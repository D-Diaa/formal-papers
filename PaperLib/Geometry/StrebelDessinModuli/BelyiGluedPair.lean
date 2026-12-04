module

public import PaperLib.Geometry.StrebelDessinModuli.GluedStrebel
public import PaperLib.Geometry.StrebelDessinModuli.SubdivisionBelyiBridge

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm

/-!
# Canonical Glued Belyi Pair of a Bipartite Ribbon Graph

For every connected bipartite ribbon graph `Γ : BipartiteRibbonGraph.{0}` whose vertices all have
degree at least `2`, equipping `PaperLib.RibbonGraph.ofBipartite Γ` with the constant half-edge
length `1 / 2` yields a compact connected Riemann surface
`GluedSurface (belyiGluedRibbon Γ hconn hdeg)` carrying an explicit holomorphic Belyi map
`belyiGluedMap Γ hconn hdeg` to `OnePoint ℂ`.

## Main declarations

* `TauCeti.RiemannSurface.cosSqrt`: the entire function `cos(√s)` used in vertex charts.
* `TauCeti.RiemannSurface.belyiGluedRibbon`: the `GluedRibbon` on
  `PaperLib.RibbonGraph.ofBipartite Γ` with constant edge length `1 / 2`.
* `TauCeti.RiemannSurface.belyiGluedMap`: the explicit holomorphic Belyi map on
  `GluedSurface (belyiGluedRibbon Γ hconn hdeg)`.
* `TauCeti.RiemannSurface.belyiGluedPair`: the resulting `AnalyticBelyiPair.{0}` whose underlying
  surface is definitionally `GluedSurface (belyiGluedRibbon Γ hconn hdeg)`.
* `TauCeti.RiemannSurface.belyiGluedPair_strebelDifferential_meromorphicEq`: the Belyi--Strebel
  pullback `(belyiGluedPair Γ hconn hdeg).strebelDifferential` is meromorphically equal to
  `GluedSurface.gluedStrebelDiff (belyiGluedRibbon Γ hconn hdeg)`.
-/

public noncomputable section

open scoped ContDiff Manifold Real Topology
open Complex Equiv Filter IsManifold Metric OnePoint Set Topology

namespace TauCeti.RiemannSurface

/-! ### 1. The Entire Function `cosSqrt(s) = cos(√s)` -/

private def cosSqrtCoeff (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n / ((2 * n).factorial : ℂ)

/-- The entire power series `cosSqrt s = ∑ (-1)^n s^n / (2n)!` with `cosSqrt (u ^ 2) = cos u`. -/
def cosSqrt (s : ℂ) : ℂ :=
  ∑' n : ℕ, cosSqrtCoeff n * s ^ n

private theorem norm_cosSqrtCoeff (n : ℕ) :
    ‖cosSqrtCoeff n‖ = ((2 * n).factorial : ℝ)⁻¹ := by
  rw [cosSqrtCoeff, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
    one_div]

private theorem summable_cosSqrt_term (s : ℂ) :
    Summable (fun n : ℕ ↦ cosSqrtCoeff n * s ^ n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖s‖ ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial ‖s‖) fun n ↦ ?_
  rw [norm_mul, norm_cosSqrtCoeff, norm_pow, inv_mul_eq_div]
  have hle : (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : n ≤ 2 * n)
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg s) n)
    (Nat.cast_pos.mpr (Nat.factorial_pos n)) hle

/-- Evaluation of `cosSqrt` on a square: `cosSqrt (u ^ 2) = Complex.cos u`. -/
theorem cosSqrt_sq (u : ℂ) : cosSqrt (u ^ 2) = Complex.cos u := by
  rw [Complex.cos_eq_tsum, cosSqrt]
  refine tsum_congr fun n ↦ ?_
  rw [cosSqrtCoeff, div_mul_eq_mul_div, ← pow_mul, mul_comm 2 n]

/-- Evaluation of `cosSqrt` at `0`: `cosSqrt 0 = 1`. -/
@[simp]
theorem cosSqrt_zero : cosSqrt 0 = 1 := by
  simpa using cosSqrt_sq 0

/-- `cosSqrt` is entire (analytic on `Set.univ`). -/
theorem analyticOnNhd_cosSqrt : AnalyticOnNhd ℂ cosSqrt Set.univ := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ cosSqrtCoeff
  have hrad : p.radius = ⊤ := by
    apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℂ cosSqrtCoeff
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      exact div_ne_zero (pow_ne_zero n (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    · have hratio : (fun n : ℕ ↦ ‖cosSqrtCoeff n.succ‖ / ‖cosSqrtCoeff n‖) =
          fun n : ℕ ↦ ((2 * n + 2 : ℝ) * (2 * n + 1 : ℝ))⁻¹ := by
        funext n
        rw [norm_cosSqrtCoeff, norm_cosSqrtCoeff]
        have hfac : (2 * n.succ).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
          have : 2 * n.succ = (2 * n + 1) + 1 := by omega
          rw [this, Nat.factorial_succ, Nat.factorial_succ]
          ring
        rw [hfac]
        have hf0 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h1 : (2 * n + 2 : ℝ) ≠ 0 := by positivity
        have h2 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hf0, h1, h2]
      rw [hratio]
      have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) htend
      have hge : (n : ℝ) + 1 ≤ (2 * n + 2 : ℝ) * (2 * n + 1 : ℝ) := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      exact inv_anti₀ (by positivity) hge
  have hfps : HasFPowerSeriesOnBall cosSqrt p 0 ⊤ := by
    refine ⟨hrad.ge, by simp, fun {y} _ ↦ ?_⟩
    rw [zero_add, cosSqrt]
    have hsum := (summable_cosSqrt_term y).hasSum
    refine hsum.congr_fun fun n ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  intro z _
  exact hfps.analyticAt_of_mem (by simp)

/-- Quadratic Taylor remainder bound `‖cosSqrt s - (1 - s / 2)‖ ≤ ‖s‖ ^ 2 / 12` for `‖s‖ ≤ 1`. -/
theorem norm_cosSqrt_sub_le {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖cosSqrt s - (1 - s / 2)‖ ≤ ‖s‖ ^ 2 / 12 := by
  have hsum := summable_cosSqrt_term s
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hfirst : ∑ i ∈ Finset.range 2, cosSqrtCoeff i * s ^ i = 1 - s / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [cosSqrtCoeff, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one, pow_one, mul_one, Nat.factorial_two, Nat.cast_ofNat]
    ring
  have htail : cosSqrt s - (1 - s / 2) = ∑' n : ℕ, cosSqrtCoeff (n + 2) * s ^ (n + 2) := by
    rw [cosSqrt, ← hsplit, hfirst]
    ring
  rw [htail]
  have hfac_ge : ∀ n : ℕ, (24 : ℝ) * (2 : ℝ) ^ n ≤ ((2 * (n + 2)).factorial : ℝ) := by
    intro n
    induction n with
    | zero => norm_num [Nat.factorial]
    | succ k ih =>
      have hstep : 2 * (k + 1 + 2) = (2 * (k + 2) + 1) + 1 := by omega
      have hfac_nat : (2 * (k + 1 + 2)).factorial =
          ((2 * (k + 2) + 1 + 1) * (2 * (k + 2) + 1)) * (2 * (k + 2)).factorial := by
        rw [hstep, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
      have hfac_r : ((2 * (k + 1 + 2)).factorial : ℝ) =
          (((2 * (k + 2) + 1 + 1) * (2 * (k + 2) + 1) : ℕ) : ℝ) *
            ((2 * (k + 2)).factorial : ℝ) := by
        exact_mod_cast hfac_nat
      have hmul2 : (2 : ℝ) ≤ (((2 * (k + 2) + 1 + 1) * (2 * (k + 2) + 1) : ℕ) : ℝ) := by
        have hnat : 2 ≤ (2 * (k + 2) + 1 + 1) * (2 * (k + 2) + 1) := by nlinarith
        exact_mod_cast hnat
      rw [hfac_r]
      calc (24 : ℝ) * 2 ^ (k + 1)
          = 2 * ((24 : ℝ) * 2 ^ k) := by ring
        _ ≤ (((2 * (k + 2) + 1 + 1) * (2 * (k + 2) + 1) : ℕ) : ℝ) *
              ((2 * (k + 2)).factorial : ℝ) :=
            mul_le_mul hmul2 ih (by positivity) (by positivity)
  have hg_sum : Summable (fun n : ℕ ↦ (‖s‖ ^ 2 / 24) * ((1 / 2 : ℝ) ^ n)) :=
    (summable_geometric_two).mul_left _
  have hbound : ∀ n : ℕ, ‖cosSqrtCoeff (n + 2) * s ^ (n + 2)‖ ≤
      (‖s‖ ^ 2 / 24) * ((1 / 2 : ℝ) ^ n) := fun n ↦ by
    rw [norm_mul, norm_cosSqrtCoeff, norm_pow, pow_add]
    have hpow_le : ‖s‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg s) hs
    have hinv_le : (((2 * (n + 2)).factorial : ℝ))⁻¹ ≤ ((24 : ℝ) * (2 : ℝ) ^ n)⁻¹ :=
      inv_anti₀ (by positivity) (hfac_ge n)
    calc (((2 * (n + 2)).factorial : ℝ))⁻¹ * (‖s‖ ^ n * ‖s‖ ^ 2)
        ≤ ((24 : ℝ) * (2 : ℝ) ^ n)⁻¹ * (1 * ‖s‖ ^ 2) := by
          gcongr
      _ = (‖s‖ ^ 2 / 24) * ((1 / 2 : ℝ) ^ n) := by
          rw [one_mul, mul_inv, one_div, inv_pow]; ring
  calc ‖∑' n : ℕ, cosSqrtCoeff (n + 2) * s ^ (n + 2)‖
      ≤ ∑' n : ℕ, ‖cosSqrtCoeff (n + 2) * s ^ (n + 2)‖ := norm_tsum_le_tsum_norm
        ((hsum.comp_injective (add_left_injective 2)).norm)
    _ ≤ ∑' n : ℕ, (‖s‖ ^ 2 / 24) * ((1 / 2 : ℝ) ^ n) :=
        ((hsum.comp_injective (add_left_injective 2)).norm).tsum_le_tsum hbound hg_sum
    _ = (‖s‖ ^ 2 / 24) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
    _ = ‖s‖ ^ 2 / 12 := by rw [tsum_geometric_two]; ring

/-! ### 2. The Glued Ribbon Graph of a Bipartite Dessin -/

/-- The underlying ribbon graph `PaperLib.RibbonGraph.ofBipartite Γ` of a connected bipartite
ribbon graph is connected. -/
theorem isConnected_ofBipartite {Γ : BipartiteRibbonGraph.{0}} (hconn : Γ.IsConnected) :
    (PaperLib.RibbonGraph.ofBipartite Γ).IsConnected := by
  let G := PaperLib.RibbonGraph.ofBipartite Γ
  rw [BipartiteRibbonGraph.isConnected_def] at hconn
  rw [PaperLib.RibbonGraph.isConnected_iff]
  obtain ⟨⟨e₀⟩, htrans⟩ := hconn
  refine ⟨⟨(true, e₀)⟩, ⟨fun d₁ d₂ ↦ ?_⟩⟩
  let K := G.monodromyGroup
  have hrot_mem : G.rot ∈ K := G.rot_mem_monodromyGroup
  have hrev_mem : G.edgeRev ∈ K := G.edgeRev_mem_monodromyGroup
  have hflip : ∀ b e, ∃ g : K, (g : Equiv.Perm G.D) (b, e) = (true, e) := by
    rintro (false | true) e
    · exact ⟨⟨G.edgeRev, hrev_mem⟩, rfl⟩
    · exact ⟨1, rfl⟩
  have hlift : ∀ h ∈ Γ.rotationGroup, ∃ g : K,
      ∀ e : Γ.E, (g : Equiv.Perm G.D) (true, e) = (true, h e) := by
    intro h hh
    rw [← BipartiteRibbonGraph.closure_pair_eq_rotationGroup] at hh
    refine Subgroup.closure_induction (p := fun h _ ↦ ∃ g : K,
        ∀ e : Γ.E, (g : Equiv.Perm G.D) (true, e) = (true, h e))
      ?_ ?_ ?_ ?_ hh
    · rintro x (rfl | rfl)
      · exact ⟨⟨G.rot, hrot_mem⟩, fun _ ↦ rfl⟩
      · refine ⟨⟨G.edgeRev * G.rot * G.edgeRev,
          Subgroup.mul_mem _ (Subgroup.mul_mem _ hrev_mem hrot_mem) hrev_mem⟩, fun e ↦ ?_⟩
        rfl
    · exact ⟨1, fun _ ↦ rfl⟩
    · rintro x y _ _ ⟨gx, hgx⟩ ⟨gy, hgy⟩
      refine ⟨gx * gy, fun e ↦ ?_⟩
      change (gx : Equiv.Perm G.D) ((gy : Equiv.Perm G.D) (true, e)) = (true, x (y e))
      rw [hgy, hgx]
    · rintro x _ ⟨gx, hgx⟩
      refine ⟨gx⁻¹, fun e ↦ ?_⟩
      have h1 := hgx (x⁻¹ e)
      have hxinv : x (x⁻¹ e) = e := by
        change (x * x⁻¹) e = e; rw [mul_inv_cancel]; rfl
      rw [hxinv] at h1
      have h2 := congrArg (fun z : G.D ↦ ((gx⁻¹ : K) : Equiv.Perm G.D) z) h1.symm
      exact h2.trans ((gx : Equiv.Perm G.D).symm_apply_apply (true, x⁻¹ e))
  rcases d₁ with ⟨b₁, e₁⟩
  rcases d₂ with ⟨b₂, e₂⟩
  obtain ⟨g₁, hg₁⟩ := hflip b₁ e₁
  obtain ⟨g₂, hg₂⟩ := hflip b₂ e₂
  obtain ⟨h, hh⟩ := htrans.exists_smul_eq e₁ e₂
  obtain ⟨gh, hgh⟩ := hlift h.1 h.2
  refine ⟨g₂⁻¹ * gh * g₁, ?_⟩
  change ((g₂⁻¹ : K) : Equiv.Perm G.D)
    ((gh : Equiv.Perm G.D) ((g₁ : Equiv.Perm G.D) (b₁, e₁))) = (b₂, e₂)
  rw [hg₁, hgh]
  have hh' : (h : Equiv.Perm Γ.E) e₁ = e₂ := hh
  rw [hh', ← hg₂]
  exact (g₂ : Equiv.Perm G.D).symm_apply_apply (b₂, e₂)

/-- The glued metric ribbon graph on `PaperLib.RibbonGraph.ofBipartite Γ` with constant edge
length `1 / 2`. -/
@[expose] def belyiGluedRibbon (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) : GluedRibbon where
  G := PaperLib.RibbonGraph.ofBipartite Γ
  w := fun _ ↦ (1 / 2 : ℝ)
  hconn := isConnected_ofBipartite hconn
  hw := (PaperLib.RibbonGraph.isMetric_iff _ _).mpr fun _ ↦ by norm_num
  hdeg := hdeg

/-- The underlying ribbon graph of `belyiGluedRibbon` is `PaperLib.RibbonGraph.ofBipartite Γ`. -/
@[simp]
theorem belyiGluedRibbon_G (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    (belyiGluedRibbon Γ hconn hdeg).G = PaperLib.RibbonGraph.ofBipartite Γ := rfl

/-- Every edge weight of `belyiGluedRibbon` is `1 / 2`. -/
@[simp]
theorem belyiGluedRibbon_w (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (e : (belyiGluedRibbon Γ hconn hdeg).G.Edge) :
    (belyiGluedRibbon Γ hconn hdeg).w e = 1 / 2 := rfl

/-- The flat chart radius of `belyiGluedRibbon` equals `1 / 8`. -/
theorem belyiGluedRibbon_flatRad (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    (belyiGluedRibbon Γ hconn hdeg).flatRad = 1 / 8 := by
  let D := belyiGluedRibbon Γ hconn hdeg
  have hmin : D.minEdgeLen = 1 / 2 := by
    apply le_antisymm
    · obtain ⟨e⟩ := D.nonemptyEdge
      exact D.minEdgeLen_le e
    · exact Finset.le_inf' _ _ fun e _ ↦ le_rfl
  change D.minEdgeLen / 4 = 1 / 8
  rw [hmin]; norm_num

/-- Vertex color (`true` = black, `false` = white) on `PaperLib.RibbonGraph.ofBipartite Γ`. -/
def belyiVertColor (Γ : BipartiteRibbonGraph.{0}) :
    (PaperLib.RibbonGraph.ofBipartite Γ).Vertex → Bool :=
  Quotient.lift (fun d : Bool × Γ.E ↦ d.1) fun x y h ↦ by
    obtain ⟨n, rfl⟩ := h
    have hstep : ∀ (m : ℤ) (z : (PaperLib.RibbonGraph.ofBipartite Γ).D),
        (((PaperLib.RibbonGraph.ofBipartite Γ).rot ^ m) z).1 = z.1 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ k ih =>
        intro z; rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; rfl
      | pred k ih =>
        intro z; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; rfl
    exact (hstep n x).symm

/-- `belyiVertColor` on `vertexOf (b, e)` equals `b`. -/
@[simp]
theorem belyiVertColor_vertexOf (Γ : BipartiteRibbonGraph.{0}) (b : Bool) (e : Γ.E) :
    belyiVertColor Γ ((PaperLib.RibbonGraph.ofBipartite Γ).vertexOf (b, e)) = b := by rfl

private theorem facePerm_fst_ofBipartite (Γ : BipartiteRibbonGraph.{0})
    (d : (PaperLib.RibbonGraph.ofBipartite Γ).D) :
    ((PaperLib.RibbonGraph.ofBipartite Γ).facePerm d).1 = !d.1 := by
  rcases d with ⟨false | true, e⟩ <;> rfl

private theorem facePerm_pow_fst_ofBipartite (Γ : BipartiteRibbonGraph.{0}) (n : ℕ)
    (d : (PaperLib.RibbonGraph.ofBipartite Γ).D) :
    (((PaperLib.RibbonGraph.ofBipartite Γ).facePerm ^ n) d).1 = if Even n then d.1 else !d.1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, facePerm_fst_ofBipartite, ih]
    by_cases hk : Even k
    · have hodd : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
      simp [hk, hodd]
    · have hev : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      simp [hk, hev]

private theorem even_faceDegree_ofBipartite (Γ : BipartiteRibbonGraph.{0})
    (f : (PaperLib.RibbonGraph.ofBipartite Γ).Face) :
    Even ((PaperLib.RibbonGraph.ofBipartite Γ).faceDegree f) := by
  obtain ⟨d, rfl⟩ := (PaperLib.RibbonGraph.ofBipartite Γ).faceOf_surjective f
  have hper : Function.minimalPeriod (PaperLib.RibbonGraph.ofBipartite Γ).facePerm d =
      (PaperLib.RibbonGraph.ofBipartite Γ).faceDegree
        ((PaperLib.RibbonGraph.ofBipartite Γ).faceOf d) :=
    ((PaperLib.RibbonGraph.ofBipartite Γ).faceDegree_faceOf_eq_minimalPeriod d).symm
  have hfix : ((PaperLib.RibbonGraph.ofBipartite Γ).facePerm ^
      (PaperLib.RibbonGraph.ofBipartite Γ).faceDegree
        ((PaperLib.RibbonGraph.ofBipartite Γ).faceOf d)) d = d := by
    rw [← hper]; exact Function.iterate_minimalPeriod
  have hfst := congrArg Prod.fst hfix
  rw [facePerm_pow_fst_ofBipartite] at hfst
  by_contra hodd
  simp only [hodd, ↓reduceIte] at hfst
  cases h : d.1 <;> simp [h] at hfst

/-- Half the face degree of a face `f` in `PaperLib.RibbonGraph.ofBipartite Γ` (the ramification
order of `belyiGluedMap` at the pole of `f`). -/
def faceHalfDeg (Γ : BipartiteRibbonGraph.{0})
    (f : (PaperLib.RibbonGraph.ofBipartite Γ).Face) : ℕ :=
  (PaperLib.RibbonGraph.ofBipartite Γ).faceDegree f / 2

private theorem two_mul_faceHalfDeg (Γ : BipartiteRibbonGraph.{0})
    (f : (PaperLib.RibbonGraph.ofBipartite Γ).Face) :
    2 * faceHalfDeg Γ f = (PaperLib.RibbonGraph.ofBipartite Γ).faceDegree f := by
  obtain ⟨k, hk⟩ := even_faceDegree_ofBipartite Γ f
  rw [faceHalfDeg, hk]
  omega

/-- Every face of `PaperLib.RibbonGraph.ofBipartite Γ` has positive half-degree. -/
theorem faceHalfDeg_pos (Γ : BipartiteRibbonGraph.{0})
    (f : (PaperLib.RibbonGraph.ofBipartite Γ).Face) :
    0 < faceHalfDeg Γ f := by
  have hpos := (PaperLib.RibbonGraph.ofBipartite Γ).faceDegree_pos f
  have h2 := two_mul_faceHalfDeg Γ f
  omega

private theorem facePerim_belyiGluedRibbon (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (f : (belyiGluedRibbon Γ hconn hdeg).G.Face) :
    (belyiGluedRibbon Γ hconn hdeg).facePerim f = (faceHalfDeg Γ f : ℝ) := by
  let D := belyiGluedRibbon Γ hconn hdeg
  rw [D.facePerim_eq_sum_range]
  simp only [D, belyiGluedRibbon_w, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 :
      ((PaperLib.RibbonGraph.ofBipartite Γ).faceDegree f : ℝ) = 2 * (faceHalfDeg Γ f : ℝ) := by
    exact_mod_cast (two_mul_faceHalfDeg Γ f).symm
  change ((PaperLib.RibbonGraph.ofBipartite Γ).faceDegree f : ℝ) * (1 / 2) = (faceHalfDeg Γ f : ℝ)
  rw [h2]; ring

private theorem dartOffset_belyiGluedRibbon (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (d : (belyiGluedRibbon Γ hconn hdeg).G.D) :
    (belyiGluedRibbon Γ hconn hdeg).dartOffset d =
      ((belyiGluedRibbon Γ hconn hdeg).dartIdx d : ℝ) / 2 := by
  change (∑ k ∈ Finset.range ((belyiGluedRibbon Γ hconn hdeg).dartIdx d),
    (belyiGluedRibbon Γ hconn hdeg).w _) = _
  simp only [belyiGluedRibbon_w, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Sign `±1` encoding the color of the canonical dart of face `f` in `belyiGluedRibbon`. -/
def faceSign (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (f : (belyiGluedRibbon Γ hconn hdeg).G.Face) : ℂ :=
  if ((belyiGluedRibbon Γ hconn hdeg).faceCanonDart f).1 then 1 else -1

/-- `faceSign` has unit modulus. -/
theorem norm_faceSign (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (f : (belyiGluedRibbon Γ hconn hdeg).G.Face) :
    ‖faceSign Γ hconn hdeg f‖ = 1 := by
  rw [faceSign]; split_ifs <;> simp

/-- `faceSign` is nonzero. -/
theorem faceSign_ne_zero (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (f : (belyiGluedRibbon Γ hconn hdeg).G.Face) :
    faceSign Γ hconn hdeg f ≠ 0 := by
  intro h0
  have := norm_faceSign Γ hconn hdeg f
  rw [h0, norm_zero] at this
  norm_num at this

private theorem faceSign_mul_faceCoord_pow (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (d : (belyiGluedRibbon Γ hconn hdeg).G.D) (ζ : ℂ) :
    faceSign Γ hconn hdeg ((belyiGluedRibbon Γ hconn hdeg).G.faceOf d) *
        ((belyiGluedRibbon Γ hconn hdeg).faceCoord d ζ) ^
          (faceHalfDeg Γ ((belyiGluedRibbon Γ hconn hdeg).G.faceOf d)) =
      (if d.1 then (1 : ℂ) else -1) * Complex.exp (2 * Real.pi * Complex.I * ζ) := by
  let D := belyiGluedRibbon Γ hconn hdeg
  set f := D.G.faceOf d
  set m := faceHalfDeg Γ f
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (faceHalfDeg_pos Γ f).ne'
  have hperim : D.facePerim f = (m : ℝ) := facePerim_belyiGluedRibbon Γ hconn hdeg f
  have hoff : D.dartOffset d = (D.dartIdx d : ℝ) / 2 := dartOffset_belyiGluedRibbon Γ hconn hdeg d
  rw [GluedSurface.faceCoord_eq, GluedSurface.dartPhase_eq, hperim, hoff, mul_pow,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have harg1 : (m : ℂ) * (Complex.I * ((2 * Real.pi / (m : ℝ) * ((D.dartIdx d : ℝ) / 2) : ℝ) : ℂ)) =
      (D.dartIdx d : ℕ) * (Real.pi * Complex.I) := by
    push_cast; field_simp [hm_ne]
  have harg2 : (m : ℂ) * (Complex.I * ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * ζ) =
      2 * Real.pi * Complex.I * ζ := by
    push_cast; field_simp [hm_ne]
  rw [harg1, harg2, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [← mul_assoc]
  congr 1
  have hpow_d := D.facePerm_pow_dartIdx d
  have hfst : d.1 =
      if Even (D.dartIdx d) then (D.faceCanonDart f).1 else !(D.faceCanonDart f).1 := by
    have h1 : (((PaperLib.RibbonGraph.ofBipartite Γ).facePerm ^ D.dartIdx d)
        (D.faceCanonDart f : (PaperLib.RibbonGraph.ofBipartite Γ).D)).1 = d.1 :=
      congrArg Prod.fst hpow_d
    have h2 := facePerm_pow_fst_ofBipartite Γ (D.dartIdx d)
      (D.faceCanonDart f : (PaperLib.RibbonGraph.ofBipartite Γ).D)
    exact h1.symm.trans h2
  rw [faceSign, hfst]
  by_cases hev : Even (D.dartIdx d)
  · simp only [hev, ↓reduceIte, Even.neg_one_pow hev, mul_one]; rfl
  · have hodd : Odd (D.dartIdx d) := Nat.not_even_iff_odd.mp hev
    simp only [hev, ↓reduceIte, Odd.neg_one_pow hodd]
    change (if (D.faceCanonDart f).1 = true then (1 : ℂ) else -1) * -1 =
      if !(D.faceCanonDart f).1 = true then 1 else -1
    cases (D.faceCanonDart f).1 <;> norm_num

/-- Universal face-disk rational formula `u ↦ -(u - 1) ^ 2 / (4 * u)`. -/
def mpFace (u : ℂ) : ℂ := -(u - 1) ^ 2 / (4 * u)

/-- Definitional formula for `mpFace`. -/
theorem mpFace_def (u : ℂ) : mpFace u = -(u - 1) ^ 2 / (4 * u) := by rfl

private theorem mpFace_exp (ζ : ℂ) :
    mpFace (Complex.exp (2 * Real.pi * Complex.I * ζ)) =
      (1 - Complex.cos (2 * Real.pi * ζ)) / 2 := by
  rw [mpFace, Complex.cos]
  set e := Complex.exp (2 * Real.pi * Complex.I * ζ)
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp (2 * Real.pi * ζ * Complex.I) = e := by
    dsimp only [e]; congr 1; ring
  have h2 : Complex.exp (-(2 * Real.pi * ζ) * Complex.I) = e⁻¹ := by
    rw [neg_mul, Complex.exp_neg, h1]
  rw [h1, h2]
  field_simp [he0]
  ring

private theorem mpFace_neg_exp (ζ : ℂ) :
    mpFace (-Complex.exp (2 * Real.pi * Complex.I * ζ)) =
      (1 + Complex.cos (2 * Real.pi * ζ)) / 2 := by
  rw [mpFace, Complex.cos]
  set e := Complex.exp (2 * Real.pi * Complex.I * ζ)
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp (2 * Real.pi * ζ * Complex.I) = e := by
    dsimp only [e]; congr 1; ring
  have h2 : Complex.exp (-(2 * Real.pi * ζ) * Complex.I) = e⁻¹ := by
    rw [neg_mul, Complex.exp_neg, h1]
  rw [h1, h2]
  field_simp [he0]
  ring

private theorem mpFace_sign_exp (b : Bool) (ζ : ℂ) :
    mpFace ((if b then (1 : ℂ) else -1) * Complex.exp (2 * Real.pi * Complex.I * ζ)) =
      if b then (1 - Complex.cos (2 * Real.pi * ζ)) / 2
      else (1 + Complex.cos (2 * Real.pi * ζ)) / 2 := by
  cases b
  · simp [mpFace_neg_exp]
  · simp [mpFace_exp]

private theorem cos_two_pi_half_sub (ζ : ℂ) :
    Complex.cos (2 * Real.pi * ((1 / 2 : ℂ) - ζ)) = -Complex.cos (2 * Real.pi * ζ) := by
  have h : 2 * Real.pi * ((1 / 2 : ℂ) - ζ) = Real.pi - 2 * Real.pi * ζ := by ring
  rw [h, Complex.cos_pi_sub]

private theorem mpFace_faceCoord (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (d : (belyiGluedRibbon Γ hconn hdeg).G.D) (ζ : ℂ) :
    mpFace (faceSign Γ hconn hdeg ((belyiGluedRibbon Γ hconn hdeg).G.faceOf d) *
      ((belyiGluedRibbon Γ hconn hdeg).faceCoord d ζ) ^
        (faceHalfDeg Γ ((belyiGluedRibbon Γ hconn hdeg).G.faceOf d))) =
      if d.1 then (1 - Complex.cos (2 * Real.pi * ζ)) / 2
      else (1 + Complex.cos (2 * Real.pi * ζ)) / 2 := by
  rw [faceSign_mul_faceCoord_pow, mpFace_sign_exp]

/-! ### 3. Explicit Belyi Map and `AnalyticBelyiPair` Construction -/

/-- Explicit holomorphic Belyi map `β_Γ : GluedSurface (belyiGluedRibbon Γ hconn hdeg) → OnePoint ℂ`
sending black vertices to `0`, white vertices to `1`, face poles to `∞`, and each flat edge strip
to `[0, 1]` via `sin²(π ζ)` or `cos²(π ζ)`. -/
def belyiGluedMap (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    GluedSurface (belyiGluedRibbon Γ hconn hdeg) → OnePoint ℂ
  | .face f w _ =>
    if w = 0 then OnePoint.infty
    else ((mpFace (faceSign Γ hconn hdeg f * w ^ faceHalfDeg Γ f) : ℂ) : OnePoint ℂ)
  | .edge e t _ =>
    ((if ((belyiGluedRibbon Γ hconn hdeg).edgeCanonDart e).1
      then (1 - Complex.cos (2 * Real.pi * (t : ℂ))) / 2
      else (1 + Complex.cos (2 * Real.pi * (t : ℂ))) / 2 : ℂ) : OnePoint ℂ)
  | .vertex v =>
    if belyiVertColor Γ v then ((0 : ℂ) : OnePoint ℂ) else ((1 : ℂ) : OnePoint ℂ)

/-- Evaluation of `belyiGluedMap` on a face point. -/
theorem belyiGluedMap_face (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (f : (belyiGluedRibbon Γ hconn hdeg).G.Face) (w : ℂ) (hw : ‖w‖ < 1) :
    belyiGluedMap Γ hconn hdeg (GluedSurface.face f w hw) =
      if w = 0 then OnePoint.infty
      else ((mpFace (faceSign Γ hconn hdeg f * w ^ faceHalfDeg Γ f) : ℂ) : OnePoint ℂ) := by rfl

/-- Evaluation of `belyiGluedMap` on an edge point. -/
theorem belyiGluedMap_edge (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (e : (belyiGluedRibbon Γ hconn hdeg).G.Edge) (t : ℝ)
    (ht : 0 < t ∧ t < (belyiGluedRibbon Γ hconn hdeg).w e) :
    belyiGluedMap Γ hconn hdeg (GluedSurface.edge e t ht) =
      ((if ((belyiGluedRibbon Γ hconn hdeg).edgeCanonDart e).1
        then (1 - Complex.cos (2 * Real.pi * (t : ℂ))) / 2
        else (1 + Complex.cos (2 * Real.pi * (t : ℂ))) / 2 : ℂ) : OnePoint ℂ) := by rfl

/-- Evaluation of `belyiGluedMap` on a vertex point. -/
theorem belyiGluedMap_vertex (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (v : (belyiGluedRibbon Γ hconn hdeg).G.Vertex) :
    belyiGluedMap Γ hconn hdeg (GluedSurface.vertex v) =
      if belyiVertColor Γ v then ((0 : ℂ) : OnePoint ℂ) else ((1 : ℂ) : OnePoint ℂ) := by rfl

private theorem belyiGluedMap_faceEmbed (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (f : (belyiGluedRibbon Γ hconn hdeg).G.Face)
    (z : GluedSurface.chartDom (belyiGluedRibbon Γ hconn hdeg) (.face f)) :
    belyiGluedMap Γ hconn hdeg (GluedSurface.faceEmbed (belyiGluedRibbon Γ hconn hdeg) f z) =
      if z.1 = 0 then OnePoint.infty
      else ((mpFace (faceSign Γ hconn hdeg f * z.1 ^ faceHalfDeg Γ f) : ℂ) : OnePoint ℂ) := rfl

private theorem belyiGluedMap_edgeEmbed (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (e : (belyiGluedRibbon Γ hconn hdeg).G.Edge)
    (ζ : GluedSurface.chartDom (belyiGluedRibbon Γ hconn hdeg) (.edge e)) :
    belyiGluedMap Γ hconn hdeg (GluedSurface.edgeEmbed (belyiGluedRibbon Γ hconn hdeg) e ζ) =
      ((if ((belyiGluedRibbon Γ hconn hdeg).edgeCanonDart e).1
        then (1 - Complex.cos (2 * Real.pi * ζ.1)) / 2
        else (1 + Complex.cos (2 * Real.pi * ζ.1)) / 2 : ℂ) : OnePoint ℂ) := by
  let D := belyiGluedRibbon Γ hconn hdeg
  rcases lt_trichotomy ζ.1.im 0 with hneg | hzero | hpos
  · rw [GluedSurface.edgeEmbed_of_im_neg D e ζ hneg]
    set d' := D.G.edgeRev (D.edgeCanonDart e)
    have hfc0 : D.faceCoord d' ((D.w e : ℂ) - ζ.1) ≠ 0 := D.faceCoord_ne_zero _ _
    simp only [belyiGluedMap, hfc0, ↓reduceIte]
    rw [mpFace_faceCoord]
    have hflip : d'.1 = !(D.edgeCanonDart e).1 := rfl
    have hw : (D.w e : ℂ) = (1 / 2 : ℂ) := by simp [D]
    rw [hflip, hw, cos_two_pi_half_sub]
    cases (D.edgeCanonDart e).1 <;> simp [sub_eq_add_neg]
  · rw [GluedSurface.edgeEmbed_of_im_zero D e ζ hzero]
    have hreal : (ζ.1.re : ℂ) = ζ.1 := Complex.ext rfl (by simpa using hzero.symm)
    simp only [belyiGluedMap, hreal]
  · rw [GluedSurface.edgeEmbed_of_im_pos D e ζ hpos]
    set d := D.edgeCanonDart e
    have hfc0 : D.faceCoord d ζ.1 ≠ 0 := D.faceCoord_ne_zero _ _
    simp only [belyiGluedMap, hfc0, ↓reduceIte]
    rw [mpFace_faceCoord]

/-- Evaluation of `belyiGluedMap` along an oriented dart edge point. -/
theorem belyiGluedMap_dartEdgePoint (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (d : (belyiGluedRibbon Γ hconn hdeg).G.D) {t : ℝ}
    (ht : 0 < t ∧ t < (belyiGluedRibbon Γ hconn hdeg).w
      ((belyiGluedRibbon Γ hconn hdeg).G.edgeOf d)) :
    belyiGluedMap Γ hconn hdeg (GluedSurface.dartEdgePoint (belyiGluedRibbon Γ hconn hdeg) d ht) =
      ((if d.1 then (1 - Complex.cos (2 * Real.pi * (t : ℂ))) / 2
        else (1 + Complex.cos (2 * Real.pi * (t : ℂ))) / 2 : ℂ) : OnePoint ℂ) := by
  let D := belyiGluedRibbon Γ hconn hdeg
  by_cases hc : d = D.edgeCanonDart (D.G.edgeOf d)
  · rw [GluedSurface.dartEdgePoint_of_eq D hc, belyiGluedMap_edge]
    have hc1 : ((belyiGluedRibbon Γ hconn hdeg).edgeCanonDart (D.G.edgeOf d)).1 = d.1 :=
      congrArg Prod.fst hc.symm
    rw [hc1]
  · rw [GluedSurface.dartEdgePoint_of_ne D hc, belyiGluedMap_edge]
    have hrev : d = D.G.edgeRev (D.edgeCanonDart (D.G.edgeOf d)) :=
      (D.eq_edgeCanonDart_or_edgeRev d).resolve_left hc
    have hflip : d.1 = !((belyiGluedRibbon Γ hconn hdeg).edgeCanonDart (D.G.edgeOf d)).1 := by
      have h1 : d.1 = (D.G.edgeRev (D.edgeCanonDart (D.G.edgeOf d))).1 := congrArg Prod.fst hrev
      exact h1
    have hw : (D.w (D.G.edgeOf d) : ℝ) = 1 / 2 := rfl
    rw [hw, Complex.ofReal_sub]
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [hhalf, cos_two_pi_half_sub, hflip]
    cases ((belyiGluedRibbon Γ hconn hdeg).edgeCanonDart (D.G.edgeOf d)).1 <;>
      simp [sub_eq_add_neg]

/-- Evaluation of `belyiGluedMap` in a vertex chart via the entire function `cosSqrt`. -/
theorem belyiGluedMap_vertEmbed (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (v : (belyiGluedRibbon Γ hconn hdeg).G.Vertex)
    (z : GluedSurface.chartDom (belyiGluedRibbon Γ hconn hdeg) (.vert v)) :
    belyiGluedMap Γ hconn hdeg (GluedSurface.vertEmbed (belyiGluedRibbon Γ hconn hdeg) v z) =
      ((if belyiVertColor Γ v
        then (1 - cosSqrt ((2 * Real.pi : ℂ) ^ 2 *
          z.1 ^ (belyiGluedRibbon Γ hconn hdeg).G.vertexDegree v)) / 2
        else (1 + cosSqrt ((2 * Real.pi : ℂ) ^ 2 *
          z.1 ^ (belyiGluedRibbon Γ hconn hdeg).G.vertexDegree v)) / 2
        : ℂ) : OnePoint ℂ) := by
  let D := belyiGluedRibbon Γ hconn hdeg
  have hk_ne : D.G.vertexDegree v ≠ 0 := (D.G.vertexDegree_pos v).ne'
  rcases GluedSurface.exists_vert_decomp D v z with hz0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ, hζ, hzz⟩
  · rw [GluedSurface.vertEmbed_eq_vertex_of_val_zero D hz0, hz0, zero_pow hk_ne, mul_zero,
      cosSqrt_zero]
    simp only [belyiGluedMap]
    cases belyiVertColor Γ v <;> norm_num
  · rw [GluedSurface.vertEmbed_eq_ray_of_val D j ht hzt, belyiGluedMap_dartEdgePoint]
    have hpow : z.1 ^ D.G.vertexDegree v = ((t : ℂ)) ^ 2 := by
      rw [hzt, sectorCoord_def, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hkC : (D.G.vertexDegree v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
      have h1 : (D.G.vertexDegree v : ℂ) *
          (Complex.I * ((2 * Real.pi * (j : ℝ) / (D.G.vertexDegree v : ℝ) : ℝ) : ℂ)) =
          (j : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hkC]
      have h2 : (D.G.vertexDegree v : ℂ) *
          (((2 : ℂ) / (D.G.vertexDegree v : ℂ)) * Complex.log (t : ℂ)) =
          (2 : ℕ) * Complex.log (t : ℂ) := by push_cast; field_simp [hkC]
      rw [h1, h2, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
        Complex.exp_nat_mul, Complex.exp_log (Complex.ofReal_ne_zero.mpr ht.1.ne')]
    have hcol : (D.vertDart v j).1 = belyiVertColor Γ v :=
      (belyiVertColor_vertexOf Γ (D.vertDart v j).1 (D.vertDart v j).2).symm.trans
        (congrArg (belyiVertColor Γ) (D.vertexOf_vertDart v j))
    rw [hpow, ← mul_pow, cosSqrt_sq, hcol]
  · rw [GluedSurface.vertEmbed_eq_sector_of_val D j hζ hzz]
    have hfc0 : D.faceCoord (D.vertDart v j) ζ ≠ 0 := D.faceCoord_ne_zero _ _
    simp only [belyiGluedMap, hfc0, ↓reduceIte]
    rw [mpFace_faceCoord]
    have hpow : z.1 ^ D.G.vertexDegree v = ζ ^ 2 := by
      rw [hzz]; exact sectorCoord_pow_eq_sq hk_ne j hζ
    have hcol : (D.vertDart v j).1 = belyiVertColor Γ v :=
      (belyiVertColor_vertexOf Γ (D.vertDart v j).1 (D.vertDart v j).2).symm.trans
        (congrArg (belyiVertColor Γ) (D.vertexOf_vertDart v j))
    rw [hpow, ← mul_pow, cosSqrt_sq, hcol]

private lemma belyi_edge_chart_mem (D : GluedRibbon) (e : D.G.Edge) {t : ℝ}
    (ht : 0 < t ∧ t < D.w e) :
    ∃ ht_dom : (t : ℂ) ∈ GluedSurface.chartDom D (.edge e),
      GluedSurface.edge e t ht = GluedSurface.gluedEmbed D (.edge e) ⟨(t : ℂ), ht_dom⟩ ∧
      GluedSurface.edge e t ht ∈ (GluedSurface.gluedChart D (.edge e)).source ∧
      GluedSurface.gluedChart D (.edge e) (GluedSurface.edge e t ht) = (t : ℂ) := by
  have ht_dom : (t : ℂ) ∈ GluedSurface.chartDom D (.edge e) :=
    (GluedSurface.mem_chartDom_edge D e (t : ℂ)).mpr
      ⟨by rw [Complex.ofReal_re]; exact ht.1, by rw [Complex.ofReal_re]; exact ht.2⟩
  have hx_eq : GluedSurface.edge e t ht =
      GluedSurface.gluedEmbed D (.edge e) ⟨(t : ℂ), ht_dom⟩ := by
    rw [GluedSurface.gluedEmbed_edge,
      GluedSurface.edgeEmbed_of_im_zero D e ⟨(t : ℂ), ht_dom⟩ (by simp)]
    simp
  have hx_src : GluedSurface.edge e t ht ∈ (GluedSurface.gluedChart D (.edge e)).source := by
    rw [GluedSurface.gluedChart_source]; exact ⟨⟨(t : ℂ), ht_dom⟩, hx_eq.symm⟩
  have hc_val : GluedSurface.gluedChart D (.edge e) (GluedSurface.edge e t ht) = (t : ℂ) := by
    rw [hx_eq]; exact GluedSurface.gluedChart_apply_embed D (.edge e) ⟨(t : ℂ), ht_dom⟩
  exact ⟨ht_dom, hx_eq, hx_src, hc_val⟩

/-- `belyiGluedMap` is everywhere holomorphic (`MDifferentiable 𝓘(ℂ) 𝓘(ℂ)`). -/
theorem mdifferentiable_belyiGluedMap (Γ : BipartiteRibbonGraph.{0})
    (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (belyiGluedMap Γ hconn hdeg) := by
  let D := belyiGluedRibbon Γ hconn hdeg
  intro x
  cases x with
  | face f w hw =>
    let c := GluedSurface.gluedChart D (.face f)
    have hc_atlas : c ∈ maximalAtlas 𝓘(ℂ) 1 (GluedSurface D) :=
      GluedSurface.gluedChart_mem_maximalAtlas D (.face f)
    have hx_src : GluedSurface.face f w hw ∈ c.source := by
      rw [GluedSurface.gluedChart_source]
      exact ⟨⟨w, (GluedSurface.mem_chartDom_face D f w).mpr (mem_ball_zero_iff.mpr hw)⟩, rfl⟩
    have hc_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c (GluedSurface.face f w hw) :=
      (contMDiffAt_of_mem_maximalAtlas hc_atlas hx_src).mdifferentiableAt one_ne_zero
    have hc_val : c (GluedSurface.face f w hw) = w :=
      GluedSurface.gluedChart_apply_embed D (.face f)
        ⟨w, (GluedSurface.mem_chartDom_face D f w).mpr (mem_ball_zero_iff.mpr hw)⟩
    let uFun : ℂ → ℂ := fun z ↦ faceSign Γ hconn hdeg f * z ^ faceHalfDeg Γ f
    have hu_ana : ∀ z, AnalyticAt ℂ uFun z := fun z ↦
      analyticAt_const.mul (analyticAt_id.pow _)
    have hu_norm : ∀ z, ‖z‖ < 1 → ‖uFun z‖ < 1 := fun z hz ↦ by
      rw [norm_mul, norm_faceSign, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (faceHalfDeg_pos Γ f).ne'
    by_cases hw0 : w = 0
    · subst hw0
      let gInv : ℂ → ℂ := fun z ↦ -4 * uFun z / (uFun z - 1) ^ 2
      have hden0 : (uFun 0 - 1) ^ 2 ≠ 0 := by
        have : uFun 0 = 0 := by simp [uFun, zero_pow (faceHalfDeg_pos Γ f).ne']
        rw [this]; norm_num
      have hg_ana : AnalyticAt ℂ gInv 0 :=
        (analyticAt_const.mul (hu_ana 0)).div ((hu_ana 0 |>.sub analyticAt_const).pow 2) hden0
      have hinv_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart.symm ∘ gInv) 0 := by
        have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.invChart.symm (gInv 0) :=
          OnePoint.contMDiff_invChart_symm.mdifferentiable (by simp) (gInv 0)
        exact h1.comp 0 hg_ana.differentiableAt.mdifferentiableAt
      have hcomp := (hc_val.symm ▸ hinv_md).comp (GluedSurface.face f 0 hw) hc_at
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.mem_nhds hx_src] with y hy
      rw [GluedSurface.gluedChart_source] at hy
      obtain ⟨⟨z, hz⟩, rfl⟩ := hy
      have hzb : ‖z‖ < 1 := mem_ball_zero_iff.mp ((GluedSurface.mem_chartDom_face D f z).mp hz)
      change belyiGluedMap Γ hconn hdeg (GluedSurface.faceEmbed D f ⟨z, hz⟩) =
        OnePoint.invChart.symm (gInv (c (GluedSurface.gluedEmbed D (.face f) ⟨z, hz⟩)))
      rw [GluedSurface.gluedChart_apply_embed, belyiGluedMap_faceEmbed]
      by_cases hz0 : z = 0
      · subst hz0
        have hu0 : uFun 0 = 0 := by simp [uFun, zero_pow (faceHalfDeg_pos Γ f).ne']
        simp [gInv, hu0, OnePoint.invChart_symm_zero]
      · simp only [hz0, ↓reduceIte]
        have hu_ne : uFun z ≠ 0 :=
          mul_ne_zero (faceSign_ne_zero Γ hconn hdeg f) (pow_ne_zero _ hz0)
        have hu_sub : uFun z - 1 ≠ 0 := fun h ↦ by
          have : ‖uFun z‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
          linarith [hu_norm z hzb]
        have hg_ne : gInv z ≠ 0 :=
          div_ne_zero (mul_ne_zero (by norm_num) hu_ne) (pow_ne_zero 2 hu_sub)
        rw [OnePoint.invChart_symm_of_ne_zero hg_ne]
        congr 1
        dsimp only [mpFace, gInv, uFun]
        field_simp [hu_ne, hu_sub]
    · have hu_ne : uFun w ≠ 0 :=
        mul_ne_zero (faceSign_ne_zero Γ hconn hdeg f) (pow_ne_zero _ hw0)
      have hmp_ana : AnalyticAt ℂ (fun z ↦ mpFace (uFun z)) w :=
        ((hu_ana w |>.sub analyticAt_const).pow 2).neg.div (analyticAt_const.mul (hu_ana w))
          (mul_ne_zero (by norm_num) hu_ne)
      have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun z : ℂ ↦ ((mpFace (uFun z) : ℂ) : OnePoint ℂ)) w :=
        (OnePoint.contMDiff_coe.mdifferentiable (by simp) _).comp w
          hmp_ana.differentiableAt.mdifferentiableAt
      have hcomp := (hc_val.symm ▸ hcoe_md).comp (GluedSurface.face f w hw) hc_at
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.mem_nhds hx_src,
        isOpen_ne.mem_nhds (show GluedSurface.face f w hw ≠ GluedSurface.face f 0 (by simp) from
          fun heq ↦ hw0 (by cases heq; rfl))] with y hy hne
      rw [GluedSurface.gluedChart_source] at hy
      obtain ⟨⟨z, hz⟩, rfl⟩ := hy
      have hz0 : z ≠ 0 := fun h0 ↦ hne (by subst h0; rfl)
      change belyiGluedMap Γ hconn hdeg (GluedSurface.faceEmbed D f ⟨z, hz⟩) =
        ((mpFace (uFun (c (GluedSurface.gluedEmbed D (.face f) ⟨z, hz⟩))) : ℂ) : OnePoint ℂ)
      rw [GluedSurface.gluedChart_apply_embed, belyiGluedMap_faceEmbed]
      simp only [hz0, ↓reduceIte, uFun]
  | edge e t ht =>
    let c := GluedSurface.gluedChart D (.edge e)
    have hc_atlas : c ∈ maximalAtlas 𝓘(ℂ) 1 (GluedSurface D) :=
      GluedSurface.gluedChart_mem_maximalAtlas D (.edge e)
    obtain ⟨ht_dom, hx_eq, hx_src, hc_val⟩ := belyi_edge_chart_mem D e ht
    have hc_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c (GluedSurface.edge e t ht) :=
      (contMDiffAt_of_mem_maximalAtlas hc_atlas hx_src).mdifferentiableAt one_ne_zero
    let gEdge : ℂ → ℂ := fun ζ ↦
      if (D.edgeCanonDart e).1 then (1 - Complex.cos (2 * Real.pi * ζ)) / 2
      else (1 + Complex.cos (2 * Real.pi * ζ)) / 2
    have hg_diff : DifferentiableAt ℂ gEdge (t : ℂ) := by
      dsimp only [gEdge]
      split_ifs <;> fun_prop
    have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun ζ : ℂ ↦ (gEdge ζ : OnePoint ℂ)) (t : ℂ) :=
      (OnePoint.contMDiff_coe.mdifferentiable (by simp) _).comp (t : ℂ) hg_diff.mdifferentiableAt
    have hcomp := (hc_val.symm ▸ hcoe_md).comp (GluedSurface.edge e t ht) hc_at
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hx_src] with y hy
    rw [GluedSurface.gluedChart_source] at hy
    obtain ⟨⟨ζ, hζ⟩, rfl⟩ := hy
    change belyiGluedMap Γ hconn hdeg (GluedSurface.edgeEmbed D e ⟨ζ, hζ⟩) =
      (gEdge (c (GluedSurface.gluedEmbed D (.edge e) ⟨ζ, hζ⟩)) : OnePoint ℂ)
    rw [GluedSurface.gluedChart_apply_embed, belyiGluedMap_edgeEmbed]
  | vertex v =>
    let c := GluedSurface.gluedChart D (.vert v)
    have hc_atlas : c ∈ maximalAtlas 𝓘(ℂ) 1 (GluedSurface D) :=
      GluedSurface.gluedChart_mem_maximalAtlas D (.vert v)
    have h0_dom : (0 : ℂ) ∈ GluedSurface.chartDom D (.vert v) :=
      (GluedSurface.mem_chartDom_vert D v 0).mpr (mem_ball_self (D.vertRad_pos v))
    have hx_eq : GluedSurface.vertex v = GluedSurface.gluedEmbed D (.vert v) ⟨0, h0_dom⟩ :=
      (GluedSurface.vertEmbed_eq_vertex_of_val_zero D rfl).symm
    have hx_src : GluedSurface.vertex v ∈ c.source := by
      rw [GluedSurface.gluedChart_source]; exact ⟨⟨0, h0_dom⟩, hx_eq.symm⟩
    have hc_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c (GluedSurface.vertex v) :=
      (contMDiffAt_of_mem_maximalAtlas hc_atlas hx_src).mdifferentiableAt one_ne_zero
    have hc_val : c (GluedSurface.vertex v) = 0 := by
      rw [hx_eq]; exact GluedSurface.gluedChart_apply_embed D (.vert v) ⟨0, h0_dom⟩
    let gVert : ℂ → ℂ := fun z ↦
      if belyiVertColor Γ v
      then (1 - cosSqrt ((2 * Real.pi : ℂ) ^ 2 * z ^ D.G.vertexDegree v)) / 2
      else (1 + cosSqrt ((2 * Real.pi : ℂ) ^ 2 * z ^ D.G.vertexDegree v)) / 2
    have hg_diff : DifferentiableAt ℂ gVert 0 := by
      have hcs : DifferentiableAt ℂ
          (fun z : ℂ ↦ cosSqrt ((2 * Real.pi : ℂ) ^ 2 * z ^ D.G.vertexDegree v)) 0 :=
        (analyticOnNhd_cosSqrt _ (Set.mem_univ _)).differentiableAt.comp 0
          ((differentiableAt_const _).mul (differentiableAt_id.pow _))
      dsimp only [gVert]
      split_ifs
      · exact ((differentiableAt_const _).sub hcs).div_const _
      · exact ((differentiableAt_const _).add hcs).div_const _
    have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ (gVert z : OnePoint ℂ)) 0 :=
      (OnePoint.contMDiff_coe.mdifferentiable (by simp) _).comp 0 hg_diff.mdifferentiableAt
    have hcomp := (hc_val.symm ▸ hcoe_md).comp (GluedSurface.vertex v) hc_at
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hx_src] with y hy
    rw [GluedSurface.gluedChart_source] at hy
    obtain ⟨⟨z, hz⟩, rfl⟩ := hy
    change belyiGluedMap Γ hconn hdeg (GluedSurface.vertEmbed D v ⟨z, hz⟩) =
      (gVert (c (GluedSurface.gluedEmbed D (.vert v) ⟨z, hz⟩)) : OnePoint ℂ)
    rw [GluedSurface.gluedChart_apply_embed, belyiGluedMap_vertEmbed]

/-- `belyiGluedMap` is nonconstant. -/
theorem exists_ne_belyiGluedMap (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    ∃ x x', belyiGluedMap Γ hconn hdeg x ≠ belyiGluedMap Γ hconn hdeg x' := by
  let D := belyiGluedRibbon Γ hconn hdeg
  obtain ⟨d₀⟩ := D.nonemptyD
  refine ⟨GluedSurface.face (D.G.faceOf d₀) 0 (by simp),
    GluedSurface.vertex (D.G.vertexOf d₀), ?_⟩
  simp only [belyiGluedMap, ↓reduceIte]
  split_ifs
  · exact OnePoint.infty_ne_coe 0
  · exact OnePoint.infty_ne_coe 1

private theorem localMultiplicity_eq_one_of_chart_deriv_ne_zero
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {f : X → OnePoint ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {c : OpenPartialHomeomorph X ℂ} {x : X} (hx : x ∈ c.source)
    {g : ℂ → ℂ} (hg_ana : AnalyticAt ℂ g (c x)) (hg_deriv : deriv g (c x) ≠ 0)
    (hfg : ∀ᶠ y in 𝓝 x, f y = (g (c y) : OnePoint ℂ)) :
    localMultiplicity f x = 1 := by
  rw [localMultiplicity_eq_one_iff (Filter.Eventually.of_forall hf)]
  obtain ⟨V, hV_nhds, hV_inj⟩ := (exists_injOn_nhds_iff_deriv_ne_zero hg_ana).mpr hg_deriv
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (c.open_source.mem_nhds hx)
      (Filter.inter_mem ((c.continuousAt hx).preimage_mem_nhds hV_nhds) hfg))
  refine ⟨U, hU_open.mem_nhds hxU, fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_⟩
  obtain ⟨hx₁_src, hx₁_V, hx₁_fg⟩ := hU_sub hx₁
  obtain ⟨hx₂_src, hx₂_V, hx₂_fg⟩ := hU_sub hx₂
  have hgEq : g (c x₁) = g (c x₂) :=
    OnePoint.coe_injective (hx₁_fg.symm.trans (hEq.trans hx₂_fg))
  exact c.injOn hx₁_src hx₂_src (hV_inj hx₁_V hx₂_V hgEq)

/-- Every branch value of `belyiGluedMap` lies in `{0, 1, ∞}`. -/
theorem branchValues_subset_belyiGluedMap (Γ : BipartiteRibbonGraph.{0})
    (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    (FiniteHolomorphicMap.ofMDifferentiable (mdifferentiable_belyiGluedMap Γ hconn hdeg)
      (exists_ne_belyiGluedMap Γ hconn hdeg)).branchValues ⊆
        {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} := by
  let D := belyiGluedRibbon Γ hconn hdeg
  let β := FiniteHolomorphicMap.ofMDifferentiable (mdifferentiable_belyiGluedMap Γ hconn hdeg)
    (exists_ne_belyiGluedMap Γ hconn hdeg)
  intro y hy
  rw [FiniteHolomorphicMap.mem_branchValues_iff] at hy
  obtain ⟨x, rfl, hmult⟩ := hy
  have hcoe : (β : GluedSurface D → OnePoint ℂ) = belyiGluedMap Γ hconn hdeg :=
    FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  have hmult' : localMultiplicity (belyiGluedMap Γ hconn hdeg) x ≠ 1 := by
    rw [hcoe] at hmult; omega
  rw [hcoe]
  cases x with
  | vertex v =>
    simp only [belyiGluedMap]
    cases belyiVertColor Γ v <;> simp
  | face f w hw =>
    by_cases hw0 : w = 0
    · subst hw0; simp [belyiGluedMap]
    · exfalso; apply hmult'
      let c := GluedSurface.gluedChart D (.face f)
      have hx_dom : w ∈ GluedSurface.chartDom D (.face f) :=
        (GluedSurface.mem_chartDom_face D f w).mpr (mem_ball_zero_iff.mpr hw)
      have hx_src : GluedSurface.face f w hw ∈ c.source := by
        rw [GluedSurface.gluedChart_source]; exact ⟨⟨w, hx_dom⟩, rfl⟩
      have hc_val : c (GluedSurface.face f w hw) = w :=
        GluedSurface.gluedChart_apply_embed D (.face f) ⟨w, hx_dom⟩
      let m := faceHalfDeg Γ f
      let s := faceSign Γ hconn hdeg f
      let uFun : ℂ → ℂ := fun z ↦ s * z ^ m
      have hu_ana : AnalyticAt ℂ uFun w := analyticAt_const.mul (analyticAt_id.pow _)
      have hu_ne : uFun w ≠ 0 := mul_ne_zero (faceSign_ne_zero Γ hconn hdeg f) (pow_ne_zero _ hw0)
      have hmp_ana : AnalyticAt ℂ (fun z ↦ mpFace (uFun z)) w :=
        ((hu_ana.sub analyticAt_const).pow 2).neg.div (analyticAt_const.mul hu_ana)
          (mul_ne_zero (by norm_num) hu_ne)
      have hderiv_u : HasDerivAt uFun (s * ((m : ℂ) * w ^ (m - 1))) w :=
        (hasDerivAt_pow m w).const_mul s
      have hderiv_mp : HasDerivAt mpFace (-(uFun w ^ 2 - 1) / (4 * uFun w ^ 2)) (uFun w) := by
        have h1 : HasDerivAt (fun u : ℂ ↦ -(u - 1) ^ 2) (-(2 * (uFun w - 1))) (uFun w) := by
          have hsub := (hasDerivAt_id (uFun w)).sub_const 1
          have hsq := (hsub.pow 2).fun_neg
          simpa using hsq
        have h2 : HasDerivAt (fun u : ℂ ↦ 4 * u) 4 (uFun w) := by
          simpa using (hasDerivAt_id (uFun w)).const_mul (4 : ℂ)
        refine (h1.div h2 (mul_ne_zero (by norm_num) hu_ne)).congr_deriv ?_
        field_simp [hu_ne]; ring
      have hderiv_comp : HasDerivAt (fun z ↦ mpFace (uFun z))
          (-(uFun w ^ 2 - 1) / (4 * uFun w ^ 2) * (s * ((m : ℂ) * w ^ (m - 1)))) w :=
        hderiv_mp.comp w hderiv_u
      have hderiv_ne : deriv (fun z ↦ mpFace (uFun z)) w ≠ 0 := by
        rw [hderiv_comp.deriv]
        have hu_norm : ‖uFun w‖ < 1 := by
          dsimp only [uFun]; rw [norm_mul, norm_faceSign, one_mul, norm_pow]
          exact pow_lt_one₀ (norm_nonneg w) hw (faceHalfDeg_pos Γ f).ne'
        have hu2_ne : uFun w ^ 2 - 1 ≠ 0 := fun h ↦ by
          have h1 : ‖uFun w‖ ^ 2 = 1 := by
            rw [← norm_pow, sub_eq_zero.mp h, norm_one]
          nlinarith [norm_nonneg (uFun w)]
        exact mul_ne_zero
          (div_ne_zero (neg_ne_zero.mpr hu2_ne) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu_ne)))
          (mul_ne_zero (faceSign_ne_zero Γ hconn hdeg f)
            (mul_ne_zero (Nat.cast_ne_zero.mpr (faceHalfDeg_pos Γ f).ne') (pow_ne_zero _ hw0)))
      refine localMultiplicity_eq_one_of_chart_deriv_ne_zero
        (mdifferentiable_belyiGluedMap Γ hconn hdeg) hx_src (hc_val.symm ▸ hmp_ana)
        (hc_val.symm ▸ hderiv_ne) ?_
      filter_upwards [c.open_source.mem_nhds hx_src,
        isOpen_ne.mem_nhds (show GluedSurface.face f w hw ≠ GluedSurface.face f 0 (by simp) from
          fun heq ↦ hw0 (by cases heq; rfl))] with y hy hne
      rw [GluedSurface.gluedChart_source] at hy
      obtain ⟨⟨z, hz⟩, rfl⟩ := hy
      have hz0 : z ≠ 0 := fun h0 ↦ hne (by subst h0; rfl)
      change belyiGluedMap Γ hconn hdeg (GluedSurface.faceEmbed D f ⟨z, hz⟩) =
        ((mpFace (uFun (c (GluedSurface.gluedEmbed D (.face f) ⟨z, hz⟩))) : ℂ) : OnePoint ℂ)
      rw [GluedSurface.gluedChart_apply_embed, belyiGluedMap_faceEmbed]
      simp only [hz0, ↓reduceIte, uFun, s, m]
  | edge e t ht =>
    exfalso; apply hmult'
    let c := GluedSurface.gluedChart D (.edge e)
    obtain ⟨ht_dom, _, hx_src, hc_val⟩ := belyi_edge_chart_mem D e ht
    let gEdge : ℂ → ℂ := fun ζ ↦
      if (D.edgeCanonDart e).1 then (1 - Complex.cos (2 * Real.pi * ζ)) / 2
      else (1 + Complex.cos (2 * Real.pi * ζ)) / 2
    have hg_ana : AnalyticAt ℂ gEdge (t : ℂ) := by
      have hdiff : Differentiable ℂ gEdge := by
        dsimp only [gEdge]; split_ifs <;> fun_prop
      exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ) _ (Set.mem_univ _)
    have hsin_ne : Complex.sin (2 * Real.pi * (t : ℂ)) ≠ 0 := by
      have h1 : Complex.sin (2 * Real.pi * (t : ℂ)) = ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sin]; push_cast; rfl
      rw [h1, Complex.ofReal_ne_zero]
      have ht1 : 0 < t := ht.1
      have hlt : t < 1 / 2 := ht.2
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    have hderiv_ne : deriv gEdge (t : ℂ) ≠ 0 := by
      have hcos_d : HasDerivAt (fun ζ : ℂ ↦ Complex.cos (2 * Real.pi * ζ))
          (-Complex.sin (2 * Real.pi * (t : ℂ)) * (2 * Real.pi)) (t : ℂ) := by
        have hlin : HasDerivAt (fun ζ : ℂ ↦ (2 * Real.pi : ℂ) * ζ) (2 * Real.pi : ℂ) (t : ℂ) := by
          simpa using (hasDerivAt_id (t : ℂ)).const_mul (2 * Real.pi : ℂ)
        exact (Complex.hasDerivAt_cos _).comp (t : ℂ) hlin
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp only [gEdge]
      split_ifs
      · have hd : HasDerivAt (fun ζ ↦ (1 - Complex.cos (2 * Real.pi * ζ)) / 2)
            ((Real.pi : ℂ) * Complex.sin (2 * Real.pi * (t : ℂ))) (t : ℂ) := by
          refine ((hcos_d.const_sub 1).div_const 2).congr_deriv ?_; ring
        rw [hd.deriv]; exact mul_ne_zero hpi_ne hsin_ne
      · have hd : HasDerivAt (fun ζ ↦ (1 + Complex.cos (2 * Real.pi * ζ)) / 2)
            (-((Real.pi : ℂ) * Complex.sin (2 * Real.pi * (t : ℂ)))) (t : ℂ) := by
          refine ((hcos_d.const_add 1).div_const 2).congr_deriv ?_; ring
        rw [hd.deriv]; exact neg_ne_zero.mpr (mul_ne_zero hpi_ne hsin_ne)
    refine localMultiplicity_eq_one_of_chart_deriv_ne_zero
      (mdifferentiable_belyiGluedMap Γ hconn hdeg) hx_src (hc_val.symm ▸ hg_ana)
      (hc_val.symm ▸ hderiv_ne) ?_
    filter_upwards [c.open_source.mem_nhds hx_src] with y hy
    rw [GluedSurface.gluedChart_source] at hy
    obtain ⟨⟨ζ, hζ⟩, rfl⟩ := hy
    change belyiGluedMap Γ hconn hdeg (GluedSurface.edgeEmbed D e ⟨ζ, hζ⟩) =
      (gEdge (c (GluedSurface.gluedEmbed D (.edge e) ⟨ζ, hζ⟩)) : OnePoint ℂ)
    rw [GluedSurface.gluedChart_apply_embed, belyiGluedMap_edgeEmbed]

/-- The canonical `AnalyticBelyiPair.{0}` attached to a connected bipartite ribbon graph `Γ` with
all vertex degrees at least `2`. Its underlying Riemann surface is definitionally
`GluedSurface (belyiGluedRibbon Γ hconn hdeg)`. -/
@[expose] def belyiGluedPair (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) : AnalyticBelyiPair.{0} where
  X := GluedSurface (belyiGluedRibbon Γ hconn hdeg)
  β := FiniteHolomorphicMap.ofMDifferentiable (mdifferentiable_belyiGluedMap Γ hconn hdeg)
    (exists_ne_belyiGluedMap Γ hconn hdeg)
  branchValues_subset := branchValues_subset_belyiGluedMap Γ hconn hdeg

/-- The underlying surface of `belyiGluedPair` is `GluedSurface (belyiGluedRibbon Γ hconn hdeg)`. -/
@[simp]
theorem belyiGluedPair_X (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    (belyiGluedPair Γ hconn hdeg).X = GluedSurface (belyiGluedRibbon Γ hconn hdeg) := rfl

/-- The Belyi map of `belyiGluedPair` coerces to `belyiGluedMap`. -/
@[simp]
theorem coe_β_belyiGluedPair (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    ⇑(belyiGluedPair Γ hconn hdeg).β = belyiGluedMap Γ hconn hdeg :=
  FiniteHolomorphicMap.coe_ofMDifferentiable _ _

/-! ### 4. Belyi--Strebel Pullback Matches `gluedStrebelDiff` -/

/-- The Belyi--Strebel pullback of `mulasePenkavaStrebel` along `belyiGluedPair` is meromorphically
equal to `GluedSurface.gluedStrebelDiff (belyiGluedRibbon Γ hconn hdeg)`. -/
theorem belyiGluedPair_strebelDifferential_meromorphicEq
    (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    (belyiGluedPair Γ hconn hdeg).strebelDifferential.MeromorphicEq
      (GluedSurface.gluedStrebelDiff (belyiGluedRibbon Γ hconn hdeg)) := by
  set D := belyiGluedRibbon Γ hconn hdeg
  rw [AnalyticBelyiPair.strebelDifferential_def]
  have hβ_fn : ((belyiGluedPair Γ hconn hdeg).β : GluedSurface D → OnePoint ℂ) =
      belyiGluedMap Γ hconn hdeg := coe_β_belyiGluedPair Γ hconn hdeg
  change (mulasePenkavaStrebel.pullback
      ((belyiGluedPair Γ hconn hdeg).β : GluedSurface D → OnePoint ℂ)).MeromorphicEq
      (GluedSurface.gluedStrebelDiff D)
  rw [hβ_fn]
  let S : Set (GluedSurface D) :=
    Set.range (GluedSurface.vertex (D := D)) ∪ Set.range (GluedSurface.polePoint D)
  refine QuadraticDifferential.MeromorphicEq.of_eqOn_compl_finite (S := S)
    ((Set.finite_range _).union (Set.finite_range _)) fun x hx ↦ ?_
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  cases x with
  | vertex v => exact absurd (Or.inl ⟨v, rfl⟩) hx
  | face f w hw =>
    have hw0 : w ≠ 0 := fun h0 ↦ hx (Or.inr ⟨f, by subst h0; rfl⟩)
    let c := GluedSurface.gluedChart D (.face f)
    have hc_atlas : c ∈ maximalAtlas 𝓘(ℂ) 1 (GluedSurface D) :=
      GluedSurface.gluedChart_mem_maximalAtlas D (.face f)
    have hw_dom : w ∈ GluedSurface.chartDom D (.face f) :=
      (GluedSurface.mem_chartDom_face D f w).mpr (mem_ball_zero_iff.mpr hw)
    have hx_src : GluedSurface.face f w hw ∈ c.source := by
      rw [GluedSurface.gluedChart_source]; exact ⟨⟨w, hw_dom⟩, rfl⟩
    have hc_val : c (GluedSurface.face f w hw) = w :=
      GluedSurface.gluedChart_apply_embed D (.face f) ⟨w, hw_dom⟩
    let m := faceHalfDeg Γ f
    let s := faceSign Γ hconn hdeg f
    let uFun : ℂ → ℂ := fun z ↦ s * z ^ m
    have hβ_val : belyiGluedMap Γ hconn hdeg (GluedSurface.face f w hw) =
        ((mpFace (uFun w) : ℂ) : OnePoint ℂ) := by
      simp [belyiGluedMap, hw0, uFun, s, m]
    have hcoeff_pb := mulasePenkavaStrebel.coeff_pullback
      (φ := belyiGluedMap Γ hconn hdeg)
      hc_atlas affineChart_mem_maxAtlas hx_src (by rw [hβ_val]; simp)
      (mdifferentiable_belyiGluedMap Γ hconn hdeg _)
    rw [hc_val, hβ_val, OnePoint.affineChart_coe,
      coeff_mulasePenkavaStrebel_affineChart] at hcoeff_pb
    have hcomp_ev : (affineChart ∘ belyiGluedMap Γ hconn hdeg ∘ c.symm) =ᶠ[𝓝 w]
        fun z ↦ mpFace (uFun z) := by
      filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨mem_ball_zero_iff.mpr hw, hw0⟩]
        with z ⟨hzb, hz0⟩
      have hz0' : z ≠ 0 := hz0
      have hzd : z ∈ GluedSurface.chartDom D (.face f) :=
        (GluedSurface.mem_chartDom_face D f z).mpr hzb
      simp only [c, D, Function.comp_apply, GluedSurface.gluedChart_symm_apply _ (.face f) hzd,
        GluedSurface.gluedEmbed_face, belyiGluedMap_faceEmbed, hz0',
        ↓reduceIte, OnePoint.affineChart_coe, uFun, s, m]
    have hu_ne : uFun w ≠ 0 := mul_ne_zero (faceSign_ne_zero Γ hconn hdeg f) (pow_ne_zero _ hw0)
    have hu_norm : ‖uFun w‖ < 1 := by
      dsimp only [uFun]; rw [norm_mul, norm_faceSign, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) hw (faceHalfDeg_pos Γ f).ne'
    have hu2_ne : uFun w ^ 2 - 1 ≠ 0 := fun h ↦ by
      have h1 : ‖uFun w‖ ^ 2 = 1 := by rw [← norm_pow, sub_eq_zero.mp h, norm_one]
      nlinarith [norm_nonneg (uFun w)]
    have hderiv_u : HasDerivAt uFun (s * ((m : ℂ) * w ^ (m - 1))) w :=
      (hasDerivAt_pow m w).const_mul s
    have hderiv_mp : HasDerivAt mpFace (-(uFun w ^ 2 - 1) / (4 * uFun w ^ 2)) (uFun w) := by
      have h1 : HasDerivAt (fun u : ℂ ↦ -(u - 1) ^ 2) (-(2 * (uFun w - 1))) (uFun w) := by
        simpa using (((hasDerivAt_id (uFun w)).sub_const 1).pow 2).fun_neg
      have h2 : HasDerivAt (fun u : ℂ ↦ 4 * u) 4 (uFun w) := by
        simpa using (hasDerivAt_id (uFun w)).const_mul (4 : ℂ)
      refine (h1.div h2 (mul_ne_zero (by norm_num) hu_ne)).congr_deriv ?_
      field_simp [hu_ne]; ring
    have hderiv_eq : deriv ((affineChart ∘ belyiGluedMap Γ hconn hdeg) ∘ c.symm) w =
        -(uFun w ^ 2 - 1) / (4 * uFun w ^ 2) * (m * uFun w / w) := by
      change deriv (affineChart ∘ belyiGluedMap Γ hconn hdeg ∘ c.symm) w = _
      rw [hcomp_ev.deriv_eq]
      change deriv (mpFace ∘ uFun) w = _
      rw [(hderiv_mp.comp w hderiv_u).deriv]
      congr 1
      have hpow : w ^ (m - 1) * w = w ^ m := by
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (faceHalfDeg_pos Γ f)
        rw [← pow_succ, hm1]
      dsimp only [uFun]
      field_simp [hw0]
      linear_combination s * (m : ℂ) * hpow
    have hcoeff_eq : (mulasePenkavaStrebel.pullback (belyiGluedMap Γ hconn hdeg)).coeff c w =
        (GluedSurface.gluedStrebelDiff D).coeff c w := by
      rw [hcoeff_pb, hderiv_eq,
        GluedSurface.coeff_gluedStrebelDiff_face D f (mem_ball_zero_iff.mpr hw),
        ite_eq_right hw0, facePerim_belyiGluedRibbon]
      have hmp_sub : 1 - mpFace (uFun w) = (uFun w + 1) ^ 2 / (4 * uFun w) := by
        dsimp only [mpFace]; field_simp [hu_ne]; ring
      have hu_m1 : uFun w - 1 ≠ 0 := fun h ↦ hu2_ne (by linear_combination (uFun w + 1) * h)
      have hu_p1 : uFun w + 1 ≠ 0 := fun h ↦ hu2_ne (by linear_combination (uFun w - 1) * h)
      rw [hmp_sub]
      dsimp only [mpFace]
      field_simp [hpi_ne, hu_ne, hw0, hu_m1, hu_p1]
      push_cast [m]
      ring
    have h1 := ((mulasePenkavaStrebel.pullback (belyiGluedMap Γ hconn hdeg)).coeff_eq_iff
      hc_atlas hx_src).mp rfl
    have h2 := ((GluedSurface.gluedStrebelDiff D).coeff_eq_iff hc_atlas hx_src).mp rfl
    rw [hc_val] at h1 h2
    rw [hcoeff_eq] at h1
    exact h1.symm.trans h2
  | edge e t ht =>
    let c := GluedSurface.gluedChart D (.edge e)
    have hc_atlas : c ∈ maximalAtlas 𝓘(ℂ) 1 (GluedSurface D) :=
      GluedSurface.gluedChart_mem_maximalAtlas D (.edge e)
    obtain ⟨ht_dom, _, hx_src, hc_val⟩ := belyi_edge_chart_mem D e ht
    let gEdge : ℂ → ℂ := fun ζ ↦
      if (D.edgeCanonDart e).1 then (1 - Complex.cos (2 * Real.pi * ζ)) / 2
      else (1 + Complex.cos (2 * Real.pi * ζ)) / 2
    have hβ_val : belyiGluedMap Γ hconn hdeg (GluedSurface.edge e t ht) =
        (gEdge (t : ℂ) : OnePoint ℂ) := rfl
    have hcoeff_pb := mulasePenkavaStrebel.coeff_pullback
      (φ := belyiGluedMap Γ hconn hdeg)
      hc_atlas affineChart_mem_maxAtlas hx_src (by rw [hβ_val]; simp)
      (mdifferentiable_belyiGluedMap Γ hconn hdeg _)
    rw [hc_val, hβ_val, OnePoint.affineChart_coe,
      coeff_mulasePenkavaStrebel_affineChart] at hcoeff_pb
    have hcomp_ev : (affineChart ∘ belyiGluedMap Γ hconn hdeg ∘ c.symm) =ᶠ[𝓝 (t : ℂ)]
        gEdge := by
      have hopen : IsOpen (GluedSurface.chartDom D (.edge e) : Set ℂ) :=
        (GluedSurface.chartDom D (.edge e)).isOpen
      filter_upwards [hopen.mem_nhds ht_dom] with ζ hζ
      simp only [c, D, Function.comp_apply, GluedSurface.gluedChart_symm_apply _ (.edge e) hζ,
        GluedSurface.gluedEmbed_edge, belyiGluedMap_edgeEmbed,
        OnePoint.affineChart_coe, gEdge]
    have hsin_ne : Complex.sin (2 * Real.pi * (t : ℂ)) ≠ 0 := by
      have h1 : Complex.sin (2 * Real.pi * (t : ℂ)) = ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sin]; push_cast; rfl
      rw [h1, Complex.ofReal_ne_zero]
      have ht1 : 0 < t := ht.1
      have hlt : t < 1 / 2 := ht.2
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    have hcos_d : HasDerivAt (fun ζ : ℂ ↦ Complex.cos (2 * Real.pi * ζ))
        (-Complex.sin (2 * Real.pi * (t : ℂ)) * (2 * Real.pi)) (t : ℂ) := by
      have hlin : HasDerivAt (fun ζ : ℂ ↦ (2 * Real.pi : ℂ) * ζ) (2 * Real.pi : ℂ) (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul (2 * Real.pi : ℂ)
      exact (Complex.hasDerivAt_cos _).comp (t : ℂ) hlin
    have hderiv_sq :
        (deriv ((affineChart ∘ belyiGluedMap Γ hconn hdeg) ∘ c.symm) (t : ℂ)) ^ 2 =
        (Real.pi : ℂ) ^ 2 * Complex.sin (2 * Real.pi * (t : ℂ)) ^ 2 := by
      change (deriv (affineChart ∘ belyiGluedMap Γ hconn hdeg ∘ c.symm) (t : ℂ)) ^ 2 = _
      rw [hcomp_ev.deriv_eq]
      dsimp only [gEdge]
      split_ifs
      · have hd : HasDerivAt (fun ζ ↦ (1 - Complex.cos (2 * Real.pi * ζ)) / 2)
            ((Real.pi : ℂ) * Complex.sin (2 * Real.pi * (t : ℂ))) (t : ℂ) := by
          refine ((hcos_d.const_sub 1).div_const 2).congr_deriv ?_; ring
        rw [hd.deriv]; ring
      · have hd : HasDerivAt (fun ζ ↦ (1 + Complex.cos (2 * Real.pi * ζ)) / 2)
            (-((Real.pi : ℂ) * Complex.sin (2 * Real.pi * (t : ℂ)))) (t : ℂ) := by
          refine ((hcos_d.const_add 1).div_const 2).congr_deriv ?_; ring
        rw [hd.deriv]; ring
    have hprod_eq : gEdge (t : ℂ) * (1 - gEdge (t : ℂ)) =
        Complex.sin (2 * Real.pi * (t : ℂ)) ^ 2 / 4 := by
      have hcs := Complex.sin_sq_add_cos_sq (2 * Real.pi * (t : ℂ))
      dsimp only [gEdge]
      split_ifs <;> linear_combination -hcs / 4
    have hcoeff_eq : (mulasePenkavaStrebel.pullback (belyiGluedMap Γ hconn hdeg)).coeff c (t : ℂ) =
        (GluedSurface.gluedStrebelDiff D).coeff c (t : ℂ) := by
      rw [hcoeff_pb, hderiv_sq, GluedSurface.coeff_gluedStrebelDiff_edge D e ht_dom]
      have hden : 4 * (Real.pi : ℂ) ^ 2 * gEdge (t : ℂ) * (1 - gEdge (t : ℂ)) =
          (Real.pi : ℂ) ^ 2 * Complex.sin (2 * Real.pi * (t : ℂ)) ^ 2 := by
        calc 4 * (Real.pi : ℂ) ^ 2 * gEdge (t : ℂ) * (1 - gEdge (t : ℂ))
            = 4 * (Real.pi : ℂ) ^ 2 * (gEdge (t : ℂ) * (1 - gEdge (t : ℂ))) := by ring
          _ = 4 * (Real.pi : ℂ) ^ 2 * (Complex.sin (2 * Real.pi * (t : ℂ)) ^ 2 / 4) := by
              rw [hprod_eq]
          _ = (Real.pi : ℂ) ^ 2 * Complex.sin (2 * Real.pi * (t : ℂ)) ^ 2 := by ring
      rw [hden, one_div,
        inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 2 hpi_ne) (pow_ne_zero 2 hsin_ne))]
    have h1 := ((mulasePenkavaStrebel.pullback (belyiGluedMap Γ hconn hdeg)).coeff_eq_iff
      hc_atlas hx_src).mp rfl
    have h2 := ((GluedSurface.gluedStrebelDiff D).coeff_eq_iff hc_atlas hx_src).mp rfl
    rw [hc_val] at h1 h2
    rw [hcoeff_eq] at h1
    exact h1.symm.trans h2

end TauCeti.RiemannSurface
