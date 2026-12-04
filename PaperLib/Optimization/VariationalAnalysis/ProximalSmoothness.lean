/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

/-!
# Proximal Smoothness and Clarke Normal Inequalities

Proximal smoothness (`PaperLib.VariationalAnalysis.IsProximallySmooth`) of closed nonempty sets of
positive reach in real inner product spaces, the proximal normal cone
(`PaperLib.VariationalAnalysis.proxNormalCone`), the quadratic normal inequality of Clarke, Stern,
and Wolenski, and the `2`-Lipschitz bound on the nearest-point projection over the half-radius
closed tubular neighborhood, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.VariationalAnalysis.tubeSet`, `PaperLib.VariationalAnalysis.closedTubeSet`: open and
  closed `γ`-tubular neighborhoods `{x | Metric.infDist x S < γ}` and
  `{x | Metric.infDist x S ≤ γ}` in any pseudometric space.
* `PaperLib.VariationalAnalysis.IsProximallySmooth`: `γ`-proximal smoothness (`0 < γ`,
  `S.Nonempty`, `IsClosed S`, and `ENNReal.ofReal γ ≤ Metric.federerReachEdist S`).
* `PaperLib.VariationalAnalysis.proxNormalCone`: proximal normal cone of `S` at `x`, consisting of
  vectors `v` such that `x ∈ S` and `x` is the unique nearest point in `S` to `x + t • v` for
  all sufficiently small `t > 0`.

## Main results

* `PaperLib.VariationalAnalysis.IsProximallySmooth.tubeSet_subset_unpSet`,
  `PaperLib.VariationalAnalysis.IsProximallySmooth.closedTubeSet_subset_unpSet`,
  `PaperLib.VariationalAnalysis.IsProximallySmooth.nearestPointProj_mem_of_mem_closedTubeSet`,
  `PaperLib.VariationalAnalysis.IsProximallySmooth.norm_sub_nearestPointProj_le`: unique
  nearest-point projection and distance bounds on open and half-radius closed tubes.
* `PaperLib.VariationalAnalysis.proxNormalCone_subset_federerNormalCone`,
  `PaperLib.VariationalAnalysis.sub_nearestPointProj_mem_proxNormalCone`,
  `PaperLib.VariationalAnalysis.zero_mem_proxNormalCone`,
  `PaperLib.VariationalAnalysis.smul_mem_proxNormalCone`,
  `PaperLib.VariationalAnalysis.proxNormalCone_eq_normalCone_of_convex`: inclusions and
  structural properties of the proximal normal cone, and coincidence with
  `Optimization.normalCone` on closed convex sets in Hilbert spaces.
* `PaperLib.VariationalAnalysis.IsProximallySmooth.normal_ineq`: Clarke–Stern–Wolenski
  quadratic normal inequality `⟪v, y - x⟫ ≤ (‖v‖ / (4 * γ)) * ‖y - x‖ ^ 2` for a
  `2 * γ`-proximally smooth set `S`.
* `PaperLib.VariationalAnalysis.IsProximallySmooth.norm_nearestPointProj_sub_le`,
  `PaperLib.VariationalAnalysis.IsProximallySmooth.nearestPointProj_lipschitzOn`: `2`-Lipschitz
  regularity of `Metric.nearestPointProj S` on `closedTubeSet S γ`.

## References

* F. H. Clarke, R. J. Stern, and P. R. Wolenski, *Proximal smoothness and the lower-$C^2$
  property*, J. Convex Anal. **2** (1995), no. 1–2, 117–144, `doi:10.68381/jca02008`.
* H. Federer, *Curvature measures*, Trans. Amer. Math. Soc. **93** (1959), 418–491,
  `doi:10.1090/s0002-9947-1959-0110078-1`.
* R. A. Poliquin, R. T. Rockafellar, and L. Thibault, *Local differentiability of distance
  functions*, Trans. Amer. Math. Soc. **352** (2000), no. 11, 5231–5249,
  `doi:10.1090/s0002-9947-00-02550-2`.
* F. H. Clarke, Yu. S. Ledyaev, R. J. Stern, and P. R. Wolenski, *Nonsmooth Analysis and Control
  Theory*, Graduate Texts in Mathematics, vol. 178, Springer, New York, 1998,
  `doi:10.1007/b97650`.

## Tags

proximal smoothness, Federer reach, proximal normal cone, tubular neighborhood,
Clarke–Stern–Wolenski inequality
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.VariationalAnalysis

section TubeSets

variable {V : Type*} [PseudoMetricSpace V]

/-- Open `γ`-tubular neighborhood `{x | Metric.infDist x S < γ}` of a set `S`. -/
@[expose]
def tubeSet (S : Set V) (γ : ℝ) : Set V :=
  {x : V | Metric.infDist x S < γ}

/-- Closed `γ`-tubular neighborhood `{x | Metric.infDist x S ≤ γ}` of a set `S`. -/
@[expose]
def closedTubeSet (S : Set V) (γ : ℝ) : Set V :=
  {x : V | Metric.infDist x S ≤ γ}

/-- Membership characterization for `PaperLib.VariationalAnalysis.tubeSet`. -/
@[simp]
theorem mem_tubeSet_iff {S : Set V} {γ : ℝ} {x : V} :
    x ∈ tubeSet S γ ↔ Metric.infDist x S < γ :=
  Iff.rfl

/-- Membership characterization for `PaperLib.VariationalAnalysis.closedTubeSet`. -/
@[simp]
theorem mem_closedTubeSet_iff {S : Set V} {γ : ℝ} {x : V} :
    x ∈ closedTubeSet S γ ↔ Metric.infDist x S ≤ γ :=
  Iff.rfl

/-- Every open `γ`-tubular neighborhood is contained in the closed `γ`-tubular neighborhood. -/
theorem tubeSet_subset_closedTubeSet (S : Set V) (γ : ℝ) :
    tubeSet S γ ⊆ closedTubeSet S γ :=
  fun _ hx ↦ mem_closedTubeSet_iff.mpr (le_of_lt (mem_tubeSet_iff.mp hx))

/-- Monotonicity of `tubeSet S γ` in the tube radius `γ`. -/
@[gcongr]
theorem tubeSet_mono {S : Set V} {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    tubeSet S γ₁ ⊆ tubeSet S γ₂ :=
  fun _ hx ↦ mem_tubeSet_iff.mpr (lt_of_lt_of_le (mem_tubeSet_iff.mp hx) h)

/-- Monotonicity of `closedTubeSet S γ` in the tube radius `γ`. -/
@[gcongr]
theorem closedTubeSet_mono {S : Set V} {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    closedTubeSet S γ₁ ⊆ closedTubeSet S γ₂ :=
  fun _ hx ↦ mem_closedTubeSet_iff.mpr (le_trans (mem_closedTubeSet_iff.mp hx) h)

/-- Any set `S` is contained in its closed `γ`-tubular neighborhood for `0 ≤ γ`. -/
theorem subset_closedTubeSet_of_nonneg {S : Set V} {γ : ℝ} (hγ : 0 ≤ γ) :
    S ⊆ closedTubeSet S γ := by
  intro x hx
  rw [mem_closedTubeSet_iff, Metric.infDist_zero_of_mem hx]
  exact hγ

/-- Any set `S` is contained in its open `γ`-tubular neighborhood for `0 < γ`. -/
theorem subset_tubeSet_of_pos {S : Set V} {γ : ℝ} (hγ : 0 < γ) :
    S ⊆ tubeSet S γ := by
  intro x hx
  rw [mem_tubeSet_iff, Metric.infDist_zero_of_mem hx]
  exact hγ

end TubeSets

section Definitions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A closed nonempty set `S` in a real inner product space is `γ`-proximally smooth (`γ > 0`)
if its extended Federer reach is at least `γ` (`ENNReal.ofReal γ ≤ Metric.federerReachEdist S`). -/
@[expose]
def IsProximallySmooth (S : Set V) (γ : ℝ) : Prop :=
  0 < γ ∧ S.Nonempty ∧ IsClosed S ∧ ENNReal.ofReal γ ≤ Metric.federerReachEdist S

/-- The proximal normal cone of `S` at `x`: vectors `v` for which `x ∈ S` and `x` is the unique
nearest point in `S` to `x + t • v` for all sufficiently small `t > 0`. -/
@[expose]
def proxNormalCone (S : Set V) (x : V) : Set V :=
  {v : V | x ∈ S ∧ ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Ioo (0 : ℝ) c,
    x + t • v ∈ Metric.unpSet S ∧ Metric.nearestPointProj S (x + t • v) = x}

/-- Definitional equality for `PaperLib.VariationalAnalysis.IsProximallySmooth`. -/
theorem isProximallySmooth_def (S : Set V) (γ : ℝ) :
    IsProximallySmooth S γ =
      (0 < γ ∧ S.Nonempty ∧ IsClosed S ∧ ENNReal.ofReal γ ≤ Metric.federerReachEdist S) :=
  rfl

/-- Logical characterization of `PaperLib.VariationalAnalysis.IsProximallySmooth`. -/
theorem isProximallySmooth_iff {S : Set V} {γ : ℝ} :
    IsProximallySmooth S γ ↔
      0 < γ ∧ S.Nonempty ∧ IsClosed S ∧ ENNReal.ofReal γ ≤ Metric.federerReachEdist S :=
  Iff.rfl

/-- Definitional equality for `PaperLib.VariationalAnalysis.proxNormalCone`. -/
theorem proxNormalCone_def (S : Set V) (x : V) :
    proxNormalCone S x =
      {v : V | x ∈ S ∧ ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Ioo (0 : ℝ) c,
        x + t • v ∈ Metric.unpSet S ∧ Metric.nearestPointProj S (x + t • v) = x} :=
  rfl

/-- Membership characterization of `PaperLib.VariationalAnalysis.proxNormalCone`. -/
theorem mem_proxNormalCone_iff {S : Set V} {x v : V} :
    v ∈ proxNormalCone S x ↔
      x ∈ S ∧ ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Ioo (0 : ℝ) c,
        x + t • v ∈ Metric.unpSet S ∧ Metric.nearestPointProj S (x + t • v) = x :=
  Iff.rfl

end Definitions

section Properties

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Positivity of the radius `γ` for a `γ`-proximally smooth set. -/
theorem IsProximallySmooth.pos {S : Set V} {γ : ℝ} (h : IsProximallySmooth S γ) : 0 < γ :=
  h.1

/-- Nonemptiness of a `γ`-proximally smooth set. -/
theorem IsProximallySmooth.nonempty {S : Set V} {γ : ℝ} (h : IsProximallySmooth S γ) :
    S.Nonempty :=
  h.2.1

/-- Closedness of a `γ`-proximally smooth set. -/
theorem IsProximallySmooth.isClosed {S : Set V} {γ : ℝ} (h : IsProximallySmooth S γ) :
    IsClosed S :=
  h.2.2.1

/-- Lower bound `ENNReal.ofReal γ ≤ Metric.federerReachEdist S` for a `γ`-proximally smooth set. -/
theorem IsProximallySmooth.le_federerReachEdist {S : Set V} {γ : ℝ}
    (h : IsProximallySmooth S γ) : ENNReal.ofReal γ ≤ Metric.federerReachEdist S :=
  h.2.2.2

/-- Downward monotonicity of proximal smoothness in the radius `γ`. -/
theorem IsProximallySmooth.mono {S : Set V} {γ₁ γ₂ : ℝ} (h : IsProximallySmooth S γ₂)
    (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) : IsProximallySmooth S γ₁ :=
  ⟨hγ₁, h.nonempty, h.isClosed, (ENNReal.ofReal_le_ofReal hle).trans h.le_federerReachEdist⟩

/-- Every nonempty closed convex set is `γ`-proximally smooth for any `γ > 0`. -/
theorem IsProximallySmooth.of_convex {S : Set V} (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) {γ : ℝ} (hγ : 0 < γ) : IsProximallySmooth S γ :=
  ⟨hγ, hne, hclosed, (Metric.federerReachEdist_eq_top_of_convex hconv) ▸ le_top⟩

/-- Every point in the open `γ`-tube of a `γ`-proximally smooth set admits a unique nearest
point in `S`. -/
theorem IsProximallySmooth.tubeSet_subset_unpSet [ProperSpace V] {S : Set V} {γ : ℝ}
    (h : IsProximallySmooth S γ) : tubeSet S γ ⊆ Metric.unpSet S :=
  Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist h.nonempty h.isClosed
    h.le_federerReachEdist

/-- In a `2 * γ`-proximally smooth set `S`, the closed `γ`-tube lies inside `Metric.unpSet S`. -/
theorem IsProximallySmooth.closedTubeSet_subset_unpSet [ProperSpace V] {S : Set V} {γ : ℝ}
    (h : IsProximallySmooth S (2 * γ)) : closedTubeSet S γ ⊆ Metric.unpSet S := by
  have hγ : 0 < γ := by linarith [h.pos]
  intro x hx
  rw [mem_closedTubeSet_iff] at hx
  exact h.tubeSet_subset_unpSet (lt_of_le_of_lt hx (by linarith))

/-- Every point `x` in the closed `γ`-tube of a `2 * γ`-proximally smooth set `S` projects onto
`Metric.nearestPointProj S x ∈ S`. -/
theorem IsProximallySmooth.nearestPointProj_mem_of_mem_closedTubeSet [ProperSpace V]
    {S : Set V} {γ : ℝ} (h : IsProximallySmooth S (2 * γ)) {x : V} (hx : x ∈ closedTubeSet S γ) :
    Metric.nearestPointProj S x ∈ S :=
  Metric.nearestPointProj_mem_of_mem_unpSet (h.closedTubeSet_subset_unpSet hx)

/-- Distance bound `‖x - Metric.nearestPointProj S x‖ ≤ γ` on `closedTubeSet S γ`. -/
theorem IsProximallySmooth.norm_sub_nearestPointProj_le [ProperSpace V] {S : Set V} {γ : ℝ}
    (h : IsProximallySmooth S (2 * γ)) {x : V} (hx : x ∈ closedTubeSet S γ) :
    ‖x - Metric.nearestPointProj S x‖ ≤ γ := by
  have hunp := h.closedTubeSet_subset_unpSet hx
  rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hunp]
  exact hx

/-- Any vector in `proxNormalCone S x` forces `x ∈ S`. -/
theorem mem_of_mem_proxNormalCone {S : Set V} {x v : V} (hv : v ∈ proxNormalCone S x) : x ∈ S :=
  hv.1

/-- Outside `S`, the proximal normal cone `proxNormalCone S x` is empty. -/
@[simp]
theorem proxNormalCone_of_notMem {S : Set V} {x : V} (hx : x ∉ S) :
    proxNormalCone S x = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hv ↦ hx hv.1

private lemma exists_pos_mem_metricProjSet_of_mem_proxNormalCone {S : Set V} {x v : V}
    (hv : v ∈ proxNormalCone S x) :
    ∃ t : ℝ, 0 < t ∧ x ∈ Metric.metricProjSet S (x + t • v) := by
  rcases hv with ⟨_, c, hc, hray⟩
  obtain ⟨hunp, hproj⟩ := hray (c / 2) ⟨half_pos hc, half_lt_self hc⟩
  refine ⟨c / 2, half_pos hc, ?_⟩
  convert Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp using 1
  exact hproj.symm

/-- Every proximal normal vector belongs to Federer's contingent normal cone. -/
theorem proxNormalCone_subset_federerNormalCone (S : Set V) (x : V) :
    proxNormalCone S x ⊆ Metric.federerNormalCone S x := by
  intro v hv
  obtain ⟨t, ht, hmem⟩ := exists_pos_mem_metricProjSet_of_mem_proxNormalCone hv
  have hfed := Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hmem
  rw [add_sub_cancel_left] at hfed
  simp only [Metric.mem_federerNormalCone_iff] at hfed ⊢
  intro w hw
  have hle := hfed w hw
  rw [real_inner_smul_left] at hle
  exact nonpos_of_mul_nonpos_right hle ht

/-- For any `x ∈ Metric.unpSet S`, the projection residual `x - Metric.nearestPointProj S x` lies
in the proximal normal cone of `S` at `Metric.nearestPointProj S x`. -/
theorem sub_nearestPointProj_mem_proxNormalCone {S : Set V} {x : V} (hx : x ∈ Metric.unpSet S) :
    x - Metric.nearestPointProj S x ∈ proxNormalCone S (Metric.nearestPointProj S x) := by
  refine ⟨Metric.nearestPointProj_mem_of_mem_unpSet hx, 1, zero_lt_one, fun t ht ↦ ?_⟩
  have hp := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hx
  have ht' : t ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
  have hcomb : (1 - t) • Metric.nearestPointProj S x + t • x =
      Metric.nearestPointProj S x + t • (x - Metric.nearestPointProj S x) := by
    module
  refine ⟨?_, ?_⟩
  · rw [← hcomb]
    exact (Metric.combo_mem_unpSet_diff_medialAxisCore hp ht').1
  · rw [← hcomb]
    exact Metric.nearestPointProj_combo_eq hp ht'

/-- Zero always belongs to `proxNormalCone S x` when `x ∈ S`. -/
theorem zero_mem_proxNormalCone {S : Set V} {x : V} (hx : x ∈ S) :
    (0 : V) ∈ proxNormalCone S x := by
  refine ⟨hx, 1, zero_lt_one, fun t _ ↦ ?_⟩
  simp [Metric.subset_unpSet S hx, Metric.nearestPointProj_of_mem hx]

/-- `proxNormalCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_proxNormalCone {S : Set V} {x v : V} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ proxNormalCone S x) : c • v ∈ proxNormalCone S x := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa using zero_mem_proxNormalCone hv.1
  · rcases hv with ⟨hx, r, hr, hray⟩
    refine ⟨hx, r / c, div_pos hr hcpos, fun t ht ↦ ?_⟩
    have htc : t * c ∈ Set.Ioo (0 : ℝ) r :=
      ⟨mul_pos ht.1 hcpos, (lt_div_iff₀ hcpos).mp ht.2⟩
    simpa [smul_smul] using hray (t * c) htc

/-- On a closed convex set `S` in a Hilbert space, `proxNormalCone S x` coincides with
`Optimization.normalCone S x`. -/
theorem proxNormalCone_eq_normalCone_of_convex [CompleteSpace V] {S : Set V}
    (hclosed : IsClosed S) (hconv : Convex ℝ S) (x : V) :
    proxNormalCone S x = Optimization.normalCone S x := by
  ext v
  rw [mem_proxNormalCone_iff, Optimization.mem_normalCone_iff]
  constructor
  · intro hv
    refine ⟨hv.1, fun y hy ↦ ?_⟩
    obtain ⟨t, ht, hmem⟩ := exists_pos_mem_metricProjSet_of_mem_proxNormalCone hv
    have hle := ((Metric.mem_metricProjSet_iff_inner_le_zero hconv).mp hmem).2 y hy
    rw [add_sub_cancel_left, real_inner_smul_left] at hle
    exact nonpos_of_mul_nonpos_right hle ht
  · rintro ⟨hx, hnorm⟩
    have hunp_univ := Metric.unpSet_eq_univ_of_isClosed_convex ⟨x, hx⟩ hclosed hconv
    refine ⟨hx, 1, zero_lt_one, fun t ht ↦ ?_⟩
    have ht_univ : x + t • v ∈ Metric.unpSet S := hunp_univ ▸ Set.mem_univ _
    refine ⟨ht_univ, ?_⟩
    symm
    apply Metric.eq_nearestPointProj_of_mem_unpSet ht_univ
    rw [Metric.mem_metricProjSet_iff_inner_le_zero hconv]
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [add_sub_cancel_left, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht.1) (hnorm y hy)

/-- **Clarke–Stern–Wolenski normal inequality**: for a `2 * γ`-proximally smooth set `S` in a
real inner product space, every `x ∈ S`, proximal normal `v ∈ proxNormalCone S x`, and `y ∈ S`
satisfy `⟪v, y - x⟫ ≤ (‖v‖ / (4 * γ)) * ‖y - x‖ ^ 2`. -/
theorem IsProximallySmooth.normal_ineq {S : Set V} {γ : ℝ} (h : IsProximallySmooth S (2 * γ))
    {x v y : V} (hx : x ∈ S) (hv : v ∈ proxNormalCone S x) (hy : y ∈ S) :
    ⟪v, y - x⟫ ≤ (‖v‖ / (4 * γ)) * ‖y - x‖ ^ 2 := by
  have hinner := (Metric.ofReal_le_federerReachEdist_iff_inner_le h.pos).mp
    h.le_federerReachEdist x hx y hy v (proxNormalCone_subset_federerNormalCone S x hv)
  linarith [show ‖v‖ / (2 * γ) * ‖y - x‖ ^ 2 = 2 * ((‖v‖ / (4 * γ)) * ‖y - x‖ ^ 2) by ring]

/-- Pointwise `2`-Lipschitz bound for `Metric.nearestPointProj S` on the half-radius closed
tubular neighborhood `closedTubeSet S γ` of a `2 * γ`-proximally smooth set `S`. -/
theorem IsProximallySmooth.norm_nearestPointProj_sub_le [ProperSpace V] {S : Set V} {γ : ℝ}
    (h : IsProximallySmooth S (2 * γ)) {x y : V}
    (hx : x ∈ closedTubeSet S γ) (hy : y ∈ closedTubeSet S γ) :
    ‖Metric.nearestPointProj S x - Metric.nearestPointProj S y‖ ≤ 2 * ‖x - y‖ := by
  have hγ : 0 < γ := by linarith [h.pos]
  have hlip := Metric.norm_nearestPointProj_sub_le_of_le_federerReachEdist
    h.nonempty h.isClosed h.pos h.le_federerReachEdist (by linarith : γ < 2 * γ) x hx y hy
  have htwo : (2 * γ) / (2 * γ - γ) = 2 := by
    rw [show 2 * γ - γ = γ by ring]
    field_simp [hγ.ne']
  rwa [htwo] at hlip

/-- On the half-radius closed tubular neighborhood `closedTubeSet S γ` of a `2 * γ`-proximally
smooth set `S`, the nearest-point projection `Metric.nearestPointProj S` is `2`-Lipschitz. -/
theorem IsProximallySmooth.nearestPointProj_lipschitzOn [ProperSpace V] {S : Set V} {γ : ℝ}
    (h : IsProximallySmooth S (2 * γ)) :
    LipschitzOnWith 2 (Metric.nearestPointProj S) (closedTubeSet S γ) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  exact h.norm_nearestPointProj_sub_le hx hy

end Properties

section Witnesses

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity on the non-convex unit sphere in `ℝ²`: `Metric.sphere 0 1` is `1`-proximally
smooth (`2 * (1 / 2)`-proximally smooth), so its nearest-point projection is `2`-Lipschitz on
`closedTubeSet (Metric.sphere 0 1) (1 / 2)`. -/
example :
    IsProximallySmooth (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (2 * (1 / 2 : ℝ)) ∧
      LipschitzOnWith 2 (Metric.nearestPointProj (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (closedTubeSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2 : ℝ)) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  have hne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
  have hreach : ENNReal.ofReal (2 * (1 / 2 : ℝ)) ≤ Metric.federerReachEdist S := by
    rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Metric.federerReachEdist_sphere 0 zero_lt_one]
  have hs : IsProximallySmooth S (2 * (1 / 2 : ℝ)) :=
    ⟨by norm_num, hne, Metric.isClosed_sphere, hreach⟩
  exact ⟨hs, hs.nearestPointProj_lipschitzOn⟩

/-- Sharpness: the non-convex planar corner `Metric.planarCornerSet` has zero reach and is not
`γ`-proximally smooth for any `γ > 0`. -/
example {γ : ℝ} (hγ : 0 < γ) : ¬ IsProximallySmooth Metric.planarCornerSet γ := by
  intro h
  have hreach := h.le_federerReachEdist
  rw [Metric.federerReachEdist_planarCornerSet] at hreach
  exact not_lt_of_ge hreach (ENNReal.ofReal_pos.mpr hγ)

end Witnesses

end PaperLib.VariationalAnalysis

end
