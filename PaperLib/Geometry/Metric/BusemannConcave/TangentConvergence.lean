/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.BusemannConcave.TangentCone
public import PaperLib.Geometry.Metric.GCBAStrainer
public import PaperLib.Topology.MetricSpace.Doubling
public import PaperLib.Topology.MetricSpace.PointedGromovHausdorff

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform Compactness and Pointed Gromov–Hausdorff Tangent Convergence

This module establishes uniform compactness of spaces of directions with common length and
pointed Gromov–Hausdorff convergence to the Busemann tangent cone in doubling Busemann concave
spaces:

- **Uniform compactness of spaces of directions** (`Metric.directionsSepCardBound`,
  `Metric.BusemannDirections.card_le_of_isSeparatedBy`): every
  $\varepsilon$-separated subset of $(\Sigma_x^l X, \angle_x)$ in an $N$-doubling Busemann concave
  space has cardinality bounded solely by `directionsSepCardBound N ε`, independently of $X$, $x$,
  and $l > 0$.
- **Pointed Gromov–Hausdorff convergence**
  (`Metric.tendsto_pointedGHDist_rescaledMetric_busemannTangentCone`,
  `Metric.tendsto_pointedGHDist_rescaledMetric_seq_busemannTangentCone`): for any doubling Busemann
  concave space $(X, d)$ and $x \in X$, the rescaled spaces $(X, \lambda^{-1} d, x)$ converge in
  pointed Gromov–Hausdorff distance to $(T_x X, o)$ as $\lambda \to 0^+$.
- **Properness, separability, and tangent cone rigidity**
  (`Metric.properSpace_busemannTangentCone`, `Metric.separableSpace_busemannTangentCone`,
  `Metric.nonempty_pointed_isometryEquiv_busemannTangentCone_of_tendsto`): when $(X, d)$ is also
  complete, every tangent cone $T_x X$ is proper and separable, and any proper sequential pointed
  Gromov–Hausdorff tangent limit is pointedly isometric to $(T_x X, o)$.
- **Concrete examples** (`Metric.busemannTangentCone_real_nontrivial_witness`,
  `Metric.directionAngle_real_opposite_eq_pi`, `Metric.busemannTangentCone_punit_eq_apex`) on
  $\mathbb{R}$ and `PUnit`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Metric.directionsSepCardBound`: explicit doubling-dependent upper bound on the cardinality of
  $\varepsilon$-separated subsets of $(\Sigma_x^l X, \angle_x)$.

## Main results

- `Metric.BusemannDirections.card_le_of_isSeparatedBy`: uniform compactness bound on
  $\varepsilon$-separated direction subsets of $(\Sigma_x^l X, \angle_x)$.
- `Metric.tendsto_pointedGHDist_rescaledMetric_busemannTangentCone`,
  `Metric.tendsto_pointedGHDist_rescaledMetric_seq_busemannTangentCone`: filter and sequential
  pointed Gromov–Hausdorff convergence $(X, \lambda^{-1} d, x) \to (T_x X, o)$.
- `Metric.properSpace_busemannTangentCone`, `Metric.separableSpace_busemannTangentCone`,
  `Metric.nonempty_pointed_isometryEquiv_busemannTangentCone_of_tendsto`: properness,
  separability, and uniqueness of proper pointed Gromov–Hausdorff tangent cones.
- `Metric.busemannTangentCone_real_nontrivial_witness`,
  `Metric.directionAngle_real_opposite_eq_pi`, `Metric.busemannTangentCone_punit_eq_apex`:
  nontriviality on $\mathbb{R}$ and singleton triviality on `PUnit`.

## References

- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, 2001, `doi:10.1090/gsm/033`.
- M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Birkhäuser, 2007,
  `doi:10.1007/978-0-8176-4583-0`.
- Y. Burago, M. Gromov, and G. Perelman, "A. D. Alexandrov spaces with curvature bounded below",
  *Russian Math. Surveys* **47** (1992), no. 2, 1–58, `doi:10.1070/rm1992v047n02abeh000877`.
- M. Kell, "Sectional curvature-type conditions on metric spaces", *J. Geom. Anal.* **29**
  (2019), 616–655, `doi:10.1007/s12220-018-0013-7`.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace Metric

/-! ### 1. Uniform Compactness of Spaces of Directions in Doubling Busemann Concave Spaces -/

/-- Explicit cardinality bound depending only on the doubling constant `N : ℕ` and angular
separation `ε : ℝ` for `Metric.BusemannDirections.card_le_of_isSeparatedBy`. -/
@[expose] noncomputable def directionsSepCardBound (N : ℕ) (ε : ℝ) : ℕ :=
  (max N 1) ^ (Nat.clog 2 (Nat.ceil (16 / ε)) + 1)

section UniformCompactness

private lemma le_two_pow_clog_ceil (a : ℝ) :
    a ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil a)) := by
  refine (Nat.le_ceil a).trans ?_
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil a)

private lemma card_le_pow_of_lt_dist_doubling {X : Type*} [PseudoMetricSpace X] {N k : ℕ}
    (hN : IsDoublingWith N X) {x : X} {R s : ℝ} (hR : 0 < R)
    (hRs : R ≤ (2 : ℝ) ^ k * s) {S : Finset X}
    (hS_sub : (S : Set X) ⊆ closedBall x R)
    (hS_sep : (S : Set X).Pairwise fun a b ↦ s < dist a b) :
    S.card ≤ N ^ (k + 1) := by
  classical
  obtain ⟨t, ht_card, ht_cov⟩ := hN.exists_finset_cover_pow (k + 1) x hR
  have hmem : ∀ a : S, ∃ y ∈ t, a.1 ∈ closedBall y (R / (2 : ℝ) ^ (k + 1)) := fun a ↦ by
    rcases mem_iUnion₂.1 (ht_cov (hS_sub a.2)) with ⟨y, hy, hya⟩
    exact ⟨y, hy, hya⟩
  choose φ hφ_mem hφ_ball using hmem
  let ψ : S → t := fun a ↦ ⟨φ a, hφ_mem a⟩
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    by_contra hne
    have hφeq : φ a = φ b := congrArg Subtype.val hab
    have hlt : s < dist a.1 b.1 := hS_sep a.2 b.2 (fun h ↦ hne (Subtype.ext h))
    have ha_b : dist a.1 (φ a) ≤ R / (2 : ℝ) ^ (k + 1) := mem_closedBall.1 (hφ_ball a)
    have hb_b : dist b.1 (φ a) ≤ R / (2 : ℝ) ^ (k + 1) := by
      rw [hφeq]; exact mem_closedBall.1 (hφ_ball b)
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hdist_le : dist a.1 b.1 ≤ s := by
      calc dist a.1 b.1
        _ ≤ dist a.1 (φ a) + dist b.1 (φ a) := dist_triangle_right a.1 b.1 (φ a)
        _ ≤ R / (2 : ℝ) ^ (k + 1) + R / (2 : ℝ) ^ (k + 1) := add_le_add ha_b hb_b
        _ = R / (2 : ℝ) ^ k := by rw [pow_succ]; ring
        _ ≤ s := (div_le_iff₀ h2k).2 (by linarith)
    linarith
  have hcard : Fintype.card S ≤ Fintype.card t := Fintype.card_le_of_injective ψ hψ_inj
  simp only [Fintype.card_coe] at hcard
  exact hcard.trans ht_card

/-- **Uniform compactness of spaces of directions with common length**:
in a doubling Busemann concave metric space with doubling constant `N`, for every basepoint
`x : X`, common length `l > 0`, and separation threshold `ε > 0`, any `ε`-separated finite subset
of $(\Sigma_x^l X, \angle_x)$ has cardinality at most `directionsSepCardBound N ε`, independently
of `X`, `x`, and `l`. -/
theorem BusemannDirections.card_le_of_isSeparatedBy {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] {N : ℕ} (hN : IsDoublingWith N X) (x : X) {l ε : ℝ}
    (hl : 0 < l) (hε : 0 < ε) (S : Finset (BusemannDirections X x l))
    (hS : (S : Set (BusemannDirections X x l)).Pairwise fun u v ↦ ε ≤ directionAngle u v) :
    S.card ≤ directionsSepCardBound N ε := by
  classical
  have hN' : IsDoublingWith (max N 1) X := hN.mono (le_max_left N 1)
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  -- Step 1: Approximate each direction in `S` by a ray direction within angle `ε / 16`,
  -- preserving pairwise angular separation `≥ ε / 8` and chord separation `> l * ε / 16`.
  choose γ hγ using fun u : S ↦
    BusemannDirections.exists_ray_directionAngle_lt hl u.1 (by positivity : 0 < ε / 16)
  have hpair_ang : ∀ a b : S, a ≠ b →
      ε / 8 ≤ directionAngle (BusemannDirections.ofGerm (γ a) hl.le)
        (BusemannDirections.ofGerm (γ b) hl.le) := by
    intro a b hab
    have hsep : ε ≤ directionAngle a.1 b.1 := hS a.2 b.2 (fun h ↦ hab (Subtype.ext h))
    have h1 := directionAngle_triangle_relaxed hl a.1 b.1 (BusemannDirections.ofGerm (γ a) hl.le)
    have h2 := directionAngle_triangle_relaxed hl (BusemannDirections.ofGerm (γ a) hl.le) b.1
      (BusemannDirections.ofGerm (γ b) hl.le)
    rw [directionAngle_comm a.1 (BusemannDirections.ofGerm (γ a) hl.le)] at h1
    linarith [hγ a, hγ b]
  let rl : ℝ≥0 := ⟨l, hl.le⟩
  have hpair_dist : ∀ a b : S, a ≠ b →
      l * ε / 16 < preTangentDist (.ray (γ a) rl) (.ray (γ b) rl) := by
    intro a b hab
    set ua := BusemannDirections.ofGerm (γ a) hl.le
    set ub := BusemannDirections.ofGerm (γ b) hl.le
    have hang : ε / 8 ≤ directionAngle ua ub := hpair_ang a b hab
    have hmem := directionAngle_mem_Icc ua ub
    have hchord := dist_eq_two_mul_sin_half_directionAngle hl ua ub
    have hlo : 2 / Real.pi * (directionAngle ua ub / 2) ≤ Real.sin (directionAngle ua ub / 2) :=
      Real.mul_le_sin (by linarith [hmem.1]) (by linarith [hmem.2])
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have h1 : 2 * l * (directionAngle ua ub / Real.pi) ≤ dist ua.1 ub.1 := by
      rw [hchord]
      have : 2 / Real.pi * (directionAngle ua ub / 2) = directionAngle ua ub / Real.pi := by ring
      nlinarith
    have h2 : l * ε / 16 < 2 * l * (directionAngle ua ub / Real.pi) := by
      have h3 : ε / 32 < directionAngle ua ub / Real.pi := by rw [lt_div_iff₀ hpi0]; nlinarith
      nlinarith
    have hdist_eq : dist ua.1 ub.1 = preTangentDist (.ray (γ a) rl) (.ray (γ b) rl) :=
      BusemannTangentCone.dist_ray_ray (γ a) (γ b) rl rl
    exact hdist_eq ▸ h2.trans_le h1
  -- Step 2: Evaluate all approximating rays at a small common scale `θ > 0` where all
  -- pairwise rescaled distances exceed `l * ε / 16`.
  let Lmin : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.2 hSne) fun a ↦ (γ a).len
  have hLmin_pos : 0 < Lmin := (Finset.lt_inf'_iff _).2 fun a _ ↦ (γ a).len_pos
  have hLmin_le : ∀ a : S, Lmin ≤ (γ a).len := fun a ↦
    Finset.inf'_le (fun b : S ↦ (γ b).len) (Finset.mem_attach S a)
  have hev_dom : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ * l ≤ Lmin := by
    filter_upwards [mem_of_superset (Ioo_mem_nhdsGT (div_pos hLmin_pos hl))
      Ioo_subset_Ioc_self] with θ hθ
    exact ⟨hθ.1, (mul_le_mul_of_nonneg_right hθ.2 hl.le).trans (div_mul_cancel₀ _ hl.ne').le⟩
  have hev_pair : ∀ᶠ θ : ℝ in 𝓝[>] 0,
      ∀ a ∈ S.attach, ∀ b ∈ S.attach, a ≠ b →
        l * ε / 16 < dist ((γ a) (θ * l)) ((γ b) (θ * l)) / θ := by
    rw [Filter.eventually_all_finset]; intro a _
    rw [Filter.eventually_all_finset]; intro b _
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ hne ↦ (hne hab).elim
    · exact ((tendsto_order.1 (tendsto_preTangentDist_ratio (.ray (γ a) rl) (.ray (γ b) rl))).1
        _ (hpair_dist a b hab)).mono fun θ hθ _ ↦ hθ
  obtain ⟨θ, ⟨hθ_pos, hθl_le⟩, hθ_pair⟩ := (hev_dom.and hev_pair).exists
  -- Step 3: Apply the doubling packing bound to the separated set in `closedBall x (θ * l)`.
  let pts : S → X := fun a ↦ (γ a) (θ * l)
  have hpts_inj : Function.Injective pts := by
    intro a b hab
    by_contra hne
    have hlt := hθ_pair a (Finset.mem_attach _ a) b (Finset.mem_attach _ b) hne
    change l * ε / 16 < dist (pts a) (pts b) / θ at hlt
    rw [hab, dist_self, zero_div] at hlt
    linarith [show (0 : ℝ) < l * ε / 16 by positivity]
  let T : Finset X := S.attach.image pts
  have hT_card : T.card = S.card := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_attach]
  have hT_sub : (T : Set X) ⊆ closedBall x (θ * l) := by
    intro y hy
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨a, -, rfl⟩
    rw [mem_closedBall, dist_comm]
    exact ((γ a).dist_zero_apply ⟨by positivity, hθl_le.trans (hLmin_le a)⟩).le
  have hT_sep : (T : Set X).Pairwise fun y z ↦ θ * (l * ε / 16) < dist y z := by
    intro y hy z hz hne
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨a, -, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hz) with ⟨b, -, rfl⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg pts h)
    exact (lt_div_iff₀' hθ_pos).1
      (hθ_pair a (Finset.mem_attach _ a) b (Finset.mem_attach _ b) hab)
  set k : ℕ := Nat.clog 2 (Nat.ceil (16 / ε))
  have hRs : θ * l ≤ (2 : ℝ) ^ k * (θ * (l * ε / 16)) := by
    have hmul := mul_le_mul_of_nonneg_right (le_two_pow_clog_ceil (16 / ε))
      (by positivity : 0 ≤ θ * (l * ε / 16))
    rwa [show (16 / ε) * (θ * (l * ε / 16)) = θ * l by field_simp [hε.ne']] at hmul
  have hbound := card_le_pow_of_lt_dist_doubling hN' (by positivity) hRs hT_sub hT_sep
  rwa [hT_card] at hbound

end UniformCompactness

/-! ### 2. Pointed Gromov–Hausdorff Convergence to the Tangent Cone -/

section PointedGHConvergence

private lemma exists_max_separated_finset {X : Type*} [MetricSpace X]
    {N : ℕ} (hN : IsDoublingWith N X) (x : X) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ (lam₀ : ℝ) (S₀ : Finset X),
      0 < lam₀ ∧ (S₀ : Set X) ⊆ closedBall x (lam₀ * R) ∧
      ((S₀ : Set X).Pairwise fun a b ↦ lam₀ * δ < dist a b) ∧
      ∀ (lam : ℝ) (S : Finset X), 0 < lam →
        (S : Set X) ⊆ closedBall x (lam * R) →
        ((S : Set X).Pairwise fun a b ↦ lam * δ < dist a b) →
        S.card ≤ S₀.card := by
  set k : ℕ := Nat.clog 2 (Nat.ceil (R / δ))
  have h2k : R / δ ≤ (2 : ℝ) ^ k := le_two_pow_clog_ceil (R / δ)
  have hcap : ∀ (lam : ℝ) (S : Finset X), 0 < lam →
      (S : Set X) ⊆ closedBall x (lam * R) →
      ((S : Set X).Pairwise fun a b ↦ lam * δ < dist a b) →
      S.card ≤ N ^ (k + 1) := fun lam S hlam hsub hsep ↦ by
    have hRs : lam * R ≤ (2 : ℝ) ^ k * (lam * δ) := by
      have hmul := mul_le_mul_of_nonneg_right h2k (mul_pos hlam hδ).le
      rwa [show R / δ * (lam * δ) = lam * R by field_simp [hδ.ne']] at hmul
    exact card_le_pow_of_lt_dist_doubling hN (mul_pos hlam hR) hRs hsub hsep
  let P : ℕ → Prop := fun m ↦ ∃ (lam : ℝ) (S : Finset X),
    0 < lam ∧ (S : Set X) ⊆ closedBall x (lam * R) ∧
    ((S : Set X).Pairwise fun a b ↦ lam * δ < dist a b) ∧ S.card = m
  have hP1 : P 1 := ⟨1, {x}, zero_lt_one, by simp [hR.le], by simp, Finset.card_singleton x⟩
  have hPbdd : ∀ m, P m → m ≤ N ^ (k + 1) := fun m ⟨lam, S, hlam, hsub, hsep, hcard⟩ ↦
    hcard ▸ hcap lam S hlam hsub hsep
  classical
  have hne : {m ∈ Finset.range (N ^ (k + 1) + 1) | P m}.Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hPbdd 1 hP1)), hP1⟩⟩
  obtain ⟨lam₀, S₀, hlam₀, hS₀_sub, hS₀_sep, hS₀_card⟩ :=
    (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  refine ⟨lam₀, S₀, hlam₀, hS₀_sub, hS₀_sep, fun lam S hlam hsub hsep ↦ ?_⟩
  rw [hS₀_card]
  exact Finset.le_max' _ S.card
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hcap lam S hlam hsub hsep)),
      lam, S, hlam, hsub, hsep, rfl⟩)

private lemma abs_dist_sub_dist_le {X : Type*} [PseudoMetricSpace X] (a b c d : X) :
    |dist a b - dist c d| ≤ dist a c + dist b d := by
  have h1 := dist_triangle4 a c d b
  have h2 := dist_triangle4 c a b d
  rw [dist_comm d b] at h1
  rw [dist_comm c a] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Helper: given a finite family of closed sets covering `B ⊆ Xr`, produces a Borel-measurable
map sending `x₀` to `y₀` and every `u ∈ B \ {x₀}` to `v i` for some `i` with `u ∈ C i`. -/
private lemma exists_borel_finite_net_map {Xr Y : Type*} [MetricSpace Xr] [MetricSpace Y]
    {n : ℕ} (x₀ : Xr) (y₀ : Y) (B : Set Xr)
    (C : Fin n → Set Xr) (hC : ∀ i, IsClosed (C i)) (v : Fin n → Y)
    (hcov : ∀ u ∈ B, ∃ i : Fin n, u ∈ C i) :
    ∃ f : Xr → Y,
      @Measurable B Y (borel B) (borel Y) (fun u ↦ f u.1) ∧
      f x₀ = y₀ ∧
      ∀ u ∈ B, u ≠ x₀ → ∃ i : Fin n, u ∈ C i ∧ f u = v i := by
  classical
  let _ : MeasurableSpace Xr := borel Xr
  have _ : BorelSpace Xr := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  have hrec : ∀ (m : ℕ) (Cm : Fin m → Set Xr) (_ : ∀ i, IsClosed (Cm i)) (vm : Fin m → Y),
      ∃ g : Xr → Y, Measurable g ∧
        ∀ u, (∃ i : Fin m, u ∈ Cm i) → ∃ i : Fin m, u ∈ Cm i ∧ g u = vm i := by
    intro m
    induction m with
    | zero =>
      intro _ _ _
      exact ⟨fun _ ↦ y₀, measurable_const, fun _ ⟨i, _⟩ ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro Ck hCk vk
      obtain ⟨g', hg'_meas, hg'_spec⟩ :=
        ih (fun j ↦ Ck j.succ) (fun j ↦ hCk j.succ) (fun j ↦ vk j.succ)
      let g : Xr → Y := fun u ↦ if u ∈ Ck 0 then vk 0 else g' u
      refine ⟨g, Measurable.piecewise (hCk 0).measurableSet measurable_const hg'_meas,
        fun u hu ↦ ?_⟩
      by_cases h0 : u ∈ Ck 0
      · exact ⟨0, h0, by simp [g, h0]⟩
      · rcases hu with ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => exact (h0 hi).elim
        | succ j =>
          obtain ⟨j', hj', hgj'⟩ := hg'_spec u ⟨j, hi⟩
          exact ⟨j'.succ, hj', by simp [g, h0, hgj']⟩
  obtain ⟨g, hg_meas, hg_spec⟩ := hrec n C hC v
  let f : Xr → Y := fun u ↦ if u = x₀ then y₀ else g u
  have hf_glob : Measurable f :=
    Measurable.piecewise (isClosed_singleton (x := x₀)).measurableSet measurable_const hg_meas
  have hsub : Subtype.instMeasurableSpace (p := (· ∈ B)) = borel B := BorelSpace.measurable_eq
  refine ⟨f, hsub ▸ hf_glob.comp continuous_subtype_val.measurable, by simp [f],
    fun u hu hne ↦ ?_⟩
  obtain ⟨i, hi, hgi⟩ := hg_spec u (hcov u hu)
  exact ⟨i, hi, by simp [f, hne, hgi]⟩

private lemma exists_isEpsIsometry_rescaled_busemannTangentCone {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] {N : ℕ} (hN : IsDoublingWith N X) (x : X)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ lam_cut : ℝ, 0 < lam_cut ∧
      ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ lam_cut →
        ∃ f : Metric.RescaledMetric lam⁻¹ (inv_pos.2 hlam) X → BusemannTangentCone X x,
          IsEpsIsometry ε ⟨x⟩ (BusemannTangentCone.apex X x) f := by
  classical
  -- Step 1: Choose a scale `lam₀ > 0` attaining maximum cardinality for a `lam₀ * δ`-separated
  -- finite subset `S₀ ⊆ closedBall x (lam₀ * R)`, and attach geodesic rays and tangent points.
  set R : ℝ := 1 / ε
  set δ : ℝ := ε / 8
  have hR0 : 0 < R := one_div_pos.2 hε0
  have hδ0 : 0 < δ := by positivity
  have hδε : 8 * δ = ε := by simp only [δ]; ring
  obtain ⟨lam₀, S₀, hlam₀, hS₀_sub, hS₀_sep, hmax⟩ :=
    exists_max_separated_finset hN x hR0 hδ0
  choose γ_seg hγ_seg using fun z : S₀ ↦ TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x z.1
  let radOf : S₀ → ℝ≥0 := fun z ↦ ⟨dist x z.1 / lam₀, div_nonneg dist_nonneg hlam₀.le⟩
  have hradOf : ∀ z : S₀, (radOf z : ℝ) = dist x z.1 / lam₀ := fun _ ↦ rfl
  let rayOf : S₀ → PreTangentRay X x := fun z ↦
    if hzx : z.1 = x then .apex
    else .ray (UnitGeodesicGerm.ofIsGeodesicSegment hzx (hγ_seg z)) (radOf z)
  let vOf : S₀ → BusemannTangentCone X x := fun z ↦
    BusemannTangentCone.coe (BusemannPreTangentCone.mk (rayOf z))
  have hvOf_dist : ∀ z z' : S₀, dist (vOf z) (vOf z') = preTangentDist (rayOf z) (rayOf z') :=
    fun z z' ↦ by
      dsimp only [vOf]
      rw [BusemannTangentCone.dist_coe, BusemannPreTangentCone.dist_mk, PreTangentRay.dist_def]
  have hvOf_apex : ∀ z : S₀,
      dist (vOf z) (BusemannTangentCone.apex X x) = preTangentDist (rayOf z) .apex := fun z ↦ by
    dsimp only [vOf]
    rw [BusemannTangentCone.apex_def, BusemannTangentCone.dist_coe,
      BusemannPreTangentCone.apex_def, BusemannPreTangentCone.dist_mk, PreTangentRay.dist_def]
  let w : S₀ → ℝ → X := fun z lam ↦ γ_seg z (lam / lam₀)
  have heval_eq : ∀ (z : S₀) {lam : ℝ}, 0 ≤ lam → lam ≤ lam₀ →
      preTangentRayEval (rayOf z) lam = w z lam := by
    intro z lam hlam0 hlam_le
    by_cases hzx : z.1 = x
    · simp only [rayOf, hzx, ↓reduceDIte, preTangentRayEval_apex, w]
      have ht : lam / lam₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hlam0 hlam₀.le, (div_le_one hlam₀).2 hlam_le⟩
      have hd := (hγ_seg z).dist_source_apply ht
      rw [hzx, dist_self, mul_zero] at hd
      exact eq_of_dist_eq_zero hd
    · simp only [rayOf, hzx, ↓reduceDIte, w, preTangentRayEval_ray,
        UnitGeodesicGerm.ofIsGeodesicSegment_apply]
      rw [hradOf z]
      have hd_ne : dist x z.1 ≠ 0 := (dist_pos.2 (Ne.symm hzx)).ne'
      congr 1; field_simp [hd_ne, hlam₀.ne']
  have hdom_ray : ∀ (z : S₀) {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      lam * (preTangentRayRad (rayOf z) : ℝ) ≤ preTangentRayLen (rayOf z) := by
    intro z lam hlam hlam_le
    by_cases hzx : z.1 = x
    · simp [rayOf, hzx]
    · simp only [rayOf, hzx, ↓reduceDIte, preTangentRayRad_ray, preTangentRayLen_ray,
        UnitGeodesicGerm.ofIsGeodesicSegment_len]
      rw [hradOf z, show lam * (dist x z.1 / lam₀) = (lam / lam₀) * dist x z.1 by ring]
      exact mul_le_of_le_one_left dist_nonneg ((div_le_one hlam₀).2 hlam_le)
  have hw_ball : ∀ (z : S₀) {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      w z lam ∈ closedBall x (lam * R) := by
    intro z lam hlam hlam_le
    rw [mem_closedBall, dist_comm]
    have ht : lam / lam₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hlam.le hlam₀.le, (div_le_one hlam₀).2 hlam_le⟩
    rw [(hγ_seg z).dist_source_apply ht]
    have hzR : dist x z.1 ≤ lam₀ * R := by rw [dist_comm]; exact mem_closedBall.1 (hS₀_sub z.2)
    exact (mul_le_mul_of_nonneg_left hzR (div_nonneg hlam.le hlam₀.le)).trans_eq
      (by field_simp [hlam₀.ne'])
  -- Step 2: By Busemann concavity, the contracted family `w · lam` remains `lam * δ`-separated
  -- of maximum cardinality for every `lam ∈ (0, lam₀]`, hence forms a `lam * δ`-net of the ball.
  have hw_sep : ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      ∀ a b : S₀, a ≠ b → lam * δ < dist (w a lam) (w b lam) := by
    intro lam hlam hlam_le a b hab
    have htI : lam / lam₀ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hlam hlam₀, (div_le_one hlam₀).2 hlam_le⟩
    have hexp := IsBusemannConcaveSpace.dist_le_div_mul_dist (hγ_seg a) (hγ_seg b) htI
    have hab_dist : lam₀ * δ < dist a.1 b.1 := hS₀_sep a.2 b.2 (fun h ↦ hab (Subtype.ext h))
    have h1 : lam₀ * δ < (lam / lam₀)⁻¹ * dist (w a lam) (w b lam) := hab_dist.trans_le hexp
    have hpos : 0 < lam / lam₀ := htI.1
    have h2 := mul_lt_mul_of_pos_left h1 hpos
    rw [← mul_assoc (lam / lam₀) (lam / lam₀)⁻¹, mul_inv_cancel₀ hpos.ne', one_mul] at h2
    rwa [show (lam / lam₀) * (lam₀ * δ) = lam * δ by field_simp [hlam₀.ne']] at h2
  have hw_inj : ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ → Function.Injective (fun z : S₀ ↦ w z lam) := by
    intro lam hlam hlam_le a b hab
    by_contra hne
    have hlt := hw_sep hlam hlam_le a b hne
    have heq : w a lam = w b lam := hab
    rw [heq, dist_self] at hlt
    linarith [mul_pos hlam hδ0]
  have hw_net : ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      ∀ y ∈ closedBall x (lam * R), ∃ z : S₀, dist y (w z lam) ≤ lam * δ := by
    intro lam hlam hlam_le y hy
    by_contra hno; push Not at hno
    let T : Finset X := S₀.attach.image (fun z ↦ w z lam)
    have hy_not_mem : y ∉ T := by
      intro hmem; rcases Finset.mem_image.1 hmem with ⟨z, -, hzy⟩
      have hlt := hno z; rw [hzy, dist_self] at hlt; linarith [mul_pos hlam hδ0]
    let T' : Finset X := insert y T
    have hT'_sub : (T' : Set X) ⊆ closedBall x (lam * R) := by
      intro u hu
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hu) with rfl | huT
      · exact hy
      · rcases Finset.mem_image.1 huT with ⟨z, -, rfl⟩; exact hw_ball z hlam hlam_le
    have hT'_sep : (T' : Set X).Pairwise fun a b ↦ lam * δ < dist a b := by
      intro a ha b hb hab
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with rfl | haT
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hbT
        · exact (hab rfl).elim
        · rcases Finset.mem_image.1 hbT with ⟨z, -, rfl⟩; exact hno z
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hbT
        · rcases Finset.mem_image.1 haT with ⟨z, -, rfl⟩; rw [dist_comm]; exact hno z
        · rcases Finset.mem_image.1 haT with ⟨za, -, rfl⟩
          rcases Finset.mem_image.1 hbT with ⟨zb, -, rfl⟩
          exact hw_sep hlam hlam_le za zb (fun h ↦ hab (congrArg (fun z ↦ w z lam) h))
    have hcard_le := hmax lam T' hlam hT'_sub hT'_sep
    have hcard_eq : T'.card = S₀.card + 1 := by
      rw [Finset.card_insert_of_notMem hy_not_mem,
        Finset.card_image_of_injective _ (hw_inj hlam hlam_le), Finset.card_attach]
    omega
  -- Step 3: Deduce that `vOf` forms a `2 * δ`-net of `closedBall apex (R - ε)` in `T_x X`.
  have hv_ray_net : ∀ (u : PreTangentRay X x),
      (preTangentRayRad u : ℝ) ≤ R → ∃ z : S₀, dist (rayOf z) u ≤ δ := by
    intro u huR
    by_contra hno; push Not at hno
    have hev_dom : ∀ᶠ lam : ℝ in 𝓝[>] 0,
        0 < lam ∧ lam ≤ lam₀ ∧ lam * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u := by
      have hc : 0 < min lam₀ (preTangentRayLen u / ((preTangentRayRad u : ℝ) + 1)) :=
        lt_min hlam₀ (div_pos (preTangentRayLen_pos u) (by positivity))
      filter_upwards [mem_of_superset (Ioo_mem_nhdsGT hc) Ioo_subset_Ioc_self] with lam hlam
      have h2 : lam ≤ preTangentRayLen u / ((preTangentRayRad u : ℝ) + 1) :=
        hlam.2.trans (min_le_right _ _)
      have h3 : lam * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u := by
        have hp : 0 < (preTangentRayRad u : ℝ) + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_right h2 hp.le
        rw [div_mul_cancel₀ _ hp.ne'] at hmul; nlinarith [hlam.1]
      exact ⟨hlam.1, hlam.2.trans (min_le_left _ _), h3⟩
    have hev_sep : ∀ᶠ lam : ℝ in 𝓝[>] 0,
        ∀ z ∈ S₀.attach,
          δ < dist (preTangentRayEval (rayOf z) lam) (preTangentRayEval u lam) / lam := by
      rw [Filter.eventually_all_finset]; intro z _
      exact (tendsto_order.1 (tendsto_preTangentDist_ratio (rayOf z) u)).1 δ (hno z)
    obtain ⟨lam, ⟨hlam0, hlam_le, hu_dom⟩, hlam_sep⟩ := (hev_dom.and hev_sep).exists
    have hu_ball : preTangentRayEval u lam ∈ closedBall x (lam * R) := by
      rw [mem_closedBall, dist_comm, dist_base_preTangentRayEval u hlam0.le hu_dom]
      exact mul_le_mul_of_nonneg_left huR hlam0.le
    obtain ⟨z, hz_close⟩ := hw_net hlam0 hlam_le (preTangentRayEval u lam) hu_ball
    have hgt := hlam_sep z (Finset.mem_attach _ z)
    rw [heval_eq z hlam0.le hlam_le, dist_comm] at hgt
    linarith [(lt_div_iff₀' hlam0).1 hgt]
  have hv_cone_net : ∀ v ∈ closedBall (BusemannTangentCone.apex X x) (R - ε),
      ∃ z : S₀, dist v (vOf z) ≤ 2 * δ := by
    intro v hv
    have hvR : dist v (BusemannTangentCone.apex X x) ≤ R - ε := mem_closedBall.1 hv
    obtain ⟨q, hqv⟩ := Metric.mem_closure_range_iff.1 (BusemannTangentCone.denseRange_coe v) δ hδ0
    rw [dist_comm] at hqv
    obtain ⟨u, rfl⟩ := BusemannPreTangentCone.mk_surjective q
    have huR : (preTangentRayRad u : ℝ) ≤ R := by
      have h1 : (preTangentRayRad u : ℝ) =
          dist (BusemannTangentCone.coe (BusemannPreTangentCone.mk u))
            (BusemannTangentCone.apex X x) := by
        rw [BusemannTangentCone.apex_def, BusemannTangentCone.dist_coe,
          BusemannPreTangentCone.apex_def, BusemannPreTangentCone.dist_mk,
          PreTangentRay.dist_apex_right]
      rw [h1]
      have htri := dist_triangle (BusemannTangentCone.coe (BusemannPreTangentCone.mk u)) v
        (BusemannTangentCone.apex X x)
      linarith [hδε]
    obtain ⟨z, hz⟩ := hv_ray_net u huR
    refine ⟨z, ?_⟩
    have htri := dist_triangle v (BusemannTangentCone.coe (BusemannPreTangentCone.mk u)) (vOf z)
    have hd_uz : dist (BusemannTangentCone.coe (BusemannPreTangentCone.mk u)) (vOf z) =
        dist (rayOf z) u := by
      dsimp only [vOf]
      rw [dist_comm, BusemannTangentCone.dist_coe, BusemannPreTangentCone.dist_mk]
    rw [dist_comm v (BusemannTangentCone.coe (BusemannPreTangentCone.mk u))] at htri
    linarith [hδε]
  -- Step 4: Obtain a cutoff `lam_cut ≤ lam₀` below which all pairwise distances on `S₀` are
  -- uniformly `δ`-approximated by `vOf`, using antitonicity of rescaled geodesic distances.
  have hev_unif : ∀ᶠ lam : ℝ in 𝓝[>] 0,
      0 < lam ∧ lam ≤ lam₀ ∧
      (∀ z ∈ S₀.attach, ∀ z' ∈ S₀.attach,
        |dist (w z lam) (w z' lam) / lam - dist (vOf z) (vOf z')| ≤ δ) := by
    have h1 : ∀ᶠ lam : ℝ in 𝓝[>] 0, 0 < lam ∧ lam ≤ lam₀ :=
      mem_of_superset (Ioo_mem_nhdsGT hlam₀) Ioo_subset_Ioc_self
    have h2 : ∀ᶠ lam : ℝ in 𝓝[>] 0,
        ∀ z ∈ S₀.attach, ∀ z' ∈ S₀.attach,
          |dist (preTangentRayEval (rayOf z) lam) (preTangentRayEval (rayOf z') lam) / lam -
            dist (vOf z) (vOf z')| ≤ δ := by
      rw [Filter.eventually_all_finset]; intro z _
      rw [Filter.eventually_all_finset]; intro z' _
      have hlim := Metric.tendsto_nhds.1 (tendsto_preTangentDist_ratio (rayOf z) (rayOf z')) δ hδ0
      exact hlim.mono fun lam hlam ↦ by
        rw [hvOf_dist z z']
        rw [Real.dist_eq] at hlam
        exact hlam.le
    exact (h1.and h2).mono fun lam ⟨⟨hlam0, hlam_le⟩, hpair⟩ ↦
      ⟨hlam0, hlam_le, fun z hz z' hz' ↦ by
        have h := hpair z hz z' hz'
        rwa [heval_eq z hlam0.le hlam_le, heval_eq z' hlam0.le hlam_le] at h⟩
  have hbase_eq : ∀ (z : S₀) {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      dist (vOf z) (BusemannTangentCone.apex X x) = dist x (w z lam) / lam := by
    intro z lam hlam hlam_le
    rw [hvOf_apex z, preTangentDist_apex_right]
    have ht : lam / lam₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hlam.le hlam₀.le, (div_le_one hlam₀).2 hlam_le⟩
    rw [(hγ_seg z).dist_source_apply ht]
    by_cases hzx : z.1 = x
    · simp [rayOf, hzx]
    · simp only [rayOf, hzx, ↓reduceDIte, preTangentRayRad_ray]
      rw [hradOf z]
      field_simp [hlam.ne', hlam₀.ne']
  obtain ⟨lam_cut, hcut_pos, hcut_le, hcut_err⟩ := hev_unif.exists
  refine ⟨lam_cut, hcut_pos, fun lam hlam hlam_cut ↦ ?_⟩
  have hlam_le : lam ≤ lam₀ := hlam_cut.trans hcut_le
  have herr_lam : ∀ z z' : S₀,
      |dist (w z lam) (w z' lam) / lam - dist (vOf z) (vOf z')| ≤ δ := by
    intro z z'
    have hupper : dist (w z lam) (w z' lam) / lam ≤ dist (vOf z) (vOf z') := by
      rw [← heval_eq z hlam.le hlam_le, ← heval_eq z' hlam.le hlam_le, hvOf_dist z z']
      exact preTangentDist_ratio_le (rayOf z) (rayOf z') hlam
        (hdom_ray z hlam hlam_le) (hdom_ray z' hlam hlam_le)
    have hmono : dist (w z lam_cut) (w z' lam_cut) / lam_cut ≤ dist (w z lam) (w z' lam) / lam := by
      rw [← heval_eq z hlam.le hlam_le, ← heval_eq z' hlam.le hlam_le,
        ← heval_eq z hcut_pos.le hcut_le, ← heval_eq z' hcut_pos.le hcut_le]
      exact antitoneOn_preTangentDist_ratio (rayOf z) (rayOf z')
        ⟨hlam, hdom_ray z hlam hlam_le, hdom_ray z' hlam hlam_le⟩
        ⟨hcut_pos, hdom_ray z hcut_pos hcut_le, hdom_ray z' hcut_pos hcut_le⟩ hlam_cut
    have hcut_z := (abs_le.1 (hcut_err z (Finset.mem_attach _ z) z' (Finset.mem_attach _ z'))).1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- Step 5: Build a Borel nearest-net map `f : Xr → T_x X` and verify pointed `ε`-isometry.
  let eS : Fin S₀.card ≃ S₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm
  let Xr := Metric.RescaledMetric lam⁻¹ (inv_pos.2 hlam) X
  let B : Set Xr := closedBall (⟨x⟩ : Xr) R
  have hB_iff : ∀ u : Xr, u ∈ B ↔ u.val ∈ closedBall x (lam * R) := fun u ↦ by
    simp only [B, mem_closedBall]
    change lam⁻¹ * dist u.val x ≤ R ↔ dist u.val x ≤ lam * R
    rw [inv_mul_le_iff₀ hlam]
  let C : Fin S₀.card → Set Xr := fun i ↦ {u : Xr | dist u.val (w (eS i) lam) ≤ lam * δ}
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦
    isClosed_le
      (((RescaledMetric.homeomorph lam⁻¹ (inv_pos.2 hlam) X).continuous).dist continuous_const)
      continuous_const
  have hC_cov : ∀ u ∈ B, ∃ i : Fin S₀.card, u ∈ C i := fun u hu ↦ by
    obtain ⟨z, hz⟩ := hw_net hlam hlam_le u.val ((hB_iff u).1 hu)
    exact ⟨eS.symm z, by simpa [C] using hz⟩
  obtain ⟨f, hf_meas, hfx, hf_spec⟩ := exists_borel_finite_net_map (⟨x⟩ : Xr)
    (BusemannTangentCone.apex X x) B C hC_closed (fun i ↦ vOf (eS i)) hC_cov
  have hf_approx : ∀ u ∈ B, ∃ z : S₀,
      dist u.val (w z lam) ≤ lam * δ ∧ dist (f u) (vOf z) ≤ δ := by
    intro u hu
    by_cases hux : u = ⟨x⟩
    · subst hux
      obtain ⟨z, hz⟩ := hw_net hlam hlam_le x (mem_closedBall_self (by positivity))
      refine ⟨z, hz, ?_⟩
      rw [hfx, dist_comm, hbase_eq z hlam hlam_le]
      exact (div_le_iff₀' hlam).2 hz
    · obtain ⟨i, hi, hfi⟩ := hf_spec u hu hux
      exact ⟨eS i, hi, by rw [hfi, dist_self]; exact hδ0.le⟩
  refine ⟨f, hε0, hf_meas, hfx, ?_, ?_⟩
  · intro u hu u' hu'
    obtain ⟨z, hzu, hfz⟩ := hf_approx u hu
    obtain ⟨z', hz'u', hfz'⟩ := hf_approx u' hu'
    have hdist_u : |dist u u' - dist (w z lam) (w z' lam) / lam| ≤ 2 * δ := by
      have hraw := abs_dist_sub_dist_le u.val u'.val (w z lam) (w z' lam)
      have hdiv : |dist u.val u'.val / lam - dist (w z lam) (w z' lam) / lam| ≤ 2 * δ := by
        rw [← sub_div, abs_div, abs_of_pos hlam]
        exact (div_le_iff₀ hlam).2 (by linarith)
      rwa [RescaledMetric.dist_eq, inv_mul_eq_div]
    have hdist_f : |dist (f u) (f u') - dist (vOf z) (vOf z')| ≤ 2 * δ :=
      (abs_dist_sub_dist_le (f u) (f u') (vOf z) (vOf z')).trans (by linarith)
    have h1 := abs_le.1 hdist_u
    have h2 := abs_le.1 hdist_f
    have h3 := abs_le.1 (herr_lam z z')
    exact abs_le.2 ⟨by linarith [hδε], by linarith [hδε]⟩
  · intro v hv
    obtain ⟨z, hzv⟩ := hv_cone_net v hv
    let wz : Xr := ⟨w z lam⟩
    have hwz_B : wz ∈ B := (hB_iff wz).2 (hw_ball z hlam hlam_le)
    obtain ⟨z', hzz', hfz'⟩ := hf_approx wz hwz_B
    have hzz'_div : dist (w z lam) (w z' lam) / lam ≤ δ := (div_le_iff₀' hlam).2 hzz'
    have hvzz' : dist (vOf z) (vOf z') ≤ 2 * δ := by
      have h3 := (abs_le.1 (herr_lam z z')).1; linarith
    refine mem_iUnion₂.2 ⟨wz, hwz_B, mem_closedBall.2 ?_⟩
    have htri := dist_triangle4 v (vOf z) (vOf z') (f wz)
    rw [dist_comm (vOf z') (f wz)] at htri
    linarith [hδε]

/-- **Pointed Gromov–Hausdorff convergence to the tangent cone**: in a doubling Busemann concave
metric space $(X, d)$, the rescaled pointed spaces $(X, \lambda^{-1} d, x)$ converge in pointed
Gromov–Hausdorff distance to $(T_x X, o)$ as $\lambda \to 0^+$. -/
theorem tendsto_pointedGHDist_rescaledMetric_busemannTangentCone {X : Type*} [MetricSpace X]
    [IsDoubling X] [IsBusemannConcaveSpace X] (x : X) :
    Tendsto
      (fun lam : {c : ℝ // 0 < c} ↦
        @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.2 lam.2) X)
          (BusemannTangentCone X x) _ _ ⟨x⟩ (BusemannTangentCone.apex X x))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := X)
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  set ε : ℝ := min (η / 3) (1 / 4)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  obtain ⟨lam_cut, hcut_pos, hcut⟩ :=
    exists_isEpsIsometry_rescaled_busemannTangentCone hN x hε0
  have hmem : (Subtype.val : {c : ℝ // 0 < c} → ℝ) ⁻¹' Ioc (0 : ℝ) lam_cut ∈
      comap (Subtype.val : {c : ℝ // 0 < c} → ℝ) (𝓝[>] 0) :=
    Filter.preimage_mem_comap (mem_of_superset (Ioo_mem_nhdsGT hcut_pos) Ioo_subset_Ioc_self)
  filter_upwards [hmem] with lam hlam
  obtain ⟨f, hf⟩ := hcut lam.1 lam.2 hlam.2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pointedGHDist_nonneg _ _)]
  exact hf.pointedGHDist_le.trans_lt (by linarith [min_le_left (η / 3) (1 / 4)])

/-- **Sequential pointed Gromov–Hausdorff convergence** to the tangent cone along any positive
sequence $\lambda_k \to 0^+$ in a doubling Busemann concave metric space. -/
theorem tendsto_pointedGHDist_rescaledMetric_seq_busemannTangentCone {X : Type*} [MetricSpace X]
    [IsDoubling X] [IsBusemannConcaveSpace X] (x : X)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) (hlam_lim : Tendsto lam atTop (𝓝 0)) :
    Tendsto
      (fun k ↦
        @Metric.pointedGHDist (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.2 (hlam_pos k)) X)
          (BusemannTangentCone X x) _ _ ⟨x⟩ (BusemannTangentCone.apex X x))
      atTop (𝓝 0) := by
  have hsub : Tendsto (fun k : ℕ ↦ (⟨lam k, hlam_pos k⟩ : {c : ℝ // 0 < c}))
      atTop (comap Subtype.val (𝓝[>] 0)) := by
    rw [tendsto_comap_iff]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlam_lim
      (Eventually.of_forall hlam_pos)
  exact (tendsto_pointedGHDist_rescaledMetric_busemannTangentCone x).comp hsub

private lemma properSpace_rescaledMetric {X : Type*} [MetricSpace X] [ProperSpace X]
    {c : ℝ} (hc : 0 < c) : ProperSpace (Metric.RescaledMetric c hc X) where
  isCompact_closedBall a r := by
    have heq : closedBall a r =
        (RescaledMetric.homeomorph c hc X) ⁻¹' closedBall a.val (r / c) := by
      ext b
      simp only [mem_closedBall, mem_preimage, RescaledMetric.dist_eq,
        RescaledMetric.homeomorph_apply]
      rw [le_div_iff₀' hc]
    rw [heq]
    exact (RescaledMetric.homeomorph c hc X).isCompact_preimage.2
      (isCompact_closedBall a.val (r / c))

/-- In a complete doubling Busemann concave space, every tangent cone `BusemannTangentCone X x`
is a proper metric space (all closed balls are compact). -/
theorem properSpace_busemannTangentCone {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsDoubling X] [IsBusemannConcaveSpace X] (x : X) :
    ProperSpace (BusemannTangentCone X x) := by
  let _ : ProperSpace X := properSpace_of_completeSpace_of_isDoubling
  let lam : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by positivity
  let Xn : ℕ → Type _ := fun n ↦ Metric.RescaledMetric (lam n)⁻¹ (inv_pos.2 (hlam_pos n)) X
  have _ : ∀ n, ProperSpace (Xn n) := fun n ↦ properSpace_rescaledMetric (inv_pos.2 (hlam_pos n))
  exact properSpace_of_tendsto_pointedGHDist_zero
    (Xn := Xn) (fun _ ↦ ⟨x⟩) (BusemannTangentCone.apex X x)
    (tendsto_pointedGHDist_rescaledMetric_seq_busemannTangentCone x hlam_pos
      tendsto_one_div_add_atTop_nhds_zero_nat)

/-- In a complete doubling Busemann concave space, every tangent cone `BusemannTangentCone X x`
is separable. -/
theorem separableSpace_busemannTangentCone {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsDoubling X] [IsBusemannConcaveSpace X] (x : X) :
    TopologicalSpace.SeparableSpace (BusemannTangentCone X x) := by
  let _ : ProperSpace (BusemannTangentCone X x) := properSpace_busemannTangentCone x
  infer_instance

/-- **Uniqueness of Gromov–Hausdorff tangent cones**:
in a complete doubling Busemann concave metric space, any proper pointed Gromov–Hausdorff limit
$(Y, y)$ of $(X, \lambda_k^{-1} d, x)$ along a positive sequence $\lambda_k \to 0^+$ is
pointedly isometric to $(T_x X, o)$. -/
theorem nonempty_pointed_isometryEquiv_busemannTangentCone_of_tendsto {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [IsDoubling X] [IsBusemannConcaveSpace X]
    [MetricSpace Y] [ProperSpace Y] (x : X) (y : Y)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hY : Tendsto
      (fun k ↦
        @Metric.pointedGHDist (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.2 (hlam_pos k)) X)
          Y _ _ ⟨x⟩ y)
      atTop (𝓝 0)) :
    Nonempty {e : BusemannTangentCone X x ≃ᵢ Y // e (BusemannTangentCone.apex X x) = y} := by
  let _ : ProperSpace (BusemannTangentCone X x) := properSpace_busemannTangentCone x
  have hT := tendsto_pointedGHDist_rescaledMetric_seq_busemannTangentCone x hlam_pos hlam_lim
  have hzero : pointedGHDist (BusemannTangentCone.apex X x) y = 0 := by
    refine le_antisymm ?_ (pointedGHDist_nonneg _ _)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hT.add hY) ?_
    refine Eventually.of_forall fun k ↦ ?_
    dsimp only
    let xk : Metric.RescaledMetric (lam k)⁻¹ (inv_pos.2 (hlam_pos k)) X := ⟨x⟩
    calc pointedGHDist (BusemannTangentCone.apex X x) y
      _ ≤ pointedGHDist (BusemannTangentCone.apex X x) xk + pointedGHDist xk y :=
          pointedGHDist_triangle _ _ _
      _ = pointedGHDist xk (BusemannTangentCone.apex X x) + pointedGHDist xk y := by
          rw [pointedGHDist_comm]
  exact (pointedGHDist_eq_zero_iff_nonempty_pointed_isometryEquiv _ _).1 hzero

end PointedGHConvergence

/-! ### 3. Concrete Positive and Singleton Witnesses -/

section Witnesses

private def realUnitGerm (dir : ℝ) (hdir : |dir| = 1) : UnitGeodesicGerm ℝ 0 where
  toFun := fun t ↦ t * dir
  len := 1
  len_pos := zero_lt_one
  map_zero := zero_mul dir
  isUnitSpeedOn s _ t _ := by
    rw [Real.dist_eq, ← sub_mul, abs_mul, hdir, mul_one]

/-- Positive witness: `BusemannTangentCone ℝ 0` is nontrivial, and the opposite unit rays
$t \mapsto t$ and $t \mapsto -t$ at $0 \in \mathbb{R}$ have distance $2$ at radius $1$. -/
theorem busemannTangentCone_real_nontrivial_witness :
    ∃ u v : BusemannTangentCone ℝ 0,
      dist u (BusemannTangentCone.apex ℝ 0) = 1 ∧
      dist v (BusemannTangentCone.apex ℝ 0) = 1 ∧
      dist u v = 2 := by
  let γ₁ := realUnitGerm 1 (by norm_num)
  let γ₂ := realUnitGerm (-1) (by norm_num)
  refine ⟨BusemannTangentCone.ray γ₁ 1, BusemannTangentCone.ray γ₂ 1,
    BusemannTangentCone.dist_ray_apex γ₁ 1, BusemannTangentCone.dist_ray_apex γ₂ 1, ?_⟩
  rw [BusemannTangentCone.dist_ray_ray]
  have hlim := tendsto_preTangentDist_ratio (.ray γ₁ 1) (.ray γ₂ 1)
  have hconst : Tendsto (fun θ : ℝ ↦
      dist (preTangentRayEval (.ray γ₁ 1) θ) (preTangentRayEval (.ray γ₂ 1) θ) / θ)
      (𝓝[>] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    simp only [preTangentRayEval_ray, γ₁, γ₂, realUnitGerm, NNReal.coe_one, mul_one,
      Real.dist_eq, mul_neg, sub_neg_eq_add]
    rw [show θ + θ = 2 * θ by ring, abs_of_pos (by positivity), mul_div_cancel_right₀ _ hθ.ne']
  exact tendsto_nhds_unique hlim hconst

/-- Positive witness: the opposite directions in $\Sigma_0^1 \mathbb{R}$ have angle $\pi$. -/
theorem directionAngle_real_opposite_eq_pi :
    ∃ u v : BusemannDirections ℝ 0 1, directionAngle u v = Real.pi := by
  obtain ⟨u, v, hu, hv, huv⟩ := busemannTangentCone_real_nontrivial_witness
  let u' : BusemannDirections ℝ 0 1 := ⟨u, hu⟩
  let v' : BusemannDirections ℝ 0 1 := ⟨v, hv⟩
  refine ⟨u', v', ?_⟩
  rw [directionAngle_def]
  change Real.arccos ((2 * (1 : ℝ) ^ 2 - dist u v ^ 2) / (2 * (1 : ℝ) ^ 2)) = Real.pi
  rw [huv]
  norm_num

/-- Singleton sanity witness: for `PUnit`, every point of `BusemannTangentCone PUnit ()` equals
`apex` (there are no unit-speed geodesic germs of positive length). -/
theorem busemannTangentCone_punit_eq_apex (v : BusemannTangentCone PUnit ()) :
    v = BusemannTangentCone.apex PUnit () := by
  have hpre : ∀ q : BusemannPreTangentCone PUnit (), q = BusemannPreTangentCone.apex PUnit () := by
    intro q
    obtain ⟨u, rfl⟩ := BusemannPreTangentCone.mk_surjective q
    cases u with
    | apex => rfl
    | ray γ _ => exact (γ.endpoint_ne (Subsingleton.elim _ _)).elim
  refine UniformSpace.Completion.induction_on v ?_ fun q ↦ ?_
  · exact isClosed_eq continuous_id continuous_const
  · change BusemannTangentCone.coe q = BusemannTangentCone.apex PUnit ()
    rw [hpre q, BusemannTangentCone.apex_def]

end Witnesses

end Metric

end
