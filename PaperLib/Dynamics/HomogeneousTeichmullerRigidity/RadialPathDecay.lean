module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.VerticalUniqueErgodicity
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.PeriodFormStokes

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Path Homotopy Tools and Small-Ray Period-Difference Decay

This module establishes the uniform exponential decay of imaginary period differences
`e^{-t} |Im(per_{α₂}(f⁻¹ ∘ γ)) - Im(per_{α₁}(f⁻¹ ∘ γ))|` for any relative path `γ` on a
translation surface `(S₀, p₀, κ)` when `α₁, α₂` share equal real relative periods, flat area,
and orientation, `α₁` is Teichmüller-geodesically recurrent, and `f` pulls back a continuous
family `β z` near `z₀` to `sl2Geodesic t • α₁`.

The proof combines:
1. A pure-topology path homotopy replacing `γ` by small coordinate rays near the marked endpoints
   plus finitely many regular sub-paths inside `(Set.range p₀)ᶜ`.
2. Generalized `C^1` Stokes (`exists_stokesPotential_of_re_relPeriod_eq`) on the endpoint rays and
   on horizontal/vertical piecewise-flat segments in uniform flat charts of `β`.
3. Uniform vertical Birkhoff convergence (`tendsto_uniform_verticalBirkhoff_zero`) for the
   mean-zero vertical Stokes density `ψV`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Dynamics ENNReal Manifold unitInterval

namespace Dynamics

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ### 1. Path homotopy, period-difference additivity, and smooth chart segments -/

/-- Difference of imaginary translation periods for `α₂` and `α₁`. -/
def imPeriodDiff (α₁ α₂ : TranslationStructure S₀ p₀ κ) {x y : S₀}
    (q : Path.Homotopic.Quotient x y) : ℝ :=
  (translationPathPeriod α₂ q).im - (translationPathPeriod α₁ q).im

/-- Unfolding lemma for `imPeriodDiff`. -/
theorem imPeriodDiff_def (α₁ α₂ : TranslationStructure S₀ p₀ κ) {x y : S₀}
    (q : Path.Homotopic.Quotient x y) :
    imPeriodDiff α₁ α₂ q = (translationPathPeriod α₂ q).im - (translationPathPeriod α₁ q).im := rfl

/-- `imPeriodDiff` vanishes on a constant path class. -/
@[simp]
theorem imPeriodDiff_refl (α₁ α₂ : TranslationStructure S₀ p₀ κ) (x : S₀) :
    imPeriodDiff α₁ α₂ (.refl x) = 0 := by
  simp [imPeriodDiff, translationPathPeriod_refl]

/-- Additivity of `imPeriodDiff` under path concatenation. -/
@[simp]
theorem imPeriodDiff_trans (α₁ α₂ : TranslationStructure S₀ p₀ κ) {x y z : S₀}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    imPeriodDiff α₁ α₂ (p.trans q) = imPeriodDiff α₁ α₂ p + imPeriodDiff α₁ α₂ q := by
  simp only [imPeriodDiff, translationPathPeriod_trans, Complex.add_im]
  ring

/-- Antisymmetry of `imPeriodDiff` under path reversal. -/
@[simp]
theorem imPeriodDiff_symm (α₁ α₂ : TranslationStructure S₀ p₀ κ) {x y : S₀}
    (p : Path.Homotopic.Quotient x y) :
    imPeriodDiff α₁ α₂ p.symm = -imPeriodDiff α₁ α₂ p := by
  simp only [imPeriodDiff, translationPathPeriod_symm, Complex.neg_im]
  ring

/-- Additivity of `imPeriodDiff` along pushed-forward concatenated paths. -/
theorem imPeriodDiff_map_trans (α₁ α₂ : TranslationStructure S₀ p₀ κ) (g : C(S₀, S₀))
    {x y z : S₀} (p : Path x y) (q : Path y z) :
    imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (p.trans q)).map g) =
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk p).map g) +
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk q).map g) := by
  rw [← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    imPeriodDiff_trans, Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_map]

/-- Antisymmetry of `imPeriodDiff` along pushed-forward reversed paths. -/
theorem imPeriodDiff_map_symm (α₁ α₂ : TranslationStructure S₀ p₀ κ) (g : C(S₀, S₀))
    {x y : S₀} (p : Path x y) :
    imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk p.symm).map g) =
      -imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk p).map g) := by
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.map_symm, Path.Homotopic.Quotient.mk_symm,
    imPeriodDiff_symm, Path.Homotopic.Quotient.mk_map]

/-- Homotopy invariance of `imPeriodDiff` along pushed-forward paths. -/
theorem imPeriodDiff_map_eq_of_homotopic (α₁ α₂ : TranslationStructure S₀ p₀ κ)
    (g : C(S₀, S₀)) {x y : S₀} {p q : Path x y} (h : p.Homotopic q) :
    imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk p).map g) =
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk q).map g) := by
  rw [Path.Homotopic.Quotient.eq.mpr h]

/-- Pointwise equality of paths implies equality of `imPeriodDiff` after pushforward. -/
theorem imPeriodDiff_map_eq_of_apply_eq (α₁ α₂ : TranslationStructure S₀ p₀ κ)
    (g : C(S₀, S₀)) {x y x' y' : S₀} (p : Path x y) (q : Path x' y') (h : ∀ t, p t = q t) :
    imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk p).map g) =
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk q).map g) := by
  simp only [imPeriodDiff, ← Path.Homotopic.Quotient.mk_map]
  rw [translationPathPeriod_mk_eq_of_apply_eq α₂ (p.map g.continuous) (q.map g.continuous)
      (fun t ↦ congrArg g (h t)),
    translationPathPeriod_mk_eq_of_apply_eq α₁ (p.map g.continuous) (q.map g.continuous)
      (fun t ↦ congrArg g (h t))]

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
private lemma segmentPath_homotopic_trans {γ : ℝ → S₀} (hγ : Continuous γ)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (segmentPath hγ a c).Homotopic ((segmentPath hγ a b).trans (segmentPath hγ b c)) := by
  rcases eq_or_lt_of_le (hab.trans hbc) with hac | hac
  · have hba : b = a := le_antisymm (hac ▸ hbc) hab
    have heq : segmentPath hγ a c = (segmentPath hγ a b).trans (segmentPath hγ b c) := by
      ext t
      simp only [segmentPath_apply, Path.trans_apply]
      split_ifs <;> congr 1 <;> (rw [hba, hac]; ring)
    rw [heq]
  · have hca_pos : 0 < c - a := sub_pos.mpr hac
    let θ : ℝ := (b - a) / (c - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hab) hca_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hca_pos).mpr (by linarith)
    let rfun : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 2 * t * θ else θ + (2 * t - 1) * (1 - θ)
    have hrfun_cont : Continuous rfun := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
      intro t ht
      rw [ht]; ring
    have hrfun_mem : ∀ t : I, rfun (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
      dsimp only [rfun]
      split_ifs with ht
      · exact ⟨by nlinarith [t.2.1], by nlinarith [t.2.1, t.2.2]⟩
      · push Not at ht
        exact ⟨by nlinarith [t.2.2], by nlinarith [t.2.2]⟩
    let φ : I → I := fun t ↦ ⟨rfun t, hrfun_mem t⟩
    have hφ_cont : Continuous φ :=
      (hrfun_cont.comp continuous_subtype_val).subtype_mk hrfun_mem
    have hφ0 : φ 0 = 0 := Subtype.ext (by simp [φ, rfun])
    have hφ1 : φ 1 = 1 := Subtype.ext (by simp [φ, rfun]; norm_num)
    have heq : (segmentPath hγ a c).reparam φ hφ_cont hφ0 hφ1 =
        (segmentPath hγ a b).trans (segmentPath hγ b c) := by
      ext t
      simp only [Path.reparam, Path.coe_mk_mk, Function.comp_apply, segmentPath_apply,
        Path.trans_apply, φ, rfun]
      split_ifs with ht
      · congr 1; dsimp only [θ]; field_simp [hca_pos.ne']; ring
      · congr 1; dsimp only [θ]; field_simp [hca_pos.ne']; ring
    rw [← heq]
    exact ⟨Path.Homotopy.reparam (segmentPath hγ a c) φ hφ_cont hφ0 hφ1⟩

/-- Additivity of `imPeriodDiff` when splitting a `segmentPath` at an intermediate time. -/
theorem imPeriodDiff_segmentPath_split (α₁ α₂ : TranslationStructure S₀ p₀ κ) (g : C(S₀, S₀))
    {γ : ℝ → S₀} (hγ : Continuous γ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (segmentPath hγ a c)).map g) =
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (segmentPath hγ a b)).map g) +
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (segmentPath hγ b c)).map g) := by
  rw [imPeriodDiff_map_eq_of_homotopic α₁ α₂ g (segmentPath_homotopic_trans hγ hab hbc),
    imPeriodDiff_map_trans]

/-- Partitioning `segmentPath` on `[0, 1]` into `N` subintervals splits `imPeriodDiff`. -/
theorem imPeriodDiff_segmentPath_partition (α₁ α₂ : TranslationStructure S₀ p₀ κ)
    (g : C(S₀, S₀)) {γ : ℝ → S₀} (hγ : Continuous γ) {N : ℕ} (hN : 1 ≤ N) :
    imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (segmentPath hγ 0 1)).map g) =
      ∑ k : Fin N, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hγ ((k : ℝ) / N) (((k : ℝ) + 1) / N))).map g) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hind : ∀ n : ℕ, n ≤ N →
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (segmentPath hγ 0 ((n : ℝ) / N))).map g) =
        ∑ k ∈ Finset.range n, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
          (segmentPath hγ ((k : ℝ) / N) (((k : ℝ) + 1) / N))).map g) := by
    intro n hn
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      rw [imPeriodDiff_map_eq_of_apply_eq α₁ α₂ g (segmentPath hγ 0 ((0 : ℕ) / (N : ℝ)))
        (Path.refl (γ 0)) (fun t ↦ by simp [segmentPath_apply]),
        ← Path.Homotopic.Quotient.mk_map, Path.map_refl,
        Path.Homotopic.Quotient.mk_refl, imPeriodDiff_refl]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hn), Nat.cast_succ]
      exact imPeriodDiff_segmentPath_split α₁ α₂ g hγ
        (div_nonneg (Nat.cast_nonneg k) hNpos.le)
        (div_le_div_of_nonneg_right (by linarith) hNpos.le)
  have hfull := hind N le_rfl
  rw [div_self hNpos.ne'] at hfull
  rw [hfull, ← Fin.sum_univ_eq_sum_range]

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Any two paths with the same endpoints inside a convex chart ball are homotopic. -/
theorem path_homotopic_of_mem_chart_ball (c : OpenPartialHomeomorph S₀ ℂ)
    {w₀ : ℂ} {R : ℝ} (hball : Metric.ball w₀ R ⊆ c.target) {x y : S₀} (p q : Path x y)
    (hp : ∀ t : I, p t ∈ c.symm '' Metric.ball w₀ R)
    (hq : ∀ t : I, q t ∈ c.symm '' Metric.ball w₀ R) :
    p.Homotopic q := by
  have hp_src : ∀ t : I, p t ∈ c.source := fun t ↦ by
    obtain ⟨z, hz, hzeq⟩ := hp t; rw [← hzeq]; exact c.map_target (hball hz)
  have hq_src : ∀ t : I, q t ∈ c.source := fun t ↦ by
    obtain ⟨z, hz, hzeq⟩ := hq t; rw [← hzeq]; exact c.map_target (hball hz)
  have hp_ball : ∀ t : I, c (p t) ∈ Metric.ball w₀ R := fun t ↦ by
    obtain ⟨z, hz, hzeq⟩ := hp t; rw [← hzeq, c.right_inv (hball hz)]; exact hz
  have hq_ball : ∀ t : I, c (q t) ∈ Metric.ball w₀ R := fun t ↦ by
    obtain ⟨z, hz, hzeq⟩ := hq t; rw [← hzeq, c.right_inv (hball hz)]; exact hz
  let Hc : I × I → ℂ := fun st ↦
    (1 - (st.1 : ℝ)) • c (p st.2) + (st.1 : ℝ) • c (q st.2)
  have hHc_ball : ∀ st : I × I, Hc st ∈ Metric.ball w₀ R := fun st ↦
    (convex_ball w₀ R) (hp_ball st.2) (hq_ball st.2) (sub_nonneg.mpr st.1.2.2) st.1.2.1 (by ring)
  have hHc_cont : Continuous Hc := by
    have hcp : Continuous (fun t : I ↦ c (p t)) :=
      c.continuousOn.comp_continuous p.continuous hp_src
    have hcq : Continuous (fun t : I ↦ c (q t)) :=
      c.continuousOn.comp_continuous q.continuous hq_src
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hcp.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
      (hcq.comp continuous_snd))
  refine ⟨{
    toFun := fun st ↦ c.symm (Hc st)
    continuous_toFun := c.continuousOn_symm.comp_continuous hHc_cont fun st ↦ hball (hHc_ball st)
    map_zero_left := fun t ↦ by simp [Hc, c.left_inv (hp_src t)]
    map_one_left := fun t ↦ by simp [Hc, c.left_inv (hq_src t)]
    prop' := fun s t ht ↦ by
      rcases ht with rfl | rfl
      · have h0 : Hc (s, 0) = c x := by
          simp only [Hc, p.source, q.source, ← add_smul, sub_add_cancel, one_smul]
        change c.symm (Hc (s, 0)) = p 0
        rw [h0, p.source, c.left_inv (by simpa [p.source] using hp_src 0)]
      · have h1 : Hc (s, 1) = c y := by
          simp only [Hc, p.target, q.target, ← add_smul, sub_add_cancel, one_smul]
        change c.symm (Hc (s, 1)) = p 1
        rw [h1, p.target, c.left_inv (by simpa [p.target] using hp_src 1)]
  }⟩

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Smooth global extension of a straight segment inside a coordinate ball `Metric.ball w₀ R`. -/
theorem exists_smooth_chart_segment (c : OpenPartialHomeomorph S₀ ℂ)
    (hc_inv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm c.target)
    {w₀ : ℂ} {R : ℝ} (hball : Metric.ball w₀ R ⊆ c.target)
    {u v : ℂ} (hu : u ∈ Metric.ball w₀ R) (hv : v ∈ Metric.ball w₀ R) :
    ∃ (ρ : ℝ → S₀) (δ : ℝ), 0 < δ ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 ρ ∧
      (∀ s : ℝ, ρ s ∈ c.symm '' Metric.ball w₀ R) ∧
      (∀ s ∈ Set.Ioo (-δ) (1 + δ), ρ s = c.symm ((1 - (s : ℂ)) * u + (s : ℂ) * v)) := by
  have hu' : ‖u - w₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hv' : ‖v - w₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  let d : ℝ := R - max ‖u - w₀‖ ‖v - w₀‖
  have hd : 0 < d := sub_pos.mpr (max_lt hu' hv')
  let δ₀ : ℝ := min (1 / 2) (d / (2 * (‖v - u‖ + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  let B : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 + δ₀ / 2, 1 / 2 + δ₀, by positivity, by linarith⟩
  let τ : ℝ → ℝ := fun s ↦ 1 / 2 + (s - 1 / 2) * B s
  have hτ_cd : ContDiff ℝ 1 τ :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul B.contDiff)
  have hτ_id : ∀ s ∈ Set.Ioo (-(δ₀ / 2)) (1 + δ₀ / 2), τ s = s := fun s hs ↦ by
    have hmem : s ∈ Metric.closedBall (1 / 2 : ℝ) B.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by dsimp only [B]; linarith [hs.1], by dsimp only [B]; linarith [hs.2]⟩
    simp only [τ, B.one_of_mem_closedBall hmem, mul_one]
    ring
  have hτ_range : ∀ s : ℝ, τ s ∈ Set.Ioo (-δ₀) (1 + δ₀) := fun s ↦ by
    by_cases hmem : s ∈ Metric.ball (1 / 2 : ℝ) B.rOut
    · have habs : |s - 1 / 2| < 1 / 2 + δ₀ := by
        simpa [B, Metric.mem_ball, Real.dist_eq] using hmem
      have hprod : |(s - 1 / 2) * B s| < 1 / 2 + δ₀ := by
        rw [abs_mul, abs_of_nonneg B.nonneg]
        calc |s - 1 / 2| * B s ≤ |s - 1 / 2| * 1 :=
              mul_le_mul_of_nonneg_left B.le_one (abs_nonneg _)
          _ = |s - 1 / 2| := mul_one _
          _ < 1 / 2 + δ₀ := habs
      have hle := abs_lt.mp hprod
      exact ⟨by dsimp only [τ]; linarith [hle.1], by dsimp only [τ]; linarith [hle.2]⟩
    · have hzero : B s = 0 := by
        by_contra hne
        exact hmem (B.support_eq ▸ Function.mem_support.mpr hne)
      simp only [τ, hzero, mul_zero, add_zero]
      exact ⟨by linarith, by linarith⟩
  let line : ℝ → ℂ := fun s ↦ (1 - (τ s : ℂ)) * u + (τ s : ℂ) * v
  have hline_ball : ∀ s : ℝ, line s ∈ Metric.ball w₀ R := fun s ↦ by
    have ht := hτ_range s
    rw [Metric.mem_ball, dist_eq_norm]
    have hδ_mul : δ₀ * ‖v - u‖ ≤ d / 2 := by
      have h1 : δ₀ ≤ d / (2 * (‖v - u‖ + 1)) := min_le_right _ _
      have hden : 0 < 2 * (‖v - u‖ + 1) := by positivity
      have h2 : δ₀ * (2 * (‖v - u‖ + 1)) ≤ d := (le_div_iff₀ hden).mp h1
      nlinarith [norm_nonneg (v - u)]
    by_cases h0 : 0 ≤ τ s
    · by_cases h1 : τ s ≤ 1
      · have hconv : (1 - (τ s : ℂ)) * u + (τ s : ℂ) * v =
            (1 - τ s) • u + τ s • v := by simp [Complex.real_smul]
        rw [show line s = (1 - τ s) • u + τ s • v from hconv]
        simpa [Metric.mem_ball, dist_eq_norm] using
          (convex_ball w₀ R) hu hv (sub_nonneg.mpr h1) h0 (by ring)
      · push Not at h1
        have hrew : line s - w₀ = (v - w₀) + ((τ s - 1 : ℝ) : ℂ) * (v - u) := by
          simp only [line, Complex.ofReal_sub, Complex.ofReal_one]; ring
        rw [hrew]
        calc ‖(v - w₀) + ((τ s - 1 : ℝ) : ℂ) * (v - u)‖
            ≤ ‖v - w₀‖ + ‖((τ s - 1 : ℝ) : ℂ) * (v - u)‖ := norm_add_le _ _
          _ = ‖v - w₀‖ + (τ s - 1) * ‖v - u‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h1)]
          _ ≤ (R - d) + δ₀ * ‖v - u‖ := by
              have hvm : ‖v - w₀‖ ≤ R - d := by
                dsimp only [d]; linarith [le_max_right ‖u - w₀‖ ‖v - w₀‖]
              have hts : (τ s - 1) * ‖v - u‖ ≤ δ₀ * ‖v - u‖ :=
                mul_le_mul_of_nonneg_right (by linarith [ht.2]) (norm_nonneg _)
              linarith
          _ < R := by linarith
    · push Not at h0
      have hrew : line s - w₀ = (u - w₀) + ((τ s : ℝ) : ℂ) * (v - u) := by
        simp only [line]; ring
      rw [hrew]
      calc ‖(u - w₀) + ((τ s : ℝ) : ℂ) * (v - u)‖
          ≤ ‖u - w₀‖ + ‖((τ s : ℝ) : ℂ) * (v - u)‖ := norm_add_le _ _
        _ = ‖u - w₀‖ + (-τ s) * ‖v - u‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h0]
        _ ≤ (R - d) + δ₀ * ‖v - u‖ := by
            have hum : ‖u - w₀‖ ≤ R - d := by
              dsimp only [d]; linarith [le_max_left ‖u - w₀‖ ‖v - w₀‖]
            have hts : (-τ s) * ‖v - u‖ ≤ δ₀ * ‖v - u‖ :=
              mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _)
            linarith
        _ < R := by linarith
  have hline_cd : ContDiff ℝ 1 line :=
    (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp hτ_cd)).mul contDiff_const |>.add
      ((Complex.ofRealCLM.contDiff.comp hτ_cd).mul contDiff_const)
  refine ⟨fun s ↦ c.symm (line s), δ₀ / 2, half_pos hδ₀, ?_, fun s ↦ ⟨line s, hline_ball s, rfl⟩,
    fun s hs ↦ by simp only [line, hτ_id s hs]⟩
  exact hc_inv.comp_contMDiff hline_cd.contMDiff fun s ↦ hball (hline_ball s)

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Derivative of a linear curve `s ↦ c.symm ((1 - s) u + s v)` in a coordinate chart. -/
private lemma curveVelocity_smooth_chart_segment (c : OpenPartialHomeomorph S₀ ℂ)
    (hc_inv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm c.target)
    {w₀ : ℂ} {R : ℝ} (hball : Metric.ball w₀ R ⊆ c.target)
    {u v : ℂ} (hu : u ∈ Metric.ball w₀ R) (hv : v ∈ Metric.ball w₀ R)
    {ρ : ℝ → S₀} {δ : ℝ} (hδ : 0 < δ)
    (hρ_eq : ∀ s ∈ Set.Ioo (-δ) (1 + δ), ρ s = c.symm ((1 - (s : ℂ)) * u + (s : ℂ) * v))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm ((1 - (s : ℂ)) * u + (s : ℂ) * v)
        ((NormedSpace.fromTangentSpace ((1 - (s : ℂ)) * u + (s : ℂ) * v)).symm (v - u)) := by
  let line : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) * u + (t : ℂ) * v
  have hs_ioo : s ∈ Set.Ioo (-δ) (1 + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hline_s : line s ∈ Metric.ball w₀ R := by
    have hconv : line s = (1 - s) • u + s • v := by simp [line, Complex.real_smul]
    rw [hconv]
    exact (convex_ball w₀ R) hu hv (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hev : ρ =ᶠ[𝓝 s] c.symm ∘ line := by
    filter_upwards [isOpen_Ioo.mem_nhds hs_ioo] with t ht
    exact hρ_eq t ht
  have hcs_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (line s) :=
    ((hc_inv (line s) (hball hline_s)).contMDiffAt
      (c.open_target.mem_nhds (hball hline_s))).mdifferentiableAt one_ne_zero
  have hder : HasDerivAt line (v - u) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - (t : ℂ)) * u) (-u) s := by
      simpa using ((hasDerivAt_const s (1 : ℂ)).sub h1).mul_const u
    have h3 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * v) v s := by
      simpa using h1.mul_const v
    have h4 := h2.add h3
    convert h4 using 1; ring
  have hline_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) line s :=
    hder.differentiableAt.mdifferentiableAt
  have hch := mfderiv_comp s hcs_md hline_md
  have heq : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ρ s =
      (tangentSpaceCast 𝓘(ℝ, ℂ) ((c.symm ∘ line) s) (ρ s) :
        TangentSpace 𝓘(ℝ, ℂ) ((c.symm ∘ line) s) →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (ρ s)).comp
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (c.symm ∘ line) s) := hev.mfderiv_eq
  have h1 := congrArg (fun L ↦ L (1 : TangentSpace 𝓘(ℝ) s)) heq
  change (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ρ s (1 : TangentSpace 𝓘(ℝ) s) : ℂ) =
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (c.symm ∘ line) s (1 : TangentSpace 𝓘(ℝ) s) : ℂ) at h1
  rw [TauCeti.Manifold.curveVelocity_apply]
  change (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ρ s (1 : TangentSpace 𝓘(ℝ) s) : ℂ) =
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm ((1 - (s : ℂ)) * u + (s : ℂ) * v)
      ((NormedSpace.fromTangentSpace ((1 - (s : ℂ)) * u + (s : ℂ) * v)).symm (v - u)) : ℂ)
  rw [h1, hch, ContinuousLinearMap.comp_apply]
  congr 1
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ line s 1 = v - u
  rw [hder.hasFDerivAt.fderiv]
  simp

/-- Any two points in a punctured disk `Metric.ball w₀ R \ {z*}` can be joined by a continuous path
avoiding `z*`. -/
theorem exists_path_ball_diff_singleton {w₀ zstar : ℂ} {R : ℝ}
    {u v : ℂ} (hu : u ∈ Metric.ball w₀ R) (hv : v ∈ Metric.ball w₀ R)
    (huz : u ≠ zstar) (hvz : v ≠ zstar) :
    ∃ γ : Path u v, ∀ t : I, γ t ∈ Metric.ball w₀ R ∧ γ t ≠ zstar := by
  by_cases huv : u = v
  · subst huv
    exact ⟨Path.refl u, fun _ ↦ ⟨hu, huz⟩⟩
  · let mid : ℂ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hmid_ball : mid ∈ Metric.ball w₀ R :=
      (convex_ball w₀ R) hu hv (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball mid hmid_ball
    have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    have hvu_norm_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr hvu_ne
    let e_perp : ℂ := Complex.I * ((v - u) / (‖v - u‖ : ℂ))
    have he_norm : ‖e_perp‖ = 1 := by
      simp only [e_perp, norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hvu_norm_pos, div_self hvu_norm_pos.ne']
    let φ : ℂ → ℝ := fun z ↦ ((z - u) * starRingEnd ℂ (v - u)).im
    have hφ_u : φ u = 0 := by simp [φ]
    have hφ_v : φ v = 0 := by
      have hprod : (v - u) * starRingEnd ℂ (v - u) = ((‖v - u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      dsimp only [φ]
      rw [hprod, Complex.ofReal_im]
    have hφ_mid : φ mid = 0 := by
      have hmid_sub : mid - u = (1 / 2 : ℝ) • (v - u) := by
        simp only [mid, Complex.real_smul]; push_cast; ring
      have hprod : (mid - u) * starRingEnd ℂ (v - u) =
          (((1 / 2 : ℝ) * ‖v - u‖ ^ 2 : ℝ) : ℂ) := by
        rw [hmid_sub, Complex.real_smul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      dsimp only [φ]
      rw [hprod, Complex.ofReal_im]
    have hφ_e : (e_perp * starRingEnd ℂ (v - u)).im = ‖v - u‖ := by
      have hprod : e_perp * starRingEnd ℂ (v - u) = Complex.I * (‖v - u‖ : ℂ) := by
        dsimp only [e_perp]
        rw [mul_assoc, div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hne : (‖v - u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvu_norm_pos.ne'
        push_cast
        field_simp [hne]
      rw [hprod]
      simp
    let sgn : ℝ := if φ zstar ≤ 0 then 1 else -1
    let y : ℂ := mid + ((sgn * (δ / 2)) : ℝ) • e_perp
    have hy_ball : y ∈ Metric.ball w₀ R := by
      apply hδ_sub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hδ_pos)]
      have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      rw [hsgn_abs, one_mul]
      linarith
    have hφ_y : φ y = sgn * (δ / 2) * ‖v - u‖ := by
      have hsplit : (y - u) * starRingEnd ℂ (v - u) =
          (mid - u) * starRingEnd ℂ (v - u) +
            ((sgn * (δ / 2) : ℝ) : ℂ) * (e_perp * starRingEnd ℂ (v - u)) := by
        simp only [y, Complex.real_smul]; ring
      dsimp only [φ]
      rw [hsplit, Complex.add_im]
      have h1 : ((mid - u) * starRingEnd ℂ (v - u)).im = 0 := hφ_mid
      rw [h1, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        hφ_e]
    have hφ_aff : ∀ (a b : ℂ) (t : ℝ), φ ((1 - t) • a + t • b) = (1 - t) * φ a + t * φ b := by
      intro a b t
      have hsplit : (((1 - t) • a + t • b) - u) * starRingEnd ℂ (v - u) =
          ((1 - t : ℝ) : ℂ) * ((a - u) * starRingEnd ℂ (v - u)) +
            ((t : ℝ) : ℂ) * ((b - u) * starRingEnd ℂ (v - u)) := by
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
      dsimp only [φ]
      rw [hsplit, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    have hseg : ∀ (a b : ℂ), a ∈ Metric.ball w₀ R → b ∈ Metric.ball w₀ R →
        (∀ t : I, (1 - (t : ℝ)) • a + (t : ℝ) • b ≠ zstar) →
        ∃ p : Path a b, ∀ t : I, p t ∈ Metric.ball w₀ R ∧ p t ≠ zstar := fun a b ha hb hne ↦ by
      refine ⟨{
        toFun := fun t ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp
      }, fun t ↦ ⟨(convex_ball w₀ R) ha hb (sub_nonneg.mpr t.2.2) t.2.1 (by ring), hne t⟩⟩
    have hne_uy : ∀ t : I, (1 - (t : ℝ)) • u + (t : ℝ) • y ≠ zstar := fun t heq ↦ by
      by_cases ht0 : (t : ℝ) = 0
      · simp only [ht0, sub_zero, one_smul, zero_smul, add_zero] at heq
        exact huz heq
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        have hφeq := congrArg φ heq
        rw [hφ_aff, hφ_u, mul_zero, zero_add, hφ_y] at hφeq
        dsimp only [sgn] at hφeq
        split_ifs at hφeq with hle
        · nlinarith [mul_pos (mul_pos ht_pos (half_pos hδ_pos)) hvu_norm_pos]
        · push Not at hle
          nlinarith [mul_pos (mul_pos ht_pos (half_pos hδ_pos)) hvu_norm_pos]
    have hne_yv : ∀ t : I, (1 - (t : ℝ)) • y + (t : ℝ) • v ≠ zstar := fun t heq ↦ by
      by_cases ht1 : (t : ℝ) = 1
      · simp only [ht1, sub_self, zero_smul, one_smul, zero_add] at heq
        exact hvz heq
      · have ht_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1)
        have hφeq := congrArg φ heq
        rw [hφ_aff, hφ_v, mul_zero, add_zero, hφ_y] at hφeq
        dsimp only [sgn] at hφeq
        split_ifs at hφeq with hle
        · nlinarith [mul_pos (mul_pos ht_pos (half_pos hδ_pos)) hvu_norm_pos]
        · push Not at hle
          nlinarith [mul_pos (mul_pos ht_pos (half_pos hδ_pos)) hvu_norm_pos]
    obtain ⟨p₁, hp₁⟩ := hseg u y hu hy_ball hne_uy
    obtain ⟨p₂, hp₂⟩ := hseg y v hy_ball hv hne_yv
    refine ⟨p₁.trans p₂, fun t ↦ ?_⟩
    rw [Path.trans_apply]
    split_ifs
    · exact hp₁ _
    · exact hp₂ _

/-! ### 2. Stokes pullback identity, small-ray decay, and flat-chart segment covectors -/

/-- Generalized Stokes pullback identity scaled by `Real.exp (-t)` on a `C^1` regular segment. -/
theorem exp_neg_stokes_C1_seg
    {α₁ α₂ βz : TranslationStructure S₀ p₀ κ} {t : ℝ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfp : ∀ i : Fin m, f (p₀ i) = p₀ i)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      βz.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) =
        (sl2Geodesic t).1.mulVec (α₁.realCovector x v))
    {φ : ComplexSurface α₁ → ℝ} {ψV ψH : S₀ → ℝ}
    (hψV_cont : Continuous ψV) (hψH_cont : Continuous ψH)
    (hC1_seg : ∀ {c : ℝ → S₀} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) (a b : ℝ),
      (∀ s ∈ Set.uIcc a b, c s ∉ Set.range p₀) →
      imPeriodDiff α₁ α₂ (.mk (segmentPath hc.continuous a b)) =
        (∫ s in a..b,
          (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).re * ψH (c s) +
          (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).im * ψV (c s)) +
        (φ (toComplexSurface α₁ (c b)) - φ (toComplexSurface α₁ (c a))))
    {ρ : ℝ → S₀} (hρ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 ρ) (a b : ℝ)
    (hρ_reg : ∀ s ∈ Set.uIcc a b, ρ s ∉ Set.range p₀)
    (hcont_cov : ContinuousOn
      (fun s ↦ βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s))
      (Set.uIcc a b)) :
    Real.exp (-t) * imPeriodDiff α₁ α₂
        ((Path.Homotopic.Quotient.mk (segmentPath hρ.continuous a b)).map
          ⟨f.symm, f.symm.continuous⟩) =
      Real.exp (-2 * t) * (∫ s in a..b,
        (βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).re *
          ψH (f.symm (ρ s))) +
      (∫ s in a..b,
        (βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).im *
          ψV (f.symm (ρ s))) +
      Real.exp (-t) * (φ (toComplexSurface α₁ (f.symm (ρ b))) -
        φ (toComplexSurface α₁ (f.symm (ρ a)))) := by
  let c : ℝ → S₀ := f.symm ∘ ρ
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c := f.symm.contMDiff.comp hρ
  have hc_reg : ∀ s ∈ Set.uIcc a b, c s ∉ Set.range p₀ := fun s hs hmem ↦ by
    obtain ⟨i, hi⟩ := hmem
    apply hρ_reg s hs
    exact ⟨i, by rw [← hfp i, hi]; exact f.apply_symm_apply (ρ s)⟩
  have hpath_eq : (segmentPath hρ.continuous a b).map f.symm.continuous =
      segmentPath hc.continuous a b := by ext s; rfl
  have hper_eq : imPeriodDiff α₁ α₂
      ((Path.Homotopic.Quotient.mk (segmentPath hρ.continuous a b)).map
        ⟨f.symm, f.symm.continuous⟩) =
      imPeriodDiff α₁ α₂ (.mk (segmentPath hc.continuous a b)) := by
    rw [← Path.Homotopic.Quotient.mk_map, hpath_eq]
  have hcov : ∀ s : ℝ,
      (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).re =
        Real.exp (-t) *
          (βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).re ∧
      (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).im =
        Real.exp t *
          (βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).im := by
    intro s
    have hvel : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c s)
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s) =
        TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s := by
      rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply]
      have hcomp := mfderiv_comp s
        (f.contMDiff.mdifferentiable one_ne_zero (c s)) (hc.mdifferentiable one_ne_zero s)
      have hfc : (f : S₀ → S₀) ∘ c = ρ := by ext u; exact f.apply_symm_apply (ρ u)
      rw [hfc] at hcomp
      exact (congrArg (fun L ↦ L (1 : TangentSpace 𝓘(ℝ) s)) hcomp).symm
    have hpull := hfω (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)
    rw [hvel, show f (c s) = ρ s from f.apply_symm_apply (ρ s)] at hpull
    have h0 := (congrFun hpull 0).symm
    have h1 := (congrFun hpull 1).symm
    simp only [TranslationStructure.realCovector_zero, TranslationStructure.realCovector_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, sl2Geodesic_apply, Fin.isValue, true_and,
      zero_ne_one, one_ne_zero, false_and, ↓reduceIte, zero_mul, add_zero, zero_add] at h0 h1
    constructor
    · calc (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).re
          = Real.exp (-t) *
              (Real.exp t * (α₁.complexCovector (c s)
                (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).re) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-t) *
              (βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).re := by
            rw [h0]
    · calc (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).im
          = Real.exp t *
              (Real.exp (-t) * (α₁.complexCovector (c s)
                (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).im) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp t *
              (βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).im := by
            rw [h1]
  have hintH : IntervalIntegrable (fun s ↦
      (βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).re *
        ψH (f.symm (ρ s))) volume a b :=
    ((Complex.continuous_re.comp_continuousOn hcont_cov).mul
      (hψH_cont.comp hc.continuous).continuousOn).intervalIntegrable
  have hintV : IntervalIntegrable (fun s ↦
      (βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).im *
        ψV (f.symm (ρ s))) volume a b :=
    ((Complex.continuous_im.comp_continuousOn hcont_cov).mul
      (hψV_cont.comp hc.continuous).continuousOn).intervalIntegrable
  have hstokes := hC1_seg hc a b hc_reg
  rw [hper_eq, hstokes, mul_add]
  have hint_rew : (∫ s in a..b,
      (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).re * ψH (c s) +
      (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).im * ψV (c s)) =
      Real.exp (-t) * (∫ s in a..b,
        (βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).re *
          ψH (f.symm (ρ s))) +
      Real.exp t * (∫ s in a..b,
        (βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).im *
          ψV (f.symm (ρ s))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hintH.const_mul _) (hintV.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [(hcov s).1, (hcov s).2]
    dsimp only [c, Function.comp_apply]
    ring
  rw [hint_rew, mul_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]
  have h2t : -t + -t = -2 * t := by ring
  rw [h2t]
  rfl

/-- Uniform decay on a small straight coordinate ray starting at a marked point `p₀ i`. -/
theorem exp_neg_delta_lt_of_small_radial
    {T : Type*} [TopologicalSpace T]
    {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β)
    (z₀ : T)
    {W : Set S₀} (hWo : IsOpen W) (hWrange : Set.range p₀ ⊆ W)
    {φ : ComplexSurface α₁ → ℝ} {ψV ψH : S₀ → ℝ}
    (hψV_cont : Continuous ψV) (hψH_cont : Continuous ψH)
    {M_φ M_H M_V : ℝ} (hM_φ : ∀ x : S₀, |φ (toComplexSurface α₁ x)| ≤ M_φ)
    (hM_H : ∀ x : S₀, |ψH x| ≤ M_H) (hM_V : ∀ x : S₀, |ψV x| ≤ M_V)
    (hM_φ0 : 0 ≤ M_φ) (hM_H0 : 0 ≤ M_H) (hM_V0 : 0 ≤ M_V)
    (hW_exact : ∀ {x y : S₀} (γ : Path x y), (∀ s : I, γ s ∈ W) →
      imPeriodDiff α₁ α₂ (.mk γ) =
        φ (toComplexSurface α₁ y) - φ (toComplexSurface α₁ x))
    (hC1_seg : ∀ {c : ℝ → S₀} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) (a b : ℝ),
      (∀ s ∈ Set.uIcc a b, c s ∉ Set.range p₀) →
      imPeriodDiff α₁ α₂ (.mk (segmentPath hc.continuous a b)) =
        (∫ s in a..b,
          (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).re * ψH (c s) +
          (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).im * ψV (c s)) +
        (φ (toComplexSurface α₁ (c b)) - φ (toComplexSurface α₁ (c a))))
    (i : Fin m) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (chartAt ℂ (p₀ i) (p₀ i)) r ⊆ (chartAt ℂ (p₀ i)).target)
    (hiso : ((chartAt ℂ (p₀ i)).symm '' Metric.ball (chartAt ℂ (p₀ i) (p₀ i)) r) ∩ Set.range p₀ ⊆
      {p₀ i})
    {η : ℝ} (hη : 0 < η) :
    ∃ (a_pt : S₀) (ray : Path (p₀ i) a_pt) (V : Set T) (T₁ : ℝ),
      a_pt ∈ (chartAt ℂ (p₀ i)).symm '' Metric.ball (chartAt ℂ (p₀ i) (p₀ i)) r ∧
      a_pt ∉ Set.range p₀ ∧
      (∀ s : I, ray s ∈ (chartAt ℂ (p₀ i)).symm '' Metric.ball (chartAt ℂ (p₀ i) (p₀ i)) r) ∧
      IsOpen V ∧ z₀ ∈ V ∧
      ∀ (t : ℝ), T₁ ≤ t → ∀ z ∈ V,
      ∀ (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀),
        (∀ j : Fin m, f (p₀ j) = p₀ j) →
        (∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
          (β z).realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) =
            (sl2Geodesic t).1.mulVec (α₁.realCovector x v)) →
      Real.exp (-t) *
        |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk ray).map ⟨f.symm, f.symm.continuous⟩)| <
          η := by
  let c := chartAt ℂ (p₀ i)
  let w₀ : ℂ := c (p₀ i)
  have hc_atlas : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ (p₀ i)
  have hw₀_tgt : w₀ ∈ c.target := c.map_source (mem_chart_source ℂ (p₀ i))
  have hcov_cont : ContinuousAt (fun p : T × ℂ ↦ chartComplexCovector (β p.1) c p.2) (z₀, w₀) :=
    (continuousOn_chartComplexCovector_of_continuousFamily hβ hc_atlas).continuousAt
      ((isOpen_univ.prod c.open_target).mem_nhds ⟨trivial, hw₀_tgt⟩)
  let C : ℝ := ‖chartComplexCovector (β z₀) c w₀‖ + 1
  have hC_pos : 0 < C := by positivity
  have hnorm_cont : ContinuousAt (fun p : T × ℂ ↦ ‖chartComplexCovector (β p.1) c p.2‖) (z₀, w₀) :=
    continuous_norm.continuousAt.comp hcov_cont
  have hnhds : (fun p : T × ℂ ↦ ‖chartComplexCovector (β p.1) c p.2‖) ⁻¹' Set.Iio C ∈
      𝓝 (z₀, w₀) :=
    hnorm_cont.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
  rw [nhds_prod_eq] at hnhds
  obtain ⟨V₀, hV₀_nhds, B₀, hB₀_nhds, hVB_sub⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨V, hVV₀, hV_open, hz₀V⟩ := mem_nhds_iff.mp hV₀_nhds
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hB₀_nhds
  let r' : ℝ := min r r₁
  have hr'_pos : 0 < r' := lt_min hr hr₁_pos
  have hcov_bd : ∀ z ∈ V, ∀ w ∈ Metric.ball w₀ r', ‖chartComplexCovector (β z) c w‖ ≤ C := by
    intro z hz w hw
    have hprod_mem : (z, w) ∈ V₀ ×ˢ B₀ :=
      ⟨hVV₀ hz, hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hw)⟩
    have hmem := hVB_sub hprod_mem
    rw [Set.mem_preimage, Set.mem_Iio] at hmem
    exact hmem.le
  let lam : ℝ := min (r' / 2) (η / (4 * (M_V + 1) * (C + 1)))
  have hlam_pos : 0 < lam := lt_min (half_pos hr'_pos) (by positivity)
  have hlam_lt_r' : lam < r' := (min_le_left _ _).trans_lt (half_lt_self hr'_pos)
  have hlam_lt_r : lam < r := hlam_lt_r'.trans_le (min_le_left _ _)
  have hu_ball : w₀ ∈ Metric.ball w₀ r' := Metric.mem_ball_self hr'_pos
  have hv_ball : w₀ + (lam : ℂ) ∈ Metric.ball w₀ r' := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlam_pos]
    exact hlam_lt_r'
  have hc_inv_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm c.target :=
    (contMDiffOn_chart_symm (x := p₀ i) :
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) c.symm c.target).of_le (by simp)
  obtain ⟨ρ, δ_ext, hδ_ext, hρ_cd, hρ_ball, hρ_eq⟩ := exists_smooth_chart_segment c hc_inv_cd
    ((Metric.ball_subset_ball (min_le_left r r₁)).trans hball) hu_ball hv_ball
  have hρ0 : ρ 0 = p₀ i := by
    rw [hρ_eq 0 ⟨by linarith, by linarith⟩]
    simp [w₀, c.left_inv (mem_chart_source ℂ (p₀ i))]
  let a_pt : S₀ := ρ 1
  have ha_mem : a_pt ∈ c.symm '' Metric.ball w₀ r := by
    obtain ⟨w, hw, hweq⟩ := hρ_ball 1
    exact ⟨w, Metric.ball_subset_ball (min_le_left _ _) hw, hweq⟩
  have ha_reg : a_pt ∉ Set.range p₀ := by
    intro hmem
    have h1 : a_pt = p₀ i := hiso ⟨ha_mem, hmem⟩
    have h2 : a_pt = c.symm (w₀ + (lam : ℂ)) := by
      dsimp only [a_pt]
      rw [hρ_eq 1 ⟨by linarith, by linarith⟩]; simp
    have h3 : w₀ + (lam : ℂ) = w₀ := by
      have := congrArg c (h2.symm.trans h1)
      rwa [c.right_inv (hball (Metric.ball_subset_ball (min_le_left _ _) hv_ball))] at this
    have h4 : (lam : ℂ) = 0 := by linear_combination h3
    exact hlam_pos.ne' (Complex.ofReal_eq_zero.mp h4)
  let ray : Path (p₀ i) a_pt := (segmentPath hρ_cd.continuous 0 1).cast hρ0.symm rfl
  have hray_ball : ∀ s : I, ray s ∈ c.symm '' Metric.ball w₀ r := fun s ↦ by
    obtain ⟨w, hw, hweq⟩ := hρ_ball ((1 - (s : ℝ)) * 0 + (s : ℝ) * 1)
    exact ⟨w, Metric.ball_subset_ball (min_le_left _ _) hw, hweq⟩
  let K : ℝ := C * lam * M_H + 4 * M_φ + 1
  have hK_pos : 0 < K := by positivity
  let T₁ : ℝ := max 0 (Real.log (2 * K / η) + 1)
  refine ⟨a_pt, ray, V, T₁, ha_mem, ha_reg, hray_ball, hV_open, hz₀V, ?_⟩
  intro t ht z hz f hfp hfω
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hlog : Real.log (2 * K / η) < t := by
    linarith [le_max_right (0 : ℝ) (Real.log (2 * K / η) + 1)]
  have hexp_lt : Real.exp (-t) * K < η / 2 := by
    have h1 : 2 * K / η < Real.exp t := (Real.log_lt_iff_lt_exp (by positivity)).mp hlog
    rw [Real.exp_neg]
    have h2 : K < Real.exp t * (η / 2) := by
      have := (div_lt_iff₀ hη).mp h1
      linarith
    have h3 : (Real.exp t)⁻¹ * K < (Real.exp t)⁻¹ * (Real.exp t * (η / 2)) :=
      mul_lt_mul_of_pos_left h2 (inv_pos.mpr (Real.exp_pos t))
    rwa [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos t).ne', one_mul] at h3
  have hexp2_le : Real.exp (-2 * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  have hf0_W : f.symm (ρ 0) ∈ W := by
    rw [hρ0]
    have hsymm_p : f.symm (p₀ i) = p₀ i := by
      calc f.symm (p₀ i) = f.symm (f (p₀ i)) := by rw [hfp i]
        _ = p₀ i := f.symm_apply_apply (p₀ i)
    rw [hsymm_p]
    exact hWrange ⟨i, rfl⟩
  have hcont_fρ : Continuous (fun s : ℝ ↦ f.symm (ρ s)) := f.symm.continuous.comp hρ_cd.continuous
  obtain ⟨δ_w, hδ_w_pos, hδ_w_sub⟩ := Metric.isOpen_iff.mp (hWo.preimage hcont_fρ) 0 hf0_W
  let δ_t : ℝ := min (1 / 2) (δ_w / 2)
  have hδ_t_pos : 0 < δ_t := lt_min (by norm_num) (half_pos hδ_w_pos)
  have hδ_t_lt1 : δ_t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hray_eq : imPeriodDiff α₁ α₂
      ((Path.Homotopic.Quotient.mk ray).map ⟨f.symm, f.symm.continuous⟩) =
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (segmentPath hρ_cd.continuous 0 1)).map
        ⟨f.symm, f.symm.continuous⟩) :=
    imPeriodDiff_map_eq_of_apply_eq α₁ α₂ _ ray (segmentPath hρ_cd.continuous 0 1) (fun _ ↦ rfl)
  rw [hray_eq, imPeriodDiff_segmentPath_split α₁ α₂ ⟨f.symm, f.symm.continuous⟩ hρ_cd.continuous
    hδ_t_pos.le hδ_t_lt1.le]
  have hpart1 : |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
      (segmentPath hρ_cd.continuous 0 δ_t)).map ⟨f.symm, f.symm.continuous⟩)| ≤ 2 * M_φ := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rw [hW_exact ((segmentPath hρ_cd.continuous 0 δ_t).map f.symm.continuous) fun s ↦ by
      apply hδ_w_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      have hs_val : (1 - (s : ℝ)) * 0 + (s : ℝ) * δ_t = (s : ℝ) * δ_t := by ring
      change |(1 - (s : ℝ)) * 0 + (s : ℝ) * δ_t| < δ_w
      rw [hs_val, abs_of_nonneg (mul_nonneg s.2.1 hδ_t_pos.le)]
      calc (s : ℝ) * δ_t ≤ 1 * δ_t := mul_le_mul_of_nonneg_right s.2.2 hδ_t_pos.le
        _ = δ_t := one_mul _
        _ ≤ δ_w / 2 := min_le_right _ _
        _ < δ_w := half_lt_self hδ_w_pos]
    calc |φ (toComplexSurface α₁ (f.symm (ρ δ_t))) - φ (toComplexSurface α₁ (f.symm (ρ 0)))|
        ≤ |φ (toComplexSurface α₁ (f.symm (ρ δ_t)))| +
            |φ (toComplexSurface α₁ (f.symm (ρ 0)))| := abs_sub _ _
      _ ≤ M_φ + M_φ := add_le_add (hM_φ _) (hM_φ _)
      _ = 2 * M_φ := by ring
  have hρ_reg_tail : ∀ s ∈ Set.uIcc δ_t 1, ρ s ∉ Set.range p₀ := by
    intro s hs hmem
    rw [Set.uIcc_of_le hδ_t_lt1.le] at hs
    have hs_mem : ρ s ∈ c.symm '' Metric.ball w₀ r := by
      obtain ⟨w, hw, hweq⟩ := hρ_ball s
      exact ⟨w, Metric.ball_subset_ball (min_le_left _ _) hw, hweq⟩
    have h1 : ρ s = p₀ i := hiso ⟨hs_mem, hmem⟩
    have h2 : ρ s = c.symm (w₀ + (s : ℂ) * (lam : ℂ)) := by
      rw [hρ_eq s ⟨by linarith [hs.1], by linarith [hs.2]⟩]; congr 1; ring
    have hws_ball : w₀ + (s : ℂ) * (lam : ℂ) ∈ Metric.ball w₀ r' := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le hδ_t_pos hs.1), abs_of_pos hlam_pos]
      calc s * lam ≤ 1 * lam := mul_le_mul_of_nonneg_right hs.2 hlam_pos.le
        _ = lam := one_mul _
        _ < r' := hlam_lt_r'
    have h3 : w₀ + (s : ℂ) * (lam : ℂ) = w₀ := by
      have := congrArg c (h2.symm.trans h1)
      rwa [c.right_inv (hball (Metric.ball_subset_ball (min_le_left _ _) hws_ball))] at this
    have h4 : (s : ℂ) * (lam : ℂ) = 0 := by linear_combination h3
    have h5 : s * lam = 0 := Complex.ofReal_eq_zero.mp (by simpa [Complex.ofReal_mul] using h4)
    exact (mul_pos (lt_of_lt_of_le hδ_t_pos hs.1) hlam_pos).ne' h5
  have hcov_eq : ∀ s ∈ Set.uIcc δ_t 1,
      (β z).complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s) =
        chartComplexCovector (β z) c (w₀ + (s : ℂ) * (lam : ℂ)) (lam : ℂ) := by
    intro s hs
    rw [Set.uIcc_of_le hδ_t_lt1.le] at hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_t_pos.le.trans hs.1, hs.2⟩
    have hvel := curveVelocity_smooth_chart_segment c hc_inv_cd
      ((Metric.ball_subset_ball (min_le_left r r₁)).trans hball) hu_ball hv_ball hδ_ext hρ_eq hs01
    have hsimp_pt : (1 - (s : ℂ)) * w₀ + (s : ℂ) * (w₀ + (lam : ℂ)) =
        w₀ + (s : ℂ) * (lam : ℂ) := by ring
    have hsimp_dir : (w₀ + (lam : ℂ)) - w₀ = (lam : ℂ) := by ring
    rw [hsimp_pt, hsimp_dir] at hvel
    rw [hvel, chartComplexCovector_apply, hρ_eq s ⟨by linarith [hs01.1], by linarith [hs01.2]⟩,
      hsimp_pt]
  have hcont_cov : ContinuousOn
      (fun s ↦ (β z).complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s))
      (Set.uIcc δ_t 1) := by
    refine ContinuousOn.congr (f := fun (s : ℝ) ↦
        chartComplexCovector (β z) c (w₀ + (s : ℂ) * (lam : ℂ)) (lam : ℂ)) ?_ hcov_eq
    have hmaps : Set.MapsTo (fun s : ℝ ↦ w₀ + (s : ℂ) * (lam : ℂ)) (Set.uIcc δ_t 1) c.target := by
      intro s hs
      rw [Set.uIcc_of_le hδ_t_lt1.le] at hs
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le hδ_t_pos hs.1), abs_of_pos hlam_pos]
      calc s * lam ≤ 1 * lam := mul_le_mul_of_nonneg_right hs.2 hlam_pos.le
        _ = lam := one_mul _
        _ < r := hlam_lt_r
    exact ((continuousOn_chartComplexCovector (β z) hc_atlas).comp
      (by fun_prop) hmaps).clm_apply continuousOn_const
  have hstokes := exp_neg_stokes_C1_seg f hfp hfω hψV_cont hψH_cont hC1_seg hρ_cd δ_t 1
    hρ_reg_tail hcont_cov
  have hcov_norm : ∀ s ∈ Set.uIcc δ_t 1,
      ‖(β z).complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)‖ ≤ C * lam := by
    intro s hs
    rw [hcov_eq s hs]
    rw [Set.uIcc_of_le hδ_t_lt1.le] at hs
    have hws_ball : w₀ + (s : ℂ) * (lam : ℂ) ∈ Metric.ball w₀ r' := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le hδ_t_pos hs.1), abs_of_pos hlam_pos]
      calc s * lam ≤ 1 * lam := mul_le_mul_of_nonneg_right hs.2 hlam_pos.le
        _ = lam := one_mul _
        _ < r' := hlam_lt_r'
    calc ‖chartComplexCovector (β z) c (w₀ + (s : ℂ) * (lam : ℂ)) (lam : ℂ)‖
        ≤ ‖chartComplexCovector (β z) c (w₀ + (s : ℂ) * (lam : ℂ))‖ * ‖(lam : ℂ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * lam := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
          exact mul_le_mul_of_nonneg_right (hcov_bd z hz _ hws_ball) hlam_pos.le
  have hintH_bd : |∫ s in δ_t..1,
      ((β z).complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).re *
        ψH (f.symm (ρ s))| ≤ C * lam * M_H := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C * lam * M_H)
      (a := δ_t) (b := 1) (f := fun s ↦
        ((β z).complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).re *
          ψH (f.symm (ρ s))) fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hs' : s ∈ Set.uIcc δ_t 1 := Set.uIoc_subset_uIcc hs
      exact mul_le_mul ((Complex.abs_re_le_norm _).trans (hcov_norm s hs'))
        (hM_H _) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδ_t_lt1)] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have hintV_bd : |∫ s in δ_t..1,
      ((β z).complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).im *
        ψV (f.symm (ρ s))| ≤ C * lam * M_V := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C * lam * M_V)
      (a := δ_t) (b := 1) (f := fun s ↦
        ((β z).complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).im *
          ψV (f.symm (ρ s))) fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hs' : s ∈ Set.uIcc δ_t 1 := Set.uIoc_subset_uIcc hs
      exact mul_le_mul ((Complex.abs_im_le_norm _).trans (hcov_norm s hs'))
        (hM_V _) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδ_t_lt1)] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have hMV_lt : C * lam * M_V < η / 2 := by
    have h1 : lam ≤ η / (4 * (M_V + 1) * (C + 1)) := min_le_right _ _
    have hden : 0 < 4 * (M_V + 1) * (C + 1) := by positivity
    have h2 : lam * (4 * (M_V + 1) * (C + 1)) ≤ η := (le_div_iff₀ hden).mp h1
    have h3 : C * M_V < (M_V + 1) * (C + 1) := by nlinarith
    have h4 : C * lam * M_V < lam * ((M_V + 1) * (C + 1)) := by
      have := mul_lt_mul_of_pos_left h3 hlam_pos
      linarith
    linarith
  have hpart2 : Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
      (segmentPath hρ_cd.continuous δ_t 1)).map ⟨f.symm, f.symm.continuous⟩)| ≤
      Real.exp (-2 * t) * (C * lam * M_H) + C * lam * M_V + Real.exp (-t) * (2 * M_φ) := by
    have habs_mul : Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hρ_cd.continuous δ_t 1)).map ⟨f.symm, f.symm.continuous⟩)| =
      |Real.exp (-t) * imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hρ_cd.continuous δ_t 1)).map ⟨f.symm, f.symm.continuous⟩)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
    rw [habs_mul, hstokes]
    have hφ2 : |φ (toComplexSurface α₁ (f.symm (ρ 1))) -
        φ (toComplexSurface α₁ (f.symm (ρ δ_t)))| ≤ 2 * M_φ :=
      (abs_sub _ _).trans (by linarith [hM_φ (f.symm (ρ 1)), hM_φ (f.symm (ρ δ_t))])
    calc |Real.exp (-2 * t) * (∫ s in δ_t..1,
            ((β z).complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).re *
              ψH (f.symm (ρ s))) +
          (∫ s in δ_t..1,
            ((β z).complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).im *
              ψV (f.symm (ρ s))) +
          Real.exp (-t) * (φ (toComplexSurface α₁ (f.symm (ρ 1))) -
            φ (toComplexSurface α₁ (f.symm (ρ δ_t))))|
        ≤ |Real.exp (-2 * t) * (∫ s in δ_t..1,
            ((β z).complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).re *
              ψH (f.symm (ρ s)))| +
          |∫ s in δ_t..1,
            ((β z).complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s)).im *
              ψV (f.symm (ρ s))| +
          |Real.exp (-t) * (φ (toComplexSurface α₁ (f.symm (ρ 1))) -
            φ (toComplexSurface α₁ (f.symm (ρ δ_t))))| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ Real.exp (-2 * t) * (C * lam * M_H) + C * lam * M_V + Real.exp (-t) * (2 * M_φ) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hintH_bd (Real.exp_pos _).le) hintV_bd)
            (mul_le_mul_of_nonneg_left hφ2 (Real.exp_pos _).le)
  calc Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hρ_cd.continuous 0 δ_t)).map ⟨f.symm, f.symm.continuous⟩) +
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hρ_cd.continuous δ_t 1)).map ⟨f.symm, f.symm.continuous⟩)|
      ≤ Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
          (segmentPath hρ_cd.continuous 0 δ_t)).map ⟨f.symm, f.symm.continuous⟩)| +
        Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
          (segmentPath hρ_cd.continuous δ_t 1)).map ⟨f.symm, f.symm.continuous⟩)| := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le
    _ ≤ Real.exp (-t) * (2 * M_φ) +
        (Real.exp (-2 * t) * (C * lam * M_H) + C * lam * M_V + Real.exp (-t) * (2 * M_φ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpart1 (Real.exp_pos _).le) hpart2
    _ ≤ Real.exp (-t) * K + C * lam * M_V := by
        have h1 : Real.exp (-2 * t) * (C * lam * M_H) ≤ Real.exp (-t) * (C * lam * M_H) :=
          mul_le_mul_of_nonneg_right hexp2_le (by positivity)
        have h2 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
        dsimp only [K]; nlinarith
    _ < η / 2 + η / 2 := add_lt_add hexp_lt hMV_lt
    _ = η := add_halves η

/-- Covector evaluation on a smooth straight segment in a flat chart equals `v - u`. -/
theorem complexCovector_flatChart_segment
    {βz : TranslationStructure S₀ p₀ κ} (Φ : OpenPartialHomeomorph S₀ ℂ)
    (hcd_to : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ Φ.source)
    (hcd_inv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm Φ.target)
    (hderiv : ∀ x ∈ Φ.source, ∀ w : TangentSpace 𝓘(ℝ, ℂ) x,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x w = βz.complexCovector x w)
    {r : ℝ} (hball : Metric.ball (0 : ℂ) r ⊆ Φ.target)
    {u v : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) r) (hv : v ∈ Metric.ball (0 : ℂ) r)
    {ρ : ℝ → S₀} {δ : ℝ} (hδ : 0 < δ)
    (hρ_eq : ∀ s ∈ Set.Ioo (-δ) (1 + δ), ρ s = Φ.symm ((1 - (s : ℂ)) * u + (s : ℂ) * v))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    βz.complexCovector (ρ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρ s) = v - u := by
  have hs_ioo : s ∈ Set.Ioo (-δ) (1 + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hline_s : (1 - (s : ℂ)) * u + (s : ℂ) * v ∈ Metric.ball (0 : ℂ) r := by
    have hconv : (1 - (s : ℂ)) * u + (s : ℂ) * v = (1 - s) • u + s • v := by
      simp [Complex.real_smul]
    rw [hconv]
    exact (convex_ball 0 r) hu hv (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hρs_src : ρ s ∈ Φ.source := by
    rw [hρ_eq s hs_ioo]; exact Φ.map_target (hball hline_s)
  rw [← hderiv (ρ s) hρs_src, curveVelocity_smooth_chart_segment Φ hcd_inv hball hu hv hδ hρ_eq hs]
  have hΦ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (ρ s) :=
    ((hcd_to (ρ s) hρs_src).contMDiffAt (Φ.open_source.mem_nhds hρs_src)).mdifferentiableAt
      one_ne_zero
  have hΦs_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm ((1 - (s : ℂ)) * u + (s : ℂ) * v) :=
    ((hcd_inv _ (hball hline_s)).contMDiffAt
      (Φ.open_target.mem_nhds (hball hline_s))).mdifferentiableAt one_ne_zero
  have hev : (Φ : S₀ → ℂ) ∘ Φ.symm =ᶠ[𝓝 ((1 - (s : ℂ)) * u + (s : ℂ) * v)] id := by
    filter_upwards [Φ.open_target.mem_nhds (hball hline_s)] with w hw
    exact Φ.right_inv hw
  rw [hρ_eq s hs_ioo] at hΦ_md ⊢
  have hch := mfderiv_comp ((1 - (s : ℂ)) * u + (s : ℂ) * v) hΦ_md hΦs_md
  have hid : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) ((1 - (s : ℂ)) * u + (s : ℂ) * v) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) ((1 - (s : ℂ)) * u + (s : ℂ) * v)) :=
    mfderiv_id
  have heq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((Φ : S₀ → ℂ) ∘ Φ.symm) ((1 - (s : ℂ)) * u + (s : ℂ) * v) =
      (tangentSpaceCast 𝓘(ℝ, ℂ) ((id : ℂ → ℂ) ((1 - (s : ℂ)) * u + (s : ℂ) * v))
        (((Φ : S₀ → ℂ) ∘ Φ.symm) ((1 - (s : ℂ)) * u + (s : ℂ) * v)) :
        TangentSpace 𝓘(ℝ, ℂ) _ →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) _).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) ((1 - (s : ℂ)) * u + (s : ℂ) * v)) := hev.mfderiv_eq
  have h1 := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace _).symm (v - u))) heq
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((Φ : S₀ → ℂ) ∘ Φ.symm) ((1 - (s : ℂ)) * u + (s : ℂ) * v)
      ((NormedSpace.fromTangentSpace _).symm (v - u)) =
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) ((1 - (s : ℂ)) * u + (s : ℂ) * v)
      ((NormedSpace.fromTangentSpace _).symm (v - u)) at h1
  rw [hch, ContinuousLinearMap.comp_apply, hid, ContinuousLinearMap.id_apply] at h1
  exact h1


end Dynamics
