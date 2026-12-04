/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Teichmuller.InfiniteSurface.Basic

import Mathlib.Topology.Connected.Basic

/-!
# Straight-Line Uniqueness, Cylinder Disjointness, Spine Avoidance, and Moduli Divergence

Pure proofs (under standard Lean axioms) for
`PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfiniteTranslationSurface`:

1. **Straight-line trajectories in translation charts**: every straight-line curve is continuous,
   every chart line `u ↦ e.symm (a + u • v)` inside `e.target` is straight, and any two straight
   trajectories in the same direction agreeing at one point coincide on any connected interval
   (`PaperLib.Dynamics.Teichmuller.InfiniteSurface`
   `.InfiniteTranslationSurface.eqOn_of_isStraightInDirection`).
2. **Cylinder disjointness & chart circumference bound**: parallel flat cylinders of unequal
   circumference have disjoint open cores
   (`PaperLib.Dynamics.Teichmuller.InfiniteSurface`
   `.InfFlatCylinder.disjoint_openImage_of_lt_circumference`), and any flat cylinder whose open core
   meets a half-radius ball inside a translation chart of radius $r$ has circumference at least
   $r / 2$ (`PaperLib.Dynamics.Teichmuller.InfiniteSurface`
   `.InfFlatCylinder.circumference_ge_of_chart_inter`).
3. **Saddle-connection avoidance**: a saddle connection parallel to a cylinder cannot enter its
   open core (`PaperLib.Dynamics.Teichmuller.InfiniteSurface`
   `.SaddleConnection.disjoint_openImage_of_isParallelDir`), and if it has even one point outside
   `C.closedSet`, its entire image is disjoint from `C.closedSet`
   (`PaperLib.Dynamics.Teichmuller.InfiniteSurface`
   `.SaddleConnection.disjoint_closedSet_of_exists_not_mem`).
4. **Rigid-spine moduli divergence**: on any finite-area infinite-type translation surface, a
   cylinder decomposition with a rigid spine admits an injective sequence of distinct cylinders
   whose widths tend to $0$, whose inverse moduli $c / w$ tend to $+\infty$, and whose conformal
   moduli $w / c$ tend to $0$ (`PaperLib.Dynamics.Teichmuller.InfiniteSurface`
   `.InfCylinderDecomposition.exists_injective_tendsto_invModulus_atTop_of_isRigidSpine`).

## Main results

- `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.InfiniteTranslationSurface.isStraightInDirection_chart_line`
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.InfiniteTranslationSurface.continuousOn_of_isStraightInDirection`
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.InfiniteTranslationSurface.eqOn_of_isStraightInDirection`
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.isStraightInDirection_leaf`
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.InfFlatCylinder.disjoint_openImage_of_lt_circumference`
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.InfFlatCylinder.disjoint_openImage_of_ne_circumference`
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfFlatCylinder.circumference_ge_of_chart_inter`
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.SaddleConnection.disjoint_openImage_of_isParallelDir`
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.SaddleConnection.disjoint_closedSet_of_exists_not_mem`
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.InfCylinderDecomposition.tendsto_invModulus_atTop_of_finiteArea_and_circumference_ge`
- `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.InfCylinderDecomposition.exists_injective_tendsto_invModulus_atTop_of_isRigidSpine`

## References

- K. Strebel, *Quadratic Differentials*, Ergebnisse der Mathematik und ihrer Grenzgebiete **5**,
  Springer-Verlag, Berlin, 1984, `doi:10.1007/978-3-662-02414-0`.
- Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, Springer-Verlag, Tokyo,
  1992, `doi:10.1007/978-4-431-68174-8`.
- P. Hubert and T. A. Schmidt, *Infinitely generated Veech groups*, Duke Math. J. **123** (2004),
  no. 1, 49–69, `doi:10.1215/s0012-7094-04-12312-8`.
- P. Hubert and G. Schmithüsen, *Infinite translation surfaces with infinitely generated Veech
  groups*, J. Mod. Dyn. **4** (2010), no. 4, 715–732, `doi:10.3934/jmd.2010.4.715`.
- K. Frączek and C. Ulcigrai, *Non-ergodic $\mathbb{Z}$-periodic billiards and infinite
  translation surfaces*, Invent. Math. **197** (2014), no. 2, 241–298,
  `doi:10.1007/s00222-013-0482-z`.

## Tags

translation surface, infinite-type translation surface, saddle connection, flat cylinder,
conformal modulus, rigid spine
-/

public section

noncomputable section

universe u v

open Filter MeasureTheory Set Topology

namespace PaperLib.Dynamics.Teichmuller.InfiniteSurface

/-! ### 1. Straight-Line Trajectories in Translation Charts -/

namespace InfiniteTranslationSurface

/-- Any Euclidean line segment `u ↦ e.symm (a + u • v)` lying inside the target of a translation
chart `e` in the atlas is a straight-line trajectory in direction `v`. -/
theorem isStraightInDirection_chart_line {X : InfiniteTranslationSurface.{u}}
    {e : OpenPartialHomeomorph X.Carrier (Fin 2 → ℝ)}
    (he : e ∈ ChartedSpace.atlas (H := Fin 2 → ℝ) (M := X.Carrier))
    {I : Set ℝ} {a v : Fin 2 → ℝ} (hsub : ∀ u ∈ I, a + u • v ∈ e.target) :
    X.IsStraightInDirection I v (fun u ↦ e.symm (a + u • v)) := by
  rw [isStraightInDirection_def]
  intro u₀ hu₀
  set z₀ := a + u₀ • v
  set p₀ := e.symm z₀
  set e₂ := chartAt (Fin 2 → ℝ) p₀
  have he₂ : e₂ ∈ ChartedSpace.atlas (H := Fin 2 → ℝ) (M := X.Carrier) := chart_mem_atlas _ p₀
  have hz₀_src : z₀ ∈ (e.symm.trans e₂).source := ⟨hsub u₀ hu₀, mem_chart_source _ p₀⟩
  obtain ⟨c, hc⟩ := X.trans_translation e he e₂ he₂ z₀ hz₀_src
  have hline_cont : ContinuousAt (fun u : ℝ ↦ a + u • v) u₀ :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hmem_trans : (e.symm.trans e₂).source ∈ 𝓝 z₀ :=
    (e.symm.trans e₂).open_source.mem_nhds hz₀_src
  have hev : ∀ᶠ u in 𝓝[I] u₀, a + u • v ∈ (e.symm.trans e₂).source ∧
      (e.symm.trans e₂) (a + u • v) = a + u • v + c :=
    (hline_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := I))).eventually
      (Filter.inter_mem hmem_trans hc)
  have hc₀ : e₂ p₀ = z₀ + c := by
    have h0 := hc.self_of_nhds
    simpa [OpenPartialHomeomorph.trans_apply, p₀, z₀] using h0
  filter_upwards [hev] with u ⟨hu_trans, hu_eq⟩
  refine ⟨hu_trans.2, ?_⟩
  have h1 : e₂ (e.symm (a + u • v)) = a + u • v + c := by
    simpa [OpenPartialHomeomorph.trans_apply] using hu_eq
  rw [h1, hc₀, sub_smul]
  dsimp only [z₀]
  abel

/-- Any curve satisfying `IsStraightInDirection` on `I` is continuous on `I`. -/
lemma continuousOn_of_isStraightInDirection {X : InfiniteTranslationSurface.{u}} {I : Set ℝ}
    {v : Fin 2 → ℝ} {γ : ℝ → X.Carrier} (hγ : X.IsStraightInDirection I v γ) :
    ContinuousOn γ I := by
  rw [isStraightInDirection_def] at hγ
  intro t₀ ht₀
  have hloc := hγ t₀ ht₀
  set e := chartAt (Fin 2 → ℝ) (γ t₀)
  have hrhs : ContinuousAt (fun t : ℝ ↦ e (γ t₀) + (t - t₀) • v) t₀ :=
    (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).continuousAt
  have hmem : e (γ t₀) + (t₀ - t₀) • v ∈ e.target := by
    simp [e.map_source (mem_chart_source _ _)]
  have hcomp : ContinuousAt (fun t : ℝ ↦ e.symm (e (γ t₀) + (t - t₀) • v)) t₀ :=
    (e.continuousAt_symm (by simpa using hmem)).comp hrhs
  have hev : (fun t : ℝ ↦ e.symm (e (γ t₀) + (t - t₀) • v)) =ᶠ[𝓝[I] t₀] γ := by
    filter_upwards [hloc] with t ⟨ht_src, ht_eq⟩
    change e.symm (e (γ t₀) + (t - t₀) • v) = γ t
    rw [← ht_eq]
    exact e.left_inv ht_src
  exact (hcomp.continuousWithinAt.congr_of_eventuallyEq hev.symm (by
    simp [e.left_inv (mem_chart_source _ _)]))

/-- **Uniqueness of straight-line trajectories**: if two curves `γ₁, γ₂ : ℝ → X.Carrier` are both
straight in the same direction `v` on a connected set `I ⊆ ℝ` and agree at `t₀ ∈ I`, then they
coincide everywhere on `I`. -/
theorem eqOn_of_isStraightInDirection {X : InfiniteTranslationSurface.{u}} {I : Set ℝ}
    (hI : IsConnected I) {v : Fin 2 → ℝ} {γ₁ γ₂ : ℝ → X.Carrier}
    (h₁ : X.IsStraightInDirection I v γ₁) (h₂ : X.IsStraightInDirection I v γ₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (heq : γ₁ t₀ = γ₂ t₀) :
    Set.EqOn γ₁ γ₂ I := by
  have hc₁ : ContinuousOn γ₁ I := continuousOn_of_isStraightInDirection h₁
  have hc₂ : ContinuousOn γ₂ I := continuousOn_of_isStraightInDirection h₂
  rw [isStraightInDirection_def] at h₁ h₂
  let S : Set I := {t : I | γ₁ t.1 = γ₂ t.1}
  have hS_closed : IsClosed S := isClosed_eq hc₁.domRestrict hc₂.domRestrict
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hloc₁ := h₁ t.1 t.2
    have hloc₂ := h₂ t.1 t.2
    have hteq : γ₁ t.1 = γ₂ t.1 := ht
    set e := chartAt (Fin 2 → ℝ) (γ₁ t.1)
    have hloc₂' : ∀ᶠ u in 𝓝[I] t.1,
        γ₂ u ∈ e.source ∧ e (γ₂ u) = e (γ₁ t.1) + (u - t.1) • v := by
      rwa [← hteq] at hloc₂
    have hev : ∀ᶠ u in 𝓝[I] t.1, γ₁ u = γ₂ u := by
      filter_upwards [hloc₁, hloc₂'] with u ⟨hu₁, hchart₁⟩ ⟨hu₂, hchart₂⟩
      exact e.injOn hu₁ hu₂ (hchart₁.trans hchart₂.symm)
    have ht_tend : Tendsto (Subtype.val : I → ℝ) (𝓝 t) (𝓝[I] t.1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        continuous_subtype_val.continuousAt (Eventually.of_forall fun u ↦ u.2)
    exact ht_tend.eventually hev
  have hS_ne : S.Nonempty := ⟨⟨t₀, ht₀⟩, heq⟩
  have hconn : ConnectedSpace I := Subtype.connectedSpace hI
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro t ht
  have : (⟨t, ht⟩ : I) ∈ S := hS_univ ▸ Set.mem_univ _
  exact this

end InfiniteTranslationSurface

/-! ### 2. Cylinder Leaves, Disjointness, and Chart Circumference Lower Bound -/

private lemma norm_dirVec_le_one (θ : ℝ) : ‖dirVec θ‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases i
  · simpa [Real.norm_eq_abs] using Real.abs_cos_le_one θ
  · simpa [Real.norm_eq_abs] using Real.abs_sin_le_one θ

namespace InfFlatCylinder

/-- Every horizontal leaf `u ↦ C.toFun (s₀ + ε * u, t₀)` inside a cylinder's open core is a
straight-line trajectory in direction `ε • dirVec C.angle`. -/
lemma isStraightInDirection_leaf {X : InfiniteTranslationSurface.{u}} (C : InfFlatCylinder X)
    (s₀ : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 C.width) {ε : ℝ} :
    X.IsStraightInDirection Set.univ (ε • dirVec C.angle)
      (fun u ↦ C.toFun (s₀ + ε * u, t₀)) := by
  rw [InfiniteTranslationSurface.isStraightInDirection_def]
  intro u₀ _
  have hloc := C.local_translation (s₀ + ε * u₀) t₀ ht₀
  have hcont : ContinuousAt (fun u : ℝ ↦ (s₀ + ε * u, t₀)) u₀ :=
    ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
      continuous_const).continuousAt
  have hev := hcont.eventually hloc
  rw [nhdsWithin_univ]
  filter_upwards [hev] with u ⟨hu_src, hu_eq⟩
  refine ⟨hu_src, ?_⟩
  rw [hu_eq]
  congr 1
  simp only [dirFrame_def, sub_self, zero_smul, add_zero]
  rw [show s₀ + ε * u - (s₀ + ε * u₀) = ε * (u - u₀) by ring, smul_smul, mul_comm ε (u - u₀),
    ← smul_smul]

/-- **Cylinder disjointness**: if two flat cylinders on `X` have parallel directions and strictly
unequal circumferences, then their open cores are disjoint. -/
theorem disjoint_openImage_of_lt_circumference {X : InfiniteTranslationSurface.{u}}
    {C₁ C₂ : InfFlatCylinder X} (hpar : IsParallelDir C₁.angle C₂.angle)
    (hlt : C₁.circumference < C₂.circumference) :
    Disjoint C₁.openImage C₂.openImage := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨s₁, t₁, ht₁, rfl⟩ := (mem_openImage_iff C₁).mp hp₁
  obtain ⟨s₂, t₂, ht₂, hp₂⟩ := (mem_openImage_iff C₂).mp hp₂
  obtain ⟨ε, hε, hdir⟩ := dirVec_eq_sign_of_isParallelDir hpar
  have h1 : X.IsStraightInDirection Set.univ (dirVec C₁.angle)
      (fun u ↦ C₁.toFun (s₁ + 1 * u, t₁)) := by
    simpa only [one_smul] using C₁.isStraightInDirection_leaf s₁ ht₁ (ε := 1)
  have h2 : X.IsStraightInDirection Set.univ (dirVec C₁.angle)
      (fun u ↦ C₂.toFun (s₂ + ε * u, t₂)) := by
    simpa only [← hdir] using C₂.isStraightInDirection_leaf s₂ ht₂ (ε := ε)
  have heq_on : Set.EqOn (fun u ↦ C₁.toFun (s₁ + 1 * u, t₁))
      (fun u ↦ C₂.toFun (s₂ + ε * u, t₂)) Set.univ := by
    refine InfiniteTranslationSurface.eqOn_of_isStraightInDirection isConnected_univ h1 h2
      (Set.mem_univ 0) ?_
    simp [hp₂]
  have hret := heq_on (Set.mem_univ C₁.circumference)
  simp only [one_mul, C₁.periodic s₁ t₁ ht₁, ← hp₂] at hret
  let k₀ : ℤ := ⌊s₂ / C₂.circumference⌋
  let s₂' : ℝ := s₂ - (k₀ : ℝ) * C₂.circumference
  have hs₂' : s₂' ∈ Set.Ico 0 C₂.circumference :=
    ⟨by have := (le_div_iff₀ C₂.circumference_pos).mp (Int.floor_le (s₂ / C₂.circumference))
        linarith,
     by have := (div_lt_iff₀ C₂.circumference_pos).mp (Int.lt_floor_add_one (s₂ / C₂.circumference))
        linarith⟩
  let s₂'' := s₂' + ε * C₁.circumference
  let k₁ : ℤ := ⌊s₂'' / C₂.circumference⌋
  let s₂''' : ℝ := s₂'' - (k₁ : ℝ) * C₂.circumference
  have hs₂''' : s₂''' ∈ Set.Ico 0 C₂.circumference :=
    ⟨by have := (le_div_iff₀ C₂.circumference_pos).mp (Int.floor_le (s₂'' / C₂.circumference))
        linarith,
     by have := (div_lt_iff₀ C₂.circumference_pos).mp
          (Int.lt_floor_add_one (s₂'' / C₂.circumference))
        linarith⟩
  have hper1 : C₂.toFun (s₂', t₂) = C₂.toFun (s₂, t₂) := by
    have h := C₂.periodic_zsmul (-k₀) s₂ t₂ ht₂
    simpa only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] using h
  have hper2 : C₂.toFun (s₂''', t₂) = C₂.toFun (s₂ + ε * C₁.circumference, t₂) := by
    have h := C₂.periodic_zsmul (-(k₀ + k₁)) (s₂ + ε * C₁.circumference) t₂ ht₂
    have harg : s₂ + ε * C₁.circumference + ((-(k₀ + k₁) : ℤ) : ℝ) * C₂.circumference = s₂''' := by
      push_cast; simp only [s₂''', s₂'']; ring
    rw [← harg]
    exact h
  have heq_strip : s₂''' = s₂' := by
    have hinj := C₂.injOn_strip
      (show (s₂''', t₂) ∈ Set.Ico 0 C₂.circumference ×ˢ Set.Ioo 0 C₂.width from ⟨hs₂''', ht₂⟩)
      (show (s₂', t₂) ∈ Set.Ico 0 C₂.circumference ×ˢ Set.Ioo 0 C₂.width from ⟨hs₂', ht₂⟩)
      (hper2.trans (hret.symm.trans hper1.symm))
    exact congrArg Prod.fst hinj
  have hdiff : ε * C₁.circumference = (k₁ : ℝ) * C₂.circumference := by
    dsimp only [s₂''', s₂''] at heq_strip
    linarith
  have hne0 : (k₁ : ℝ) ≠ 0 := by
    intro hk
    rw [hk, zero_mul] at hdiff
    rcases hε with rfl | rfl <;> linarith [C₁.circumference_pos]
  have hk₁_ge : (1 : ℝ) ≤ |(k₁ : ℝ)| := by
    have hk_int : k₁ ≠ 0 := fun h ↦ hne0 (by simp [h])
    exact_mod_cast Int.one_le_abs hk_int
  have habs : C₁.circumference = |(k₁ : ℝ)| * C₂.circumference := by
    have h1 := congrArg abs hdiff
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [abs_mul, hε_abs, one_mul, abs_of_pos C₁.circumference_pos, abs_mul,
      abs_of_pos C₂.circumference_pos] at h1
    exact h1
  nlinarith [C₂.circumference_pos]

/-- Two parallel flat cylinders with distinct circumferences have disjoint open cores. -/
theorem disjoint_openImage_of_ne_circumference {X : InfiniteTranslationSurface.{u}}
    {C₁ C₂ : InfFlatCylinder X} (hpar : IsParallelDir C₁.angle C₂.angle)
    (hne : C₁.circumference ≠ C₂.circumference) :
    Disjoint C₁.openImage C₂.openImage := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact disjoint_openImage_of_lt_circumference hpar hlt
  · exact (disjoint_openImage_of_lt_circumference (isParallelDir_symm hpar) hgt).symm

/-- **Chart circumference lower bound**: if the open core of a flat cylinder `C` intersects the
half-radius ball inside a translation chart `e` of radius `r > 0` centered at `c₀`, then
`r / 2 ≤ C.circumference`. -/
theorem circumference_ge_of_chart_inter {X : InfiniteTranslationSurface.{u}}
    {e : OpenPartialHomeomorph X.Carrier (Fin 2 → ℝ)}
    (he : e ∈ ChartedSpace.atlas (H := Fin 2 → ℝ) (M := X.Carrier))
    {c₀ : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c₀ r ⊆ e.target)
    {C : InfFlatCylinder X} {z : X.Carrier} (hz_cyl : z ∈ C.openImage)
    (hz_src : z ∈ e.source) (hz_ball : e z ∈ Metric.ball c₀ (r / 2)) :
    r / 2 ≤ C.circumference := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s₀, t₀, ht₀, rfl⟩ := (mem_openImage_iff C).mp hz_cyl
  have hsub : ∀ u ∈ Set.Ico (0 : ℝ) (r / 2),
      e (C.toFun (s₀, t₀)) + u • dirVec C.angle ∈ e.target := by
    intro u hu
    apply hball
    rw [Metric.mem_ball] at hz_ball ⊢
    calc dist (e (C.toFun (s₀, t₀)) + u • dirVec C.angle) c₀
        ≤ dist (e (C.toFun (s₀, t₀)) + u • dirVec C.angle) (e (C.toFun (s₀, t₀))) +
          dist (e (C.toFun (s₀, t₀))) c₀ := dist_triangle _ _ _
      _ = ‖u • dirVec C.angle‖ + dist (e (C.toFun (s₀, t₀))) c₀ := by
          rw [dist_eq_norm, add_sub_cancel_left]
      _ = |u| * ‖dirVec C.angle‖ + dist (e (C.toFun (s₀, t₀))) c₀ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ u * 1 + dist (e (C.toFun (s₀, t₀))) c₀ := by
          rw [abs_of_nonneg hu.1]
          gcongr
          · exact hu.1
          · exact norm_dirVec_le_one C.angle
      _ < r / 2 + r / 2 := by linarith [hu.2]
      _ = r := by ring
  have hline := InfiniteTranslationSurface.isStraightInDirection_chart_line he hsub
  have hleaf : X.IsStraightInDirection (Set.Ico 0 (r / 2)) (dirVec C.angle)
      (fun u ↦ C.toFun (s₀ + u, t₀)) := by
    rw [InfiniteTranslationSurface.isStraightInDirection_def]
    intro u₀ _
    have h1 := (InfiniteTranslationSurface.isStraightInDirection_def _ _ _ _ ▸
      C.isStraightInDirection_leaf s₀ ht₀ (ε := 1)) u₀ (Set.mem_univ u₀)
    have hnhds : 𝓝[Set.Ico 0 (r / 2)] u₀ ≤ 𝓝[Set.univ] u₀ :=
      nhdsWithin_mono _ (Set.subset_univ _)
    filter_upwards [hnhds h1] with u hu
    simpa only [one_mul, one_smul] using hu
  have hconn : IsConnected (Set.Ico (0 : ℝ) (r / 2)) :=
    ⟨⟨0, ⟨le_rfl, half_pos hr⟩⟩, isPreconnected_Ico⟩
  have heq0 : e.symm (e (C.toFun (s₀, t₀)) + (0 : ℝ) • dirVec C.angle) = C.toFun (s₀ + 0, t₀) := by
    simp [e.left_inv hz_src]
  have heq_on := InfiniteTranslationSurface.eqOn_of_isStraightInDirection hconn hline hleaf
    ⟨le_rfl, half_pos hr⟩ heq0
  have hc_mem : C.circumference ∈ Set.Ico (0 : ℝ) (r / 2) := ⟨C.circumference_pos.le, hlt⟩
  have hret := heq_on hc_mem
  dsimp only at hret
  rw [C.periodic s₀ t₀ ht₀] at hret
  have hmap := congrArg e hret
  rw [e.right_inv (hsub C.circumference hc_mem)] at hmap
  have hsmul0 : C.circumference • dirVec C.angle = 0 := by
    have h := congrArg (· - e (C.toFun (s₀, t₀))) hmap
    simpa only [add_sub_cancel_left, sub_self] using h
  exact dirVec_ne_zero C.angle ((smul_eq_zero.mp hsmul0).resolve_left C.circumference_pos.ne')

end InfFlatCylinder

/-! ### 3. Saddle-Connection Avoidance of Open and Closed Parallel Cylinders -/

namespace SaddleConnection

/-- **Saddle-connection open-core avoidance**: if a saddle connection `σ` is parallel to the waist
direction of a flat cylinder `C`, then `σ.image` is disjoint from `C.openImage`. -/
theorem disjoint_openImage_of_isParallelDir {X : InfiniteTranslationSurface.{u}}
    (σ : SaddleConnection X) (C : InfFlatCylinder X) (hpar : IsParallelDir σ.angle C.angle) :
    Disjoint σ.image C.openImage := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨t₀, ht₀, rfl⟩ := (mem_image_iff σ).mp hp₁
  obtain ⟨s₀, y₀, hy₀, hp⟩ := (InfFlatCylinder.mem_openImage_iff C).mp hp₂
  obtain ⟨ε, _, hdir⟩ := dirVec_eq_sign_of_isParallelDir hpar
  have hσ_sub : X.IsStraightInDirection (Set.Ico t₀ σ.length) (dirVec σ.angle) σ.toFun := by
    rw [InfiniteTranslationSurface.isStraightInDirection_def]
    intro t ht
    have ht_ioo : t ∈ Set.Ioo 0 σ.length := ⟨lt_of_lt_of_le ht₀.1 ht.1, ht.2⟩
    have hloc := (InfiniteTranslationSurface.isStraightInDirection_def _ _ _ _ ▸ σ.straight)
      t ht_ioo
    have hnhds : 𝓝[Set.Ico t₀ σ.length] t ≤ 𝓝[Set.Ioo 0 σ.length] t :=
      nhdsWithin_mono _ fun x hx ↦ ⟨lt_of_lt_of_le ht₀.1 hx.1, hx.2⟩
    exact hnhds hloc
  have hC_sub : X.IsStraightInDirection (Set.Ico t₀ σ.length) (dirVec σ.angle)
      (fun t ↦ C.toFun (s₀ + ε * (t - t₀), y₀)) := by
    rw [InfiniteTranslationSurface.isStraightInDirection_def]
    intro t _
    have hleaf := (InfiniteTranslationSurface.isStraightInDirection_def _ _ _ _ ▸
      C.isStraightInDirection_leaf (s₀ - ε * t₀) hy₀ (ε := ε)) t (Set.mem_univ t)
    have hnhds : 𝓝[Set.Ico t₀ σ.length] t ≤ 𝓝[Set.univ] t := nhdsWithin_mono _ (Set.subset_univ _)
    filter_upwards [hnhds hleaf] with u hu
    have ha1 : s₀ - ε * t₀ + ε * u = s₀ + ε * (u - t₀) := by ring
    have ha2 : s₀ - ε * t₀ + ε * t = s₀ + ε * (t - t₀) := by ring
    rw [ha1, ha2, ← hdir] at hu
    exact hu
  have hconn : IsConnected (Set.Ico t₀ σ.length) :=
    ⟨⟨t₀, ⟨le_rfl, ht₀.2⟩⟩, isPreconnected_Ico⟩
  have heq_on : Set.EqOn σ.toFun (fun t ↦ C.toFun (s₀ + ε * (t - t₀), y₀))
      (Set.Ico t₀ σ.length) := by
    refine InfiniteTranslationSurface.eqOn_of_isStraightInDirection hconn hσ_sub hC_sub
      ⟨le_rfl, ht₀.2⟩ ?_
    simpa [sub_self, mul_zero, add_zero] using hp.symm
  let q : X.Carrier := C.toFun (s₀ + ε * (σ.length - t₀), y₀)
  have hlim_q : Tendsto (fun t ↦ X.toCompletion (C.toFun (s₀ + ε * (t - t₀), y₀)))
      (𝓝[Set.Ico t₀ σ.length] σ.length) (𝓝 (X.toCompletion q)) := by
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 C.width) := isOpen_univ.prod isOpen_Ioo
    have hC_cont : ContinuousAt C.toFun (s₀ + ε * (σ.length - t₀), y₀) :=
      C.openImage_continuousOn.continuousAt (hopen.mem_nhds ⟨Set.mem_univ _, hy₀⟩)
    have hline : ContinuousAt (fun t : ℝ ↦ (s₀ + ε * (t - t₀), y₀)) σ.length :=
      ((continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).prodMk
          continuous_const).continuousAt
    have hcomp : ContinuousAt (fun t : ℝ ↦ C.toFun (s₀ + ε * (t - t₀), y₀)) σ.length :=
      hC_cont.comp (x := σ.length) hline
    exact (X.isEmbedding_toCompletion.continuous.continuousAt.comp hcomp).continuousWithinAt
  have hlim_ext : Tendsto σ.extFun (𝓝[Set.Ico t₀ σ.length] σ.length)
      (𝓝 (σ.extFun σ.length)) :=
    (σ.continuousOn_ext σ.length ⟨σ.length_pos.le, le_rfl⟩).mono_left
      (nhdsWithin_mono _ fun x hx ↦ ⟨(ht₀.1.trans_le hx.1).le, hx.2.le⟩)
  have hev_eq : σ.extFun =ᶠ[𝓝[Set.Ico t₀ σ.length] σ.length]
      fun t ↦ X.toCompletion (C.toFun (s₀ + ε * (t - t₀), y₀)) := by
    have hlt_mem : Set.Ioo t₀ σ.length ∈ 𝓝[Set.Ico t₀ σ.length] σ.length := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht₀.2]
      exact Ioo_mem_nhdsLT ht₀.2
    have hmem2 : Set.Ico t₀ σ.length ∈ 𝓝[Set.Ico t₀ σ.length] σ.length := self_mem_nhdsWithin
    filter_upwards [hlt_mem, hmem2] with t ht_ioo ht_ico
    have ht_all : t ∈ Set.Ioo 0 σ.length := ⟨ht₀.1.trans ht_ioo.1, ht_ioo.2⟩
    rw [σ.ext_eq_on_Ioo t ht_all, heq_on ht_ico]
  have hne_bot : (𝓝[Set.Ico t₀ σ.length] σ.length).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT ht₀.2]
    exact nhdsLT_neBot σ.length
  have hσ_eq_q : σ.extFun σ.length = X.toCompletion q :=
    tendsto_nhds_unique (hlim_ext.congr' hev_eq) hlim_q
  exact (InfiniteTranslationSurface.mem_singularSet_iff X _).mp σ.end_singular ⟨q, hσ_eq_q.symm⟩

/-- **Saddle-connection closed-cylinder dichotomy**: if a saddle connection `σ` is parallel to a
flat cylinder `C` and at least one point of `σ.image` lies outside `C.closedSet`, then `σ.image`
is completely disjoint from `C.closedSet`. -/
theorem disjoint_closedSet_of_exists_not_mem {X : InfiniteTranslationSurface.{u}}
    (σ : SaddleConnection X) (C : InfFlatCylinder X) (hpar : IsParallelDir σ.angle C.angle)
    (hex : ∃ t ∈ Set.Ioo 0 σ.length, σ.toFun t ∉ C.closedSet) :
    Disjoint σ.image C.closedSet := by
  obtain ⟨ε_sign, _, hdir⟩ := dirVec_eq_sign_of_isParallelDir hpar
  have hcont : ContinuousOn σ.toFun (Set.Ioo 0 σ.length) :=
    InfiniteTranslationSurface.continuousOn_of_isStraightInDirection σ.straight
  let S : Set (Set.Ioo 0 σ.length) := { t | σ.toFun t.1 ∈ C.closedSet }
  have hS_closed : IsClosed S := C.isClosed_closedSet.preimage hcont.domRestrict
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    set p₀ := σ.toFun t₀.1
    set e := chartAt (Fin 2 → ℝ) p₀
    have he_atlas : e ∈ ChartedSpace.atlas (H := Fin 2 → ℝ) (M := X.Carrier) :=
      chart_mem_atlas _ p₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e p₀)
      (e.map_source (mem_chart_source _ p₀))
    have hloc := (InfiniteTranslationSurface.isStraightInDirection_def _ _ _ _ ▸ σ.straight)
      t₀.1 t₀.2
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hloc
    let δ := min δ₁ (r / 3)
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (by linarith)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ_pos) fun t ht_ball ↦ ?_
    have ht_dist : |t.1 - t₀.1| < δ := by
      simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht_ball
    have ht_loc : σ.toFun t.1 ∈ e.source ∧
        e (σ.toFun t.1) = e p₀ + (t.1 - t₀.1) • dirVec σ.angle :=
      hδ₁_sub ⟨by simpa [Metric.mem_ball, Real.dist_eq] using
        lt_of_lt_of_le ht_dist (min_le_left _ _), t.2⟩
    change σ.toFun t.1 ∈ C.closedSet
    rw [InfFlatCylinder.closedSet_def, mem_closure_iff]
    intro U hU_open htU
    have hU_tgt_open : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open
    have hU_tgt_mem : e (σ.toFun t.1) ∈ e.target ∩ e.symm ⁻¹' U :=
      ⟨e.map_source ht_loc.1, by simp [e.left_inv ht_loc.1, htU]⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU_tgt_open _ hU_tgt_mem
    let ε' := min ε (r / 3)
    have hε'_pos : 0 < ε' := lt_min hε_pos (by linarith)
    have hV_open : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e p₀) ε') :=
      e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hp₀_V : p₀ ∈ e.source ∩ e ⁻¹' Metric.ball (e p₀) ε' :=
      ⟨mem_chart_source _ p₀, Metric.mem_ball_self hε'_pos⟩
    have ht₀_clos : p₀ ∈ closure C.openImage := by
      have h : p₀ ∈ C.closedSet := ht₀
      rwa [InfFlatCylinder.closedSet_def] at h
    obtain ⟨z, ⟨hz_src, hz_ball⟩, hz_cyl⟩ := mem_closure_iff.mp ht₀_clos _ hV_open hp₀_V
    obtain ⟨s₁, y₁, hy₁, rfl⟩ := (InfFlatCylinder.mem_openImage_iff C).mp hz_cyl
    let a : Fin 2 → ℝ := e (C.toFun (s₁, y₁)) - t₀.1 • dirVec σ.angle
    have ha_eq : ∀ u : ℝ, a + u • dirVec σ.angle =
        e (C.toFun (s₁, y₁)) + (u - t₀.1) • dirVec σ.angle := fun u ↦ by
      simp only [a, sub_smul]; abel
    have hsub : ∀ u ∈ Set.uIcc t₀.1 t.1, a + u • dirVec σ.angle ∈ e.target := fun u hu ↦ by
      rw [ha_eq]
      apply hr_sub
      have hu_dist : |u - t₀.1| ≤ |t.1 - t₀.1| := by
        rcases le_total t₀.1 t.1 with hle | hle
        · rw [Set.uIcc_of_le hle] at hu
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hu.2]
        · rw [Set.uIcc_of_ge hle] at hu
          rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hu.1]
      have hz_d : dist (e (C.toFun (s₁, y₁))) (e p₀) < ε' := Metric.mem_ball.mp hz_ball
      rw [Metric.mem_ball]
      calc dist (e (C.toFun (s₁, y₁)) + (u - t₀.1) • dirVec σ.angle) (e p₀)
          ≤ dist (e (C.toFun (s₁, y₁)) + (u - t₀.1) • dirVec σ.angle) (e (C.toFun (s₁, y₁))) +
            dist (e (C.toFun (s₁, y₁))) (e p₀) := dist_triangle _ _ _
        _ = |u - t₀.1| * ‖dirVec σ.angle‖ + dist (e (C.toFun (s₁, y₁))) (e p₀) := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        _ ≤ |t.1 - t₀.1| * 1 + dist (e (C.toFun (s₁, y₁))) (e p₀) := by
            gcongr
            exact norm_dirVec_le_one σ.angle
        _ < δ + ε' := by linarith
        _ ≤ r / 3 + r / 3 := add_le_add (min_le_right _ _) (min_le_right _ _)
        _ < r := by linarith
    have hline := InfiniteTranslationSurface.isStraightInDirection_chart_line he_atlas hsub
    have hleaf : X.IsStraightInDirection (Set.uIcc t₀.1 t.1) (dirVec σ.angle)
        (fun u ↦ C.toFun (s₁ + ε_sign * (u - t₀.1), y₁)) := by
      rw [InfiniteTranslationSurface.isStraightInDirection_def]
      intro u₀ _
      have h1 := (InfiniteTranslationSurface.isStraightInDirection_def _ _ _ _ ▸
        C.isStraightInDirection_leaf (s₁ - ε_sign * t₀.1) hy₁ (ε := ε_sign)) u₀ (Set.mem_univ u₀)
      have hnhds : 𝓝[Set.uIcc t₀.1 t.1] u₀ ≤ 𝓝[Set.univ] u₀ :=
        nhdsWithin_mono _ (Set.subset_univ _)
      filter_upwards [hnhds h1] with u hu
      have ha1 : s₁ - ε_sign * t₀.1 + ε_sign * u = s₁ + ε_sign * (u - t₀.1) := by ring
      have ha2 : s₁ - ε_sign * t₀.1 + ε_sign * u₀ = s₁ + ε_sign * (u₀ - t₀.1) := by ring
      rw [ha1, ha2, ← hdir] at hu
      exact hu
    have heq0 : e.symm (a + t₀.1 • dirVec σ.angle) = C.toFun (s₁ + ε_sign * (t₀.1 - t₀.1), y₁) := by
      rw [ha_eq, sub_self, zero_smul, add_zero, mul_zero, add_zero, e.left_inv hz_src]
    have hconn_uIcc : IsConnected (Set.uIcc t₀.1 t.1) :=
      ⟨⟨t₀.1, Set.left_mem_uIcc⟩, isPreconnected_Icc⟩
    have heq_on := InfiniteTranslationSurface.eqOn_of_isStraightInDirection hconn_uIcc
      hline hleaf Set.left_mem_uIcc heq0
    have hpt_eq := heq_on Set.right_mem_uIcc
    dsimp only at hpt_eq
    refine ⟨C.toFun (s₁ + ε_sign * (t.1 - t₀.1), y₁), ?_,
      (InfFlatCylinder.mem_openImage_iff C).mpr ⟨_, y₁, hy₁, rfl⟩⟩
    rw [← hpt_eq, ha_eq]
    have hmem_ball : e (C.toFun (s₁, y₁)) + (t.1 - t₀.1) • dirVec σ.angle ∈
        Metric.ball (e (σ.toFun t.1)) ε := by
      rw [Metric.mem_ball, ht_loc.2, dist_eq_norm]
      have hsub_eq : e (C.toFun (s₁, y₁)) + (t.1 - t₀.1) • dirVec σ.angle -
          (e p₀ + (t.1 - t₀.1) • dirVec σ.angle) = e (C.toFun (s₁, y₁)) - e p₀ := by abel
      rw [hsub_eq, ← dist_eq_norm]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_left _ _)
    exact (hε_sub hmem_ball).2
  have hconn : ConnectedSpace (Set.Ioo 0 σ.length) :=
    Subtype.connectedSpace (isConnected_Ioo σ.length_pos)
  rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hS_empty | hS_univ
  · rw [Set.disjoint_left]
    intro p hp hmem
    obtain ⟨t, ht, rfl⟩ := (mem_image_iff σ).mp hp
    have : (⟨t, ht⟩ : Set.Ioo 0 σ.length) ∈ S := hmem
    rw [hS_empty] at this
    exact this
  · exfalso
    obtain ⟨t, ht, hnot⟩ := hex
    have : (⟨t, ht⟩ : Set.Ioo 0 σ.length) ∈ S := hS_univ ▸ Set.mem_univ _
    exact hnot this

end SaddleConnection

/-! ### 4. Finite-Area Moduli Divergence from Rigid Spines -/

namespace InfCylinderDecomposition

/-- **Finite-area moduli divergence**: on a finite-area infinite-type translation surface `X`, if a
sequence of distinct cylinders `u : ℕ → D.Index` in a cylinder decomposition `D` all have
circumference bounded below by `L > 0`, then their widths tend to `0`, their inverse moduli
`invModulus = c / w` tend to `+∞`, and their conformal moduli `modulus = w / c` tend to `0`. -/
theorem tendsto_invModulus_atTop_of_finiteArea_and_circumference_ge
    {X : InfiniteTranslationSurface.{u}} (hfin : X.HasFiniteArea) {θ : ℝ}
    (D : InfCylinderDecomposition.{u, v} X θ) {u : ℕ → D.Index} (hu_inj : Function.Injective u)
    {L : ℝ} (hL : 0 < L) (hcirc : ∀ n, L ≤ (D.cyl (u n)).circumference) :
    Tendsto (fun n ↦ (D.cyl (u n)).width) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (D.cyl (u n)).invModulus) atTop atTop ∧
    Tendsto (fun n ↦ (D.cyl (u n)).modulus) atTop (𝓝 0) := by
  have hdisj : Pairwise fun a b ↦ Disjoint (D.cyl (u a)).openImage (D.cyl (u b)).openImage :=
    fun a b hab ↦ D.pairwise_disjoint (hu_inj.ne hab)
  have hmeas : ∀ n, MeasurableSet (D.cyl (u n)).openImage :=
    fun n ↦ (D.cyl (u n)).measurableSet_openImage
  have htsum_le : ∑' n : ℕ, ENNReal.ofReal (D.cyl (u n)).area ≤ X.totalArea := by
    have heq : ∑' n : ℕ, ENNReal.ofReal (D.cyl (u n)).area =
        X.areaMeasure (⋃ n : ℕ, (D.cyl (u n)).openImage) := by
      rw [MeasureTheory.measure_iUnion hdisj hmeas]
      congr 1; ext n
      exact (D.cyl (u n)).areaMeasure_openImage.symm
    rw [heq, InfiniteTranslationSurface.totalArea_def]; exact measure_mono (Set.subset_univ _)
  have hsummable : Summable (fun n : ℕ ↦ (D.cyl (u n)).area) := by
    let fNN : ℕ → NNReal := fun n ↦ ⟨(D.cyl (u n)).area, (D.cyl (u n)).area_pos.le⟩
    have hcoe : ∑' n : ℕ, (fNN n : ENNReal) ≠ ⊤ := by
      have heq_f : (fun n : ℕ ↦ (fNN n : ENNReal)) =
          fun n : ℕ ↦ ENNReal.ofReal (D.cyl (u n)).area := by
        ext n; exact (ENNReal.ofReal_eq_coe_nnreal (D.cyl (u n)).area_pos.le).symm
      rw [heq_f]
      have hfin_ne : X.totalArea ≠ ⊤ :=
        ((InfiniteTranslationSurface.hasFiniteArea_iff X).mp hfin).ne
      exact ne_top_of_le_ne_top hfin_ne htsum_le
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe)
  have harea_zero : Tendsto (fun n ↦ (D.cyl (u n)).area) atTop (𝓝 0) :=
    hsummable.tendsto_atTop_zero
  have hwidth_zero : Tendsto (fun n ↦ (D.cyl (u n)).width) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (D.cyl (u n)).width_pos.le) (fun n ↦ ?_)
      (by simpa [zero_div] using harea_zero.div_const L)
    rw [InfFlatCylinder.area_def]
    have hmul : L * (D.cyl (u n)).width ≤ (D.cyl (u n)).circumference * (D.cyl (u n)).width :=
      mul_le_mul_of_nonneg_right (hcirc n) (D.cyl (u n)).width_pos.le
    exact (le_div_iff₀ hL).mpr (by linarith)
  have hinvMod_atTop : Tendsto (fun n ↦ (D.cyl (u n)).invModulus) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    by_cases hM : M ≤ 0
    · exact ⟨0, fun n _ ↦ hM.trans (D.cyl (u n)).invModulus_pos.le⟩
    · push Not at hM
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hwidth_zero) (L / M) (div_pos hL hM)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hw_lt : (D.cyl (u n)).width < L / M := by
        have hdist := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_pos (D.cyl (u n)).width_pos] at hdist
      rw [InfFlatCylinder.invModulus_def, le_div_iff₀ (D.cyl (u n)).width_pos]
      have hMw : M * (D.cyl (u n)).width < L := (lt_div_iff₀' hM).mp hw_lt
      linarith [hcirc n]
  have hmod_zero : Tendsto (fun n ↦ (D.cyl (u n)).modulus) atTop (𝓝 0) := by
    have hmod_eq : (fun n ↦ (D.cyl (u n)).modulus) = fun n ↦ ((D.cyl (u n)).invModulus)⁻¹ := by
      ext n
      rw [InfFlatCylinder.invModulus_eq_inv_modulus, inv_inv]
    rw [hmod_eq]
    exact tendsto_inv_atTop_zero.comp hinvMod_atTop
  exact ⟨hwidth_zero, hinvMod_atTop, hmod_zero⟩

/-- **Rigid-spine moduli divergence**: on a finite-area infinite-type translation surface `X`, any
cylinder decomposition `D` admitting a rigid spine `σ` automatically contains an injective sequence
of distinct cylinders `u : ℕ → D.Index` whose widths tend to `0`, whose inverse moduli
`invModulus = c / w` tend to `+∞`, and whose conformal moduli `modulus = w / c` tend to `0`. -/
theorem exists_injective_tendsto_invModulus_atTop_of_isRigidSpine
    {X : InfiniteTranslationSurface.{u}} (hfin : X.HasFiniteArea) {θ : ℝ}
    (D : InfCylinderDecomposition.{u, v} X θ) {σ : SaddleConnection X}
    (hspine : IsRigidSpine D σ) :
    ∃ u : ℕ → D.Index, Function.Injective u ∧
      Tendsto (fun n ↦ (D.cyl (u n)).width) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (D.cyl (u n)).invModulus) atTop atTop ∧
      Tendsto (fun n ↦ (D.cyl (u n)).modulus) atTop (𝓝 0) := by
  classical
  let p₀ : X.Carrier := σ.toFun (σ.length / 2)
  have hp₀_img : p₀ ∈ σ.image :=
    (SaddleConnection.mem_image_iff σ).mpr
      ⟨σ.length / 2, ⟨half_pos σ.length_pos, half_lt_self σ.length_pos⟩, rfl⟩
  have hp₀_not_cyl : ∀ i : D.Index, p₀ ∉ (D.cyl i).closedSet := fun i hi ↦ by
    have hdisj := ((isRigidSpine_iff D σ).mp hspine).2
    rw [InfCylinderDecomposition.unionClosed_def] at hdisj
    exact Set.disjoint_left.mp hdisj hp₀_img (Set.mem_iUnion.mpr ⟨i, hi⟩)
  set e := chartAt (Fin 2 → ℝ) p₀
  have he_atlas : e ∈ ChartedSpace.atlas (H := Fin 2 → ℝ) (M := X.Carrier) := chart_mem_atlas _ p₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e p₀)
    (e.map_source (mem_chart_source _ p₀))
  let W : Set X.Carrier := e.source ∩ e ⁻¹' Metric.ball (e p₀) (r / 2)
  have hW_open : IsOpen W :=
    e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hp₀_W : p₀ ∈ W := ⟨mem_chart_source _ p₀, Metric.mem_ball_self (half_pos hr_pos)⟩
  have hex_next : ∀ (S : Finset D.Index), ∃ i : D.Index,
      i ∉ S ∧ (W ∩ (D.cyl i).openImage).Nonempty := by
    intro S
    let F : Set X.Carrier := ⋃ j ∈ S, (D.cyl j).closedSet
    have hF_closed : IsClosed F :=
      S.finite_toSet.isClosed_biUnion fun j _ ↦ (D.cyl j).isClosed_closedSet
    have hp₀_not_F : p₀ ∉ F := by
      simp only [F, Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact fun j _ ↦ hp₀_not_cyl j
    have hU_open : IsOpen (W \ F) := hW_open.sdiff hF_closed
    have hp₀_U : p₀ ∈ W \ F := ⟨hp₀_W, hp₀_not_F⟩
    have hdense : p₀ ∈ closure D.unionOpen := D.dense_unionOpen ▸ Set.mem_univ p₀
    obtain ⟨z, ⟨hz_W, hz_not_F⟩, hz_open⟩ := mem_closure_iff.mp hdense _ hU_open hp₀_U
    rw [InfCylinderDecomposition.unionOpen_def] at hz_open
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz_open
    refine ⟨i, ?_, z, hz_W, hi⟩
    intro hiS
    apply hz_not_F
    exact Set.mem_biUnion hiS ((InfFlatCylinder.closedSet_def _).symm ▸ subset_closure hi)
  let nextIdx : Finset D.Index → D.Index := fun S ↦ Classical.choose (hex_next S)
  have hnext_not : ∀ S, nextIdx S ∉ S := fun S ↦ (Classical.choose_spec (hex_next S)).1
  have hnext_W : ∀ S, (W ∩ (D.cyl (nextIdx S)).openImage).Nonempty :=
    fun S ↦ (Classical.choose_spec (hex_next S)).2
  let build : ∀ n : ℕ, Fin n → D.Index := Nat.rec Fin.elim0 fun m f ↦
    Fin.snoc (α := fun _ ↦ D.Index) f (nextIdx (Finset.univ.image f))
  have hbuild_step : ∀ m k (h : k < m), build (m + 1) ⟨k, Nat.lt_succ_of_lt h⟩ = build m ⟨k, h⟩ :=
    fun m k h ↦ by
      change Fin.snoc (α := fun _ ↦ D.Index) (build m)
        (nextIdx (Finset.univ.image (build m))) (Fin.castSucc ⟨k, h⟩) = _
      exact Fin.snoc_castSucc (α := fun _ ↦ D.Index) _ _ _
  have hbuild_last : ∀ m, build (m + 1) (Fin.last m) = nextIdx (Finset.univ.image (build m)) :=
    fun m ↦ Fin.snoc_last (α := fun _ ↦ D.Index) _ _
  let u : ℕ → D.Index := fun n ↦ build (n + 1) (Fin.last n)
  have hu_eq : ∀ m k (h : k < m), build m ⟨k, h⟩ = u k := by
    intro m
    induction m with
    | zero => intro k h; omega
    | succ m ih =>
      intro k h
      by_cases hk : k = m
      · subst hk; rfl
      · have hlt : k < m := by omega
        exact (hbuild_step m k hlt).trans (ih k hlt)
  have hu_inj : Function.Injective u := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : u a ∈ Finset.univ.image (build b) :=
        Finset.mem_image.mpr ⟨⟨a, hlt⟩, Finset.mem_univ _, hu_eq b a hlt⟩
      have hnot : u b ∉ Finset.univ.image (build b) := by
        simpa only [u, hbuild_last] using hnext_not (Finset.univ.image (build b))
      exact hnot (hab ▸ hmem)
    · have hmem : u b ∈ Finset.univ.image (build a) :=
        Finset.mem_image.mpr ⟨⟨b, hgt⟩, Finset.mem_univ _, hu_eq a b hgt⟩
      have hnot : u a ∉ Finset.univ.image (build a) := by
        simpa only [u, hbuild_last] using hnext_not (Finset.univ.image (build a))
      exact hnot (hab.symm ▸ hmem)
  have hcirc : ∀ n, r / 2 ≤ (D.cyl (u n)).circumference := fun n ↦ by
    have hW_n : (W ∩ (D.cyl (u n)).openImage).Nonempty := by
      simpa only [u, hbuild_last] using hnext_W (Finset.univ.image (build n))
    obtain ⟨z, ⟨hz_src, hz_ball⟩, hz_cyl⟩ := hW_n
    exact InfFlatCylinder.circumference_ge_of_chart_inter he_atlas hr_pos hr_sub hz_cyl hz_src
      hz_ball
  exact ⟨u, hu_inj,
    D.tendsto_invModulus_atTop_of_finiteArea_and_circumference_ge hfin hu_inj (half_pos hr_pos)
      hcirc⟩

end InfCylinderDecomposition

end PaperLib.Dynamics.Teichmuller.InfiniteSurface
