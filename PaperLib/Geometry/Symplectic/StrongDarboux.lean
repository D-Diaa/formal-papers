module

public import TauCeti.Analysis.Normed.Module.Alternating.Curry
public import TauCeti.Geometry.Symplectic.Manifold.Flat

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.Moser
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.SmoothParameter
import TauCeti.Dynamics.Flow.TimeDependent
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Weinstein's Strong Darboux Theorem on Banach Manifolds

On an infinite-dimensional Banach manifold `M` modeled on a real Banach space `E`, algebraic
pointwise nondegeneracy of a closed smooth two-form `ω` (injectivity of its flat map
`ω♭_x : T_x M → (T_x M)*`) does not suffice for the existence of local Darboux coordinates, as
shown by Marsden's weak-symplectic counterexamples. By **Weinstein's strong Darboux theorem**
(Alan Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in Mathematics
6 (1971), 329–346, §2), when `ω` is **strongly nondegenerate** at an interior point `x₀`—meaning
that `ω♭_{x₀} : T_{x₀} M → (T_{x₀} M)*` is a toplinear isomorphism (`IsInvertible`)—Moser's
homotopy method extends under standard Lean axioms, without smooth bump functions or local
compactness, to produce a smooth partial diffeomorphism `chart : M → E` centered at `x₀`
(`chart x₀ = 0`) on whose domain `ω` pulls back from the constant model two-form `ω_{x₀}`.

The proof proceeds in three Banach-analytic and geometric stages:
1. **Local smooth time-dependent flow near a rest point on a Banach space**
   (`SymplecticGeometry.exists_localFlow_restPoint_banach`):
   Rather than cutting off a locally smooth vector field `X : ℝ → E → E` with a finite-dimensional
   smooth bump function, we bound `‖DX‖` on a convex tube `[-δ, 1 + δ] × closedBall x₀ ε` around
   the compact rest-point trajectory `[0, 1] × {x₀}` and retract `ℝ × E` onto that tube via
   `Set.projIcc` and `TauCeti.centeredRadialRetraction`. The retracted field is globally Lipschitz
   and agrees with `X` on the open tube `(-δ, 1 + δ) × ball x₀ ε`. Applying the Banach-space
   implicit-function Picard solver `ODE.exists_contDiffOn_picard_solution` and propagating
   open-set `C^∞` regularity along the connected time interval via the flow composition law yields
   a `C^∞` partial diffeomorphism at time `1` together with the ODE and spatial variational
   equation near `x₀`.
2. **Flat Banach Moser lemma and flat strong Darboux theorem**
   (`SymplecticGeometry.exists_partialDiffeomorph_moser_banach`,
   `SymplecticGeometry.exists_partialDiffeomorph_strongDarboux_banach`):
   Using openness of invertible bounded linear operators (`TauCeti.exists_contDiffOn_moserField`),
   the straight-line interpolation `ω_t = (1 - t) ω₀ + t ω₁` between closed two-forms agreeing
   with a strongly nondegenerate form at `x₀` admits a unique local `C^∞` Moser vector field
   solving `ι_{X_t} ω_t = -α` and vanishing at `x₀`. Integrating `X_t` via
   `SymplecticGeometry.exists_localFlow_restPoint_banach` and applying Moser's identity gives a
   local `C^∞` diffeomorphism pulling `ω₁` back to `ω₀`; combining with the Banach-space Poincaré
   homotopy primitive (`StarConvex.exists_contDiffOn_forall_extDeriv_eq`) and
   inverting/translating gives centered flat Darboux coordinates.
3. **Weinstein's strong Darboux chart on Banach manifolds**
   (`TauCeti.SmoothTwoForm.exists_strongDarbouxChart_of_isInteriorPoint`,
   `TauCeti.SmoothTwoForm.exists_strongDarbouxChart`):
   Reading `form` in the preferred extended chart at an interior point `x₀` (automatic on a
   boundaryless Banach manifold) and composing `TauCeti.extChartPartialDiffeomorph` with the flat
   Banach Darboux partial diffeomorphism yields a centered `C^∞` chart pulling `form` at `x₀` back
   to `form`.

## Main declarations

* `SymplecticGeometry.exists_localFlow_restPoint_banach`: local `C^∞` flow and time-one partial
  diffeomorphism with spatial variational equation near a rest point of a time-dependent vector
  field on a Banach space.
* `SymplecticGeometry.exists_partialDiffeomorph_moser_banach`: local Moser deformation lemma for
  closed `C^∞` two-forms on a Banach space around a strongly nondegenerate point.
* `SymplecticGeometry.exists_partialDiffeomorph_strongDarboux_banach`: centered flat strong
  Darboux theorem for closed `C^∞` two-forms on an open subset of a Banach space.
* `TauCeti.SmoothTwoForm.exists_strongDarbouxChart_of_isInteriorPoint`: Weinstein's strong Darboux
  theorem around an interior point of a smooth Banach manifold (possibly with boundary).
* `TauCeti.SmoothTwoForm.exists_strongDarbouxChart`: Weinstein's strong Darboux theorem around
  every point of a boundaryless smooth Banach manifold.
-/

public section

noncomputable section

open Set Filter Topology Metric TauCeti
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

/-! ### Smooth dependence and propagation for retracted Banach ODEs -/

section GlobalSolutionOpen

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem eq_globalSolution_of_smul (v : F → F) {K : ℝ≥0}
    (hv : LipschitzWith K v) (x : F) (ε : ℝ) {u : ℝ → F} (hu₀ : u 0 = x)
    (hu : ContinuousOn u (Icc 0 1))
    (hu' : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt u (ε • v (u s)) (Ici s) s) :
    u 1 = ODE.globalSolution v hv x ε := by
  have hflow : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ ODE.globalSolution v hv x (ε * r))
      (ε • v (ODE.globalSolution v hv x (ε * s))) s := fun s ↦ by
    simpa [Function.comp_def, mul_comm] using
      (ODE.hasDerivAt_globalSolution v hv x (ε * s)).scomp s ((hasDerivAt_id s).const_mul ε)
  have heq := ODE_solution_unique (v := fun _ z ↦ ε • v z) (K := ‖ε‖₊ * K)
    (a := 0) (b := 1) (f := u) (g := fun r ↦ ODE.globalSolution v hv x (ε * r))
    (fun _ ↦ (lipschitzWith_smul ε).comp hv) hu hu'
    (((ODE.continuous_globalSolution_apply v hv x).comp
      (continuous_const.mul continuous_id)).continuousOn)
    (fun s _ ↦ (hflow s).hasDerivWithinAt)
    (by simp [hu₀])
  simpa using heq (right_mem_Icc.2 zero_le_one)

/-- Near `(b, 0)` with `b` in an open `C^∞` domain `O` of a globally Lipschitz vector field `v`,
the autonomous global solution is `C^∞` on a single open neighborhood in `F × ℝ`. -/
private theorem exists_isOpen_contDiffOn_globalSolution_zero {v : F → F} {K : ℝ≥0}
    (hv : LipschitzWith K v) {O : Set F} (hO : IsOpen O) (hvs : ContDiffOn ℝ ∞ v O)
    {b : F} (hb : b ∈ O) :
    ∃ W : Set (F × ℝ), IsOpen W ∧ (b, 0) ∈ W ∧
      ContDiffOn ℝ ∞ (fun p : F × ℝ ↦ ODE.globalSolution v hv p.1 p.2) W := by
  have htop : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) = ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  let S : Set ((F × ℝ) × F) := (fun q ↦ q.1.1 + q.2) ⁻¹' O
  have hS : IsOpen S := hO.preimage (by fun_prop)
  have hbase : ((b, (0 : ℝ)), (0 : F)) ∈ S := by simpa [S] using hb
  have hf : ContDiffOn ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1)
      (fun q : (F × ℝ) × F ↦ q.1.2 • v (q.1.1 + q.2)) S := by
    rw [htop]
    exact contDiff_fst.snd.contDiffOn.smul
      (hvs.comp (contDiff_fst.fst.add contDiff_snd).contDiffOn fun _ hq ↦ hq)
  have hzero : ∀ᶠ y in 𝓝 (0 : F),
      (fun q : (F × ℝ) × F ↦ q.1.2 • v (q.1.1 + q.2)) ((b, (0 : ℝ)), y) = 0 :=
    .of_forall fun _ ↦ zero_smul ℝ _
  obtain ⟨γ, W, hW, hbW, hγW, -, hprop⟩ :=
    ODE.exists_contDiffOn_picard_solution (n := (⊤ : ℕ∞))
      (fun q : (F × ℝ) × F ↦ q.1.2 • v (q.1.1 + q.2)) (b, (0 : ℝ)) (0 : F)
      hS hbase hf hzero
  rw [htop] at hγW
  have hsmooth : ContDiffOn ℝ ∞ (fun p : F × ℝ ↦ p.1 + γ p ⟨1, by norm_num⟩) W := by
    have heval := ((ContinuousMap.evalCLM (R := ℝ)
      (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)).contDiff (n := ∞)).comp_contDiffOn hγW
    exact contDiffOn_fst.add (by simpa [Function.comp_def] using heval)
  refine ⟨W, hW, hbW, hsmooth.congr fun p hpW ↦ ?_⟩
  obtain ⟨hpicard, -, hright⟩ := (hprop p hpW).2
  have hγ0 : γ p ⟨0, by norm_num⟩ = 0 := by simpa using hpicard ⟨0, by norm_num⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ p.1 + γ p (projIcc 0 1 zero_le_one s)) (Icc 0 1) :=
    Continuous.continuousOn (by fun_prop)
  have hderiv : ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun r : ℝ ↦ p.1 + γ p (projIcc 0 1 zero_le_one r))
        (p.2 • v (p.1 + γ p (projIcc 0 1 zero_le_one s))) (Ici s) s :=
    fun s hs ↦ (hright s hs).const_add p.1
  have heq := eq_globalSolution_of_smul v hv p.1 p.2
    (u := fun s : ℝ ↦ p.1 + γ p (projIcc 0 1 zero_le_one s))
    (by simpa [projIcc_left] using congrArg (fun w : F ↦ p.1 + w) hγ0) hcont hderiv
  simpa [projIcc_right] using heq.symm

/-- Flow composition propagates open-neighborhood `C^∞` regularity of `ODE.globalSolution` from
`(a, s)` and `(ODE.globalSolution v hv a s, t - s)` to `(a, t)`. -/
private theorem exists_isOpen_contDiffOn_globalSolution_add {v : F → F} {K : ℝ≥0}
    (hv : LipschitzWith K v) {a : F} {s t : ℝ} {V₁ V₂ : Set (F × ℝ)}
    (hV₁ : IsOpen V₁) (ha₁ : (a, s) ∈ V₁)
    (hG₁ : ContDiffOn ℝ ∞ (fun p : F × ℝ ↦ ODE.globalSolution v hv p.1 p.2) V₁)
    (hV₂ : IsOpen V₂) (ha₂ : (ODE.globalSolution v hv a s, t - s) ∈ V₂)
    (hG₂ : ContDiffOn ℝ ∞ (fun p : F × ℝ ↦ ODE.globalSolution v hv p.1 p.2) V₂) :
    ∃ V : Set (F × ℝ), IsOpen V ∧ (a, t) ∈ V ∧
      ContDiffOn ℝ ∞ (fun p : F × ℝ ↦ ODE.globalSolution v hv p.1 p.2) V := by
  let U₁ : Set (F × ℝ) := (fun p : F × ℝ ↦ (p.1, s)) ⁻¹' V₁
  have hU₁ : IsOpen U₁ := hV₁.preimage (continuous_fst.prodMk continuous_const)
  let Φ : F × ℝ → F × ℝ := fun p ↦ (ODE.globalSolution v hv p.1 s, p.2 - s)
  have hΦ : ContDiffOn ℝ ∞ Φ U₁ :=
    (hG₁.comp (contDiffOn_fst.prodMk contDiffOn_const) fun _ hp ↦ hp).prodMk
      (contDiffOn_snd.sub contDiffOn_const)
  let V : Set (F × ℝ) := U₁ ∩ Φ ⁻¹' V₂
  have hV : IsOpen V := hΦ.continuousOn.isOpen_inter_preimage hU₁ hV₂
  have hat : (a, t) ∈ V := ⟨ha₁, ha₂⟩
  have hcomp : ContDiffOn ℝ ∞ (fun p : F × ℝ ↦ ODE.globalSolution v hv (Φ p).1 (Φ p).2) V :=
    hG₂.comp (hΦ.mono inter_subset_left) inter_subset_right
  refine ⟨V, hV, hat, hcomp.congr fun p _ ↦ ?_⟩
  dsimp only [Φ]
  rw [← ODE.globalSolution_add]
  congr 1
  ring

/-- Along any open interval `Ioo α β` containing `0` on which the trajectory of `a` stays inside
an open `C^∞` domain `O` of `v`, `ODE.globalSolution v hv` is `C^∞` on an open neighborhood of
`(a, t)` for every `t ∈ Ioo α β`. -/
private theorem exists_isOpen_contDiffOn_globalSolution_of_mem_Ioo {v : F → F} {K : ℝ≥0}
    (hv : LipschitzWith K v) {O : Set F} (hO : IsOpen O) (hvs : ContDiffOn ℝ ∞ v O)
    {a : F} {α β : ℝ} (h0 : (0 : ℝ) ∈ Ioo α β)
    (horb : ∀ s ∈ Ioo α β, ODE.globalSolution v hv a s ∈ O) {t : ℝ} (ht : t ∈ Ioo α β) :
    ∃ V : Set (F × ℝ), IsOpen V ∧ (a, t) ∈ V ∧
      ContDiffOn ℝ ∞ (fun p : F × ℝ ↦ ODE.globalSolution v hv p.1 p.2) V := by
  let S : Set ℝ := {s ∈ Ioo α β | ∃ V : Set (F × ℝ), IsOpen V ∧ (a, s) ∈ V ∧
    ContDiffOn ℝ ∞ (fun p : F × ℝ ↦ ODE.globalSolution v hv p.1 p.2) V}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨h0, ?_⟩
    have haO : a ∈ O := by simpa using horb 0 h0
    exact exists_isOpen_contDiffOn_globalSolution_zero hv hO hvs haO
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨hsJ, V₁, hV₁, ha₁, hG₁⟩
    obtain ⟨W, hW, hbW, hGW⟩ :=
      exists_isOpen_contDiffOn_globalSolution_zero hv hO hvs (horb s hsJ)
    have hcont : ContinuousAt (fun u : ℝ ↦ (ODE.globalSolution v hv a s, u - s)) s :=
      continuousAt_const.prodMk (continuousAt_id.sub continuousAt_const)
    have hevW : ∀ᶠ u in 𝓝 s, (ODE.globalSolution v hv a s, u - s) ∈ W :=
      hcont.preimage_mem_nhds (hW.mem_nhds (by simpa using hbW))
    filter_upwards [isOpen_Ioo.mem_nhds hsJ, hevW] with u huJ huW
    exact ⟨huJ, exists_isOpen_contDiffOn_globalSolution_add hv hV₁ ha₁ hG₁ hW huW hGW⟩
  have hS_rel_closed : Ioo α β ∩ closure S ⊆ S := by
    rintro s ⟨hsJ, hs_cl⟩
    obtain ⟨W, hW, hbW, hGW⟩ :=
      exists_isOpen_contDiffOn_globalSolution_zero hv hO hvs (horb s hsJ)
    have hcont : ContinuousAt (fun u : ℝ ↦ (ODE.globalSolution v hv a u, s - u)) s :=
      (ODE.continuous_globalSolution_apply v hv a).continuousAt.prodMk
        (continuousAt_const.sub continuousAt_id)
    have hevW : {u : ℝ | (ODE.globalSolution v hv a u, s - u) ∈ W} ∈ 𝓝 s :=
      hcont.preimage_mem_nhds (hW.mem_nhds (by simpa using hbW))
    obtain ⟨u, huW, -, V₁, hV₁, hau₁, hG₁⟩ := mem_closure_iff_nhds.1 hs_cl _ hevW
    exact ⟨hsJ, exists_isOpen_contDiffOn_globalSolution_add hv hV₁ hau₁ hG₁ hW huW hGW⟩
  by_contra hnot
  have ht_compl : t ∈ (closure S)ᶜ := fun hcl ↦ hnot (hS_rel_closed ⟨ht, hcl⟩).2
  have hcov : Ioo α β ⊆ S ∪ (closure S)ᶜ := fun u hu ↦ by
    by_cases hcl : u ∈ closure S
    · exact Or.inl (hS_rel_closed ⟨hu, hcl⟩)
    · exact Or.inr hcl
  obtain ⟨u, -, huS, hu_ncl⟩ := isPreconnected_Ioo S (closure S)ᶜ hS_open
    isClosed_closure.isOpen_compl hcov ⟨0, h0, h0S⟩ ⟨t, ht, ht_compl⟩
  exact hu_ncl (subset_closure huS)

end GlobalSolutionOpen

/-! ### Local flow near a rest point on a Banach space -/

section RestPointFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Retracting `ℝ × E` onto a small convex cylinder `Icc (-δ) (1 + δ) ×ˢ closedBall x₀ ε` inside
`T ×ˢ U` turns a locally `C^∞` time-dependent vector field `X` into a field `Y` whose autonomous
suspension is globally Lipschitz, agreeing with `X` on `Ioo (-δ) (1 + δ) ×ˢ ball x₀ ε` and
preserving rest points in `closedBall x₀ ε`. -/
private theorem exists_lipschitzWith_retracted_timeDependentField
    {X : ℝ → E → E} {T : Set ℝ} {U : Set E} {x₀ : E}
    (hT : IsOpen T) (hU : IsOpen U) (hTI : Icc 0 1 ⊆ T) (hx₀ : x₀ ∈ U)
    (hX : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ X p.1 p.2) (T ×ˢ U)) :
    ∃ (δ ε : ℝ) (K : ℝ≥0) (Y : ℝ → E → E),
      0 < δ ∧ 0 < ε ∧ LipschitzWith K (timeDependentSuspension Y) ∧
      Icc (-δ) (1 + δ) ×ˢ closedBall x₀ ε ⊆ T ×ˢ U ∧
      (∀ q ∈ Ioo (-δ) (1 + δ) ×ˢ ball x₀ ε, Y q.1 q.2 = X q.1 q.2) ∧
      ∀ y ∈ closedBall x₀ ε, (∀ t ∈ T, X t y = 0) → ∀ t, Y t y = 0 := by
  let X_u : ℝ × E → E := fun p ↦ X p.1 p.2
  have hTU : IsOpen (T ×ˢ U) := hT.prod hU
  have hD_cont : ContinuousOn (fun p ↦ ‖fderiv ℝ X_u p‖) (T ×ˢ U) :=
    (hX.continuousOn_fderiv_of_isOpen hTU (by simp)).norm
  have hK₀_compact : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({x₀} : Set E)) :=
    isCompact_Icc.prod isCompact_singleton
  have hK₀_sub : Icc (0 : ℝ) 1 ×ˢ ({x₀} : Set E) ⊆ T ×ˢ U :=
    Set.prod_mono hTI (singleton_subset_iff.2 hx₀)
  obtain ⟨M, hM⟩ := (hK₀_compact.image_of_continuousOn (hD_cont.mono hK₀_sub)).bddAbove
  let B : ℝ := max 0 M + 1
  have hB_pos : 0 ≤ B := by positivity
  let N_bound : Set (ℝ × E) := (T ×ˢ U) ∩ (fun p ↦ ‖fderiv ℝ X_u p‖) ⁻¹' Iio B
  have hN_open : IsOpen N_bound := hD_cont.isOpen_inter_preimage hTU isOpen_Iio
  have hK₀_N : Icc (0 : ℝ) 1 ×ˢ ({x₀} : Set E) ⊆ N_bound := fun p hp ↦ by
    refine ⟨hK₀_sub hp, ?_⟩
    change ‖fderiv ℝ X_u p‖ < B
    have hpM : ‖fderiv ℝ X_u p‖ ≤ M := hM ⟨p, hp, rfl⟩
    have hle : M ≤ max 0 M := le_max_right 0 M
    linarith
  obtain ⟨T₁, U₁, hT₁, hU₁, hIT₁, hxU₁, hT₁U₁⟩ :=
    generalized_tube_lemma isCompact_Icc (isCompact_singleton (x := x₀)) hN_open hK₀_N
  obtain ⟨δ₀, hδ₀, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hT₁ hIT₁
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hδ_eq : δ = δ₀ / 2 := rfl
  have hIcc_T₁ : Icc (-δ) (1 + δ) ⊆ T₁ := by
    intro t ht
    apply hthick
    rw [mem_thickening_iff]
    refine ⟨(projIcc 0 1 zero_le_one t : ℝ), (projIcc 0 1 zero_le_one t).2, ?_⟩
    rw [Real.dist_eq, coe_projIcc]
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · rw [min_eq_right (by linarith), max_eq_left ht0.le, sub_zero, abs_of_neg ht0]
      linarith [ht.1, hδ_eq]
    · simp [hδ₀]
    · rcases le_or_gt t 1 with ht1 | ht1
      · rw [min_eq_right ht1, max_eq_right ht0.le, sub_self, abs_zero]
        exact hδ₀
      · rw [min_eq_left ht1.le, max_eq_right zero_le_one, abs_of_pos (sub_pos.2 ht1)]
        linarith [ht.2, hδ_eq]
  obtain ⟨ε, hε, hεU₁⟩ := nhds_basis_closedBall.mem_iff.1 (hU₁.mem_nhds (hxU₁ rfl))
  let C_box : Set (ℝ × E) := Icc (-δ) (1 + δ) ×ˢ closedBall x₀ ε
  have hC_N : C_box ⊆ N_bound := (Set.prod_mono hIcc_T₁ hεU₁).trans hT₁U₁
  have hC_TU : C_box ⊆ T ×ˢ U := fun p hp ↦ (hC_N hp).1
  have hC_conv : Convex ℝ C_box := (convex_Icc (-δ) (1 + δ)).prod (convex_closedBall x₀ ε)
  let K_box : ℝ≥0 := ⟨B, hB_pos⟩
  have hX_lip : LipschitzOnWith K_box X_u C_box := by
    refine hC_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun p hp ↦ (hX.differentiableOn (by simp)).differentiableAt (hTU.mem_nhds (hC_TU hp)))
      fun p hp ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact le_of_lt (hC_N hp).2
  have hδ_le : -δ ≤ 1 + δ := by linarith
  let R : ℝ × E → ℝ × E :=
    fun p ↦ ((projIcc (-δ) (1 + δ) hδ_le p.1 : ℝ), centeredRadialRetraction x₀ ε p.2)
  have hproj_lip : LipschitzWith 1 (fun t : ℝ ↦ (projIcc (-δ) (1 + δ) hδ_le t : ℝ)) := by
    simpa [coe_projIcc] using
      (LipschitzWith.const (-δ)).max ((LipschitzWith.const (1 + δ)).min LipschitzWith.id)
  have hR_lip : LipschitzWith 2 R := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Prod.dist_eq, NNReal.coe_ofNat]
    refine max_le ?_ ?_
    · have h1 := hproj_lip.dist_le_mul p.1 q.1
      have hfst : dist p.1 q.1 ≤ dist p q := le_max_left _ _
      simp only [NNReal.coe_one, one_mul] at h1
      linarith [dist_nonneg (x := p) (y := q)]
    · have h2 := (lipschitzWith_centeredRadialRetraction (x₀ := x₀) hε.le).dist_le_mul p.2 q.2
      have hsnd : dist p.2 q.2 ≤ dist p q := le_max_right _ _
      simp only [NNReal.coe_ofNat] at h2
      linarith
  have hR_mem (p : ℝ × E) : R p ∈ C_box :=
    ⟨(projIcc (-δ) (1 + δ) hδ_le p.1).2, centeredRadialRetraction_mem_closedBall hε.le p.2⟩
  let Y : ℝ → E → E := fun t x ↦ X_u (R (t, x))
  have hY_lip : LipschitzWith (K_box * 2) (fun p : ℝ × E ↦ Y p.1 p.2) :=
    lipschitzOnWith_univ.1 <| hX_lip.comp (lipschitzOnWith_univ.2 hR_lip) fun p _ ↦ hR_mem p
  have hS : LipschitzWith (max 0 (K_box * 2)) (timeDependentSuspension Y) := by
    convert (LipschitzWith.const (1 : ℝ)).prodMk hY_lip using 1
    funext ⟨t, x⟩
    exact timeDependentSuspension_apply Y t x
  refine ⟨δ, ε, max 0 (K_box * 2), Y, hδ, hε, hS, hC_TU, fun q hq ↦ ?_, fun y hy hXy t ↦ ?_⟩
  · have ht : (projIcc (-δ) (1 + δ) hδ_le q.1 : ℝ) = q.1 := by
      simp [projIcc_of_mem hδ_le (Ioo_subset_Icc_self hq.1)]
    have hx : centeredRadialRetraction x₀ ε q.2 = q.2 :=
      centeredRadialRetraction_of_mem_closedBall (ball_subset_closedBall hq.2)
    simp only [Y, X_u, R, ht, hx]
  · have hy_ret : centeredRadialRetraction x₀ ε y = y :=
      centeredRadialRetraction_of_mem_closedBall hy
    have ht_T : (projIcc (-δ) (1 + δ) hδ_le t : ℝ) ∈ T :=
      (hC_TU (mk_mem_prod (projIcc (-δ) (1 + δ) hδ_le t).2 hy)).1
    simp only [Y, X_u, R, hy_ret]
    exact hXy _ ht_T

/-- Assemble two globally continuous inverse maps `f` and `g` on `E` that are `C^∞` on open sets
`W₁` and `W₂` into a `C^∞` partial diffeomorphism with source `W₁ ∩ f ⁻¹' W₂` and target
`W₂ ∩ g ⁻¹' W₁`. -/
private def partialDiffeomorphOfInverses {f g : E → E}
    (hlinv : Function.LeftInverse g f) (hrinv : Function.RightInverse g f)
    (hfc : Continuous f) (hgc : Continuous g) {W₁ W₂ : Set E}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hf_sm : ContDiffOn ℝ ∞ f W₁) (hg_sm : ContDiffOn ℝ ∞ g W₂) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    { toFun := f
      invFun := g
      source := W₁ ∩ f ⁻¹' W₂
      target := W₂ ∩ g ⁻¹' W₁
      map_source' := fun x hx ↦ ⟨hx.2, by simpa [mem_preimage, hlinv x] using hx.1⟩
      map_target' := fun y hy ↦ ⟨hy.2, by simpa [mem_preimage, hrinv y] using hy.1⟩
      left_inv' := fun x _ ↦ hlinv x
      right_inv' := fun y _ ↦ hrinv y
      open_source := hW₁.inter (hW₂.preimage hfc)
      open_target := hW₂.inter (hW₁.preimage hgc)
      continuousOn_toFun := hfc.continuousOn
      continuousOn_invFun := hgc.continuousOn }
    (hf_sm.mono inter_subset_left) (hg_sm.mono inter_subset_left)

private theorem partialDiffeomorphOfInverses_source {f g : E → E}
    (hlinv : Function.LeftInverse g f) (hrinv : Function.RightInverse g f)
    (hfc : Continuous f) (hgc : Continuous g) {W₁ W₂ : Set E}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hf_sm : ContDiffOn ℝ ∞ f W₁) (hg_sm : ContDiffOn ℝ ∞ g W₂) :
    (partialDiffeomorphOfInverses hlinv hrinv hfc hgc hW₁ hW₂ hf_sm hg_sm).source =
      W₁ ∩ f ⁻¹' W₂ :=
  congrArg PartialEquiv.source
    (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

private theorem partialDiffeomorphOfInverses_target {f g : E → E}
    (hlinv : Function.LeftInverse g f) (hrinv : Function.RightInverse g f)
    (hfc : Continuous f) (hgc : Continuous g) {W₁ W₂ : Set E}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hf_sm : ContDiffOn ℝ ∞ f W₁) (hg_sm : ContDiffOn ℝ ∞ g W₂) :
    (partialDiffeomorphOfInverses hlinv hrinv hfc hgc hW₁ hW₂ hf_sm hg_sm).target =
      W₂ ∩ g ⁻¹' W₁ :=
  congrArg PartialEquiv.target
    (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

private theorem partialDiffeomorphOfInverses_apply {f g : E → E}
    (hlinv : Function.LeftInverse g f) (hrinv : Function.RightInverse g f)
    (hfc : Continuous f) (hgc : Continuous g) {W₁ W₂ : Set E}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hf_sm : ContDiffOn ℝ ∞ f W₁) (hg_sm : ContDiffOn ℝ ∞ g W₂) (x : E) :
    partialDiffeomorphOfInverses hlinv hrinv hfc hgc hW₁ hW₂ hf_sm hg_sm x = f x :=
  congrFun (congrArg PartialEquiv.toFun
    (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)) x

variable [CompleteSpace E]

/-- **Local flow near a rest point on a Banach space.** Let `X` be a time-dependent vector field
on a real Banach space `E`, jointly `C^∞` on `T ×ˢ U` for open sets `T ⊇ [0, 1]` and `U ∋ x₀`,
and suppose `X t x₀ = 0` for all `t ∈ T`. Then there exist a `C^∞` partial diffeomorphism `Φ` on
`E` around `x₀` and a time-dependent family `ψ : ℝ → E → E` with `ψ 0 = id` and `Φ = ψ 1` on
`Φ.source` such that `ψ` fixes every rest point in `Φ.source` (in particular `Φ x₀ = x₀`), maps
`Φ.source` into `U` across all times `t ∈ [0, 1]`, and solves both the ODE
`∂_t (ψ t x) = X t (ψ t x)` and the variational equation
`∂_t (D(ψ t) x) = D(X t)(ψ t x) ∘ D(ψ t) x` for all `x ∈ Φ.source` and `t ∈ [0, 1]`. -/
theorem exists_localFlow_restPoint_banach
    {X : ℝ → E → E} {T : Set ℝ} {U : Set E} {x₀ : E}
    (hT : IsOpen T) (hU : IsOpen U) (hTI : Icc 0 1 ⊆ T) (hx₀ : x₀ ∈ U)
    (hX : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ X p.1 p.2) (T ×ˢ U))
    (hX₀ : ∀ t ∈ T, X t x₀ = 0) :
    ∃ (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) (ψ : ℝ → E → E),
      x₀ ∈ Φ.source ∧ Φ.source ⊆ U ∧ Φ.target ⊆ U ∧
      EqOn Φ (ψ 1) Φ.source ∧ ψ 0 = id ∧
      (∀ y ∈ Φ.source, (∀ t ∈ T, X t y = 0) → ∀ t, ψ t y = y) ∧
      ∀ x ∈ Φ.source, ∀ t ∈ Icc (0 : ℝ) 1, ψ t x ∈ U ∧
        HasDerivAt (fun s ↦ ψ s x) (X t (ψ t x)) t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (ψ s) x)
          ((fderiv ℝ (X t) (ψ t x)).comp (fderiv ℝ (ψ t) x)) t := by
  obtain ⟨δ, ε, K, Y, hδ, hε, hS, hC_TU, hYX, hYrest⟩ :=
    exists_lipschitzWith_retracted_timeDependentField hT hU hTI hx₀ hX
  let O : Set (ℝ × E) := Ioo (-δ) (1 + δ) ×ˢ ball x₀ ε
  have hO_open : IsOpen O := isOpen_Ioo.prod isOpen_ball
  have hO_TU : O ⊆ T ×ˢ U :=
    (Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall).trans hC_TU
  have hSY_smooth : ContDiffOn ℝ ∞ (timeDependentSuspension Y) O := by
    have hSX : ContDiffOn ℝ ∞ (fun q : ℝ × E ↦ ((1 : ℝ), X q.1 q.2)) O :=
      contDiffOn_const.prodMk (hX.mono hO_TU)
    refine hSX.congr fun q hq ↦ ?_
    rw [timeDependentSuspension_apply, hYX q hq]
  -- Every rest point in `closedBall x₀ ε` is fixed by the global time-dependent flow of `Y`.
  have hfix_ball (y : E) (hy_ball : y ∈ closedBall x₀ ε) (hy : ∀ t ∈ T, X t y = 0)
      (s t : ℝ) : timeDependentFlow Y hS s t y = y :=
    (eq_timeDependentFlow Y hS (y := fun _ ↦ y)
      (fun u ↦ by rw [hYrest y hy_ball hy u]; exact hasDerivAt_const u y) s t).symm
  have hx₀_cball : x₀ ∈ closedBall x₀ ε := mem_closedBall_self hε.le
  have hx₀_ball : x₀ ∈ ball x₀ ε := mem_ball_self hε
  -- Joint smoothness of `(t, x) ↦ ψ t x` along `[0, 1] × {x₀}` via clopen propagation.
  let ψ : ℝ → E → E := timeDependentFlow Y hS 0
  have hψ_eq_G (s : ℝ) (x : E) :
      ψ s x = (ODE.globalSolution (timeDependentSuspension Y) hS (0, x) s).2 := by
    have h := congrArg Prod.snd (globalSolution_timeDependentSuspension Y hS 0 s x)
    simpa [ψ] using h.symm
  have horb₀ (s : ℝ) (hs : s ∈ Ioo (-δ) (1 + δ)) :
      ODE.globalSolution (timeDependentSuspension Y) hS (0, x₀) s ∈ O := by
    have h := globalSolution_timeDependentSuspension Y hS 0 s x₀
    rw [sub_zero, hfix_ball x₀ hx₀_cball hX₀ 0 s] at h
    rw [h]
    exact ⟨hs, hx₀_ball⟩
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
  -- Open neighborhood of `[0, 1] × {x₀}` where `(t, x) ↦ ψ t x` is `C^∞` and `(t, ψ t x) ∈ O`.
  let W_all : Set (ℝ × E) := (fun q : ℝ × E ↦ (q.1, ψ q.1 q.2)) ⁻¹' O ∩
    {q : ℝ × E | ∃ V : Set (ℝ × E),
      IsOpen V ∧ q ∈ V ∧ ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ ψ p.1 p.2) V}
  have hψ_cont : Continuous (fun q : ℝ × E ↦ (q.1, ψ q.1 q.2)) :=
    continuous_fst.prodMk ((continuous_timeDependentFlow Y hS).comp
      (by fun_prop : Continuous fun q : ℝ × E ↦ (((0 : ℝ), q.1), q.2)))
  have hW_all_open : IsOpen W_all := by
    refine (hO_open.preimage hψ_cont).inter ?_
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨V, hV, hqV, hψV⟩
    exact Filter.mem_of_superset (hV.mem_nhds hqV) fun z hz ↦ ⟨V, hV, hz, hψV⟩
  have hK₀_W : Icc (0 : ℝ) 1 ×ˢ ({x₀} : Set E) ⊆ W_all := by
    rintro ⟨t, x⟩ hp
    have ht : t ∈ Icc (0 : ℝ) 1 := hp.1
    have hx : x = x₀ := mem_singleton_iff.1 hp.2
    rw [hx]
    have ht_Ioo : t ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨⟨ht_Ioo, by simpa [ψ, hfix_ball x₀ hx₀_cball hX₀ 0 t] using hx₀_ball⟩, ?_⟩
    obtain ⟨V_G, hV_G, htV, hGV⟩ :=
      exists_isOpen_contDiffOn_globalSolution_of_mem_Ioo hS hO_open hSY_smooth h0_Ioo horb₀ ht_Ioo
    let ι : ℝ × E → (ℝ × E) × ℝ := fun p ↦ ((0, p.2), p.1)
    have hι : ContDiff ℝ ∞ ι := (contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst
    refine ⟨ι ⁻¹' V_G, hV_G.preimage hι.continuous, htV, ?_⟩
    exact (contDiff_snd.comp_contDiffOn
      (hGV.comp hι.contDiffOn fun _ hp ↦ hp)).congr fun p _ ↦ hψ_eq_G p.1 p.2
  obtain ⟨T_orb, U_orb, -, hU_orb, hIT_orb, hxU_orb, hTU_orb⟩ :=
    generalized_tube_lemma isCompact_Icc (isCompact_singleton (x := x₀)) hW_all_open hK₀_W
  -- Smoothness of the inverse time-dependent flow `ψ' := timeDependentFlow Y hS 1 0` near `x₀`.
  let ψ' : E → E := timeDependentFlow Y hS 1 0
  have hψ'_eq_G (y : E) :
      ψ' y = (ODE.globalSolution (timeDependentSuspension Y) hS (1, y) (-1)).2 := by
    have h := congrArg Prod.snd (globalSolution_timeDependentSuspension Y hS 1 0 y)
    simpa [ψ'] using h.symm
  have horb₁ (s : ℝ) (hs : s ∈ Ioo (-1 - δ) δ) :
      ODE.globalSolution (timeDependentSuspension Y) hS (1, x₀) s ∈ O := by
    have h := globalSolution_timeDependentSuspension Y hS 1 (1 + s) x₀
    have hsub : 1 + s - 1 = s := by ring
    rw [hsub, hfix_ball x₀ hx₀_cball hX₀ 1 (1 + s)] at h
    rw [h]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hx₀_ball⟩
  obtain ⟨V_inv, hV_inv, hxV_inv, hG_inv⟩ :=
    exists_isOpen_contDiffOn_globalSolution_of_mem_Ioo hS hO_open hSY_smooth
      (α := -1 - δ) (β := δ) (t := -1) ⟨by linarith, hδ⟩ horb₁ ⟨by linarith, by linarith⟩
  let ι_inv : E → (ℝ × E) × ℝ := fun y ↦ ((1, y), -1)
  have hι_inv : ContDiff ℝ ∞ ι_inv := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  let W_inv : Set E := ι_inv ⁻¹' V_inv
  have hW_inv_open : IsOpen W_inv := hV_inv.preimage hι_inv.continuous
  have hxW_inv : x₀ ∈ W_inv := hxV_inv
  have hψ'_smooth : ContDiffOn ℝ ∞ ψ' W_inv :=
    (contDiff_snd.comp_contDiffOn
      (hG_inv.comp hι_inv.contDiffOn fun _ hy ↦ hy)).congr fun y _ ↦ hψ'_eq_G y
  -- Forward smoothness of `ψ 1` on `W_fwd := U_orb ∩ ball x₀ ε`.
  let W_fwd : Set E := U_orb ∩ ball x₀ ε
  have hW_fwd_open : IsOpen W_fwd := hU_orb.inter isOpen_ball
  have hxW_fwd : x₀ ∈ W_fwd := ⟨hxU_orb rfl, hx₀_ball⟩
  have hψ1_smooth : ContDiffOn ℝ ∞ (ψ 1) W_fwd := by
    intro x hx
    obtain ⟨-, V, hV, h1xV, hψV⟩ :=
      hTU_orb (mk_mem_prod (hIT_orb (right_mem_Icc.2 zero_le_one)) hx.1)
    have hat : ContDiffAt ℝ ∞ (ψ 1) x :=
      (hψV.contDiffAt (hV.mem_nhds h1xV)).comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact hat.contDiffWithinAt
  -- Assemble `ψ 1` and `ψ'` on `W_fwd ∩ (ψ 1) ⁻¹' W_inv` into a `PartialDiffeomorph`.
  have hψ1_cont : Continuous (ψ 1) :=
    (continuous_timeDependentFlow Y hS).comp
      (by fun_prop : Continuous fun x : E ↦ (((0 : ℝ), (1 : ℝ)), x))
  have hψ'_cont : Continuous ψ' :=
    (continuous_timeDependentFlow Y hS).comp
      (by fun_prop : Continuous fun y : E ↦ (((1 : ℝ), (0 : ℝ)), y))
  have hrinv : Function.RightInverse ψ' (ψ 1) := rightInverse_timeDependentFlow Y hS 0 1
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    partialDiffeomorphOfInverses (leftInverse_timeDependentFlow Y hS 0 1) hrinv
      hψ1_cont hψ'_cont hW_fwd_open hW_inv_open hψ1_smooth hψ'_smooth
  have hΦ_src : Φ.source = W_fwd ∩ ψ 1 ⁻¹' W_inv :=
    partialDiffeomorphOfInverses_source ..
  have hΦ_tgt : Φ.target = W_inv ∩ ψ' ⁻¹' W_fwd :=
    partialDiffeomorphOfInverses_target ..
  have hΦ_coe (x : E) : Φ x = ψ 1 x :=
    partialDiffeomorphOfInverses_apply _ _ _ _ _ _ _ _ x
  have hx₀_src : x₀ ∈ Φ.source := by
    rw [hΦ_src]
    exact ⟨hxW_fwd, by simpa [ψ, hfix_ball x₀ hx₀_cball hX₀ 0 1] using hxW_inv⟩
  have hψ0 : ψ 0 = id := funext fun x ↦ timeDependentFlow_self Y hS 0 x
  -- Prove the orbit inclusion, ODE, and variational equation on `W_fwd` first.
  have horb_prop (x : E) (hx : x ∈ W_fwd) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ψ t x ∈ U ∧ HasDerivAt (fun s ↦ ψ s x) (X t (ψ t x)) t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (ψ s) x)
          ((fderiv ℝ (X t) (ψ t x)).comp (fderiv ℝ (ψ t) x)) t := by
    have htx_W : (t, x) ∈ W_all := hTU_orb (mk_mem_prod (hIT_orb ht) hx.1)
    have hmemO : (t, ψ t x) ∈ O := htx_W.1
    have hψtU : ψ t x ∈ U := (hO_TU hmemO).2
    have hderiv_orbit (z : E) (hz : z ∈ W_fwd) :
        HasDerivAt (fun s ↦ ψ s z) (X t (ψ t z)) t := by
      have hzO : (t, ψ t z) ∈ O := (hTU_orb (mk_mem_prod (hIT_orb ht) hz.1)).1
      rw [← hYX (t, ψ t z) hzO]
      exact hasDerivAt_timeDependentFlow Y hS 0 t z
    obtain ⟨V, hV, htxV, hψV⟩ := htx_W.2
    have hψ_at : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ ψ p.1 p.2) (t, x) :=
      hψV.contDiffAt (hV.mem_nhds htxV)
    have hvel : ∀ᶠ z in 𝓝 x, HasDerivAt (fun s ↦ ψ s z) (X t (ψ t z)) t :=
      Filter.eventually_of_mem (hW_fwd_open.mem_nhds hx) hderiv_orbit
    have hvar := (hψ_at.of_le (by simp)).hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hvel
    have hXt_diff : DifferentiableAt ℝ (X t) (ψ t x) :=
      ((hX.differentiableOn (by simp)).differentiableAt
        ((hT.prod hU).mem_nhds (hO_TU hmemO))).comp (ψ t x)
        ((differentiableAt_const t).prodMk differentiableAt_id)
    have hψt_diff : DifferentiableAt ℝ (ψ t) x :=
      ((hψ_at.differentiableAt (by simp)).comp x
        ((differentiableAt_const t).prodMk differentiableAt_id))
    have hcomp_eq : fderiv ℝ (fun z ↦ X t (ψ t z)) x =
        (fderiv ℝ (X t) (ψ t x)).comp (fderiv ℝ (ψ t) x) :=
      fderiv_comp x hXt_diff hψt_diff
    rw [hcomp_eq] at hvar
    exact ⟨hψtU, hderiv_orbit x hx, hvar⟩
  refine ⟨Φ, ψ, hx₀_src, ?_, ?_, fun x _ ↦ hΦ_coe x, hψ0, ?_, ?_⟩
  · intro x hx
    have hx_fwd : x ∈ W_fwd := (hΦ_src ▸ hx).1
    simpa [hψ0] using (horb_prop x hx_fwd 0 ⟨le_rfl, zero_le_one⟩).1
  · intro y hy
    have hx_fwd : ψ' y ∈ W_fwd := (hΦ_tgt ▸ hy).2
    simpa [hrinv y] using (horb_prop (ψ' y) hx_fwd 1 ⟨zero_le_one, le_rfl⟩).1
  · intro y hy hXy t
    have hy_cball : y ∈ closedBall x₀ ε := ball_subset_closedBall (hΦ_src ▸ hy).1.2
    exact hfix_ball y hy_cball hXy 0 t
  · intro x hx t ht
    exact horb_prop x (hΦ_src ▸ hx).1 t ht

end RestPointFlow

/-! ### Flat Banach Moser lemma and flat Banach strong Darboux theorem -/

section FlatBanachDarboux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Banach Moser lemma, local form.** Let `ω₀`, `ω₁` be closed `C^∞` differential two-forms on
an open subset `W` of a real Banach space `E`, with `ω₁ - ω₀ = dα` on `W` for a `C^∞` one-form
`α` vanishing at `x₀ ∈ W`. If `ω₁ x₀ = ω₀ x₀` and `ω₀ x₀` is **strongly nondegenerate** (its flat
map `ContinuousAlternatingMap.flatL ℝ E ℝ (ω₀ x₀) : E →L[ℝ] E →L[ℝ] ℝ` is invertible), then there
exists a `C^∞` partial diffeomorphism `ψ` of `E` around `x₀` mapping `ψ.source` and `ψ.target`
into `W`, fixing every point of `ψ.source` where `α` vanishes (in particular `ψ x₀ = x₀`), and
pulling `ω₁` back to `ω₀` throughout `ψ.source`. -/
theorem exists_partialDiffeomorph_moser_banach
    {ω₀ ω₁ : E → E [⋀^Fin 2]→L[ℝ] ℝ} {α : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {W : Set E} {x₀ : E} (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    (hω₀ : ContDiffOn ℝ ∞ ω₀ W) (hω₁ : ContDiffOn ℝ ∞ ω₁ W) (hα : ContDiffOn ℝ ∞ α W)
    (hdω₀ : ∀ x ∈ W, extDeriv ω₀ x = 0) (hdω₁ : ∀ x ∈ W, extDeriv ω₁ x = 0)
    (hdα : ∀ x ∈ W, extDeriv α x = ω₁ x - ω₀ x) (hα₀ : α x₀ = 0) (heq : ω₁ x₀ = ω₀ x₀)
    (hstrong : (ContinuousAlternatingMap.flatL ℝ E ℝ (ω₀ x₀)).IsInvertible) :
    ∃ ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      x₀ ∈ ψ.source ∧ ψ x₀ = x₀ ∧ ψ.source ⊆ W ∧ ψ.target ⊆ W ∧
      (∀ x ∈ ψ.source, α x = 0 → ψ x = x) ∧
      ∀ x ∈ ψ.source, (ω₁ (ψ x)).compContinuousLinearMap (fderiv ℝ ψ x) = ω₀ x := by
  let e : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he (a : E [⋀^Fin 1]→L[ℝ] ℝ) (m : Fin 1 → E) : e a (m 0) = a m := by
    simp only [e, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply,
      ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  let B₀ : E → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦ ContinuousAlternatingMap.flatL ℝ E ℝ (ω₀ y)
  let B₁ : E → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦ ContinuousAlternatingMap.flatL ℝ E ℝ (ω₁ y)
  have hflat := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := E [⋀^Fin 2]→L[ℝ] ℝ)
    (F := E →L[ℝ] E →L[ℝ] ℝ) (ContinuousAlternatingMap.flatL ℝ E ℝ)
  obtain ⟨T, U, X, hT, hU, hTI, hxU, hUW, hX, hXeq⟩ := exists_contDiffOn_moserField hstrong hW hx₀
    (hflat.comp_contDiffOn hω₀) (hflat.comp_contDiffOn hω₁) rfl (congrArg _ heq)
    (e.contDiff.comp_contDiffOn hα)
  have hXα (t : ℝ) (ht : t ∈ T) (y : E) (hy : y ∈ U) (hαy : α y = 0) : X (t, y) = 0 :=
    ((hXeq (t, y) ⟨ht, hy⟩ 0).1 fun w ↦ by simp [hαy]).symm
  have hXω (p : ℝ × E) (hp : p ∈ T ×ˢ U) :
      ((1 - p.1) • ω₀ p.2 + p.1 • ω₁ p.2).curryLeft (X p) = -α p.2 := by
    have hp' := (hXeq p hp (X p)).2 rfl
    ext m
    have hm : m = ![m 0] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [hm, ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.neg_apply,
      ← he (α p.2) ![m 0]]
    simpa [B₀, B₁] using hp' (m 0)
  obtain ⟨Φ, ψ, hx₀_src, hΦ_srcU, hΦ_tgtU, hEqOn, hψ0, hfix, horb⟩ :=
    exists_localFlow_restPoint_banach (X := fun t y ↦ X (t, y)) hT hU hTI hxU hX
      fun t ht ↦ hXα t ht x₀ hxU hα₀
  have hfix_α (x : E) (hx : x ∈ Φ.source) (hαx : α x = 0) : Φ x = x := by
    rw [hEqOn hx]
    exact hfix x hx (fun t ht ↦ hXα t ht x (hΦ_srcU hx) hαx) 1
  refine ⟨Φ, hx₀_src, hfix_α x₀ hx₀_src hα₀, hΦ_srcU.trans hUW, hΦ_tgtU.trans hUW, hfix_α,
    fun x hx ↦ ?_⟩
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ψ t x ∈ U := (horb x hx t ht).1
  have hmoser := compContinuousLinearMap_fderiv_eq_of_curryLeft_eq_neg (ω₀ := ω₀) (ω₁ := ω₁)
    (α := α) (ψ := ψ) (X := fun t y ↦ X (t, y)) (x := x)
    (fun t ht ↦ (hω₀.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds (hUW (hmem t ht))))
    (fun t ht ↦ (hω₁.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds (hUW (hmem t ht))))
    (fun t ht ↦ hdω₀ _ (hUW (hmem t ht))) (fun t ht ↦ hdω₁ _ (hUW (hmem t ht)))
    (fun t ht ↦ hdα _ (hUW (hmem t ht)))
    (fun t ht ↦ Filter.mem_of_superset (hU.mem_nhds (hmem t ht)) fun y hy ↦
      hXω (t, y) ⟨hTI ht, hy⟩)
    (fun t ht ↦ ((hX.differentiableOn (by simp)).differentiableAt
      ((hT.prod hU).mem_nhds ⟨hTI ht, hmem t ht⟩)).comp (ψ t x)
        ((differentiableAt_const t).prodMk differentiableAt_id))
    (fun t ht ↦ (horb x hx t ht).2.1) (fun t ht ↦ (horb x hx t ht).2.2)
  have hfderiv_eq : fderiv ℝ Φ x = fderiv ℝ (ψ 1) x :=
    (hEqOn.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx)).fderiv_eq
  rw [hEqOn hx, hfderiv_eq]
  rw [hψ0, fderiv_id] at hmoser
  refine hmoser.trans ?_
  ext v
  simp

/-- **Flat Banach strong Darboux theorem.** Let `η` be a closed `C^∞` differential two-form on an
open subset `W` of a real Banach space `E`, and let `x₀ ∈ W` be a point at which `η x₀` is
strongly nondegenerate (`(ContinuousAlternatingMap.flatL ℝ E ℝ (η x₀)).IsInvertible`). Then there
exists a centered `C^∞` partial diffeomorphism `Φ` of `E` (`x₀ ∈ Φ.source`, `Φ x₀ = 0`,
`Φ.source ⊆ W`) on whose source `η` equals the pullback of the constant two-form `η x₀` along
`Φ`. -/
theorem exists_partialDiffeomorph_strongDarboux_banach
    {η : E → E [⋀^Fin 2]→L[ℝ] ℝ} {W : Set E} {x₀ : E}
    (hW : IsOpen W) (hx₀ : x₀ ∈ W) (hη : ContDiffOn ℝ ∞ η W)
    (hdη : ∀ x ∈ W, extDeriv η x = 0)
    (hstrong : (ContinuousAlternatingMap.flatL ℝ E ℝ (η x₀)).IsInvertible) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      x₀ ∈ Φ.source ∧ Φ x₀ = 0 ∧ Φ.source ⊆ W ∧
      ∀ y ∈ Φ.source, η y = (η x₀).compContinuousLinearMap (fderiv ℝ Φ y) := by
  obtain ⟨r₀, hr₀, hr₀W⟩ := Metric.isOpen_iff.1 hW x₀ hx₀
  let B : Set E := ball x₀ r₀
  have hBo : IsOpen B := isOpen_ball
  have hx₀B : x₀ ∈ B := mem_ball_self hr₀
  have hBstar : StarConvex ℝ x₀ B := (convex_ball x₀ r₀).starConvex hx₀B
  have hηc : ∀ y ∈ B, extDeriv (fun x ↦ η x - η x₀) y = 0 := fun y hy ↦ by
    simpa only [extDeriv, fderiv_sub_const] using hdη y (hr₀W hy)
  obtain ⟨α, hα, hα₀, hdα⟩ :=
    hBstar.exists_contDiffOn_forall_extDeriv_eq hBo (r := (⊤ : ℕ∞)) le_top
      ((hη.mono hr₀W).sub contDiffOn_const) hηc
  obtain ⟨ψ, hx₀ψ, hψx₀, -, hψtgt, -, hψ⟩ :=
    exists_partialDiffeomorph_moser_banach (ω₀ := fun _ ↦ η x₀) (ω₁ := η) hBo hx₀B
      contDiffOn_const (hη.mono hr₀W) hα
      (fun x _ ↦ by
        rw [extDeriv, fderiv_const_apply,
          ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero])
      (fun x hx ↦ hdη x (hr₀W hx)) hdα hα₀ rfl hstrong
  let T_shift : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    partialDiffeomorphOfInverses (f := fun z ↦ z - x₀) (g := fun z ↦ z + x₀)
      (fun z ↦ sub_add_cancel z x₀) (fun z ↦ add_sub_cancel_right z x₀)
      (continuous_id.sub continuous_const) (continuous_id.add continuous_const)
      isOpen_univ isOpen_univ
      (contDiff_id.sub contDiff_const).contDiffOn
      (contDiff_id.add contDiff_const).contDiffOn
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ := ψ.symm.trans T_shift
  have hΦ_src : Φ.source = ψ.target := by
    have hT_src : T_shift.source = univ := by
      simpa using partialDiffeomorphOfInverses_source (f := fun z ↦ z - x₀) (g := fun z ↦ z + x₀)
        (fun z ↦ sub_add_cancel z x₀) (fun z ↦ add_sub_cancel_right z x₀)
        (continuous_id.sub continuous_const) (continuous_id.add continuous_const)
        isOpen_univ isOpen_univ
        (contDiff_id.sub contDiff_const).contDiffOn (contDiff_id.add contDiff_const).contDiffOn
    have hsymm_src : ψ.symm.source = ψ.target :=
      congrArg PartialEquiv.source ψ.symm_toPartialEquiv
    rw [PartialDiffeomorph.trans_source, hT_src, preimage_univ, inter_univ, hsymm_src]
  have hΦ_coe : ⇑Φ = fun y ↦ ψ.symm y - x₀ := by
    ext y
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply]
    exact partialDiffeomorphOfInverses_apply _ _ _ _ _ _ _ _ (ψ.symm y)
  have hx₀_Φ : x₀ ∈ Φ.source := by
    rw [hΦ_src, ← hψx₀]
    exact ψ.map_source hx₀ψ
  have hψsymm_x₀ : ψ.symm x₀ = x₀ := by
    conv_lhs => rw [← hψx₀]
    exact ψ.left_inv hx₀ψ
  have hΦ_x₀ : Φ x₀ = 0 := by
    rw [congrFun hΦ_coe x₀, hψsymm_x₀, sub_self]
  refine ⟨Φ, hx₀_Φ, hΦ_x₀, hΦ_src.symm ▸ hψtgt.trans hr₀W, fun y hy ↦ ?_⟩
  have hy_tgt : y ∈ ψ.target := hΦ_src ▸ hy
  have hx_src : ψ.symm y ∈ ψ.source := ψ.map_target hy_tgt
  have hψ_right : ψ (ψ.symm y) = y := ψ.right_inv hy_tgt
  have hzy : (η y).compContinuousLinearMap (fderiv ℝ ψ (ψ.symm y)) = η x₀ := by
    simpa only [hψ_right] using hψ (ψ.symm y) hx_src
  have hψ_diff : DifferentiableAt ℝ ψ (ψ.symm y) :=
    (ψ.mdifferentiableAt (by simp) hx_src).differentiableAt
  have hψsymm_diff : DifferentiableAt ℝ ψ.symm y :=
    (ψ.symm.mdifferentiableAt (by simp) hy_tgt).differentiableAt
  have hid_ev : ψ ∘ ψ.symm =ᶠ[𝓝 y] id :=
    Filter.eventuallyEq_of_mem (ψ.open_target.mem_nhds hy_tgt) fun z hz ↦ ψ.right_inv hz
  have hcomp_id : (fderiv ℝ ψ (ψ.symm y)).comp (fderiv ℝ ψ.symm y) =
      ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp y hψ_diff hψsymm_diff, hid_ev.fderiv_eq, fderiv_id]
  rw [hΦ_coe, fderiv_sub_const, ← hzy]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  have hi := congrArg (fun L : E →L[ℝ] E ↦ L (v i)) hcomp_id
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using hi.symm

end FlatBanachDarboux

end SymplecticGeometry

/-! ### Weinstein's strong Darboux theorem on Banach manifolds -/

namespace TauCeti.SmoothTwoForm

section BanachManifold

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Weinstein's strong Darboux theorem at an interior point.** Let `form` be a closed smooth
two-form on a smooth Banach manifold `M` modeled on a real Banach space `E`, and let `x₀` be an
interior point of `M` at which `form` is **strongly nondegenerate**
(`(form.flat x₀).IsInvertible`). Then there exists a smooth partial diffeomorphism `chart : M → E`
with `x₀ ∈ chart.source` and `chart x₀ = 0` such that on `chart.source`, `form` pulls back from
its constant value at `x₀` via `mvfderiv I chart`. -/
theorem exists_strongDarbouxChart_of_isInteriorPoint
    {form : SmoothTwoForm I M} (hclosed : form.IsClosed) {x₀ : M}
    (hstrong : (form.flat x₀).IsInvertible) (hx₀ : I.IsInteriorPoint x₀) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        SmoothBundleForm.eval₂ form x v w =
          SmoothBundleForm.eval₂ form x₀ (mvfderiv I chart x v) (mvfderiv I chart x w) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let η : E → E [⋀^Fin 2]→L[ℝ] ℝ := RoughForm.inChartAt form.1 x₀
  let W : Set E := interior (extChartAt I x₀).target
  let y₀ : E := extChartAt I x₀ x₀
  have hy₀W : y₀ ∈ W := (ModelWithCorners.isInteriorPoint_iff (I := I)).mp hx₀
  have hηy₀ : η y₀ = form.1 x₀ := RoughForm.inChartAt_extChartAt_self form.1 x₀
  have hstrong_flat : (ContinuousAlternatingMap.flatL ℝ E ℝ (η y₀)).IsInvertible := by
    obtain ⟨L, hL⟩ := hstrong
    refine ⟨L, ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
    let v' : TangentSpace I x₀ := v
    let w' : TangentSpace I x₀ := w
    have hv : (L : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ) v' w' =
        form.flat x₀ v' w' :=
      congrArg (fun A : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ ↦ A v' w') hL
    have heval : form.flat x₀ v' w' = η y₀ ![v, w] :=
      (form.flat_apply x₀ v' w').trans
        ((SmoothBundleForm.eval₂_apply form x₀ v' w').trans
          (congrArg (fun B : E [⋀^Fin 2]→L[ℝ] ℝ ↦ B ![v, w]) hηy₀.symm))
    exact hv.trans (heval.trans (ContinuousAlternatingMap.flatL_apply_apply (η y₀) v w).symm)
  obtain ⟨Φ_flat, hy₀Φ, hΦy₀, -, hη_inv⟩ :=
    SymplecticGeometry.exists_partialDiffeomorph_strongDarboux_banach isOpen_interior hy₀W
      (form.isSmoothForm.contDiffOn_inChartAt_interior_target x₀)
      (fun z hz ↦ hclosed.extDeriv_inChartAt_eq_zero x₀ hz) hstrong_flat
  let e₀ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ := extChartPartialDiffeomorph I ∞ x₀
  let chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ := e₀.trans Φ_flat
  have hchart_src : chart.source = e₀.source ∩ extChartAt I x₀ ⁻¹' Φ_flat.source := by
    rw [PartialDiffeomorph.trans_source, coe_extChartPartialDiffeomorph]
  have hchart_coe (y : M) : chart y = Φ_flat (extChartAt I x₀ y) := by
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply, coe_extChartPartialDiffeomorph]
  have hx₀_src : x₀ ∈ chart.source := by
    rw [hchart_src]
    exact ⟨(mem_extChartPartialDiffeomorph_source I ∞ x₀).2 hx₀, hy₀Φ⟩
  have hchart_x₀ : chart x₀ = 0 := by
    rw [hchart_coe, hΦy₀]
  refine ⟨chart, hx₀_src, hchart_x₀, fun x hx v w ↦ ?_⟩
  have hx_pair : x ∈ e₀.source ∧ extChartAt I x₀ x ∈ Φ_flat.source := by
    rwa [hchart_src] at hx
  have hx_ext : x ∈ (extChartAt I x₀).source :=
    ((extChartPartialDiffeomorph_source I ∞ x₀) ▸ hx_pair.1).1
  have hx_chart : x ∈ (chartAt H x₀).source := by
    simpa only [extChartAt_source] using hx_ext
  have hΦ_diff : DifferentiableAt ℝ Φ_flat (extChartAt I x₀ x) :=
    (Φ_flat.mdifferentiableAt (by simp) hx_pair.2).differentiableAt
  have hmvf (u : TangentSpace I x) :
      mvfderiv I chart x u =
        fderiv ℝ Φ_flat (extChartAt I x₀ x) (mvfderiv I (extChartAt I x₀) x u) := by
    have hcomp : ⇑chart = ⇑Φ_flat ∘ ⇑(extChartAt I x₀) := funext hchart_coe
    rw [hcomp]
    exact mvfderiv_comp_apply_of_differentiableAt hΦ_diff
      (mdifferentiableAt_extChartAt hx_chart) u
  have hvec : (fun i ↦ mvfderiv I (extChartAt I x₀) x (![v, w] i)) =
      ![mvfderiv I (extChartAt I x₀) x v, mvfderiv I (extChartAt I x₀) x w] := by
    ext i
    fin_cases i <;> rfl
  let u₁ : TangentSpace I x₀ := mvfderiv I chart x v
  let u₂ : TangentSpace I x₀ := mvfderiv I chart x w
  change SmoothBundleForm.eval₂ form x v w = SmoothBundleForm.eval₂ form x₀ u₁ u₂
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply,
    RoughForm.apply_eq_inChartAt_mvfderiv form.1 hx_ext, hvec, ← hηy₀]
  change η (extChartAt I x₀ x)
      ![mvfderiv I (extChartAt I x₀) x v, mvfderiv I (extChartAt I x₀) x w] =
    η y₀ ![mvfderiv I chart x v, mvfderiv I chart x w]
  dsimp only [η, y₀]
  rw [hmvf v, hmvf w, hη_inv (extChartAt I x₀ x) hx_pair.2]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

section Boundaryless

variable [BoundarylessManifold I M]

/-- **Weinstein's strong Darboux theorem.** Around any point `x₀` of a boundaryless smooth Banach
manifold `M` modeled on a real Banach space `E`, if a closed smooth two-form `form` is strongly
nondegenerate at `x₀` (`(form.flat x₀).IsInvertible`), then there exists a smooth partial
diffeomorphism `chart : M → E` with `x₀ ∈ chart.source` and `chart x₀ = 0` on whose domain `form`
pulls back from its constant value at `x₀` via `mvfderiv I chart`. -/
theorem exists_strongDarbouxChart
    {form : SmoothTwoForm I M} (hclosed : form.IsClosed) {x₀ : M}
    (hstrong : (form.flat x₀).IsInvertible) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        SmoothBundleForm.eval₂ form x v w =
          SmoothBundleForm.eval₂ form x₀ (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  exists_strongDarbouxChart_of_isInteriorPoint hclosed hstrong
    BoundarylessManifold.isInteriorPoint

end Boundaryless

end BanachManifold

end TauCeti.SmoothTwoForm

end
