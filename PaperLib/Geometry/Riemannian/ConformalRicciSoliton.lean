/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.TransSasakianCurvature
public import PaperLib.Geometry.DifferentialGeometry.RicciSoliton
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.TorseForming.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Almost Conformal Ricci Solitons, Gradient Curvature Identities, and Concurrent Potentials

This module develops the Riemannian geometry of almost conformal Ricci solitons and almost
conformal gradient Ricci solitons on smooth finite-dimensional Riemannian manifolds `(M, g)` under
standard Lean axioms.

## Main definitions

- `RiemannianGeometry.SolitonRegime`, `RiemannianGeometry.solitonRegimeOfReal`: qualitative
  classification of scalar soliton parameters into shrinking (`λ > 0`), steady (`λ = 0`), and
  expanding (`λ < 0`) regimes.
- `RiemannianGeometry.IsAlmostConformalRicciSoliton`, `RiemannianGeometry.IsConformalRicciSoliton`:
  almost conformal and conformal Ricci solitons `𝓛_V g + 2 Ric = (2 λ - (p + 2 / dim M)) g`.
- `RiemannianGeometry.IsAlmostConformalGradientRicciSoliton`,
  `RiemannianGeometry.IsConformalGradientRicciSoliton`: gradient counterparts
  `Hess f + Ric = (λ - (p / 2 + 1 / dim M)) g`.
- `RiemannianGeometry.covDerivRicciOperator`: metric-dual covariant derivative `(∇_u Q) v` of the
  Ricci operator `Q`.

## Main results

- `RiemannianGeometry.isConformalRicciSoliton_iff_tauCeti`,
  `RiemannianGeometry.isAlmostConformalGradientRicciSoliton_iff_isAlmostConformalRicciSoliton`,
  `RiemannianGeometry.isConformalGradientRicciSoliton_neg_two_div_finrank_iff`: convention bridges
  to `TauCeti.Manifold.IsConformalRicciSoliton` and `TauCeti.Manifold.IsGradientRicciSoliton`.
- `RiemannianGeometry.covDerivRicciOperator_eq_covDeriv`: Leibniz formula
  `(∇_u Q)(V x) = ∇_u (Q V) - Q(∇_u V)`.
- `RiemannianGeometry.curvatureTensor_mgradient_eq`,
  `RiemannianGeometry.curvatureTensor_mgradient_eq_of_const_pressure`: general gradient curvature
  identity `R(u, v) (grad f) = (u (λ - p / 2)) v - (v (λ - p / 2)) u - (∇_u Q) v + (∇_v Q) u`.
- `RiemannianGeometry.lieDerivMetric_eq_of_isConcurrent`,
  `RiemannianGeometry.hessian_half_norm_sq_of_isConcurrent`,
  `RiemannianGeometry.isEinstein_of_isConcurrent_isAlmostConformalRicciSoliton`,
  `RiemannianGeometry.isAlmostConformalGradientRicciSoliton_of_isConcurrent`: reduction of almost
  conformal Ricci solitons with concurrent potential vector fields (`∇_u V = u`) to Einstein
  metrics and gradient solitons with potential `f = (1 / 2) ‖V‖²`.

## References

- A. E. Fischer, *An introduction to conformal Ricci flows*, Class. Quantum Grav. **21** (2004),
  S171--S218.
- N. Basu and A. Bhattacharyya, *Conformal Ricci soliton in Kenmotsu manifold*, Glob. J. Adv. Res.
  Class. Mod. Geom. **4** (2015), 15--21.
- K. Yano, *Concircular geometry I. Concircular transformations*, Proc. Imp. Acad. Tokyo **16**
  (1940), 195--200.
-/

public section

noncomputable section

namespace RiemannianGeometry

open Bundle CovariantDerivative Metric Riemannian.Tensor TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

section SolitonRegimes

/-- Qualitative classification of a Ricci soliton as shrinking (`λ > 0`), steady (`λ = 0`), or
expanding (`λ < 0`). -/
inductive SolitonRegime where
  | shrinking
  | steady
  | expanding
  deriving DecidableEq, Repr

/-- The `SolitonRegime` determined by a scalar parameter `lam : ℝ`. -/
def solitonRegimeOfReal (lam : ℝ) : SolitonRegime :=
  if 0 < lam then .shrinking else if lam = 0 then .steady else .expanding

/-- Unfolding lemma for `solitonRegimeOfReal`. -/
theorem solitonRegimeOfReal_def (lam : ℝ) :
    solitonRegimeOfReal lam =
      if 0 < lam then .shrinking else if lam = 0 then .steady else .expanding := by
  rw [solitonRegimeOfReal]

/-- A real parameter yields the shrinking regime iff it is positive. -/
@[simp]
theorem solitonRegimeOfReal_eq_shrinking_iff {lam : ℝ} :
    solitonRegimeOfReal lam = .shrinking ↔ 0 < lam := by
  rw [solitonRegimeOfReal_def]
  split_ifs with h1 h2 <;> simp_all

/-- A real parameter yields the steady regime iff it vanishes. -/
@[simp]
theorem solitonRegimeOfReal_eq_steady_iff {lam : ℝ} :
    solitonRegimeOfReal lam = .steady ↔ lam = 0 := by
  rw [solitonRegimeOfReal_def]
  split_ifs with h1 h2 <;> simp_all [ne_of_gt]

/-- A real parameter yields the expanding regime iff it is negative. -/
@[simp]
theorem solitonRegimeOfReal_eq_expanding_iff {lam : ℝ} :
    solitonRegimeOfReal lam = .expanding ↔ lam < 0 := by
  rw [solitonRegimeOfReal_def]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by contradiction, fun h ↦ False.elim (lt_asymm h h1)⟩
  · subst h2; simp
  · exact ⟨fun _ ↦ lt_of_le_of_ne (not_lt.mp h1) h2, fun _ ↦ rfl⟩

end SolitonRegimes

section RiemannianTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- An **almost conformal Ricci soliton** `(V, λ)` with non-dynamical scalar pressure field `p`:
`V` is a smooth vector field, `λ` is a smooth real function, and
`𝓛_V g + 2 Ric = (2 λ - (p + 2 / dim M)) g`. -/
structure IsAlmostConformalRicciSoliton (V : Π x : M, TangentSpace I x) (lam p : M → ℝ) :
    Prop where
  contMDiff : CMDiff ∞ (T% V)
  contMDiff_lam : ContMDiff I 𝓘(ℝ) ∞ lam
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    lieDerivMetric I V x u v + 2 * (leviCivitaConnection I M).ricciTensor x u v =
      (2 * lam x - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v

/-- Unpacked characterization of `IsAlmostConformalRicciSoliton`. -/
@[simp]
theorem isAlmostConformalRicciSoliton_iff {V : Π x : M, TangentSpace I x} {lam p : M → ℝ} :
    IsAlmostConformalRicciSoliton I V lam p ↔
      CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ lam ∧ ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v + 2 * (leviCivitaConnection I M).ricciTensor x u v =
          (2 * lam x - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A **conformal Ricci soliton** `(V, λ)` with constant parameter `λ : ℝ`:
`𝓛_V g + 2 Ric = (2 λ - (p + 2 / dim M)) g`. -/
def IsConformalRicciSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) (p : M → ℝ) : Prop :=
  IsAlmostConformalRicciSoliton I V (fun _ ↦ lam) p

/-- Unfolding lemma for `IsConformalRicciSoliton`. -/
theorem isConformalRicciSoliton_def {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsConformalRicciSoliton I V lam p ↔
      IsAlmostConformalRicciSoliton I V (fun _ ↦ lam) p := Iff.rfl

/-- Unpacked characterization of `IsConformalRicciSoliton`. -/
@[simp]
theorem isConformalRicciSoliton_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsConformalRicciSoliton I V lam p ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v + 2 * (leviCivitaConnection I M).ricciTensor x u v =
          (2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v := by
  simp [isConformalRicciSoliton_def, contMDiff_const]

/-- Convention bridge comparing `IsConformalRicciSoliton` with
`TauCeti.Manifold.IsConformalRicciSoliton` (opposite sign of `λ` and shifted pressure `p`). -/
theorem isConformalRicciSoliton_iff_tauCeti {V : Π x : M, TangentSpace I x} {lam : ℝ}
    {p : M → ℝ} :
    IsConformalRicciSoliton I V lam p ↔
      TauCeti.Manifold.IsConformalRicciSoliton I V (-lam)
        (fun x ↦ -(p x + 4 / (Module.finrank ℝ E : ℝ))) := by
  rw [isConformalRicciSoliton_iff, TauCeti.Manifold.isConformalRicciSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  have hr :
      (2 * -lam - (-(p x + 4 / (Module.finrank ℝ E : ℝ)) + 2 / (Module.finrank ℝ E : ℝ))) *
          inner ℝ u v =
        -((2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v) := by ring
  rw [hr]; constructor <;> intro h <;> linarith

/-- An **almost conformal gradient Ricci soliton** with smooth potential `f : M → ℝ`, smooth
soliton function `λ : M → ℝ`, and pressure field `p : M → ℝ`, satisfying
`Hess f + Ric = (λ - (p / 2 + 1 / dim M)) g`. -/
structure IsAlmostConformalGradientRicciSoliton (f lam p : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  contMDiff_lam : ContMDiff I 𝓘(ℝ) ∞ lam
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    hessian I f x u v + (leviCivitaConnection I M).ricciTensor x u v =
      (lam x - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v

/-- Unpacked characterization of `IsAlmostConformalGradientRicciSoliton`. -/
@[simp]
theorem isAlmostConformalGradientRicciSoliton_iff {f lam p : M → ℝ} :
    IsAlmostConformalGradientRicciSoliton I f lam p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ContMDiff I 𝓘(ℝ) ∞ lam ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v + (leviCivitaConnection I M).ricciTensor x u v =
          (lam x - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Equivalence between `IsAlmostConformalGradientRicciSoliton I f lam p` and
`IsAlmostConformalRicciSoliton I (mgradient I f) lam p`. -/
theorem isAlmostConformalGradientRicciSoliton_iff_isAlmostConformalRicciSoliton
    {f lam p : M → ℝ} :
    IsAlmostConformalGradientRicciSoliton I f lam p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ IsAlmostConformalRicciSoliton I (mgradient I f) lam p := by
  let instMan : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  rw [isAlmostConformalGradientRicciSoliton_iff, isAlmostConformalRicciSoliton_iff]
  have hr (x : M) (u v : TangentSpace I x) :
      (2 * lam x - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v =
        2 * ((lam x - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v) := by ring
  constructor
  · rintro ⟨hf, hlam, heq⟩
    refine ⟨hf, contMDiff_mgradient hf, hlam, fun x u v ↦ ?_⟩
    rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v, hr, ← heq x u v]; ring
  · rintro ⟨hf, _, hlam, heq⟩
    refine ⟨hf, hlam, fun x u v ↦ ?_⟩
    have h1 := heq x u v
    rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v, hr] at h1; linarith

/-- A **conformal gradient Ricci soliton** with constant parameter `λ : ℝ`:
`Hess f + Ric = (λ - (p / 2 + 1 / dim M)) g`. -/
def IsConformalGradientRicciSoliton (f : M → ℝ) (lam : ℝ) (p : M → ℝ) : Prop :=
  IsAlmostConformalGradientRicciSoliton I f (fun _ ↦ lam) p

/-- Unfolding lemma for `IsConformalGradientRicciSoliton`. -/
theorem isConformalGradientRicciSoliton_def {f : M → ℝ} {lam : ℝ} {p : M → ℝ} :
    IsConformalGradientRicciSoliton I f lam p ↔
      IsAlmostConformalGradientRicciSoliton I f (fun _ ↦ lam) p := Iff.rfl

/-- Unpacked characterization of `IsConformalGradientRicciSoliton`. -/
@[simp]
theorem isConformalGradientRicciSoliton_iff {f : M → ℝ} {lam : ℝ} {p : M → ℝ} :
    IsConformalGradientRicciSoliton I f lam p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v + (leviCivitaConnection I M).ricciTensor x u v =
          (lam - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v := by
  simp [isConformalGradientRicciSoliton_def, contMDiff_const]

/-- A conformal gradient Ricci soliton defines a conformal Ricci soliton with `V = grad f`. -/
theorem IsConformalGradientRicciSoliton.toIsConformalRicciSoliton {f : M → ℝ} {lam : ℝ}
    {p : M → ℝ} (h : IsConformalGradientRicciSoliton I f lam p) :
    IsConformalRicciSoliton I (mgradient I f) lam p :=
  ((isAlmostConformalGradientRicciSoliton_iff_isAlmostConformalRicciSoliton I).mp h).2

/-- At pressure `p = -2 / dim M`, a conformal gradient Ricci soliton reduces to an ordinary
gradient Ricci soliton `Hess f + Ric = λ g`. -/
theorem isConformalGradientRicciSoliton_neg_two_div_finrank_iff {f : M → ℝ} {lam : ℝ} :
    IsConformalGradientRicciSoliton I f lam (fun _ ↦ -(2 / (Module.finrank ℝ E : ℝ))) ↔
      TauCeti.Manifold.IsGradientRicciSoliton I f lam := by
  rw [isConformalGradientRicciSoliton_iff, TauCeti.Manifold.isGradientRicciSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  have hr : (lam - (-(2 / (Module.finrank ℝ E : ℝ)) / 2 + 1 / (Module.finrank ℝ E : ℝ))) *
      inner ℝ u v = lam * inner ℝ u v := by ring
  rw [hr, add_comm]

/-- The covariant derivative `(∇_u Q) v` of the Ricci operator `Q`, characterized by metric
duality `⟪(∇_u Q) v, w⟫ = (∇_u Ric)(v, w)`. -/
def covDerivRicciOperator (x : M) (u v : TangentSpace I x) : TangentSpace I x :=
  rieszDual (I := I) x (((leviCivitaConnection I M).derivRicciTensor x v).flip u)

variable {I}

/-- Unfolding lemma for `covDerivRicciOperator`. -/
theorem covDerivRicciOperator_def (x : M) (u v : TangentSpace I x) :
    covDerivRicciOperator I x u v =
      rieszDual (I := I) x (((leviCivitaConnection I M).derivRicciTensor x v).flip u) := by
  rw [covDerivRicciOperator]

/-- Metric duality for the covariant derivative of the Ricci operator:
`⟪(∇_u Q) v, w⟫ = (∇_u Ric)(v, w)`. -/
@[simp]
theorem inner_covDerivRicciOperator (x : M) (u v w : TangentSpace I x) :
    inner ℝ (covDerivRicciOperator I x u v) w =
      (leviCivitaConnection I M).derivRicciTensor x v w u := by
  rw [covDerivRicciOperator_def, inner_rieszDual]; rfl

private theorem mdifferentiableAt_ricciOperator_apply
    {V : Π y : M, TangentSpace I y} {x : M} (hV : MDiffAt (T% V) x) :
    MDiffAt (T% (fun y ↦ ricciOperator I y (V y))) x := by
  let instMan : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  let hx : x ∈ (chartAt H x).source := mem_chart_source H x
  let hopen : IsOpen (chartAt H x).source := (chartAt H x).open_source
  -- Step 1: express `Q V` locally in the chart frame using the inverse Gram matrix.
  let c : Fin (Module.finrank ℝ E) → M → ℝ := fun i y ↦
    ∑ j, chartInvGramMatrix (I := I) x y i j *
      cov.ricciTensor y (V y) (chartLocalFrame (I := I) x j y)
  have hframe_md : ∀ j : Fin (Module.finrank ℝ E),
      MDiffAt (T% (chartLocalFrame (I := I) x j)) x := fun j ↦
    ((by simpa only [TangentBundle.trivializationAt_baseSet] using
      contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j :
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ _ _).contMDiffAt
      (hopen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hGinv_md : ∀ i j : Fin (Module.finrank ℝ E),
      MDiffAt (fun y ↦ chartInvGramMatrix (I := I) x y i j) x := fun i j ↦
    ((by simpa only [TangentBundle.trivializationAt_baseSet] using
      contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) x i j :
      ContMDiffOn I 𝓘(ℝ) ∞ _ _).contMDiffAt
      (hopen.mem_nhds hx)).mdifferentiableAt (by simp)
  -- Step 2: deduce differentiability of the frame expansion and transfer by local equality.
  have hc_md : ∀ i : Fin (Module.finrank ℝ E), MDiffAt (c i) x := fun i ↦ by
    simpa only [c, Finset.sum_fn, Pi.mul_apply] using MDifferentiableAt.sum fun j _ ↦
      (hGinv_md i j).mul (cov.mdifferentiableAt_ricciTensor_apply hV (hframe_md j))
  have hsec : MDiffAt (T% (fun y ↦ ∑ i : Fin (Module.finrank ℝ E),
      c i y • chartLocalFrame (I := I) x i y)) x := by
    simpa only [Finset.sum_fn, Pi.smul_apply'] using
      MDifferentiableAt.sum_section (s := Finset.univ)
        fun i _ ↦ (hc_md i).smul_section (hframe_md i)
  refine hsec.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hriesz := rieszDual_eq_sum_chartLocalFrame (I := I) x hy
    ((cov.ricciTensor y (V y)).toContinuousLinearMap)
  have heq : ricciOperator I y (V y) = ∑ i, c i y • chartLocalFrame (I := I) x i y := by
    dsimp only [cov] at hriesz; rw [ricciOperator_def, hriesz]; rfl
  exact TotalSpace.ext rfl (heq_of_eq heq)

/-- Covariant-derivative formula for the Ricci operator along a section differentiable at `x`:
`(∇_u Q)(V x) = ∇_u (Q V) - Q(∇_u V)`. -/
theorem covDerivRicciOperator_eq_covDeriv
    {V : Π y : M, TangentSpace I y} {x : M} (hV : MDiffAt (T% V) x)
    (u : TangentSpace I x) :
    covDerivRicciOperator I x u (V x) =
      leviCivitaConnection I M (fun y ↦ ricciOperator I y (V y)) x u -
        ricciOperator I x (leviCivitaConnection I M V x u) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  apply ext_inner_right ℝ; intro w
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hWd : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have hm := hmc.mvfderiv_inner_eq (FiberBundle.extend E u)
    (mdifferentiableAt_ricciOperator_apply hV) hWd
  simp only [FiberBundle.extend_apply_self] at hm
  have hfun : (fun y ↦ inner ℝ (ricciOperator I y (V y)) (W y)) =
      fun y ↦ cov.ricciTensor y (V y) (W y) := funext fun y ↦ inner_ricciOperator I y (V y) (W y)
  rw [hfun] at hm
  rw [inner_covDerivRicciOperator, inner_sub_left, ← hWx,
    cov.derivRicciTensor_apply hV hWd u, hm, inner_ricciOperator, inner_ricciOperator]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mvfderiv_sub_const_apply {f : M → ℝ} {x : M} (hf : MDiffAt f x) (c : ℝ)
    (u : TangentSpace I x) :
    mvfderiv I (fun z ↦ f z - c) x u = mvfderiv I f x u := by
  have hfun : (fun z : M ↦ f z - c) = f - fun _ : M ↦ c := rfl
  rw [hfun, mvfderiv_sub hf (mdifferentiableAt_const (c := c)), sub_apply,
    mvfderiv_const, zero_apply, sub_zero]

private theorem secondCovariantDerivative_mgradient_eq_of_soliton
    {f lam p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam p)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
        (mgradient I f) x u v =
      mvfderiv I (fun z ↦ lam z - p z / 2) x u • v - covDerivRicciOperator I x u v := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  -- Step 1: set `c = λ - (p / 2 + 1 / dim M)`, so `dc = d(λ - p / 2)`.
  let c : M → ℝ := fun z ↦ lam z - (p z / 2 + 1 / (Module.finrank ℝ E : ℝ))
  have hcd : MDiffAt c x :=
    (hsol.contMDiff_lam.sub ((hp.div_const 2).add contMDiff_const)).mdifferentiableAt (by simp)
  have hdiff_c : mvfderiv I c x u = mvfderiv I (fun z ↦ lam z - p z / 2) x u := by
    have hfun : c = fun z ↦ (lam z - p z / 2) - 1 / (Module.finrank ℝ E : ℝ) := by
      funext z; dsimp only [c]; ring
    have hmd : MDiffAt (fun z ↦ lam z - p z / 2) x :=
      (hsol.contMDiff_lam.sub (hp.div_const 2)).mdifferentiableAt (by simp)
    rw [hfun, mvfderiv_sub_const_apply hmd]
  -- Step 2: test against an arbitrary tangent vector `w`, extending `v, w` to smooth sections.
  apply ext_inner_right ℝ; intro w
  obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hWd : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have hsec := inner_secondCovariantDerivative_mgradient_eq_mvfderiv_hessian hsol.contMDiff hV hWd u
  have hhess : ∀ (y : M) (a b : TangentSpace I y),
      hessian I f y a b = c y * inner ℝ a b - cov.ricciTensor y a b := fun y a b ↦ by
    have hs := hsol.soliton_eq y a b; dsimp only [c, cov]; linarith
  have hfun : (fun y ↦ hessian I f y (V y) (W y)) =
      (c * fun y ↦ inner ℝ (V y) (W y)) - fun y ↦ cov.ricciTensor y (V y) (W y) :=
    funext fun y ↦ hhess y (V y) (W y)
  have hVW_cont : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (V y) (W y)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id) hV hW
  have hVW_md : MDiffAt (fun y ↦ inner ℝ (V y) (W y)) x := hVW_cont.mdifferentiableAt (by simp)
  -- Step 3: differentiate `Hess f (V, W) = c g(V, W) - Ric(V, W)` using metric compatibility.
  have hm := hmc.mvfderiv_inner_eq (FiberBundle.extend E u) hVd hWd
  simp only [FiberBundle.extend_apply_self] at hm
  have hd_mul : mvfderiv I (c * fun y ↦ inner ℝ (V y) (W y)) x u =
      c x * (inner ℝ (cov V x u) (W x) + inner ℝ (V x) (cov W x u)) +
        inner ℝ (V x) (W x) * mvfderiv I c x u := by
    rw [mvfderiv_mul hcd hVW_md, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hm]
  rw [hfun, mvfderiv_sub (hcd.mul hVW_md) (cov.mdifferentiableAt_ricciTensor_apply hVd hWd),
    sub_apply, hd_mul] at hsec
  dsimp only [cov] at hsec hhess
  rw [hhess x ((leviCivitaConnection I M) V x u) (W x),
    hhess x (V x) ((leviCivitaConnection I M) W x u)] at hsec
  have hderivRic := cov.derivRicciTensor_apply hVd hWd u
  rw [hVx, hWx] at hderivRic
  rw [hVx, hWx, hdiff_c] at hsec
  rw [hsec, inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_covDerivRicciOperator]
  dsimp only [cov] at hderivRic; rw [hderivRic]; ring

/-- Curvature identity for the gradient of an almost conformal gradient Ricci soliton `(f, λ, p)`
with smooth pressure `p` on a Riemannian manifold:
`R(u, v) (grad f) = (u (λ - p / 2)) v - (v (λ - p / 2)) u - (∇_u Q) v + (∇_v Q) u`. -/
theorem curvatureTensor_mgradient_eq
    {f lam p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam p)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) =
      mvfderiv I (fun z ↦ lam z - p z / 2) x u • v -
        mvfderiv I (fun z ↦ lam z - p z / 2) x v • u -
        covDerivRicciOperator I x u v + covDerivRicciOperator I x v u := by
  let instMan : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  have ht : cov.IsTorsionFree :=
    (cov.isTorsionFree_iff_torsion_eq_zero).2 (torsion_leviCivitaConnection_eq_zero I)
  have hric := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht
    (contMDiff_mgradient hsol.contMDiff) x u v
  rw [secondCovariantDerivative_mgradient_eq_of_soliton hp hsol x u v,
    secondCovariantDerivative_mgradient_eq_of_soliton hp hsol x v u] at hric
  rw [← hric]; abel

/-- Gradient curvature identity for constant conformal pressure `p = p₀`:
`R(u, v) (grad f) = (u λ) v - (v λ) u - (∇_u Q) v + (∇_v Q) u`. -/
theorem curvatureTensor_mgradient_eq_of_const_pressure
    {f lam : M → ℝ} (p₀ : ℝ)
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam (fun _ ↦ p₀))
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) =
      mvfderiv I lam x u • v - mvfderiv I lam x v • u -
        covDerivRicciOperator I x u v + covDerivRicciOperator I x v u := by
  have h := curvatureTensor_mgradient_eq (contMDiff_const (c := p₀)) hsol x u v
  have hlam : MDiffAt lam x := hsol.contMDiff_lam.mdifferentiableAt (by simp)
  rwa [mvfderiv_sub_const_apply hlam (p₀ / 2) u, mvfderiv_sub_const_apply hlam (p₀ / 2) v] at h

omit [T2Space M] in
private theorem contMDiff_of_isConcurrent {V : Π x : M, TangentSpace I x}
    (hV : (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V) :
    CMDiff ∞ (T% V) :=
  hV.isConcircularWith.isTorseFormingWith.contMDiff

omit [T2Space M] in
private theorem leviCivitaConnection_eq_of_isConcurrent {V : Π x : M, TangentSpace I x}
    (hV : (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V)
    (x : M) (u : TangentSpace I x) : leviCivitaConnection I M V x u = u := by
  let g := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨hVsmooth, hcov⟩ := (g.isConcurrent_iff V).mp hV
  have hmc : IsMetricCompatible (M := M) (V := TangentSpace I) g.leviCivitaConnection := by
    rw [CovariantDerivative.isMetricCompatible_iff]
    intro z X σ τ hX hσ hτ
    have h := g.mvfderiv_inner_eq_leviCivitaConnection hX hσ hτ
    simp only [g, Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at h
    exact h
  have hLC1 : g.leviCivitaConnection.IsLeviCivitaConnection := ⟨hmc, g.torsion_leviCivitaConnection⟩
  have hLC2 : (leviCivitaConnection I M).IsLeviCivitaConnection :=
    isLeviCivitaConnection_leviCivitaConnection I
  rw [← hLC1.uniqueness I hLC2 (hVsmooth.mdifferentiableAt (by simp)) u, hcov x u]

omit [T2Space M] in
/-- For a concurrent vector field `V` (`∇_u V = u`), the metric Lie derivative satisfies
`𝓛_V g = 2 g`. -/
theorem lieDerivMetric_eq_of_isConcurrent {V : Π x : M, TangentSpace I x}
    (hV : (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V)
    (x : M) (u v : TangentSpace I x) : lieDerivMetric I V x u v = 2 * inner ℝ u v := by
  rw [lieDerivMetric_apply, leviCivitaConnection_eq_of_isConcurrent hV x u,
    leviCivitaConnection_eq_of_isConcurrent hV x v]; ring

omit [T2Space M] in
private theorem contMDiff_norm_sq_of_isConcurrent {V : Π x : M, TangentSpace I x}
    (hV : (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖V x‖ ^ 2) := by
  have hVsmooth := contMDiff_of_isConcurrent hV
  have hnorm : (fun x ↦ ‖V x‖ ^ 2) = fun x ↦ inner ℝ (V x) (V x) :=
    funext fun x ↦ (real_inner_self_eq_norm_sq (V x)).symm
  rw [hnorm]
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
    (b := id) hVsmooth hVsmooth

omit [T2Space M] in
/-- The half-squared norm `(1 / 2) ‖V‖²` of a concurrent vector field is smooth. -/
theorem contMDiff_half_norm_sq_of_isConcurrent {V : Π x : M, TangentSpace I x}
    (hV : (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (1 / 2 : ℝ) * ‖V x‖ ^ 2) :=
  contMDiff_const.mul (contMDiff_norm_sq_of_isConcurrent hV)

private theorem secondCovariantDerivative_eq_zero_of_isConcurrent {V : Π x : M, TangentSpace I x}
    (hV : (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
        V x u v = 0 := by
  let cov := leviCivitaConnection I M
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  rw [← hWx, cov.secondCovariantDerivative_apply cov (contMDiff_of_isConcurrent hV) x hW]
  have hfun : (fun y ↦ cov V y (W y)) = W :=
    funext fun y ↦ leviCivitaConnection_eq_of_isConcurrent hV y (W y)
  rw [hfun, leviCivitaConnection_eq_of_isConcurrent hV x (cov W x u), sub_self]

/-- For a concurrent vector field `V`, the Hessian of `f = (1 / 2) ‖V‖²` equals the metric:
`Hess((1 / 2) ‖V‖²) = g`. -/
theorem hessian_half_norm_sq_of_isConcurrent {V : Π x : M, TangentSpace I x}
    (hV : (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V)
    (x : M) (u v : TangentSpace I x) :
    hessian I (fun y ↦ (1 / 2 : ℝ) * ‖V y‖ ^ 2) x u v = inner ℝ u v := by
  have hsmul : (fun y ↦ (1 / 2 : ℝ) * ‖V y‖ ^ 2) = (1 / 2 : ℝ) • fun y ↦ ‖V y‖ ^ 2 := rfl
  rw [hsmul, hessian_smul I (1 / 2 : ℝ) ((contMDiff_norm_sq_of_isConcurrent hV).of_le (by simp))
      x u v, (isMetricCompatible_leviCivitaConnection I).hessian_norm_sq
      (contMDiff_of_isConcurrent hV) x u v,
    secondCovariantDerivative_eq_zero_of_isConcurrent hV x u v,
    leviCivitaConnection_eq_of_isConcurrent hV x u,
    leviCivitaConnection_eq_of_isConcurrent hV x v, inner_zero_left, mul_zero, zero_add]; ring

/-- On any Riemannian manifold, an almost conformal Ricci soliton `(V, λ, p)` with concurrent
potential vector field `V` satisfies `Ric = (λ - 1 - (p / 2 + 1 / dim M)) g`. -/
theorem ricciTensor_eq_of_isConcurrent_isAlmostConformalRicciSoliton
    {V : Π x : M, TangentSpace I x} {lam p : M → ℝ}
    (hV : (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V)
    (hsol : IsAlmostConformalRicciSoliton I V lam p) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      (lam x - 1 - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v := by
  have hs := hsol.soliton_eq x u v
  rw [lieDerivMetric_eq_of_isConcurrent hV x u v] at hs
  linear_combination (1 / 2 : ℝ) * hs

/-- Any smooth Riemannian manifold admitting an almost conformal Ricci soliton with a concurrent
potential vector field is Einstein (`CovariantDerivative.IsEinstein`). -/
theorem isEinstein_of_isConcurrent_isAlmostConformalRicciSoliton
    {V : Π x : M, TangentSpace I x} {lam p : M → ℝ}
    (hV : (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V)
    (hsol : IsAlmostConformalRicciSoliton I V lam p) :
    (leviCivitaConnection I M).IsEinstein := by
  set cov := leviCivitaConnection I M
  rw [cov.isEinstein_iff]
  intro x
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (TangentSpace I x)) with hn | hn
  · rw [cov.isEinsteinAt_iff]; ext u v
    have hsub : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp hn
    rw [hsub.elim u 0]; simp
  · rw [cov.isEinsteinAt_iff_exists_ricciTensor_eq_smul x hn]
    refine ⟨lam x - 1 - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ)), ?_⟩
    ext u v; exact ricciTensor_eq_of_isConcurrent_isAlmostConformalRicciSoliton hV hsol x u v

/-- General Riemannian reduction for concurrent potential fields: an almost conformal Ricci
soliton `(V, λ, p)` with concurrent vector field `V` is an almost conformal gradient Ricci soliton
with potential `f = (1 / 2) ‖V‖²`. -/
theorem isAlmostConformalGradientRicciSoliton_of_isConcurrent
    {V : Π x : M, TangentSpace I x} {lam p : M → ℝ}
    (hV : (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V)
    (hsol : IsAlmostConformalRicciSoliton I V lam p) :
    IsAlmostConformalGradientRicciSoliton I (fun x ↦ (1 / 2 : ℝ) * ‖V x‖ ^ 2) lam p := by
  refine ⟨contMDiff_half_norm_sq_of_isConcurrent hV, hsol.contMDiff_lam, fun x u v ↦ ?_⟩
  rw [hessian_half_norm_sq_of_isConcurrent hV x u v,
    ricciTensor_eq_of_isConcurrent_isAlmostConformalRicciSoliton hV hsol x u v]; ring

end RiemannianTheory

end RiemannianGeometry
