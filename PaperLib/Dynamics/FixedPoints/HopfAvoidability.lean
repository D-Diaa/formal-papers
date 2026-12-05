module

public import PaperLib.Dynamics.FixedPoints.DyadicIndex
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Hopf's Zero-Index Avoidability Theorem and Radial Push-Off Perturbations

Isolated and avoidable fixed points (germ and admissible-pair formulations), their locally compact
Hausdorff bridge, Hopf's radial push-off homotopy, 1D triangular bump and sign-constancy/attractor
criteria, `Dynamics.HasHopfAvoidability`, and Hopf's theorem on $\mathbb{R}$.

## Main declarations

- `Dynamics.IsIsolatedFixedPt`, `Dynamics.IsAvoidablePerturbationOn`, `Dynamics.IsAvoidableFixedPt`,
  `Dynamics.IsAvoidableFixedPtAt`, `Dynamics.IsIsolatedFixedPtOn`, `Dynamics.IsAvoidableFixedPtOn`,
  `Dynamics.IsAvoidableFixedPt.isAvoidableFixedPtOn`: isolation, avoidability, and LCH bridge.
- `Dynamics.radialPushOffHomotopy`, `Dynamics.localTriangularBump`,
  `Dynamics.isAvoidableFixedPt_Ioo_iff`, `Dynamics.HasPositiveIndexSignAtZero`,
  `Dynamics.IsTopologicalAttractorAtZero`, `Dynamics.IsAvoidableOrRepellingAtZero`.
- `Dynamics.HasHopfAvoidability`, `Dynamics.isAvoidableFixedPtOn_iff_fixedPointIndex_eq_zero`,
  `Dynamics.instHasHopfAvoidabilityReal`: Hopf's zero-index equivalence and $\mathbb{R}$ model.
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology

section IsolatedAndAvoidableFixedPoints
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- Isolated fixed point $p \in X$ of $f$: $f(p) = p$ and $\mathrm{Fix}(f) \cap W = \{p\}$
locally. -/
def IsIsolatedFixedPt (f : X → X) (p : X) : Prop :=
  IsFixedPt f p ∧ ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ fixedPoints f ∩ W = {p}

/-- Definitional equality for `Dynamics.IsIsolatedFixedPt`. -/
theorem isIsolatedFixedPt_def (f : X → X) (p : X) : IsIsolatedFixedPt f p =
    (IsFixedPt f p ∧ ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ fixedPoints f ∩ W = {p}) := rfl

/-- Characterization of `Dynamics.IsIsolatedFixedPt`. -/
@[simp, grind =] theorem isIsolatedFixedPt_iff {f : X → X} {p : X} : IsIsolatedFixedPt f p ↔
    IsFixedPt f p ∧ ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ fixedPoints f ∩ W = {p} := Iff.rfl

/-- An isolated fixed point of $f$ is in particular a fixed point of $f$. -/
theorem IsIsolatedFixedPt.isFixedPt {f : X → X} {p : X} (h : IsIsolatedFixedPt f p) :
    IsFixedPt f p := h.1

/-- Homeomorphism conjugacy preserves isolated fixed points. -/
theorem IsIsolatedFixedPt.map_homeomorph {f : X → X} {p : X} (h : IsIsolatedFixedPt f p)
    (e : X ≃ₜ Y) : IsIsolatedFixedPt (e ∘ f ∘ e.symm) (e p) := by
  rcases h with ⟨hfp, W, hW, hpW, hfix⟩
  refine ⟨by simp [Function.IsFixedPt, hfp.eq], e '' W, e.isOpenMap W hW, mem_image_of_mem e hpW,
    Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨by rw [mem_fixedPoints, IsFixedPt]; simp [hfp.eq], mem_image_of_mem e hpW⟩)⟩
  rintro y ⟨hyfix, x, hxW, rfl⟩
  have hxf : x ∈ fixedPoints f := e.injective (by simpa [Function.IsFixedPt] using hyfix)
  simp [mem_singleton_iff.mp (hfix.subset ⟨hxf, hxW⟩)]

/-- Conjugacy equivalence for `IsIsolatedFixedPt` along $e : X \simeq_{\mathrm{top}} Y$. -/
theorem isIsolatedFixedPt_conj_iff (f : X → X) (p : X) (e : X ≃ₜ Y) :
    IsIsolatedFixedPt (e ∘ f ∘ e.symm) (e p) ↔ IsIsolatedFixedPt f p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_homeomorph e⟩
  convert h.map_homeomorph e.symm; · ext x; simp
  · exact (e.symm_apply_apply p).symm

/-- Avoiding perturbation $g$ of $f$ on $W$: continuous on $W$, $g = f$ outside $W$, fixed-point
free on $W$. -/
def IsAvoidablePerturbationOn (f : X → X) (W : Set X) (g : X → X) : Prop :=
  ContinuousOn g W ∧ (∀ x ∉ W, g x = f x) ∧ fixedPoints g ∩ W = ∅

/-- Definitional equality for `Dynamics.IsAvoidablePerturbationOn`. -/
theorem isAvoidablePerturbationOn_def (f : X → X) (W : Set X) (g : X → X) :
    IsAvoidablePerturbationOn f W g =
      (ContinuousOn g W ∧ (∀ x ∉ W, g x = f x) ∧ fixedPoints g ∩ W = ∅) := rfl

/-- Characterization of `Dynamics.IsAvoidablePerturbationOn`. -/
@[simp, grind =] theorem isAvoidablePerturbationOn_iff (f : X → X) (W : Set X) (g : X → X) :
    IsAvoidablePerturbationOn f W g ↔
      ContinuousOn g W ∧ (∀ x ∉ W, g x = f x) ∧ fixedPoints g ∩ W = ∅ := Iff.rfl

/-- Neighborhood-germ avoidability of an isolated fixed point $p \in U$ on open $U \subseteq X$. -/
def IsAvoidableFixedPt (f : X → X) (U : Set X) (p : X) : Prop :=
  IsOpen U ∧ p ∈ U ∧ IsIsolatedFixedPt f p ∧ ∀ W : Set X, IsOpen W → p ∈ W → W ⊆ U →
    ∃ H : ℝ → X → X, ContinuousOn (fun q : ℝ × X ↦ H q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ U) ∧
      (∀ x ∈ U, H 0 x = f x) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U \ W, H t x = f x) ∧
      fixedPoints (H 1) ∩ W = ∅

/-- Definitional equality for `Dynamics.IsAvoidableFixedPt`. -/
theorem isAvoidableFixedPt_def (f : X → X) (U : Set X) (p : X) : IsAvoidableFixedPt f U p =
    (IsOpen U ∧ p ∈ U ∧ IsIsolatedFixedPt f p ∧ ∀ W : Set X, IsOpen W → p ∈ W → W ⊆ U →
      ∃ H : ℝ → X → X, ContinuousOn (fun q : ℝ × X ↦ H q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ U) ∧
        (∀ x ∈ U, H 0 x = f x) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U \ W, H t x = f x) ∧
        fixedPoints (H 1) ∩ W = ∅) := rfl

/-- Characterization of `Dynamics.IsAvoidableFixedPt`. -/
@[simp, grind =] theorem isAvoidableFixedPt_iff {f : X → X} {U : Set X} {p : X} :
    IsAvoidableFixedPt f U p ↔ IsOpen U ∧ p ∈ U ∧ IsIsolatedFixedPt f p ∧
      ∀ W : Set X, IsOpen W → p ∈ W → W ⊆ U → ∃ H : ℝ → X → X,
        ContinuousOn (fun q : ℝ × X ↦ H q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ U) ∧ (∀ x ∈ U, H 0 x = f x) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U \ W, H t x = f x) ∧ fixedPoints (H 1) ∩ W = ∅ := Iff.rfl

/-- The neighborhood $U$ in `Dynamics.IsAvoidableFixedPt` is open. -/
theorem IsAvoidableFixedPt.isOpen {f : X → X} {U : Set X} {p : X}
    (h : IsAvoidableFixedPt f U p) : IsOpen U := h.1

/-- The fixed point $p$ in `Dynamics.IsAvoidableFixedPt` belongs to $U$. -/
theorem IsAvoidableFixedPt.mem {f : X → X} {U : Set X} {p : X}
    (h : IsAvoidableFixedPt f U p) : p ∈ U := h.2.1

/-- An avoidable fixed point on $U$ is an isolated fixed point. -/
theorem IsAvoidableFixedPt.isIsolatedFixedPt {f : X → X} {U : Set X} {p : X}
    (h : IsAvoidableFixedPt f U p) : IsIsolatedFixedPt f p := h.2.2.1

/-- Restriction of `IsAvoidableFixedPt` to a smaller open neighborhood $U' \subseteq U$ of $p$. -/
theorem IsAvoidableFixedPt.mono_open {f : X → X} {U U' : Set X} {p : X}
    (h : IsAvoidableFixedPt f U p) (hU' : IsOpen U') (hp : p ∈ U') (hsub : U' ⊆ U) :
    IsAvoidableFixedPt f U' p := by
  refine ⟨hU', hp, h.isIsolatedFixedPt, fun W hW hpW hWU' ↦ ?_⟩
  obtain ⟨H, hcont, h0, hrel, hfix⟩ := h.2.2.2 W hW hpW (hWU'.trans hsub)
  exact ⟨H, hcont.mono (prod_mono Subset.rfl hsub), fun x hx ↦ h0 x (hsub hx),
    fun t ht x hx ↦ hrel t ht x ⟨hsub hx.1, hx.2⟩, hfix⟩

/-- Neighborhood-basis reduction for `IsAvoidableFixedPt` when $\mathrm{Fix}(f) \cap U = \{p\}$. -/
theorem IsAvoidableFixedPt.of_nhds_basis {f : X → X} {U : Set X} {p : X}
    (hU : IsOpen U) (hpU : p ∈ U) (hfixU : fixedPoints f ∩ U = {p})
    (hloc : ∀ W : Set X, IsOpen W → p ∈ W → W ⊆ U → ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧
      ∃ H : ℝ → X → X, ContinuousOn (fun q : ℝ × X ↦ H q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ U) ∧
        (∀ x ∈ U, H 0 x = f x) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U \ V, H t x = f x) ∧
        fixedPoints (H 1) ∩ V = ∅) : IsAvoidableFixedPt f U p := by
  have hfp : IsFixedPt f p := (hfixU.symm ▸ mem_singleton p).1
  refine ⟨hU, hpU, ⟨hfp, U, hU, hpU, hfixU⟩, fun W hW hpW hWU ↦ ?_⟩
  obtain ⟨V, _, hpV, hVW, H, hcont, h0, hrel, hfixV⟩ := hloc W hW hpW hWU
  refine ⟨H, hcont, h0, fun t ht x hx ↦ hrel t ht x ⟨hx.1, fun hxV ↦ hx.2 (hVW hxV)⟩,
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxH, hxW⟩ ↦ (em (x ∈ V)).elim
      (fun hxV ↦ hfixV.subset ⟨hxH, hxV⟩) fun hxV ↦ ?_⟩
  have hxf : x ∈ fixedPoints f := by
    rw [mem_fixedPoints, IsFixedPt, ← hrel 1 (by simp) x ⟨hWU hxW, hxV⟩]; exact hxH
  exact hxV (mem_singleton_iff.mp (hfixU.subset ⟨hxf, hWU hxW⟩) ▸ hpV)

/-- Homeomorphism conjugacy preserves `IsAvoidableFixedPt`. -/
theorem IsAvoidableFixedPt.map_homeomorph {f : X → X} {U : Set X} {p : X}
    (h : IsAvoidableFixedPt f U p) (e : X ≃ₜ Y) :
    IsAvoidableFixedPt (e ∘ f ∘ e.symm) (e '' U) (e p) := by
  rcases h with ⟨hU, hpU, hiso, havoid⟩
  refine ⟨e.isOpenMap U hU, mem_image_of_mem e hpU, hiso.map_homeomorph e, fun W hW hepW hWU ↦ ?_⟩
  have hpreU : e ⁻¹' W ⊆ U := fun x hx ↦ by
    obtain ⟨x', hx'U, hx'eq⟩ := hWU hx; rwa [← e.injective hx'eq]
  obtain ⟨H, hcont, h0, hrel, hfix⟩ := havoid (e ⁻¹' W) (hW.preimage e.continuous) hepW hpreU
  refine ⟨fun t y ↦ e (H t (e.symm y)), e.continuous.comp_continuousOn (hcont.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)).continuousOn ?_),
    fun _ ⟨x, hxU, hxy⟩ ↦ by subst hxy; simp [h0 x hxU],
    fun t ht _ ⟨⟨x, hxU, hxy⟩, hyW⟩ ↦ by subst hxy; simp [hrel t ht x ⟨hxU, hyW⟩],
    eq_empty_iff_forall_notMem.mpr fun y ⟨hyfix, hyW⟩ ↦ ?_⟩
  · rintro ⟨t, _⟩ ⟨ht, x, hxU, rfl⟩; exact ⟨ht, by simpa using hxU⟩
  · have hxf : e.symm y ∈ fixedPoints (H 1) :=
      e.injective (by simpa [Function.IsFixedPt] using hyfix)
    exact hfix.subset ⟨hxf, by simpa using hyW⟩

/-- Conjugacy equivalence for `IsAvoidableFixedPt` along $e : X \simeq_{\mathrm{top}} Y$. -/
theorem isAvoidableFixedPt_conj_iff (f : X → X) (U : Set X) (p : X) (e : X ≃ₜ Y) :
    IsAvoidableFixedPt (e ∘ f ∘ e.symm) (e '' U) (e p) ↔ IsAvoidableFixedPt f U p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_homeomorph e⟩
  convert h.map_homeomorph e.symm; · ext x; simp
  · ext x; simp
  · exact (e.symm_apply_apply p).symm

/-- Local germ avoidability of $p \in X$ for $f : X \to X$ on some open neighborhood $U$ of $p$. -/
def IsAvoidableFixedPtAt (f : X → X) (p : X) : Prop := ∃ U : Set X, IsAvoidableFixedPt f U p

/-- Definitional equality for `Dynamics.IsAvoidableFixedPtAt`. -/
theorem isAvoidableFixedPtAt_def (f : X → X) (p : X) :
    IsAvoidableFixedPtAt f p = (∃ U : Set X, IsAvoidableFixedPt f U p) := rfl

/-- Characterization of `Dynamics.IsAvoidableFixedPtAt`. -/
@[simp, grind =] theorem isAvoidableFixedPtAt_iff (f : X → X) (p : X) :
    IsAvoidableFixedPtAt f p ↔ ∃ U : Set X, IsAvoidableFixedPt f U p := Iff.rfl

/-- Isolating-closure $1$-admissibility when $\mathrm{Fix}(f) \cap \overline{W} = \{p\}$. -/
theorem isIterateAdmissiblePair_one_of_fixedPoints_inter_closure_eq_singleton
    {f : X → X} {W : Set X} {p : X} (hW : IsOpen W) (hpW : p ∈ W)
    (hcont : ContinuousOn f (closure W)) (hfix : fixedPoints f ∩ closure W = {p}) :
    IsIterateAdmissiblePair 1 f W := by
  have hloc : iterateFixedLocus 1 f W = {p} := by
    ext x; simpa [mem_iterateFixedLocus, Function.iterate_one, IsFixedPt] using
      Set.ext_iff.mp hfix x
  exact ⟨hW, by simpa using hcont, hloc ▸ singleton_subset_iff.mpr hpW, hloc ▸ isCompact_singleton⟩
end IsolatedAndAvoidableFixedPoints

section RadialPushOff
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- Hopf's radial push-off homotopy $f(x) + t \max(0, 1 - \|x - p\| / r) v$ for $r > 0$. -/
noncomputable def radialPushOffHomotopy (f : E → E) (p : E) (r : ℝ) (v : E) (t : ℝ) (x : E) : E :=
  if SignType.sign r = 1 then f x + (t * max 0 (1 - ‖x - p‖ / r)) • v else f x

/-- Definitional equality for `Dynamics.radialPushOffHomotopy`. -/
theorem radialPushOffHomotopy_def (f : E → E) (p : E) (r : ℝ) (v : E) :
    radialPushOffHomotopy f p r v = fun t x ↦
      if SignType.sign r = 1 then f x + (t * max 0 (1 - ‖x - p‖ / r)) • v else f x := rfl

/-- Pointwise evaluation of `Dynamics.radialPushOffHomotopy`. -/
@[grind =] theorem radialPushOffHomotopy_apply (f : E → E) (p : E) (r : ℝ) (v : E) (t : ℝ)
    (x : E) : radialPushOffHomotopy f p r v t x =
      if SignType.sign r = 1 then f x + (t * max 0 (1 - ‖x - p‖ / r)) • v else f x := rfl

/-- Evaluation of `Dynamics.radialPushOffHomotopy` for positive radius $r > 0$. -/
@[simp, grind =] theorem radialPushOffHomotopy_of_pos (f : E → E) (p : E) {r : ℝ} (hr : 0 < r)
    (v : E) (t : ℝ) (x : E) :
    radialPushOffHomotopy f p r v t x = f x + (t * max 0 (1 - ‖x - p‖ / r)) • v := by
  rw [radialPushOffHomotopy_apply, sign_pos hr]; rfl

/-- Evaluation of `Dynamics.radialPushOffHomotopy` for nonpositive radius $r \le 0$. -/
@[simp, grind =] theorem radialPushOffHomotopy_of_nonpos (f : E → E) (p : E) {r : ℝ} (hr : r ≤ 0)
    (v : E) (t : ℝ) (x : E) : radialPushOffHomotopy f p r v t x = f x := by
  rw [radialPushOffHomotopy_apply]
  rcases hr.lt_or_eq with hlt | rfl <;> [rw [sign_neg hlt]; rw [sign_zero]] <;> rfl

/-- At time $t = 0$, `Dynamics.radialPushOffHomotopy` reduces to $f$. -/
@[simp, grind =] theorem radialPushOffHomotopy_zero (f : E → E) (p : E) (r : ℝ) (v : E) (x : E) :
    radialPushOffHomotopy f p r v 0 x = f x := by rcases lt_or_ge 0 r with hr | hr <;> simp [hr]

/-- Joint continuity of `radialPushOffHomotopy` on $[0, 1] \times U$. -/
theorem continuousOn_radialPushOffHomotopy {f : E → E} {U : Set E} (hcont : ContinuousOn f U)
    (p : E) (r : ℝ) (v : E) :
    ContinuousOn (fun q : ℝ × E ↦ radialPushOffHomotopy f p r v q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ U) := by
  rcases lt_or_ge 0 r with hr | hr
  · simp only [radialPushOffHomotopy_of_pos _ _ hr]
    exact (hcont.comp continuous_snd.continuousOn mapsTo_snd_prod).add
      (((continuous_fst.mul (continuous_const.max (continuous_const.sub
        ((continuous_norm.comp (continuous_snd.sub continuous_const)).div_const r)))).smul
        continuous_const).continuousOn)
  · simp only [radialPushOffHomotopy_of_nonpos _ _ hr]
    exact hcont.comp continuous_snd.continuousOn mapsTo_snd_prod

/-- Outside $B(p, r)$ ($r > 0$), `radialPushOffHomotopy` agrees with $f$. -/
theorem radialPushOffHomotopy_eq_self_of_notMem_ball {f : E → E} {p x : E} {r : ℝ} (hr : 0 < r)
    (v : E) (t : ℝ) (hx : x ∉ Metric.ball p r) : radialPushOffHomotopy f p r v t x = f x := by
  have hge : r ≤ ‖x - p‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  simp [hr, max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr hge))]

/-- Fixed-point freeness of `radialPushOffHomotopy f p r v 1` on $B(p, r) \subseteq U$. -/
theorem fixedPoints_radialPushOffHomotopy_one_inter_ball_eq_empty {f : E → E} {U : Set E} {p v : E}
    {r : ℝ} (hr : 0 < r) (hrU : Metric.ball p r ⊆ U)
    (hray : ∀ x ∈ U, ∀ s > (0 : ℝ), f x - x ≠ -(s • v)) :
    fixedPoints (radialPushOffHomotopy f p r v 1) ∩ Metric.ball p r = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x ⟨hxH, hxb⟩ ↦ ?_
  have hlt : ‖x - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hxb
  have hs : 0 < max (0 : ℝ) (1 - ‖x - p‖ / r) :=
    lt_max_of_lt_right (sub_pos.mpr ((div_lt_one hr).mpr hlt))
  rw [mem_fixedPoints, IsFixedPt, radialPushOffHomotopy_of_pos _ _ hr, one_mul] at hxH
  exact hray x (hrU hxb) _ hs
    (eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hxH, sub_self]))

/-- Radial push-off avoidability criterion when $f(x) - x \notin -\mathbb{R}_{>0} v$ on $U$. -/
theorem isAvoidableFixedPt_of_displacement_not_neg_smul {f : E → E} {U : Set E} {p v : E}
    (hU : IsOpen U) (hpU : p ∈ U) (hfixU : fixedPoints f ∩ U = {p}) (hcont : ContinuousOn f U)
    (hray : ∀ x ∈ U, ∀ s > (0 : ℝ), f x - x ≠ -(s • v)) : IsAvoidableFixedPt f U p := by
  refine IsAvoidableFixedPt.of_nhds_basis hU hpU hfixU fun W hW hpW hWU ↦ ?_
  obtain ⟨r, hrpos, hrW⟩ := Metric.isOpen_iff.mp hW p hpW
  exact ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self hrpos, hrW,
    radialPushOffHomotopy f p r v, continuousOn_radialPushOffHomotopy hcont p r v,
    fun x _ ↦ radialPushOffHomotopy_zero f p r v x,
    fun t _ _ hx ↦ radialPushOffHomotopy_eq_self_of_notMem_ball hrpos v t hx.2,
    fixedPoints_radialPushOffHomotopy_one_inter_ball_eq_empty hrpos (hrW.trans hWU) hray⟩
end RadialPushOff

section OneDimSignAndAttractorCriteria
/-- Local triangular bump function $\max(0, \eta - |x - p|)$ supported on $(p - \eta, p + \eta)$. -/
def localTriangularBump (p η x : ℝ) : ℝ := max 0 (η - |x - p|)

/-- Definitional equality for `Dynamics.localTriangularBump`. -/
theorem localTriangularBump_def (p η : ℝ) :
    localTriangularBump p η = fun x ↦ max 0 (η - |x - p|) := rfl

/-- Pointwise evaluation of `Dynamics.localTriangularBump`. -/
@[grind =] theorem localTriangularBump_apply (p η x : ℝ) :
    localTriangularBump p η x = max 0 (η - |x - p|) := rfl

/-- Evaluating `Dynamics.localTriangularBump` at its center $p$ gives $\max(0, \eta)$. -/
@[simp, grind =] theorem localTriangularBump_self (p η : ℝ) :
    localTriangularBump p η p = max 0 η := by simp [localTriangularBump_apply]

/-- Continuity of `localTriangularBump p η`. -/
@[continuity, fun_prop] theorem continuous_localTriangularBump (p η : ℝ) :
    Continuous (localTriangularBump p η) := by rw [localTriangularBump_def]; fun_prop

/-- Outside $(p - \eta, p + \eta)$, `localTriangularBump p η x` vanishes. -/
theorem localTriangularBump_eq_zero_of_notMem_Ioo {p η x : ℝ} (hx : x ∉ Ioo (p - η) (p + η)) :
    localTriangularBump p η x = 0 := by
  rw [localTriangularBump_apply]; refine max_eq_left ?_
  have hge : η ≤ |x - p| := by
    rw [← not_lt, abs_sub_lt_iff]; intro h; exact hx ⟨by linarith [h.2], by linarith [h.1]⟩
  linarith

/-- Inside $(p - \eta, p + \eta)$, `localTriangularBump p η x` is strictly positive. -/
theorem localTriangularBump_pos_of_mem_Ioo {p η x : ℝ} (hx : x ∈ Ioo (p - η) (p + η)) :
    0 < localTriangularBump p η x := by
  rw [localTriangularBump_apply]; refine lt_max_of_lt_right ?_
  have hlt : |x - p| < η := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩; linarith

private lemma isAvoidableFixedPt_of_sign_on_punctured_helper {f : ℝ → ℝ} {U : Set ℝ} {p : ℝ}
    (hU : IsOpen U) (hpU : p ∈ U) (hfp : IsFixedPt f p) (hcont : ContinuousOn f U)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (hsign : ∀ x ∈ U, x ≠ p → 0 < s * (f x - x)) :
    IsAvoidableFixedPt f U p := by
  have hfixU : fixedPoints f ∩ U = {p} := Subset.antisymm (fun x ⟨hxf, hxU⟩ ↦ by
    by_contra hne; exact (hsign x hxU hne).ne' (by rw [mem_fixedPoints.mp hxf, sub_self, mul_zero]))
    (singleton_subset_iff.mpr ⟨hfp, hpU⟩)
  refine IsAvoidableFixedPt.of_nhds_basis hU hpU hfixU fun W hW hpW hWU ↦ ?_
  obtain ⟨r, _, hrW⟩ := Metric.isOpen_iff.mp hW p hpW
  have hIooW : Ioo (p - r) (p + r) ⊆ W := Real.ball_eq_Ioo p r ▸ hrW
  have hcb : Continuous fun q : ℝ × ℝ ↦ q.1 * s * localTriangularBump p r q.2 :=
    (continuous_fst.mul continuous_const).mul
      ((continuous_localTriangularBump p r).comp continuous_snd)
  refine ⟨Ioo (p - r) (p + r), isOpen_Ioo, ⟨by linarith, by linarith⟩, hIooW,
    fun t x ↦ f x + t * s * localTriangularBump p r x,
    (hcont.comp continuous_snd.continuousOn mapsTo_snd_prod).add hcb.continuousOn,
    fun x _ ↦ by simp, fun _ _ _ hx ↦ by
      dsimp only; rw [localTriangularBump_eq_zero_of_notMem_Ioo hx.2, mul_zero, add_zero],
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxH, hxIoo⟩ ↦ ?_⟩
  have hpos : 0 < localTriangularBump p r x := localTriangularBump_pos_of_mem_Ioo hxIoo
  have hge : 0 ≤ s * (f x - x) := (eq_or_ne x p).elim (fun h ↦ by simp [h, hfp.eq])
    fun hne ↦ (hsign x (hWU (hIooW hxIoo)) hne).le
  have hx_eq : f x + 1 * s * localTriangularBump p r x = x := mem_fixedPoints.mp hxH
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have h_eq : s * (f x - x) + localTriangularBump p r x = 0 := by
    calc s * (f x - x) + localTriangularBump p r x
      = s * (f x + 1 * s * localTriangularBump p r x - x) +
          (1 - s * s) * localTriangularBump p r x := by ring
    _ = 0 := by rw [hx_eq, hss, sub_self, mul_zero, sub_self, zero_mul, add_zero]
  linarith

/-- Avoidability criterion on $U \subseteq \mathbb{R}$ when $x < f(x)$ on $U \setminus \{p\}$. -/
theorem isAvoidableFixedPt_of_gt_on_punctured {f : ℝ → ℝ} {U : Set ℝ} {p : ℝ}
    (hU : IsOpen U) (hpU : p ∈ U) (hfp : IsFixedPt f p) (hcont : ContinuousOn f U)
    (hgt : ∀ x ∈ U, x ≠ p → x < f x) : IsAvoidableFixedPt f U p :=
  isAvoidableFixedPt_of_sign_on_punctured_helper hU hpU hfp hcont 1 (Or.inl rfl)
    fun x hx hne ↦ by linarith [hgt x hx hne]

/-- Avoidability criterion on $U \subseteq \mathbb{R}$ when $f(x) < x$ on $U \setminus \{p\}$. -/
theorem isAvoidableFixedPt_of_lt_on_punctured {f : ℝ → ℝ} {U : Set ℝ} {p : ℝ}
    (hU : IsOpen U) (hpU : p ∈ U) (hfp : IsFixedPt f p) (hcont : ContinuousOn f U)
    (hlt : ∀ x ∈ U, x ≠ p → f x < x) : IsAvoidableFixedPt f U p :=
  isAvoidableFixedPt_of_sign_on_punctured_helper hU hpU hfp hcont (-1) (Or.inr rfl)
    fun x hx hne ↦ by linarith [hlt x hx hne]

/-- Sign-change obstruction to avoidability in $\mathbb{R}$. -/
theorem not_isAvoidableFixedPt_of_sign_change {f : ℝ → ℝ} {U : Set ℝ} {p : ℝ}
    (h : ∀ r > 0, Icc (p - r) (p + r) ⊆ U →
      (f (p - r) - (p - r)) * (f (p + r) - (p + r)) < 0) : ¬ IsAvoidableFixedPt f U p := by
  rintro ⟨hU, hpU, _, havoid⟩; obtain ⟨R, hRpos, hRU⟩ := Metric.isOpen_iff.mp hU p hpU
  have hIccU : Icc (p - R / 2) (p + R / 2) ⊆ U :=
    fun x hx ↦ hRU (Real.ball_eq_Ioo p R ▸ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨H, hcont, _, hrel, hfix⟩ := havoid (Ioo (p - R / 2) (p + R / 2)) isOpen_Ioo
    ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self.trans hIccU)
  have hleft : H 1 (p - R / 2) = f (p - R / 2) :=
    hrel 1 (by simp) (p - R / 2) ⟨hIccU ⟨le_rfl, by linarith⟩, fun hx ↦ hx.1.ne rfl⟩
  have hright : H 1 (p + R / 2) = f (p + R / 2) :=
    hrel 1 (by simp) (p + R / 2) ⟨hIccU ⟨by linarith, le_rfl⟩, fun hx ↦ hx.2.ne rfl⟩
  have hH1cont : ContinuousOn (fun x ↦ H 1 x - x) (Icc (p - R / 2) (p + R / 2)) :=
    (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨by simp, hIccU hx⟩).sub continuousOn_id
  have hmul : (H 1 (p - R / 2) - (p - R / 2)) * (H 1 (p + R / 2) - (p + R / 2)) < 0 :=
    hleft ▸ hright ▸ h (R / 2) (half_pos hRpos) hIccU
  obtain ⟨x, hxIcc, hx0⟩ : (0 : ℝ) ∈ (fun x ↦ H 1 x - x) '' Icc (p - R / 2) (p + R / 2) :=
    (mul_neg_iff.mp hmul).elim
      (fun ⟨hp, hn⟩ ↦ intermediate_value_Icc' (by linarith) hH1cont ⟨hn.le, hp.le⟩)
      (fun ⟨hn, hp⟩ ↦ intermediate_value_Icc (by linarith) hH1cont ⟨hn.le, hp.le⟩)
  exact hfix.subset ⟨sub_eq_zero.mp hx0,
    lt_of_le_of_ne hxIcc.1 (by rintro rfl; dsimp at hx0; rw [hx0, zero_mul] at hmul; linarith),
    lt_of_le_of_ne hxIcc.2 (by rintro rfl; dsimp at hx0; rw [hx0, mul_zero] at hmul; linarith)⟩

/-- Strict sign constancy of $f(x) - x$ on a fixed-point-free open interval $(a, b)$. -/
theorem forall_lt_or_forall_gt_of_continuousOn_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Ioo a b)) (hfix : ∀ x ∈ Ioo a b, f x ≠ x) :
    (∀ x ∈ Ioo a b, f x < x) ∨ (∀ x ∈ Ioo a b, x < f x) := by
  by_contra! h; rcases h with ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩
  obtain ⟨z, hz, hfz⟩ := isPreconnected_Ioo.intermediate_value₂ hy hx hcont continuousOn_id hfy hfx
  exact hfix z hz hfz

private lemma sign_dichotomy_punctured_Ioo {f : ℝ → ℝ} {p δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn f (Ioo (p - δ) (p + δ)))
    (hne : ∀ x ∈ Ioo (p - δ) (p + δ), x ≠ p → f x ≠ x) :
    ((∀ x ∈ Ioo (p - δ) p, f x < x) ∨ (∀ x ∈ Ioo (p - δ) p, x < f x)) ∧
      ((∀ x ∈ Ioo p (p + δ), f x < x) ∨ (∀ x ∈ Ioo p (p + δ), x < f x)) :=
  ⟨forall_lt_or_forall_gt_of_continuousOn_Ioo (hcont.mono (Ioo_subset_Ioo le_rfl (by linarith)))
    (fun x hx ↦ hne x ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne),
   forall_lt_or_forall_gt_of_continuousOn_Ioo (hcont.mono (Ioo_subset_Ioo (by linarith) le_rfl))
    (fun x hx ↦ hne x ⟨by linarith [hx.1], hx.2⟩ hx.1.ne')⟩

/-- Sign-constancy characterization of `IsAvoidableFixedPt` on $(p - \delta, p + \delta)$. -/
theorem isAvoidableFixedPt_Ioo_iff {f : ℝ → ℝ} {p δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn f (Ioo (p - δ) (p + δ)))
    (hfix : fixedPoints f ∩ Ioo (p - δ) (p + δ) = {p}) :
    IsAvoidableFixedPt f (Ioo (p - δ) (p + δ)) p ↔
      (∀ x ∈ Ioo (p - δ) (p + δ), x ≠ p → x < f x) ∨
        (∀ x ∈ Ioo (p - δ) (p + δ), x ≠ p → f x < x) := by
  have hp : IsFixedPt f p := ((Set.ext_iff.mp hfix p).mpr rfl).1
  refine ⟨fun havoid ↦ ?_, fun h ↦ h.elim
    (isAvoidableFixedPt_of_gt_on_punctured isOpen_Ioo ⟨by linarith, by linarith⟩ hp hcont)
    (isAvoidableFixedPt_of_lt_on_punctured isOpen_Ioo ⟨by linarith, by linarith⟩ hp hcont)⟩
  obtain ⟨hll | hlg, hrl | hrg⟩ := sign_dichotomy_punctured_Ioo hδ hcont
    fun x hx hxp hfx ↦ hxp ((Set.ext_iff.mp hfix x).mp ⟨hfx, hx⟩)
  · exact Or.inr fun x hx hxp ↦
      (lt_or_gt_of_ne hxp).elim (fun h ↦ hll x ⟨hx.1, h⟩) (fun h ↦ hrl x ⟨h, hx.2⟩)
  · exact absurd havoid (not_isAvoidableFixedPt_of_sign_change fun r _ hsub ↦
      mul_neg_of_neg_of_pos (sub_neg.mpr (hll _ ⟨(hsub ⟨le_rfl, by linarith⟩).1, by linarith⟩))
        (sub_pos.mpr (hrg _ ⟨by linarith, (hsub ⟨by linarith, le_rfl⟩).2⟩)))
  · exact absurd havoid (not_isAvoidableFixedPt_of_sign_change fun r _ hsub ↦
      mul_neg_of_pos_of_neg (sub_pos.mpr (hlg _ ⟨(hsub ⟨le_rfl, by linarith⟩).1, by linarith⟩))
        (sub_neg.mpr (hrl _ ⟨by linarith, (hsub ⟨by linarith, le_rfl⟩).2⟩)))
  · exact Or.inl fun x hx hxp ↦
      (lt_or_gt_of_ne hxp).elim (fun h ↦ hlg x ⟨hx.1, h⟩) (fun h ↦ hrg x ⟨h, hx.2⟩)

/-- One-dimensional positive-index sign condition at $0 \in U$. -/
def HasPositiveIndexSignAtZero (f : ℝ → ℝ) (U : Set ℝ) : Prop :=
  (∀ x ∈ U, x < 0 → x < f x) ∧ (∀ x ∈ U, 0 < x → f x < x)

/-- Definitional equality for `Dynamics.HasPositiveIndexSignAtZero`. -/
theorem hasPositiveIndexSignAtZero_def (f : ℝ → ℝ) (U : Set ℝ) : HasPositiveIndexSignAtZero f U =
    ((∀ x ∈ U, x < 0 → x < f x) ∧ (∀ x ∈ U, 0 < x → f x < x)) := rfl

/-- Characterization of `Dynamics.HasPositiveIndexSignAtZero`. -/
@[simp, grind =] theorem hasPositiveIndexSignAtZero_iff {f : ℝ → ℝ} {U : Set ℝ} :
    HasPositiveIndexSignAtZero f U ↔
      (∀ x ∈ U, x < 0 → x < f x) ∧ (∀ x ∈ U, 0 < x → f x < x) := Iff.rfl

/-- One-dimensional topological attractor condition $|f(x)| < |x|$ on $U \setminus \{0\}$. -/
def IsTopologicalAttractorAtZero (f : ℝ → ℝ) (U : Set ℝ) : Prop := ∀ x ∈ U, x ≠ 0 → |f x| < |x|

/-- Definitional equality for `Dynamics.IsTopologicalAttractorAtZero`. -/
theorem isTopologicalAttractorAtZero_def (f : ℝ → ℝ) (U : Set ℝ) :
    IsTopologicalAttractorAtZero f U = (∀ x ∈ U, x ≠ 0 → |f x| < |x|) := rfl

/-- Characterization of `Dynamics.IsTopologicalAttractorAtZero`. -/
@[simp, grind =] theorem isTopologicalAttractorAtZero_iff {f : ℝ → ℝ} {U : Set ℝ} :
    IsTopologicalAttractorAtZero f U ↔ ∀ x ∈ U, x ≠ 0 → |f x| < |x| := Iff.rfl

/-- Every topological attractor at $0$ on $U$ satisfies `HasPositiveIndexSignAtZero f U`. -/
theorem IsTopologicalAttractorAtZero.hasPositiveIndexSignAtZero {f : ℝ → ℝ} {U : Set ℝ}
    (h : IsTopologicalAttractorAtZero f U) : HasPositiveIndexSignAtZero f U :=
  ⟨fun x hx hlt ↦ by have habs := abs_lt.mp (h x hx hlt.ne); rw [abs_of_neg hlt] at habs; linarith,
   fun x hx hgt ↦ by have habs := abs_lt.mp (h x hx hgt.ne'); rw [abs_of_pos hgt] at habs; linarith⟩

/-- Sign-preserving maps with positive index sign satisfy `IsTopologicalAttractorAtZero`. -/
theorem HasPositiveIndexSignAtZero.isTopologicalAttractorAtZero_of_sign_preserving
    {f : ℝ → ℝ} {U : Set ℝ} (h : HasPositiveIndexSignAtZero f U)
    (hneg : ∀ x ∈ U, x < 0 → f x ≤ 0) (hpos : ∀ x ∈ U, 0 < x → 0 ≤ f x) :
    IsTopologicalAttractorAtZero f U := fun x hx hx0 ↦
  (lt_or_gt_of_ne hx0).elim
    (fun hlt ↦ by rw [abs_of_nonpos (hneg x hx hlt), abs_of_neg hlt]; linarith [h.1 x hx hlt])
    (fun hgt ↦ by rw [abs_of_nonneg (hpos x hx hgt), abs_of_pos hgt]; linarith [h.2 x hx hgt])

/-- Equivalence of positive index sign and topological attraction for sign-preserving maps. -/
theorem hasPositiveIndexSignAtZero_iff_isTopologicalAttractorAtZero_of_sign_preserving
    {f : ℝ → ℝ} {U : Set ℝ} (hneg : ∀ x ∈ U, x < 0 → f x ≤ 0) (hpos : ∀ x ∈ U, 0 < x → 0 ≤ f x) :
    HasPositiveIndexSignAtZero f U ↔ IsTopologicalAttractorAtZero f U :=
  ⟨fun h ↦ h.isTopologicalAttractorAtZero_of_sign_preserving hneg hpos,
    fun h ↦ h.hasPositiveIndexSignAtZero⟩

/-- One-dimensional avoidable-or-repelling sign condition at $0 \in U$. -/
def IsAvoidableOrRepellingAtZero (f : ℝ → ℝ) (U : Set ℝ) : Prop :=
  (∀ x ∈ U, x ≠ 0 → x < f x) ∨ (∀ x ∈ U, x ≠ 0 → f x < x) ∨
    ((∀ x ∈ U, x < 0 → f x < x) ∧ (∀ x ∈ U, 0 < x → x < f x))

/-- Definitional equality for `Dynamics.IsAvoidableOrRepellingAtZero`. -/
theorem isAvoidableOrRepellingAtZero_def (f : ℝ → ℝ) (U : Set ℝ) :
    IsAvoidableOrRepellingAtZero f U = ((∀ x ∈ U, x ≠ 0 → x < f x) ∨ (∀ x ∈ U, x ≠ 0 → f x < x) ∨
      ((∀ x ∈ U, x < 0 → f x < x) ∧ (∀ x ∈ U, 0 < x → x < f x))) := rfl

/-- Characterization of `Dynamics.IsAvoidableOrRepellingAtZero`. -/
@[simp, grind =] theorem isAvoidableOrRepellingAtZero_iff {f : ℝ → ℝ} {U : Set ℝ} :
    IsAvoidableOrRepellingAtZero f U ↔ (∀ x ∈ U, x ≠ 0 → x < f x) ∨ (∀ x ∈ U, x ≠ 0 → f x < x) ∨
      ((∀ x ∈ U, x < 0 → f x < x) ∧ (∀ x ∈ U, 0 < x → x < f x)) := Iff.rfl

/-- Dichotomy on $(-\delta, \delta)$ between positive index sign and `IsAvoidableOrRepellingAtZero`.
-/
theorem not_hasPositiveIndexSignAtZero_iff_isAvoidableOrRepellingAtZero
    {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : ContinuousOn f (Ioo (-δ) δ))
    (hfix : fixedPoints f ∩ Ioo (-δ) δ = {0}) :
    ¬ HasPositiveIndexSignAtZero f (Ioo (-δ) δ) ↔
      IsAvoidableOrRepellingAtZero f (Ioo (-δ) δ) := by
  refine ⟨fun hnot ↦ ?_, fun h ha ↦ ?_⟩
  · have heq : Ioo (0 - δ) (0 + δ) = Ioo (-δ) δ := by simp
    obtain ⟨hll | hlg, hrl | hrg⟩ := sign_dichotomy_punctured_Ioo hδ (heq ▸ hcont)
      fun x hx hx0 hfx ↦ hx0 ((Set.ext_iff.mp hfix x).mp ⟨hfx, heq ▸ hx⟩)
    · exact Or.inr (Or.inl fun x hx hx0 ↦ (lt_or_gt_of_ne hx0).elim
        (fun h ↦ hll x ⟨by simpa using hx.1, h⟩) (fun h ↦ hrl x ⟨h, by simpa using hx.2⟩))
    · exact Or.inr (Or.inr ⟨fun x hx hlt ↦ hll x ⟨by simpa using hx.1, hlt⟩,
        fun x hx hgt ↦ hrg x ⟨hgt, by simpa using hx.2⟩⟩)
    · exact absurd ⟨fun x hx hlt ↦ hlg x ⟨by simpa using hx.1, hlt⟩,
        fun x hx hgt ↦ hrl x ⟨hgt, by simpa using hx.2⟩⟩ hnot
    · exact Or.inl fun x hx hx0 ↦ (lt_or_gt_of_ne hx0).elim
        (fun h ↦ hlg x ⟨by simpa using hx.1, h⟩) (fun h ↦ hrg x ⟨h, by simpa using hx.2⟩)
  · have hm : -δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    have hp : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    rcases h with hgt | hlt | ⟨hneg, _⟩
    · exact (hgt (δ / 2) hp (by linarith)).not_gt (ha.2 (δ / 2) hp (by linarith))
    · exact (hlt (-δ / 2) hm (by linarith)).not_gt (ha.1 (-δ / 2) hm (by linarith))
    · exact (hneg (-δ / 2) hm (by linarith)).not_gt (ha.1 (-δ / 2) hm (by linarith))

/-- Attractor dichotomy on $(-\delta, \delta)$ for sign-preserving continuous maps. -/
theorem not_isTopologicalAttractorAtZero_iff_isAvoidableOrRepellingAtZero
    {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : ContinuousOn f (Ioo (-δ) δ))
    (hfix : fixedPoints f ∩ Ioo (-δ) δ = {0}) (hneg : ∀ x ∈ Ioo (-δ) δ, x < 0 → f x ≤ 0)
    (hpos : ∀ x ∈ Ioo (-δ) δ, 0 < x → 0 ≤ f x) :
    ¬ IsTopologicalAttractorAtZero f (Ioo (-δ) δ) ↔
      IsAvoidableOrRepellingAtZero f (Ioo (-δ) δ) := by
  rw [← hasPositiveIndexSignAtZero_iff_isTopologicalAttractorAtZero_of_sign_preserving hneg hpos,
    not_hasPositiveIndexSignAtZero_iff_isAvoidableOrRepellingAtZero hδ hcont hfix]
end OneDimSignAndAttractorCriteria

section AdmissiblePairAndHopfProperty
variable {X : Type*} [TopologicalSpace X]
/-- Admissible-pair isolation of $p \in W$ for $f : X \to X$ on $W \subseteq X$. -/
def IsIsolatedFixedPtOn (f : X → X) (W : Set X) (p : X) : Prop :=
  IsIterateAdmissiblePair 1 f W ∧ p ∈ W ∧ iterateFixedLocus 1 f W = {p}

/-- Definitional equality for `Dynamics.IsIsolatedFixedPtOn`. -/
theorem isIsolatedFixedPtOn_def (f : X → X) (W : Set X) (p : X) : IsIsolatedFixedPtOn f W p =
    (IsIterateAdmissiblePair 1 f W ∧ p ∈ W ∧ iterateFixedLocus 1 f W = {p}) := rfl

/-- Characterization of `Dynamics.IsIsolatedFixedPtOn`. -/
@[grind =] theorem isIsolatedFixedPtOn_iff (f : X → X) (W : Set X) (p : X) :
    IsIsolatedFixedPtOn f W p ↔
      IsIterateAdmissiblePair 1 f W ∧ p ∈ W ∧ iterateFixedLocus 1 f W = {p} := Iff.rfl

/-- An isolated fixed point on $W$ defines a $1$-admissible pair $(f, W)$. -/
theorem IsIsolatedFixedPtOn.isIterateAdmissiblePair {f : X → X} {W : Set X} {p : X}
    (h : IsIsolatedFixedPtOn f W p) : IsIterateAdmissiblePair 1 f W := h.1

/-- An isolated fixed point $p$ on $W$ belongs to $W$. -/
theorem IsIsolatedFixedPtOn.mem {f : X → X} {W : Set X} {p : X}
    (h : IsIsolatedFixedPtOn f W p) : p ∈ W := h.2.1

/-- The $1$-iterate fixed-point locus of an isolated fixed point $p$ on $W$ is `{p}`. -/
theorem IsIsolatedFixedPtOn.iterateFixedLocus_eq {f : X → X} {W : Set X} {p : X}
    (h : IsIsolatedFixedPtOn f W p) : iterateFixedLocus 1 f W = {p} := h.2.2

/-- Every isolated fixed point of $f$ on $W$ is an isolated fixed point of $f$. -/
theorem IsIsolatedFixedPtOn.isIsolatedFixedPt {f : X → X} {W : Set X} {p : X}
    (h : IsIsolatedFixedPtOn f W p) : IsIsolatedFixedPt f p := by
  have hfp : IsFixedPt f p := ((mem_iterateFixedLocus 1 f W p).mp
    (h.iterateFixedLocus_eq.symm ▸ mem_singleton p)).1
  refine ⟨hfp, W, h.isIterateAdmissiblePair.isOpen, h.mem,
    Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr ⟨hfp, h.mem⟩)⟩
  have hmem : x ∈ iterateFixedLocus 1 f W := ⟨by simpa using hx.1, subset_closure hx.2⟩
  rwa [h.iterateFixedLocus_eq] at hmem

/-- Admissible-pair avoidability of an isolated fixed point $p \in W$ for $f$ on $W$. -/
def IsAvoidableFixedPtOn (f : X → X) (W : Set X) (p : X) : Prop :=
  IsIsolatedFixedPtOn f W p ∧ ∃ H : ℝ → X → X, IsIterateAdmissibleHomotopy 1 H W ∧ H 0 = f ∧
    (∀ x ∉ W, H 1 x = f x) ∧ fixedPoints (H 1) ∩ W = ∅

/-- Definitional equality for `Dynamics.IsAvoidableFixedPtOn`. -/
theorem isAvoidableFixedPtOn_def (f : X → X) (W : Set X) (p : X) : IsAvoidableFixedPtOn f W p =
    (IsIsolatedFixedPtOn f W p ∧ ∃ H : ℝ → X → X, IsIterateAdmissibleHomotopy 1 H W ∧ H 0 = f ∧
      (∀ x ∉ W, H 1 x = f x) ∧ fixedPoints (H 1) ∩ W = ∅) := rfl

/-- Characterization of `Dynamics.IsAvoidableFixedPtOn`. -/
@[simp, grind =] theorem isAvoidableFixedPtOn_iff (f : X → X) (W : Set X) (p : X) :
    IsAvoidableFixedPtOn f W p ↔ IsIsolatedFixedPtOn f W p ∧ ∃ H : ℝ → X → X,
      IsIterateAdmissibleHomotopy 1 H W ∧ H 0 = f ∧ (∀ x ∉ W, H 1 x = f x) ∧
      fixedPoints (H 1) ∩ W = ∅ := Iff.rfl

/-- An avoidable fixed point on $W$ is in particular an isolated fixed point on $W$. -/
theorem IsAvoidableFixedPtOn.isIsolatedFixedPtOn {f : X → X} {W : Set X} {p : X}
    (h : IsAvoidableFixedPtOn f W p) : IsIsolatedFixedPtOn f W p := h.1

/-- Every avoidable fixed point on $W$ admits an avoiding perturbation $H_1$ on $W$. -/
theorem IsAvoidableFixedPtOn.exists_isAvoidablePerturbationOn {f : X → X} {W : Set X} {p : X}
    (h : IsAvoidableFixedPtOn f W p) : ∃ H : ℝ → X → X, IsIterateAdmissibleHomotopy 1 H W ∧
      H 0 = f ∧ IsAvoidablePerturbationOn f W (H 1) := by
  rcases h with ⟨_, H, hH, hH0, hrel, hdisj⟩
  exact ⟨H, hH, hH0, by simpa using hH.at_one.continuousOn.mono subset_closure, hrel, hdisj⟩

/-- Locally compact Hausdorff bridge from `IsAvoidableFixedPt` to `IsAvoidableFixedPtOn`. -/
theorem IsAvoidableFixedPt.isAvoidableFixedPtOn [T2Space X] [LocallyCompactSpace X]
    {f : X → X} {U W : Set X} {p : X} (h : IsAvoidableFixedPt f U p)
    (hiso : IsIsolatedFixedPtOn f W p) : IsAvoidableFixedPtOn f W p := by
  classical
  obtain ⟨K, hKcomp, hp_int, hKWU⟩ :=
    exists_compact_subset (hiso.isIterateAdmissiblePair.isOpen.inter h.isOpen) ⟨hiso.mem, h.mem⟩
  set V : Set X := interior K
  have hKW : K ⊆ W := fun x hx ↦ (hKWU hx).1; have hKU : K ⊆ U := fun x hx ↦ (hKWU hx).2
  obtain ⟨H, hcont, h0, hrel, hfixV⟩ := h.2.2.2 V isOpen_interior hp_int (interior_subset.trans hKU)
  let H_ext : ℝ → X → X := fun t x ↦ if x ∈ K then H t x else f x
  have hcf : ContinuousOn f (closure W) := by simpa using hiso.1.continuousOn
  have hcont_ext : ContinuousOn (fun q : ℝ × X ↦ H_ext q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ closure W) := by
    have hunion : Icc (0 : ℝ) 1 ×ˢ closure W =
        (Icc (0 : ℝ) 1 ×ˢ K) ∪ (Icc (0 : ℝ) 1 ×ˢ (closure W \ V)) := by
      ext ⟨t, x⟩; simp only [mem_prod, mem_union, Set.mem_sdiff]
      exact ⟨fun ⟨ht, hx⟩ ↦ (em (x ∈ K)).elim (fun hxK ↦ Or.inl ⟨ht, hxK⟩)
        (fun hxK ↦ Or.inr ⟨ht, hx, fun hxV ↦ hxK (interior_subset hxV)⟩),
        fun hq ↦ hq.elim (fun ⟨ht, hxK⟩ ↦ ⟨ht, subset_closure (hKW hxK)⟩)
          fun ⟨ht, hx, _⟩ ↦ ⟨ht, hx⟩⟩
    rw [hunion]; refine ContinuousOn.union_of_isClosed
      ((hcont.mono (prod_mono Subset.rfl hKU)).congr fun ⟨_, x⟩ ⟨_, hxK⟩ ↦ by simp [H_ext, hxK])
      ((hcf.comp continuousOn_snd
        fun _ (hq : _ ∈ Icc (0 : ℝ) 1 ×ˢ (closure W \ V)) ↦ hq.2.1).congr
        fun ⟨t, x⟩ ⟨ht, _, hxV⟩ ↦ ?_)
      (isClosed_Icc.prod hKcomp.isClosed)
      (isClosed_Icc.prod (isClosed_closure.sdiff isOpen_interior))
    dsimp only [Function.comp_apply, H_ext]; split_ifs with hxK
    · exact hrel t ht x ⟨hKU hxK, hxV⟩
    · rfl
  have hno_fix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure W, x ∉ V → H_ext t x ≠ x :=
    fun t ht x hxcl hxV hfx ↦ hxV (by
      have heq : H_ext t x = f x := by
        by_cases hxK : x ∈ K <;> simp [H_ext, hxK, hrel t ht x ⟨hKU _, hxV⟩]
      exact (mem_singleton_iff.mp (hiso.iterateFixedLocus_eq ▸
        (mem_iterateFixedLocus 1 f W x).mpr ⟨heq.symm.trans hfx, hxcl⟩)) ▸ hp_int)
  have hsub_V : homotopyIterateFixedLocus 1 H_ext W ⊆ Icc (0 : ℝ) 1 ×ˢ V := fun ⟨t, x⟩ hq ↦
    ⟨hq.1, by by_contra hxV; exact hno_fix t hq.1 x hq.2.1 hxV hq.2.2⟩
  have hcomp : IsCompact (homotopyIterateFixedLocus 1 H_ext W) := by
    refine (isCompact_Icc.prod hKcomp).of_isClosed_subset ?_
      (hsub_V.trans (prod_mono Subset.rfl interior_subset))
    have hS : ContinuousOn (fun q : ℝ × X ↦ (H_ext q.1 q.2, q.2)) (Icc (0 : ℝ) 1 ×ˢ K) :=
      (hcont_ext.mono (prod_mono Subset.rfl (hKW.trans subset_closure))).prodMk continuousOn_snd
    convert hS.preimage_isClosed_of_isClosed (isClosed_Icc.prod hKcomp.isClosed) isClosed_diagonal
      using 1
    ext ⟨t, x⟩; simp only [mem_homotopyIterateFixedLocus, iterate_one, mem_inter_iff, mem_prod,
      mem_preimage, mem_diagonal_iff]
    exact ⟨fun hq ↦ ⟨⟨hq.1, interior_subset (hsub_V ((mem_homotopyIterateFixedLocus 1 H_ext W
      (t, x)).mpr hq)).2⟩, hq.2.2⟩,
      fun ⟨⟨ht, hxK⟩, hfx⟩ ↦ ⟨ht, subset_closure (hKW hxK), hfx⟩⟩
  refine ⟨hiso, H_ext, ⟨hiso.isIterateAdmissiblePair.isOpen, by simpa using hcont_ext,
    hsub_V.trans (prod_mono Subset.rfl (interior_subset.trans hKW)), hcomp⟩,
    by ext x; by_cases hxK : x ∈ K <;> simp [H_ext, hxK, h0 x (hKU _)],
    fun x hxW ↦ by simp [H_ext, show x ∉ K from fun hxK ↦ hxW (hKW hxK)],
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxH, hxW⟩ ↦ (em (x ∈ V)).elim (fun hxV ↦ ?_)
      fun hxV ↦ hno_fix 1 ⟨zero_le_one, le_rfl⟩ x (subset_closure hxW) hxV hxH⟩
  rw [mem_fixedPoints, IsFixedPt] at hxH
  exact hfixV.subset ⟨by
    rw [mem_fixedPoints, IsFixedPt]; simpa [H_ext, interior_subset hxV] using hxH, hxV⟩

/-- Zero-index necessity for any `IsFixedPointIndex` on an avoidable fixed point on $W$. -/
theorem IsFixedPointIndex.apply_eq_zero_of_isAvoidableFixedPtOn {idx : (X → X) → Set X → ℤ}
    (hidx : IsFixedPointIndex idx) {f : X → X} {W : Set X} {p : X}
    (hav : IsAvoidableFixedPtOn f W p) : idx f W = 0 := by
  rcases hav with ⟨_, H, hH, hH0, _, hdisj⟩
  rw [← hH0, hidx.homotopy hH, hidx.apply_eq_zero_of_disjoint hH.at_one hdisj]

/-- Zero-index necessity for `fixedPointIndex` on an avoidable fixed point on $W$. -/
theorem IsAvoidableFixedPtOn.fixedPointIndex_eq_zero [FixedPointIndexTheory X]
    {f : X → X} {W : Set X} {p : X} (hav : IsAvoidableFixedPtOn f W p) : fixedPointIndex f W = 0 :=
  (instIsFixedPointIndex (X := X)).apply_eq_zero_of_isAvoidableFixedPtOn hav

/-- Nonzero-index fixed-point persistence for any `IsFixedPointIndex`. -/
theorem IsFixedPointIndex.exists_fixedPt_of_apply_ne_zero {idx : (X → X) → Set X → ℤ}
    (hidx : IsFixedPointIndex idx) {f : X → X} {U : Set X}
    (hf : IsIterateAdmissiblePair 1 f U) (hne : idx f U ≠ 0) : ∃ x ∈ U, IsFixedPt f x := by
  by_contra! hno; exact hne (hidx.apply_eq_zero_of_disjoint hf
    (eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hxU⟩ ↦ hno x hxU hx))

/-- Nonzero-index fixed-point persistence for `fixedPointIndex`. -/
theorem exists_fixedPt_of_fixedPointIndex_ne_zero [FixedPointIndexTheory X] {f : X → X} {U : Set X}
    (hf : IsIterateAdmissiblePair 1 f U) (hne : fixedPointIndex f U ≠ 0) : ∃ x ∈ U, IsFixedPt f x :=
  (instIsFixedPointIndex (X := X)).exists_fixedPt_of_apply_ne_zero hf hne

variable (X) in
/-- `Prop`-valued mixin class asserting Hopf's zero-index avoidability property on $X$. -/
class HasHopfAvoidability [FixedPointIndexTheory X] : Prop where
  /-- Zero-index sufficiency: any isolated fixed point on $W$ with `fixedPointIndex f W = 0` is
  avoidable on $W$. -/
  isAvoidableFixedPtOn_of_fixedPointIndex_eq_zero : ∀ {f : X → X} {W : Set X} {p : X},
    IsIsolatedFixedPtOn f W p → fixedPointIndex f W = 0 → IsAvoidableFixedPtOn f W p

variable (X) in
/-- Characterization of `Dynamics.HasHopfAvoidability`. -/
@[simp, grind =] theorem hasHopfAvoidability_iff [FixedPointIndexTheory X] :
    HasHopfAvoidability X ↔ ∀ {f : X → X} {W : Set X} {p : X},
      IsIsolatedFixedPtOn f W p → fixedPointIndex f W = 0 → IsAvoidableFixedPtOn f W p :=
  ⟨fun h ↦ h.isAvoidableFixedPtOn_of_fixedPointIndex_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Hopf's zero-index avoidability equivalence under `HasHopfAvoidability X`. -/
theorem isAvoidableFixedPtOn_iff_fixedPointIndex_eq_zero [FixedPointIndexTheory X]
    [HasHopfAvoidability X] {f : X → X} {W : Set X} {p : X} (hiso : IsIsolatedFixedPtOn f W p) :
    IsAvoidableFixedPtOn f W p ↔ fixedPointIndex f W = 0 :=
  ⟨fun hav ↦ hav.fixedPointIndex_eq_zero,
    fun h0 ↦ HasHopfAvoidability.isAvoidableFixedPtOn_of_fixedPointIndex_eq_zero hiso h0⟩

variable (X) in
/-- Equivalence characterization of `HasHopfAvoidability X` via the two-way iff. -/
theorem hasHopfAvoidability_iff_forall_iff [FixedPointIndexTheory X] : HasHopfAvoidability X ↔
    ∀ {f : X → X} {W : Set X} {p : X},
      IsIsolatedFixedPtOn f W p → (IsAvoidableFixedPtOn f W p ↔ fixedPointIndex f W = 0) :=
  ⟨fun h _ _ _ hiso ↦ @isAvoidableFixedPtOn_iff_fixedPointIndex_eq_zero X _ _ h _ _ _ hiso,
    fun h ↦ ⟨fun hiso h0 ↦ (h hiso).mpr h0⟩⟩
end AdmissiblePairAndHopfProperty

section RealHopfAvoidabilityAndWitnesses
/-- Spacetime fixed-point locus `{((0 : ℝ), p)}` for the signed triangular bump homotopy on $W$. -/
theorem homotopyIterateFixedLocus_bump_of_sign_on_Ioo {f : ℝ → ℝ} {W : Set ℝ} {p δ s : ℝ}
    (hiso : IsIsolatedFixedPtOn f W p) (hδ : 0 < δ)
    (hs : s = 1 ∨ s = -1) (hsign : ∀ x ∈ Ioo (p - δ) (p + δ), 0 ≤ s * (f x - x)) :
    homotopyIterateFixedLocus 1 (fun t x ↦ f x + t * s * localTriangularBump p δ x) W =
      {((0 : ℝ), p)} := by
  have hfp : f p = p := ((mem_iterateFixedLocus 1 f W p).mp
    (hiso.iterateFixedLocus_eq.symm ▸ mem_singleton p)).1
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  ext ⟨t, x⟩; simp only [mem_homotopyIterateFixedLocus, iterate_one, mem_Icc, mem_singleton_iff,
    Prod.mk.injEq]
  refine ⟨fun ⟨⟨ht0, _⟩, hxcl, hfix⟩ ↦ ?_, fun ⟨ht, hx⟩ ↦ ?_⟩
  · by_cases hx : x ∈ Ioo (p - δ) (p + δ)
    · have hb := localTriangularBump_pos_of_mem_Ioo hx; have hn := hsign x hx
      have heq : s * (f x - x) + t * localTriangularBump p δ x = 0 := by
        calc s * (f x - x) + t * localTriangularBump p δ x
            = s * (f x + t * s * localTriangularBump p δ x - x) +
                t * (1 - s * s) * localTriangularBump p δ x := by ring
          _ = 0 := by rw [hfix, sub_self, mul_zero, hss, sub_self, mul_zero, zero_mul, add_zero]
      have ht : t = 0 := (mul_eq_zero.mp (by linarith [mul_nonneg ht0 hb.le])).resolve_right hb.ne'
      subst ht; exact ⟨rfl, mem_singleton_iff.mp (hiso.iterateFixedLocus_eq ▸
        (mem_iterateFixedLocus 1 f W x).mpr ⟨show f x = x by linarith, hxcl⟩)⟩
    · rw [localTriangularBump_eq_zero_of_notMem_Ioo hx] at hfix
      have hxp : x = p := mem_singleton_iff.mp (hiso.iterateFixedLocus_eq ▸
        (mem_iterateFixedLocus 1 f W x).mpr ⟨show f x = x by linarith, hxcl⟩)
      exact absurd (hxp ▸ ⟨by linarith, by linarith⟩) hx
  · subst ht hx; exact ⟨⟨le_rfl, zero_le_one⟩, subset_closure hiso.mem, by linarith⟩

/-- Constructive one-dimensional bump avoidability on $W \subseteq \mathbb{R}$. -/
theorem isAvoidableFixedPtOn_of_sign_on_Ioo {f : ℝ → ℝ} {W : Set ℝ} {p δ s : ℝ}
    (hiso : IsIsolatedFixedPtOn f W p) (hδ : 0 < δ) (hsub : Ioo (p - δ) (p + δ) ⊆ W)
    (hs : s = 1 ∨ s = -1) (hsign : ∀ x ∈ Ioo (p - δ) (p + δ), 0 ≤ s * (f x - x)) :
    IsAvoidableFixedPtOn f W p := by
  let H : ℝ → ℝ → ℝ := fun t x ↦ f x + t * s * localTriangularBump p δ x
  have hloc := homotopyIterateFixedLocus_bump_of_sign_on_Ioo hiso hδ hs hsign
  have hcf : ContinuousOn f (closure W) := by simpa using hiso.1.continuousOn
  have hcont_H : ContinuousOn (fun q : ℝ × ℝ ↦ H q.1 q.2) (Icc 0 1 ×ˢ closure W) :=
    (hcf.comp continuousOn_snd mapsTo_snd_prod).add (((continuous_fst.mul continuous_const).mul
      ((continuous_localTriangularBump p δ).comp continuous_snd)).continuousOn)
  refine ⟨hiso, H, ⟨hiso.isIterateAdmissiblePair.isOpen, by simpa using hcont_H,
    hloc ▸ singleton_subset_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, hiso.mem⟩,
    hloc ▸ isCompact_singleton⟩, by ext x; simp [H],
    fun x hxW ↦ by simp [H, localTriangularBump_eq_zero_of_notMem_Ioo (fun h ↦ hxW (hsub h))],
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxH, hxW⟩ ↦ ?_⟩
  have hmem := (mem_homotopyIterateFixedLocus 1 H W (1, x)).mpr
    ⟨⟨zero_le_one, le_rfl⟩, subset_closure hxW, hxH⟩
  rw [hloc, mem_singleton_iff, Prod.mk.injEq] at hmem; exact one_ne_zero hmem.1

/-- Endpoint `posStepSign` equality when `fixedPointIndex f W = 0` on $[p - \delta, p + \delta]$. -/
theorem posStepSign_eq_of_fixedPointIndex_eq_zero {f : ℝ → ℝ} {W : Set ℝ} {p δ : ℝ}
    (hiso : IsIsolatedFixedPtOn f W p) (hδ : 0 < δ) (hIcc : Icc (p - δ) (p + δ) ⊆ W)
    (h0 : fixedPointIndex f W = 0) :
    posStepSign (p + δ - f (p + δ)) = posStepSign (p - δ - f (p - δ)) := by
  have hIoo := Ioo_subset_Icc_self.trans hIcc
  have hp : p ∈ Ioo (p - δ) (p + δ) := ⟨by linarith, by linarith⟩
  have hexc := fixedPointIndex_excision hiso.isIterateAdmissiblePair isOpen_Ioo hIoo
    (by rw [hiso.iterateFixedLocus_eq, singleton_subset_iff]; exact hp)
  have hadm := hiso.isIterateAdmissiblePair.of_subset_union_disjoint_left isOpen_Ioo isOpen_empty
    hIoo (disjoint_empty _) fun x ⟨hfx, hxW⟩ ↦ Or.inl (mem_singleton_iff.mp
      (hiso.iterateFixedLocus_eq ▸ (mem_iterateFixedLocus 1 f W x).mpr
        ⟨hfx, subset_closure hxW⟩) ▸ hp)
  rw [hexc, fixedPointIndex_Ioo_eq_intervalStepDiff (by linarith) hadm, intervalStepDiff_def] at h0
  exact sub_eq_zero.mp h0

/-- One-dimensional Hopf converse on $\mathbb{R}$: zero index implies `IsAvoidableFixedPtOn`. -/
theorem isAvoidableFixedPtOn_of_fixedPointIndex_eq_zero_real {f : ℝ → ℝ} {W : Set ℝ} {p : ℝ}
    (hiso : IsIsolatedFixedPtOn f W p) (h0 : fixedPointIndex f W = 0) :
    IsAvoidableFixedPtOn f W p := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hiso.isIterateAdmissiblePair.isOpen p hiso.mem
  rw [Real.ball_eq_Ioo] at hball
  have hIcc : Icc (p - R / 2) (p + R / 2) ⊆ W :=
    fun x hx ↦ hball ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hstep := posStepSign_eq_of_fixedPointIndex_eq_zero hiso (half_pos hR) hIcc h0
  have hcont_R : ContinuousOn f (Ioo (p - R) (p + R)) :=
    (by simpa using hiso.isIterateAdmissiblePair.continuousOn : ContinuousOn f _).mono
      (hball.trans subset_closure)
  have hfp : f p = p := ((mem_iterateFixedLocus 1 f W p).mp
    (hiso.iterateFixedLocus_eq.symm ▸ mem_singleton p)).1
  have hcase : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      (∀ x ∈ Ioo (p - R) p, 0 ≤ s * (f x - x)) → (∀ x ∈ Ioo p (p + R), 0 ≤ s * (f x - x)) →
      IsAvoidableFixedPtOn f W p := fun s hs hl hr ↦
    isAvoidableFixedPtOn_of_sign_on_Ioo hiso (half_pos hR) (Ioo_subset_Icc_self.trans hIcc) hs
      fun x hx ↦ (lt_trichotomy x p).elim (fun h ↦ hl x ⟨by linarith [hx.1], h⟩)
        (Or.elim · (fun h ↦ by simp [h, hfp]) fun h ↦ hr x ⟨h, by linarith [hx.2]⟩)
  obtain ⟨hll | hlg, hrl | hrg⟩ := sign_dichotomy_punctured_Ioo hR hcont_R fun x hx hxp hfx ↦
    hxp (mem_singleton_iff.mp (hiso.iterateFixedLocus_eq ▸
      (mem_iterateFixedLocus 1 f W x).mpr ⟨hfx, subset_closure (hball hx)⟩))
  · exact hcase (-1) (Or.inr rfl) (fun x hx ↦ by linarith [hll x hx])
      fun x hx ↦ by linarith [hrl x hx]
  · rw [posStepSign_of_nonpos (by linarith [hrg (p + R / 2) ⟨by linarith, by linarith⟩]),
      posStepSign_of_pos (by linarith [hll (p - R / 2) ⟨by linarith, by linarith⟩])] at hstep; omega
  · rw [posStepSign_of_pos (by linarith [hrl (p + R / 2) ⟨by linarith, by linarith⟩]),
      posStepSign_of_nonpos (by linarith [hlg (p - R / 2) ⟨by linarith, by linarith⟩])] at hstep
    omega
  · exact hcase 1 (Or.inl rfl) (fun x hx ↦ by linarith [hlg x hx])
      fun x hx ↦ by linarith [hrg x hx]

/-- Canonical `HasHopfAvoidability` instance on $\mathbb{R}$. -/
instance instHasHopfAvoidabilityReal : HasHopfAvoidability ℝ :=
  ⟨isAvoidableFixedPtOn_of_fixedPointIndex_eq_zero_real⟩

/-- Non-tautology witness: $0 \in \mathbb{R}$ is not an isolated fixed point of $\mathrm{id}$. -/
theorem not_isIsolatedFixedPt_id : ¬ IsIsolatedFixedPt (id : ℝ → ℝ) 0 := by
  rintro ⟨_, W, hW, h0W, hfix⟩; obtain ⟨r, hrpos, hrW⟩ := Metric.isOpen_iff.mp hW 0 h0W
  have hmem : r / 2 ∈ fixedPoints (id : ℝ → ℝ) ∩ W :=
    ⟨rfl, hrW (Real.ball_eq_Ioo 0 r ▸ ⟨by linarith, by linarith⟩)⟩
  rw [hfix, mem_singleton_iff] at hmem; linarith

/-- Satisfiability witness: $0$ is avoidable for $x \mapsto x + x^2$ on $\mathbb{R}$. -/
theorem isAvoidableFixedPt_add_sq_zero : IsAvoidableFixedPt (fun x : ℝ ↦ x + x ^ 2) univ 0 :=
  isAvoidableFixedPt_of_gt_on_punctured isOpen_univ (mem_univ 0) (by simp [IsFixedPt])
    (by fun_prop) fun x _ hx ↦ by linarith [sq_pos_of_ne_zero hx]

/-- Satisfiability witness: $0$ is an isolated fixed point of $x \mapsto x + x^2$. -/
theorem isIsolatedFixedPt_add_sq_zero : IsIsolatedFixedPt (fun x : ℝ ↦ x + x ^ 2) 0 :=
  isAvoidableFixedPt_add_sq_zero.isIsolatedFixedPt

/-- Non-tautology witness: $0$ is not avoidable for $x \mapsto 2x$ on $\mathbb{R}$. -/
theorem not_isAvoidableFixedPt_mul_two_zero : ¬ IsAvoidableFixedPt (fun x : ℝ ↦ 2 * x) univ 0 :=
  not_isAvoidableFixedPt_of_sign_change fun r hr _ ↦ by nlinarith

/-- Non-tautology witness: $0$ is not avoidable for $x \mapsto x / 2$ on $\mathbb{R}$. -/
theorem not_isAvoidableFixedPt_half_zero : ¬ IsAvoidableFixedPt (fun x : ℝ ↦ x / 2) univ 0 :=
  not_isAvoidableFixedPt_of_sign_change fun r hr _ ↦ by nlinarith

/-- Contraction $x \mapsto x / 2$ satisfies `HasPositiveIndexSignAtZero` on $\mathbb{R}$. -/
theorem hasPositiveIndexSignAtZero_half : HasPositiveIndexSignAtZero (fun x : ℝ ↦ x / 2) univ :=
  ⟨fun _ _ hx ↦ by linarith, fun _ _ hx ↦ by linarith⟩

/-- Repeller $x \mapsto 2x$ fails `HasPositiveIndexSignAtZero` on $\mathbb{R}$. -/
theorem not_hasPositiveIndexSignAtZero_mul_two :
    ¬ HasPositiveIndexSignAtZero (fun x : ℝ ↦ 2 * x) univ :=
  fun ⟨_, hpos⟩ ↦ by linarith [hpos 1 (mem_univ 1) one_pos]

/-- Orientation-reversing repeller $x \mapsto -2x$ satisfies `HasPositiveIndexSignAtZero`. -/
theorem hasPositiveIndexSignAtZero_mul_neg_two :
    HasPositiveIndexSignAtZero (fun x : ℝ ↦ -2 * x) univ :=
  ⟨fun _ _ hx ↦ by linarith, fun _ _ hx ↦ by linarith⟩

/-- Contraction $x \mapsto x / 2$ satisfies `IsTopologicalAttractorAtZero` on $\mathbb{R}$. -/
theorem isTopologicalAttractorAtZero_half : IsTopologicalAttractorAtZero (fun x : ℝ ↦ x / 2) univ :=
  fun x _ hx ↦ by have hpos : 0 < |x| := abs_pos.mpr hx; rw [abs_div, Nat.abs_ofNat]; linarith

/-- Repeller $x \mapsto 2x$ fails `IsTopologicalAttractorAtZero` on $\mathbb{R}$. -/
theorem not_isTopologicalAttractorAtZero_mul_two :
    ¬ IsTopologicalAttractorAtZero (fun x : ℝ ↦ 2 * x) univ :=
  fun h ↦ by have := h 1 (mem_univ 1) one_ne_zero; norm_num at this

/-- Orientation-reversing repeller $x \mapsto -2x$ fails `IsTopologicalAttractorAtZero` on $U$. -/
theorem not_isTopologicalAttractorAtZero_mul_neg_two {U : Set ℝ} {x : ℝ}
    (hxU : x ∈ U) (hx0 : x ≠ 0) : ¬ IsTopologicalAttractorAtZero (fun y : ℝ ↦ -2 * y) U := by
  intro h; have hlt := h x hxU hx0; have hpos : 0 < |x| := abs_pos.mpr hx0
  rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at hlt; linarith

/-- Repeller $x \mapsto 2x$ satisfies `IsAvoidableOrRepellingAtZero` on $\mathbb{R}$. -/
theorem isAvoidableOrRepellingAtZero_mul_two :
    IsAvoidableOrRepellingAtZero (fun x : ℝ ↦ 2 * x) univ :=
  Or.inr (Or.inr ⟨fun _ _ hx ↦ by linarith, fun _ _ hx ↦ by linarith⟩)

/-- Contraction $x \mapsto x / 2$ fails `IsAvoidableOrRepellingAtZero` on $\mathbb{R}$. -/
theorem not_isAvoidableOrRepellingAtZero_half :
    ¬ IsAvoidableOrRepellingAtZero (fun x : ℝ ↦ x / 2) univ := by
  rintro (hgt | hlt | ⟨hneg, _⟩) <;>
    [linarith [hgt 1 (mem_univ 1) one_ne_zero];
     linarith [hlt (-1) (mem_univ (-1)) (by norm_num)];
     linarith [hneg (-1) (mem_univ (-1)) (by norm_num)]]

/-- Bump homotopy $H_t(x) = x + x^2 + t \max(0, 1 - |x|)$ on $(-1, 1) \subset \mathbb{R}$. -/
def addSqAvoidableHomotopy (t x : ℝ) : ℝ := x + x ^ 2 + t * localTriangularBump 0 1 x

/-- Definitional equality for `Dynamics.addSqAvoidableHomotopy`. -/
theorem addSqAvoidableHomotopy_def (t : ℝ) :
    addSqAvoidableHomotopy t = fun x ↦ x + x ^ 2 + t * localTriangularBump 0 1 x := rfl

/-- Pointwise evaluation of `Dynamics.addSqAvoidableHomotopy`. -/
@[grind =] theorem addSqAvoidableHomotopy_apply (t x : ℝ) :
    addSqAvoidableHomotopy t x = x + x ^ 2 + t * localTriangularBump 0 1 x := rfl

/-- At time $t = 0$, `Dynamics.addSqAvoidableHomotopy` reduces to $x \mapsto x + x^2$. -/
@[simp, grind =] theorem addSqAvoidableHomotopy_zero (x : ℝ) :
    addSqAvoidableHomotopy 0 x = x + x ^ 2 := by simp [addSqAvoidableHomotopy_apply]

/-- Satisfiability witness: `addSqAvoidableHomotopy 1` is an avoiding perturbation on $(-1, 1)$. -/
theorem isAvoidablePerturbationOn_add_sq_Ioo :
    IsAvoidablePerturbationOn (fun x : ℝ ↦ x + x ^ 2) (Ioo (-1 : ℝ) 1)
      (addSqAvoidableHomotopy 1) := by
  refine ⟨(by rw [addSqAvoidableHomotopy_def]; fun_prop : Continuous _).continuousOn, fun x hx ↦ ?_,
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxH, hxIoo⟩ ↦ ?_⟩
  · simp [addSqAvoidableHomotopy_apply,
      localTriangularBump_eq_zero_of_notMem_Ioo (p := 0) (η := 1) (by simpa using hx)]
  · rw [mem_fixedPoints, IsFixedPt, addSqAvoidableHomotopy_apply] at hxH
    have hb := localTriangularBump_pos_of_mem_Ioo (p := 0) (η := 1) (by simpa using hxIoo)
    nlinarith [sq_nonneg x]

/-- Non-tautology witness: $\mathrm{id}$ is not an avoiding perturbation on $(-1, 1)$. -/
theorem not_isAvoidablePerturbationOn_id_Ioo :
    ¬ IsAvoidablePerturbationOn (fun x : ℝ ↦ x + x ^ 2) (Ioo (-1 : ℝ) 1) (id : ℝ → ℝ) :=
  fun ⟨_, _, hfix⟩ ↦ eq_empty_iff_forall_notMem.mp hfix 0 ⟨rfl, by norm_num, by norm_num⟩

/-- Satisfiability witness: $0 \in \mathbb{R}$ is locally avoidable for $x \mapsto x + x^2$. -/
theorem isAvoidableFixedPtAt_add_sq_zero : IsAvoidableFixedPtAt (fun x : ℝ ↦ x + x ^ 2) 0 :=
  ⟨Ioo (-1 : ℝ) 1, isAvoidableFixedPt_add_sq_zero.mono_open isOpen_Ioo ⟨by norm_num, by norm_num⟩
    (subset_univ _)⟩

/-- Non-tautology witness: $0 \in \mathbb{R}$ is not locally avoidable for $\mathrm{id}$. -/
theorem not_isAvoidableFixedPtAt_id_zero : ¬ IsAvoidableFixedPtAt (fun x : ℝ ↦ x) 0 :=
  fun ⟨_, hU⟩ ↦ not_isIsolatedFixedPt_id hU.isIsolatedFixedPt

/-- Satisfiability witness: $0 \in (-1, 1)$ is isolated for $x \mapsto -x / 2$ on $(-1, 1)$. -/
theorem isIsolatedFixedPtOn_zero_neg_half_Ioo :
    IsIsolatedFixedPtOn (fun x : ℝ ↦ -x / 2) (Ioo (-1 : ℝ) 1) 0 := by
  have hloc : iterateFixedLocus 1 (fun x : ℝ ↦ -x / 2) (Ioo (-1 : ℝ) 1) = {0} := ext fun x ↦ by
    simp only [mem_iterateFixedLocus, iterate_one, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1),
      mem_Icc, mem_singleton_iff]
    exact ⟨fun ⟨hx, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by subst h; norm_num⟩⟩
  exact ⟨⟨isOpen_Ioo, (continuous_neg.div_const 2).continuousOn,
    hloc ▸ singleton_subset_iff.mpr (by norm_num), hloc ▸ isCompact_singleton⟩, by norm_num, hloc⟩

/-- Non-tautology witness: $0$ is not isolated for $\mathrm{id}$ on $(-1, 1)$. -/
theorem not_isIsolatedFixedPtOn_id_Ioo : ¬ IsIsolatedFixedPtOn (id : ℝ → ℝ) (Ioo (-1 : ℝ) 1) 0 := by
  intro hiso; have hhalf := (mem_iterateFixedLocus 1 (id : ℝ → ℝ) (Ioo (-1 : ℝ) 1) (1 / 2)).mpr
    ⟨rfl, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1) ▸ ⟨by norm_num, by norm_num⟩⟩
  rw [hiso.iterateFixedLocus_eq, mem_singleton_iff] at hhalf; norm_num at hhalf

/-- Satisfiability witness: $0 \in (-1, 1)$ is isolated for $x \mapsto x + x^2$ on $(-1, 1)$. -/
theorem isIsolatedFixedPtOn_add_sq_zero_Ioo :
    IsIsolatedFixedPtOn (fun x : ℝ ↦ x + x ^ 2) (Ioo (-1 : ℝ) 1) 0 := by
  have hfix_cl : fixedPoints (fun x : ℝ ↦ x + x ^ 2) ∩ closure (Ioo (-1 : ℝ) 1) = {0} :=
    ext fun x ↦ by
      simp only [mem_inter_iff, mem_fixedPoints, IsFixedPt, add_eq_left, sq_eq_zero_iff,
        closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), mem_Icc, mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by subst h; norm_num⟩⟩
  exact ⟨isIterateAdmissiblePair_one_of_fixedPoints_inter_closure_eq_singleton isOpen_Ioo
    (by norm_num) (continuous_id.add (continuous_id.pow 2)).continuousOn hfix_cl, by norm_num,
    ext fun x ↦ by simpa [mem_iterateFixedLocus, iterate_one, IsFixedPt] using
      Set.ext_iff.mp hfix_cl x⟩

/-- Satisfiability witness: $0 \in (-1, 1)$ is avoidable for $x \mapsto x + x^2$ on $(-1, 1)$. -/
theorem isAvoidableFixedPtOn_add_sq_zero_Ioo :
    IsAvoidableFixedPtOn (fun x : ℝ ↦ x + x ^ 2) (Ioo (-1 : ℝ) 1) 0 :=
  isAvoidableFixedPt_add_sq_zero.isAvoidableFixedPtOn isIsolatedFixedPtOn_add_sq_zero_Ioo

/-- Non-tautology witness: $0$ is not avoidable for $\mathrm{id}$ on $(-1, 1)$. -/
theorem not_isAvoidableFixedPtOn_id_Ioo : ¬ IsAvoidableFixedPtOn (fun x ↦ x) (Ioo (-1 : ℝ) 1) 0 :=
  fun h ↦ not_isIsolatedFixedPtOn_id_Ioo h.isIsolatedFixedPtOn

/-- Vanishing index witness: `fixedPointIndex (fun x ↦ x + x ^ 2) (Ioo (-1) 1) = 0`. -/
theorem fixedPointIndex_add_sq_Ioo : fixedPointIndex (fun x : ℝ ↦ x + x ^ 2) (Ioo (-1 : ℝ) 1) = 0 :=
  isAvoidableFixedPtOn_add_sq_zero_Ioo.fixedPointIndex_eq_zero

/-- Unperturbed non-avoiding witness: $0 \in \mathrm{Fix}(x \mapsto x + x^2) \cap (-1, 1)$. -/
theorem zero_mem_fixedPoints_add_sq_inter_Ioo :
    (0 : ℝ) ∈ fixedPoints (fun x : ℝ ↦ x + x ^ 2) ∩ Ioo (-1 : ℝ) 1 :=
  ⟨by simp [IsFixedPt], by norm_num, by norm_num⟩

private abbrev SeqZ := ℕ → ℤ

@[instance_reducible] private def cocountZeroTop : TopologicalSpace SeqZ where
  IsOpen U := (0 : SeqZ) ∈ U → Uᶜ.Countable
  isOpen_univ _ := by simp
  isOpen_inter U V hU hV := fun ⟨h0U, h0V⟩ ↦ by rw [compl_inter]; exact (hU h0U).union (hV h0V)
  isOpen_sUnion S hS := fun ⟨U, hUS, h0U⟩ ↦
    (hS U hUS h0U).mono (compl_sUnion S ▸ sInter_subset_of_mem (mem_image_of_mem _ hUS))

private lemma t2_cocountZeroTop : @T2Space SeqZ cocountZeroTop := by
  let _ : TopologicalSpace SeqZ := cocountZeroTop; refine ⟨fun x y hxy ↦ (em (x = 0)).elim ?_ ?_⟩
  · rintro rfl; exact ⟨{y}ᶜ, {y}, fun _ ↦ by simp, fun h0 ↦ False.elim (hxy h0),
      fun h : 0 ∈ ({y} : Set SeqZ) ↦ hxy h, rfl, disjoint_compl_left⟩
  · exact fun hx0 ↦ ⟨{x}, {x}ᶜ, fun h0 ↦ False.elim (hx0 h0.symm), fun _ ↦ by simp,
      rfl, hxy.symm, disjoint_compl_right⟩

private lemma finite_of_isCompact_cocountZeroTop {K : Set SeqZ}
    (hK : @IsCompact SeqZ cocountZeroTop K) : K.Finite := by
  let _ : TopologicalSpace SeqZ := cocountZeroTop; by_contra hinf
  let g : ℕ ↪ ↑(K \ {0}) := (Set.Infinite.sdiff hinf (finite_singleton 0)).natEmbedding
  let V : Option ℕ → Set SeqZ := fun | none => (range fun n ↦ (g n).1)ᶜ | some n => {(g n).1}
  have hopen : ∀ i, IsOpen (V i) := Option.rec (fun _ ↦ by simpa [V] using countable_range _)
    fun n h0 ↦ False.elim ((g n).2.2 h0.symm)
  have hcov : K ⊆ ⋃ i, V i := fun x _ ↦ (em (x ∈ range fun n ↦ (g n).1)).elim
    (fun ⟨n, hnx⟩ ↦ mem_iUnion.mpr ⟨some n, hnx.symm⟩) (fun hxS ↦ mem_iUnion.mpr ⟨none, hxS⟩)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hopen hcov
  obtain ⟨m, hm⟩ :=
    (t.finite_toSet.preimage (Option.some_injective ℕ).injOn).infinite_compl.nonempty
  rcases mem_iUnion₂.mp (ht (g m).2.1) with ⟨_ | n, hit, hmem⟩
  · exact hmem ⟨m, rfl⟩
  · exact hm (g.injective (Subtype.ext hmem) ▸ hit)

private lemma path_const_cocountZeroTop {γ : ℝ → SeqZ}
    (hγ : @ContinuousOn ℝ SeqZ _ cocountZeroTop γ (Icc 0 1)) : γ 0 = γ 1 := by
  let _ : TopologicalSpace SeqZ := cocountZeroTop; have _ : T2Space SeqZ := t2_cocountZeroTop
  have hM := finite_of_isCompact_cocountZeroTop (isCompact_Icc.image_of_continuousOn hγ)
  by_contra hne
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc
    (Icc 0 1 ∩ γ ⁻¹' {γ 0}) (Icc 0 1 ∩ γ ⁻¹' ((γ '' Icc 0 1) \ {γ 0}))
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc hM.sdiff.isClosed)
    (fun t ht ↦ (eq_or_ne (γ t) (γ 0)).elim (fun h ↦ Or.inl ⟨ht, h⟩)
      fun h ↦ Or.inr ⟨ht, mem_image_of_mem γ ht, h⟩)
    (eq_empty_iff_forall_notMem.mpr fun _ ⟨_, ⟨_, h0⟩, ⟨_, _, hn⟩⟩ ↦ hn h0) with hIA | hIB
  · exact Ne.symm hne (hIA ⟨zero_le_one, le_rfl⟩).2
  · exact (hIB ⟨le_rfl, zero_le_one⟩).2.2 rfl

private def cocountSet (f : SeqZ → SeqZ) (U : Set SeqZ) : Set SeqZ :=
  {x ∈ U | f x = x ∧ (x = 0 → {y : SeqZ | f y ≠ 0}.Countable)}

private noncomputable def cocountIdx (f : SeqZ → SeqZ) (U : Set SeqZ) : ℤ := (cocountSet f U).ncard

private lemma isFixedPointIndex_cocountIdx : @IsFixedPointIndex SeqZ cocountZeroTop cocountIdx := by
  let _ : TopologicalSpace SeqZ := cocountZeroTop; refine ⟨?_, ?_, ?_, ?_⟩
  · intro U c _ hc; have hset : cocountSet (fun _ ↦ c) U = {c} := ext fun x ↦
      ⟨fun h ↦ h.2.1.symm, fun h ↦ by subst h; exact ⟨hc, rfl, fun h0 ↦ by subst h0; simp⟩⟩
    simp [cocountIdx, hset]
  · intro U c _ hc; have hset : cocountSet (fun _ ↦ c) U = ∅ := eq_empty_iff_forall_notMem.mpr
      fun _ ⟨hxU, (hcx : c = _), _⟩ ↦ hc (subset_closure (hcx ▸ hxU))
    simp [cocountIdx, hset]
  · intro f U U₁ U₂ hf _ _ hsub₁ hsub₂ hdisj hcov
    have hfin : (cocountSet f U).Finite := (finite_of_isCompact_cocountZeroTop hf.isCompact).subset
      fun x ⟨hxU, hfx, _⟩ ↦ (mem_iterateFixedLocus 1 f U x).mpr ⟨hfx, subset_closure hxU⟩
    have hunion : cocountSet f U = cocountSet f U₁ ∪ cocountSet f U₂ := ext fun x ↦
      ⟨fun ⟨hxU, hP⟩ ↦ (hcov ⟨hP.1, subset_closure hxU⟩).imp (⟨·, hP⟩) (⟨·, hP⟩),
        fun h ↦ h.elim (fun ⟨hx, hP⟩ ↦ ⟨hsub₁ hx, hP⟩) fun ⟨hx, hP⟩ ↦ ⟨hsub₂ hx, hP⟩⟩
    have hd : Disjoint (cocountSet f U₁) (cocountSet f U₂) :=
      hdisj.mono (fun _ h ↦ h.1) fun _ h ↦ h.1
    rw [cocountIdx, cocountIdx, cocountIdx, hunion, ncard_union_eq hd
      (hfin.subset fun _ ⟨hx, hP⟩ ↦ ⟨hsub₁ hx, hP⟩)
      (hfin.subset fun _ ⟨hx, hP⟩ ↦ ⟨hsub₂ hx, hP⟩), Nat.cast_add]
  · intro H U hH
    have heqU : ∀ x ∈ U, H 0 x = H 1 x := fun x hxU ↦ path_const_cocountZeroTop
      (hH.continuousOn.comp (Continuous.prodMk_left x).continuousOn
        fun _ ht ↦ ⟨ht, subset_closure hxU⟩)
    have hset : cocountSet (H 0) U = cocountSet (H 1) U := ext fun x ↦ by
      simp only [cocountSet, mem_ofPred_eq]; by_cases hxU : x ∈ U
      · rw [heqU x hxU]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun hx0 ↦ ?_
        have hUc : Uᶜ.Countable := hH.isOpen (hx0 ▸ hxU)
        have hiff : ∀ i : ℝ, (∀ z ∈ U, H i z = H 0 z) →
            ({y : SeqZ | H i y ≠ 0}.Countable ↔ {y ∈ U | H 0 y ≠ 0}.Countable) := fun i hi ↦
          ⟨fun hc ↦ hc.mono fun y ⟨hyU, hy⟩ ↦ by dsimp only [mem_ofPred_eq]; rwa [hi y hyU],
            fun hc ↦ (hc.union hUc).mono fun y hy ↦ (em (y ∈ U)).elim
              (fun hyU ↦ Or.inl ⟨hyU, hi y hyU ▸ hy⟩) Or.inr⟩
        rw [hiff 0 fun _ _ ↦ rfl, hiff 1 fun z hz ↦ (heqU z hz).symm]
      · simp [hxU]
    simp only [cocountIdx, hset]

/-- Non-tautology space witness: a Hausdorff topology and `FixedPointIndexTheory` on `ℕ → ℤ`
failing `HasHopfAvoidability`. -/
theorem exists_not_hasHopfAvoidability :
    ∃ (τ : TopologicalSpace (ℕ → ℤ)) (I : @FixedPointIndexTheory (ℕ → ℤ) τ),
      @T2Space (ℕ → ℤ) τ ∧ ¬ @HasHopfAvoidability (ℕ → ℤ) τ I := by
  let _ : TopologicalSpace SeqZ := cocountZeroTop
  let I := FixedPointIndexTheory.ofIsFixedPointIndex cocountIdx isFixedPointIndex_cocountIdx
  refine ⟨cocountZeroTop, I, t2_cocountZeroTop, fun hHopf ↦ ?_⟩
  let f : SeqZ → SeqZ := fun x ↦ -x
  have hf_cont : Continuous f := continuous_def.mpr fun V hV h0 ↦ by
    have himg : (f ⁻¹' V)ᶜ = f '' Vᶜ := ext fun x ↦
      ⟨fun hx ↦ ⟨-x, by simpa [f] using hx, neg_neg x⟩, fun ⟨_, hy, hyx⟩ ↦ by subst hyx; simpa [f]⟩
    rw [himg]; exact (hV (by simpa [f] using h0)).image f
  have hloc : iterateFixedLocus 1 f univ = {0} := ext fun x ↦
    ⟨fun ⟨hx, _⟩ ↦ funext fun n ↦ by
      have h := congrFun hx n; change -x n = x n at h; change x n = 0; omega,
      fun hx ↦ ⟨by rw [mem_singleton_iff.mp hx]; rfl, subset_closure (mem_univ x)⟩⟩
  have hiso : IsIsolatedFixedPtOn f univ 0 := ⟨⟨isOpen_univ, hf_cont.continuousOn,
    hloc ▸ singleton_subset_iff.mpr (mem_univ 0), hloc ▸ isCompact_singleton⟩, mem_univ 0, hloc⟩
  have hnotc : ¬ ({0}ᶜ : Set SeqZ).Countable := fun hc ↦ by
    have hins : insert (0 : SeqZ) {0}ᶜ = univ := ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ em (x = 0)⟩
    obtain ⟨g, hg⟩ := (Set.countable_iff_exists_surjective ⟨0, mem_univ 0⟩).mp (hins ▸ hc.insert 0)
    obtain ⟨m, hm⟩ := hg ⟨fun n ↦ if (g n).1 n = 0 then 1 else 0, mem_univ _⟩
    have hgm := congrFun (congrArg Subtype.val hm) m; dsimp at hgm; split_ifs at hgm <;> omega
  have hidx0 : @fixedPointIndex SeqZ cocountZeroTop I f univ = 0 := by
    rw [fixedPointIndex_def, FixedPointIndexTheory.ofIsFixedPointIndex_index, cocountIdx]
    have hset : cocountSet f univ = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨_, hfx, hc⟩ ↦
      hnotc ((hc (mem_singleton_iff.mp (hloc ▸ ⟨hfx, subset_closure (mem_univ x)⟩))).mono
        fun y hy ↦ by dsimp only [mem_ofPred_eq, f]; simpa [neg_eq_zero] using hy)
    rw [hset, ncard_empty, Nat.cast_zero]
  obtain ⟨_, H, hH, hH0, _, hdisj⟩ :=
    @HasHopfAvoidability.isAvoidableFixedPtOn_of_fixedPointIndex_eq_zero SeqZ cocountZeroTop I
      hHopf f univ 0 hiso hidx0
  have h0eq : H 0 0 = H 1 0 := path_const_cocountZeroTop (hH.continuousOn.comp
    (Continuous.prodMk_left 0).continuousOn fun _ ht ↦ ⟨ht, subset_closure (mem_univ 0)⟩)
  exact eq_empty_iff_forall_notMem.mp hdisj 0
    ⟨by rw [mem_fixedPoints, IsFixedPt, ← h0eq, hH0]; rfl, mem_univ 0⟩
end RealHopfAvoidabilityAndWitnesses

end Dynamics
