module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import PaperLib.Topology.MetricSpace.PointedHausdorff

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Sequences

/-!
# Pointed Gromov–Hausdorff Distance, Pointed $\varepsilon$-Isometries, and Proper Rigidity

This module develops Gromov's pointed Gromov–Hausdorff distance `Metric.pointedGHDist` on pointed
pseudometric and metric spaces, Borel-measurable pointed $\varepsilon$-isometries
`Metric.IsEpsIsometry`, Cauchy completeness of `Metric.pointedGHDist` and the ambient realization
criterion for pointed convergence of separable spaces, properness preservation under pointed
Gromov–Hausdorff limits, and Arzelà–Ascoli extraction of pointed surjective isometries between
proper spaces.

## Main declarations

- `Metric.IsAdmissiblePointedPseudometric`, `Metric.isAdmissiblePointedPseudometric_iff`,
  `Metric.pointedGHDist`, `Metric.pointedGHDist_def`: admissible pointed pseudometrics on `X ⊕ Y`
  and universe-independent pointed Gromov–Hausdorff distance $d_{\mathrm{pGH}}((X, x), (Y, y))$.
- `Metric.pointedGHDist_nonneg`, `Metric.pointedGHDist_le_half`, `Metric.pointedGHDist_self`,
  `Metric.pointedGHDist_comm`, `Metric.pointedGHDist_congr`, `Metric.pointedGHDist_triangle`:
  bounded pseudometric axioms and invariance under pointed isometric equivalences.
- `Metric.pointedGHDist_le_pointedHausdorffDist`,
  `Metric.exists_pointed_coupling_of_pointedGHDist_lt`, `Metric.pointedGHDist_eq_sInf_couplings`,
  `Metric.pointedGHDist_le_add_two_mul_dist`: pointed coupling realization and basepoint-shift
  inequality $+ 2 d(f(x), g(y))$.
- `Metric.IsEpsIsometry`, `Metric.isEpsIsometry_iff`,
  `Metric.isEpsIsometry_iff_measurable_domRestrict`,
  `Metric.exists_borel_approx_of_pointedHausdorffDist_lt`,
  `Metric.exists_isEpsIsometry_of_pointed_coupling`,
  `Metric.exists_isEpsIsometry_of_pointedGHDist_lt`, `Metric.IsEpsIsometry.exists_pointed_coupling`,
  `Metric.IsEpsIsometry.pointedGHDist_le`, `Metric.exists_isEpsIsometry_pointedGHDist_eq_two_mul`:
  two-way equivalence between $H_z$, $d_{\mathrm{pGH}}$, and Borel pointed $\varepsilon$-isometries,
  together with the sharpness witness attaining $d_{\mathrm{pGH}} = 2\varepsilon$.
- `Metric.exists_complete_limit_of_pointedGHDist_cauchy`,
  `Metric.tendsto_pointedGHDist_zero_iff_exists_complete_separable_coupling`: Cauchy completeness of
  $d_{\mathrm{pGH}}$ and characterization of $d_{\mathrm{pGH}} \to 0$ on separable pointed spaces
  via a common complete separable ambient space.
- `Metric.properSpace_of_tendsto_pointedGHDist_zero`: properness rigidity of complete
  $d_{\mathrm{pGH}}$-limits of proper spaces.
- `Metric.exists_subseq_isometryEquiv_of_isEpsIsometry_tendsto_zero`,
  `Metric.pointedGHDist_eq_zero_iff_nonempty_pointed_isometryEquiv`: Arzelà–Ascoli extraction of a
  pointed surjective isometry with uniform convergence on closed balls, and the metric definiteness
  criterion $d_{\mathrm{pGH}}((X, x), (Y, y)) = 0 \iff \exists e : X \simeq_{\mathrm{i}} Y,\;
  e(x) = y$ on proper spaces.
-/

@[expose] public section

noncomputable section

open Set Filter TopologicalSpace Function
open scoped Topology ENNReal

universe u v w

namespace Metric

/-! ### Subsection 3: Pointed Gromov–Hausdorff distance and pointed ε-isometries -/

section PointedGHDist

section PseudoGH

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Predicate asserting that a pseudometric `m` on `X ⊕ Y` makes `Sum.inl` and `Sum.inr` isometric
embeddings and identifies `.inl x` and `.inr y` at distance zero. -/
def IsAdmissiblePointedPseudometric (x : X) (y : Y) (m : PseudoMetricSpace (X ⊕ Y)) : Prop :=
  @Isometry X (X ⊕ Y) _ m.toPseudoEMetricSpace Sum.inl ∧
    @Isometry Y (X ⊕ Y) _ m.toPseudoEMetricSpace Sum.inr ∧
    @dist (X ⊕ Y) m.toDist (.inl x) (.inr y) = 0

@[simp, grind =]
theorem isAdmissiblePointedPseudometric_iff (x : X) (y : Y) (m : PseudoMetricSpace (X ⊕ Y)) :
    IsAdmissiblePointedPseudometric x y m ↔
      @Isometry X (X ⊕ Y) _ m.toPseudoEMetricSpace Sum.inl ∧
        @Isometry Y (X ⊕ Y) _ m.toPseudoEMetricSpace Sum.inr ∧
        @dist (X ⊕ Y) m.toDist (.inl x) (.inr y) = 0 := Iff.rfl

/-- The set of admissible pointed pseudometrics on `X ⊕ Y` is always nonempty. -/
theorem exists_admissiblePointedPseudometric (x : X) (y : Y) :
    ∃ m : PseudoMetricSpace (X ⊕ Y), IsAdmissiblePointedPseudometric x y m := by
  have hiX : Isometry (fun u : X ↦ (u, y)) := Isometry.of_dist_eq fun _ _ ↦ by simp [Prod.dist_eq]
  have hiY : Isometry (fun v : Y ↦ (x, v)) := Isometry.of_dist_eq fun _ _ ↦ by simp [Prod.dist_eq]
  let sm := basepointShiftPseudometric hiX hiY x y
  have hdom := basepointShiftDist_le_cross hiX hiY x y
  let qm := basepointQuotPseudometric sm x y
  exact ⟨qm, @Isometry.of_dist_eq X (X ⊕ Y) _ qm Sum.inl
      (basepointQuotDist_inl_eq sm x y
        (@Isometry.of_dist_eq X (X ⊕ Y) _ sm Sum.inl fun _ _ ↦ rfl) hdom.1),
    @Isometry.of_dist_eq Y (X ⊕ Y) _ qm Sum.inr
      (basepointQuotDist_inr_eq sm x y
        (@Isometry.of_dist_eq Y (X ⊕ Y) _ sm Sum.inr fun _ _ ↦ rfl) hdom.2),
    (basepointQuotDist_universal sm x y).1⟩

/-- Pointed Gromov–Hausdorff distance `d_pGH((X, x), (Y, y))` between pointed pseudometric spaces,
defined universe-independently via admissible pointed pseudometrics on `X ⊕ Y`. -/
def pointedGHDist (x : X) (y : Y) : ℝ :=
  sInf ((fun m : PseudoMetricSpace (X ⊕ Y) ↦
    @pointedHausdorffDist (X ⊕ Y) m (.inl x) (range Sum.inl) (range Sum.inr)) ''
    {m | IsAdmissiblePointedPseudometric x y m})

/-- Unfolding lemma for `Metric.pointedGHDist`. -/
theorem pointedGHDist_def (x : X) (y : Y) :
    pointedGHDist x y =
      sInf ((fun m : PseudoMetricSpace (X ⊕ Y) ↦
        @pointedHausdorffDist (X ⊕ Y) m (.inl x) (range Sum.inl) (range Sum.inr)) ''
        {m | IsAdmissiblePointedPseudometric x y m}) := rfl

private abbrev pointedGHImage (x : X) (y : Y) : Set ℝ :=
  (fun m : PseudoMetricSpace (X ⊕ Y) ↦
    @pointedHausdorffDist (X ⊕ Y) m (.inl x) (range Sum.inl) (range Sum.inr)) ''
    {m | IsAdmissiblePointedPseudometric x y m}

private theorem pointedGHImage_bddBelow (x : X) (y : Y) : BddBelow (pointedGHImage x y) :=
  ⟨0, by rintro _ ⟨m, -, rfl⟩; exact @pointedHausdorffDist_nonneg (X ⊕ Y) m _ _ _⟩

private theorem pointedGHImage_nonempty (x : X) (y : Y) : (pointedGHImage x y).Nonempty :=
  let ⟨m, hm⟩ := exists_admissiblePointedPseudometric x y; ⟨_, ⟨m, hm, rfl⟩⟩

/-- The pointed Gromov–Hausdorff distance is nonnegative. -/
theorem pointedGHDist_nonneg (x : X) (y : Y) : 0 ≤ pointedGHDist x y :=
  le_csInf (pointedGHImage_nonempty x y) <| by
    rintro _ ⟨m, -, rfl⟩; exact @pointedHausdorffDist_nonneg (X ⊕ Y) m _ _ _

/-- The pointed Gromov–Hausdorff distance is bounded above by `1 / 2`. -/
theorem pointedGHDist_le_half (x : X) (y : Y) : pointedGHDist x y ≤ 1 / 2 := by
  obtain ⟨_, ⟨m, hm, rfl⟩⟩ := pointedGHImage_nonempty x y
  exact (csInf_le (pointedGHImage_bddBelow x y) ⟨m, hm, rfl⟩).trans
    (@pointedHausdorffDist_le_half (X ⊕ Y) m _ _ _)

/-- Upper bound for `Metric.pointedGHDist` from an isometric coupling identifying basepoints up to
zero pseudodistance. -/
theorem pointedGHDist_le_pointedHausdorffDist_of_dist_zero {Z : Type w} [PseudoMetricSpace Z]
    {x : X} {y : Y} {z : Z} {f : X → Z} {g : Y → Z}
    (hf : Isometry f) (hg : Isometry g) (hfx : dist (f x) z = 0) (hgy : dist (g y) z = 0) :
    pointedGHDist x y ≤ pointedHausdorffDist z (range f) (range g) := by
  let m : PseudoMetricSpace (X ⊕ Y) := PseudoMetricSpace.induced (Sum.elim f g) inferInstance
  have hm : IsAdmissiblePointedPseudometric x y m :=
    ⟨@Isometry.of_dist_eq X (X ⊕ Y) _ m Sum.inl fun u₁ u₂ ↦ hf.dist_eq u₁ u₂,
      @Isometry.of_dist_eq Y (X ⊕ Y) _ m Sum.inr fun v₁ v₂ ↦ hg.dist_eq v₁ v₂,
      le_antisymm ((dist_triangle (f x) z (g y)).trans (by rw [dist_comm z (g y)]; linarith))
        dist_nonneg⟩
  have himg := @_root_.Isometry.pointedHausdorffDist_image (X ⊕ Y) m Z _ (Sum.elim f g)
    (@Isometry.of_dist_eq (X ⊕ Y) Z m _ (Sum.elim f g) fun _ _ ↦ rfl) (.inl x)
    (range Sum.inl) (range Sum.inr)
  simp only [← range_comp, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl] at himg
  exact (csInf_le (pointedGHImage_bddBelow x y) ⟨m, hm, rfl⟩).trans
    (himg.symm.trans (pointedHausdorffDist_congr_basepoint hfx _ _)).le

/-- Upper bound for `Metric.pointedGHDist` from any pointed isometric coupling into `(Z, z)`. -/
theorem pointedGHDist_le_pointedHausdorffDist {Z : Type w} [PseudoMetricSpace Z]
    {x : X} {y : Y} {z : Z} {f : X → Z} {g : Y → Z}
    (hf : Isometry f) (hg : Isometry g) (hfx : f x = z) (hgy : g y = z) :
    pointedGHDist x y ≤ pointedHausdorffDist z (range f) (range g) :=
  pointedGHDist_le_pointedHausdorffDist_of_dist_zero hf hg (by simp [hfx]) (by simp [hgy])

/-- The pointed Gromov–Hausdorff distance from `(X, x)` to itself is zero. -/
@[simp]
theorem pointedGHDist_self (x : X) : pointedGHDist x x = 0 :=
  le_antisymm
    ((pointedGHDist_le_pointedHausdorffDist isometry_id isometry_id rfl rfl).trans_eq
      (pointedHausdorffDist_self x (range id)))
    (pointedGHDist_nonneg x x)

end PseudoGH

private theorem pointedGHDist_symm_le {A : Type u} {B : Type v} [PseudoMetricSpace A]
    [PseudoMetricSpace B] (a : A) (b : B) : pointedGHDist a b ≤ pointedGHDist b a :=
  le_csInf (pointedGHImage_nonempty b a) <| by
    rintro _ ⟨m, ⟨hinl, hinr, hba0⟩, rfl⟩
    exact (@pointedGHDist_le_pointedHausdorffDist_of_dist_zero A B _ _ (B ⊕ A) m a b (.inl b)
      Sum.inr Sum.inl hinr hinl (by rwa [@dist_comm (B ⊕ A) m]) (@dist_self (B ⊕ A) m _)).trans_eq
      (@pointedHausdorffDist_comm (B ⊕ A) m (.inl b) (range Sum.inr) (range Sum.inl))

/-- Symmetry of `Metric.pointedGHDist`. -/
theorem pointedGHDist_comm {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) : pointedGHDist x y = pointedGHDist y x :=
  le_antisymm (pointedGHDist_symm_le x y) (pointedGHDist_symm_le y x)

private theorem pointedGHDist_congr_le {A : Type*} {A' : Type*} {B : Type*} {B' : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace A'] [PseudoMetricSpace B] [PseudoMetricSpace B']
    (fA : A ≃ᵢ A') (fB : B ≃ᵢ B') (a : A) (b : B) :
    pointedGHDist a b ≤ pointedGHDist (fA a) (fB b) :=
  le_csInf (pointedGHImage_nonempty (fA a) (fB b)) <| by
    rintro _ ⟨m, ⟨hinl, hinr, h0⟩, rfl⟩
    have hA : @Isometry _ (A' ⊕ B') _ m.toPseudoEMetricSpace (Sum.inl ∘ fA) :=
      @Isometry.comp _ _ (A' ⊕ B') _ _ m.toPseudoEMetricSpace Sum.inl fA hinl fA.isometry
    have hB : @Isometry _ (A' ⊕ B') _ m.toPseudoEMetricSpace (Sum.inr ∘ fB) :=
      @Isometry.comp _ _ (A' ⊕ B') _ _ m.toPseudoEMetricSpace Sum.inr fB hinr fB.isometry
    have hle := @pointedGHDist_le_pointedHausdorffDist_of_dist_zero A B _ _ (A' ⊕ B') m a b
      (.inl (fA a)) (Sum.inl ∘ fA) (Sum.inr ∘ fB) hA hB (@dist_self (A' ⊕ B') m _)
      (by rwa [@dist_comm (A' ⊕ B') m])
    rwa [fA.surjective.range_comp Sum.inl, fB.surjective.range_comp Sum.inr] at hle

/-- Invariance of `Metric.pointedGHDist` under pointed isometric equivalences. -/
theorem pointedGHDist_congr {X : Type u} {X' : Type*} {Y : Type v} {Y' : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace X'] [PseudoMetricSpace Y] [PseudoMetricSpace Y']
    (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') (x : X) (y : Y) :
    pointedGHDist (eX x) (eY y) = pointedGHDist x y :=
  le_antisymm
    (by simpa using pointedGHDist_congr_le eX.symm eY.symm (eX x) (eY y))
    (pointedGHDist_congr_le eX eY x y)

/-- If `e : X ≃ᵢ Y` is a surjective isometry with `e x = y`, then `pointedGHDist x y = 0`. -/
theorem pointedGHDist_eq_zero_of_isometryEquiv {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x : X} {y : Y} (e : X ≃ᵢ Y) (he : e x = y) :
    pointedGHDist x y = 0 := by
  have hc := pointedGHDist_congr e (IsometryEquiv.refl Y) x (e x)
  have hrefl : (IsometryEquiv.refl Y) (e x) = e x := rfl
  rw [hrefl, pointedGHDist_self, he] at hc
  exact hc.symm

/-- Extraction of a pointed metric coupling `(Z, z)` whenever `pointedGHDist x y < ε`. -/
theorem exists_pointed_coupling_of_pointedGHDist_lt {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {x : X} {y : Y} {ε : ℝ} (h : pointedGHDist x y < ε) :
    ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (z : Z) (f : X → Z) (g : Y → Z),
      Isometry f ∧ Isometry g ∧ f x = z ∧ g y = z ∧
      pointedHausdorffDist z (range f) (range g) < ε ∧
      ((SeparableSpace X ∧ SeparableSpace Y) → SeparableSpace Z) := by
  obtain ⟨_, ⟨m, ⟨hinl, hinr, hxy0⟩, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (pointedGHImage_bddBelow x y) (pointedGHImage_nonempty x y)).1 h
  let Z : Type (max u v) := @SeparationQuotient (X ⊕ Y) m.toUniformSpace.toTopologicalSpace
  let instZ : MetricSpace Z := @SeparationQuotient.instMetricSpace (X ⊕ Y) m
  let _ : MetricSpace Z := instZ
  let q : X ⊕ Y → Z := @SeparationQuotient.mk (X ⊕ Y) m.toUniformSpace.toTopologicalSpace
  let f : X → Z := fun u ↦ q (.inl u); let g : Y → Z := fun v ↦ q (.inr v)
  have hf : Isometry f :=
    Isometry.of_dist_eq fun u₁ u₂ ↦ @Isometry.dist_eq X (X ⊕ Y) _ m Sum.inl hinl u₁ u₂
  have hg : Isometry g :=
    Isometry.of_dist_eq fun v₁ v₂ ↦ @Isometry.dist_eq Y (X ⊕ Y) _ m Sum.inr hinr v₁ v₂
  have hfg : f x = g y :=
    (@SeparationQuotient.mk_eq_mk (X ⊕ Y) m.toUniformSpace.toTopologicalSpace (.inl x) (.inr y)).2
      ((@Metric.inseparable_iff (X ⊕ Y) m (.inl x) (.inr y)).2 hxy0)
  have himg := @_root_.Isometry.pointedHausdorffDist_image (X ⊕ Y) m Z _ q
    (@Isometry.of_dist_eq (X ⊕ Y) Z m _ q fun _ _ ↦ rfl) (.inl x) (range Sum.inl) (range Sum.inr)
  have h1 : q '' range Sum.inl = range f := by rw [← range_comp]; rfl
  have h2 : q '' range Sum.inr = range g := by rw [← range_comp]; rfl
  rw [h1, h2] at himg
  refine ⟨Z, instZ, f x, f, g, hf, hg, rfl, hfg.symm, himg.trans_lt hlt, ?_⟩
  rintro ⟨_, _⟩; exact separableSpace_separationQuotient_sum m hf.continuous hg.continuous

/-- Characterization of `Metric.pointedGHDist` as the infimum of
`pointedHausdorffDist z (range f) (range g)` over all pointed metric couplings `(Z, z)`. -/
theorem pointedGHDist_eq_sInf_couplings {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (x : X) (y : Y) :
    pointedGHDist x y =
      sInf {r : ℝ | ∃ (Z : Type (max u (max v w))) (_ : MetricSpace Z) (z : Z)
        (f : X → Z) (g : Y → Z), Isometry f ∧ Isometry g ∧ f x = z ∧ g y = z ∧
        r = pointedHausdorffDist z (range f) (range g)} := by
  set S := {r : ℝ | ∃ (Z : Type (max u (max v w))) (_ : MetricSpace Z) (z : Z)
    (f : X → Z) (g : Y → Z), Isometry f ∧ Isometry g ∧ f x = z ∧ g y = z ∧
    r = pointedHausdorffDist z (range f) (range g)}
  have hlift : ∀ {ε : ℝ}, pointedGHDist x y < ε → ∃ r ∈ S, r < ε := fun {ε} hε ↦ by
    obtain ⟨Z₀, instZ₀, z₀, f₀, g₀, hf₀, hg₀, hfx₀, hgy₀, hlt, -⟩ :=
      exists_pointed_coupling_of_pointedGHDist_lt hε
    let _ : MetricSpace Z₀ := instZ₀; let Z : Type (max u (max v w)) := ULift.{w} Z₀
    have hup : Isometry (ULift.up : Z₀ → Z) := Isometry.of_dist_eq fun _ _ ↦ rfl
    have heq := hup.pointedHausdorffDist_image z₀ (range f₀) (range g₀)
    rw [← range_comp, ← range_comp] at heq
    exact ⟨_, ⟨Z, inferInstance, ULift.up z₀, ULift.up ∘ f₀, ULift.up ∘ g₀,
      hup.comp hf₀, hup.comp hg₀, congr_arg ULift.up hfx₀, congr_arg ULift.up hgy₀, rfl⟩,
      heq.trans_lt hlt⟩
  obtain ⟨r₀, hr₀, -⟩ :=
    hlift (lt_of_le_of_lt (pointedGHDist_le_half x y) (by norm_num : (1 / 2 : ℝ) < 1))
  have hSbdd : BddBelow S := ⟨0, by
    rintro _ ⟨Z, instZ, z, f, g, -, -, -, -, rfl⟩
    let _ : MetricSpace Z := instZ; exact pointedHausdorffDist_nonneg z (range f) (range g)⟩
  refine le_antisymm (le_csInf ⟨r₀, hr₀⟩ ?_) (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  · rintro _ ⟨Z, instZ, z, f, g, hf, hg, hfx, hgy, rfl⟩
    let _ : MetricSpace Z := instZ; exact pointedGHDist_le_pointedHausdorffDist hf hg hfx hgy
  · obtain ⟨r, hrS, hrlt⟩ := hlift (ε := pointedGHDist x y + δ) (by linarith)
    exact (csInf_le hSbdd hrS).trans hrlt.le

/-- Basepoint-shift upper bound for `Metric.pointedGHDist` under an unpointed isometric coupling. -/
theorem pointedGHDist_le_add_two_mul_dist {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g) (x : X) (y : Y) :
    pointedGHDist x y ≤ pointedHausdorffDist (f x) (range f) (range g) + 2 * dist (f x) (g y) := by
  set a := pointedHausdorffDist (f x) (range f) (range g); set b := dist (f x) (g y)
  have hb0 : 0 ≤ b := dist_nonneg
  by_cases hab : 1 / 2 ≤ a + 2 * b
  · exact (pointedGHDist_le_half x y).trans hab
  have hab' : a + 2 * b < 1 / 2 := not_le.1 hab
  obtain ⟨Z', instZ', ιX, ιY, hιX, hιY, heq, hle, -⟩ :=
    exists_metricSpace_same_basepoint_add_dist hf hg x y
  let _ : MetricSpace Z' := instZ'
  refine (pointedGHDist_le_pointedHausdorffDist hιX hιY rfl heq.symm).trans
    (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  set δ' := min (δ / 2) ((1 / 2 - (a + 2 * b)) / 2)
  have hδ'0 : 0 < δ' := lt_min (by positivity) (by linarith)
  have hδ'r : δ' ≤ (1 / 2 - (a + 2 * b)) / 2 := min_le_right _ _
  set η := a + δ'; set η' := η + 2 * b
  have hη0 : 0 < η := lt_of_le_of_lt (pointedHausdorffDist_nonneg _ _ _) (by linarith)
  have hη'0 : 0 < η' := by linarith
  have hη'half : η' < 1 / 2 := by linarith
  have hap := isPointedHausdorffApprox_of_pointedHausdorffDist_lt (z := f x) (X := range f)
    (Y := range g) (ε := η) (by linarith) (by linarith)
  have hrad : 1 / η' + b ≤ 1 / η := by
    have hnum : 1 / η - (1 / η' + b) = b * (2 - η * η') / (η * η') := by
      change 1 / η - (1 / (η + 2 * b) + b) = b * (2 - η * (η + 2 * b)) / (η * (η + 2 * b))
      field_simp; ring
    rw [← sub_nonneg, hnum]; exact div_nonneg (mul_nonneg hb0 (by nlinarith)) (by positivity)
  have hap' : IsPointedHausdorffApprox (ιX x) (range ιX) (range ιY) η' := ⟨by
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    have hu₁ : f u ∈ closedBall (f x) (1 / η) := by
      rw [mem_closedBall, hf.dist_eq, ← hιX.dist_eq]
      exact (mem_closedBall.1 hu).trans (one_div_le_one_div_of_le hη0 (by linarith))
    obtain ⟨_, ⟨v, rfl⟩, huv⟩ := hap.1 (f u) ⟨⟨u, rfl⟩, hu₁⟩
    exact ⟨ιY v, ⟨v, rfl⟩, (hle u v).trans (by linarith)⟩, by
    rintro _ ⟨⟨v, rfl⟩, hv⟩
    have hv₁ : dist (g v) (f x) ≤ 1 / η := (dist_triangle (g v) (g y) (f x)).trans <| by
      rw [dist_comm (g y) (f x), hg.dist_eq, ← hιY.dist_eq, ← heq]
      exact (add_le_add (mem_closedBall.1 hv) le_rfl).trans hrad
    obtain ⟨_, ⟨u, rfl⟩, hvu⟩ := hap.2 (g v) ⟨⟨v, rfl⟩, hv₁⟩
    exact ⟨ιX u, ⟨u, rfl⟩, by
      rw [dist_comm]; exact (hle u v).trans (by rw [dist_comm (f u)]; linarith)⟩⟩
  have hle' := pointedHausdorffDist_le_of_isPointedHausdorffApprox hη'0 hap'
  linarith [min_le_left (δ / 2) ((1 / 2 - (a + 2 * b)) / 2)]

/-- Triangle inequality for `Metric.pointedGHDist` across pointed metric spaces. -/
theorem pointedGHDist_triangle {X₁ : Type u} {X₂ : Type v} {X₃ : Type w}
    [MetricSpace X₁] [MetricSpace X₂] [MetricSpace X₃] (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) :
    pointedGHDist x₁ x₃ ≤ pointedGHDist x₁ x₂ + pointedGHDist x₂ x₃ := by
  set a := pointedGHDist x₁ x₂; set b := pointedGHDist x₂ x₃
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨Z₁₂, inst₁₂, z₁₂, f₁, g₁, hf₁, hg₁, hfx₁, hgx₂, hlt₁, -⟩ :=
    exists_pointed_coupling_of_pointedGHDist_lt (x := x₁) (y := x₂) (ε := a + δ / 2) (by linarith)
  obtain ⟨Z₂₃, inst₂₃, z₂₃, f₂, g₂, hf₂, hg₂, hfx₂, hgx₃, hlt₂, -⟩ :=
    exists_pointed_coupling_of_pointedGHDist_lt (x := x₂) (y := x₃) (ε := b + δ / 2) (by linarith)
  let _ : MetricSpace Z₁₂ := inst₁₂; let _ : MetricSpace Z₂₃ := inst₂₃
  obtain ⟨Z, instZ, ψ₁, ψ₂, ψ₃, hψ₁, hψ₂, hψ₃, hd₁₂, hd₂₃⟩ :=
    exists_metricSpace_glue_three f₁ g₁ f₂ g₂ hf₁ hg₁ hf₂ hg₂
  let _ : MetricSpace Z := instZ
  have heq₁₂ : ψ₁ x₁ = ψ₂ x₂ := eq_of_dist_eq_zero (by rw [hd₁₂, hfx₁, hgx₂, dist_self])
  have heq₃₂ : ψ₃ x₃ = ψ₂ x₂ := eq_of_dist_eq_zero (by rw [dist_comm, hd₂₃, hfx₂, hgx₃, dist_self])
  have hle₁ := pointedHausdorffDist_range_le_of_dist_le hψ₁ hψ₂ hf₁ hg₁ heq₁₂ rfl hfx₁ hgx₂
    fun u v ↦ (hd₁₂ u v).le
  have hle₂ := pointedHausdorffDist_range_le_of_dist_le hψ₂ hψ₃ hf₂ hg₂ rfl heq₃₂ hfx₂ hgx₃
    fun v w ↦ (hd₂₃ v w).le
  linarith [(pointedGHDist_le_pointedHausdorffDist hψ₁ hψ₃ heq₁₂ heq₃₂).trans
    (pointedHausdorffDist_triangle (ψ₂ x₂) (range ψ₁) (range ψ₂) (range ψ₃))]

/-- Pointed `ε`-isometry from `(X, x)` to `(Y, y)`: `ε > 0`, `f` is Borel measurable on
`closedBall x (1 / ε)`, `f x = y`, `f` has distortion at most `ε` on `closedBall x (1 / ε)`, and
`f '' closedBall x (1 / ε)` is an `ε`-cover of `closedBall y (1 / ε - ε)`. -/
def IsEpsIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (x : X) (y : Y) (f : X → Y) : Prop :=
  0 < ε ∧
    @Measurable (closedBall x (1 / ε)) Y (borel (closedBall x (1 / ε))) (borel Y)
      (fun w ↦ f w.1) ∧
    f x = y ∧
    (∀ z ∈ closedBall x (1 / ε), ∀ z' ∈ closedBall x (1 / ε),
      |dist (f z) (f z') - dist z z'| ≤ ε) ∧
    closedBall y (1 / ε - ε) ⊆ ⋃ w ∈ closedBall x (1 / ε), closedBall (f w) ε

@[simp, grind =]
theorem isEpsIsometry_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (x : X) (y : Y) (f : X → Y) :
    IsEpsIsometry ε x y f ↔
      0 < ε ∧
        @Measurable (closedBall x (1 / ε)) Y (borel (closedBall x (1 / ε))) (borel Y)
          (fun w ↦ f w.1) ∧
        f x = y ∧
        (∀ z ∈ closedBall x (1 / ε), ∀ z' ∈ closedBall x (1 / ε),
          |dist (f z) (f z') - dist z z'| ≤ ε) ∧
        closedBall y (1 / ε - ε) ⊆ ⋃ w ∈ closedBall x (1 / ε), closedBall (f w) ε := Iff.rfl

/-- Bridge characterization of `Metric.IsEpsIsometry` under `[BorelSpace]` instances. -/
theorem isEpsIsometry_iff_measurable_domRestrict {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (ε : ℝ) (x : X) (y : Y) (f : X → Y) :
    IsEpsIsometry ε x y f ↔
      0 < ε ∧ Measurable ((closedBall x (1 / ε)).domRestrict f) ∧ f x = y ∧
        (∀ z ∈ closedBall x (1 / ε), ∀ z' ∈ closedBall x (1 / ε),
          |dist (f z) (f z') - dist z z'| ≤ ε) ∧
        closedBall y (1 / ε - ε) ⊆ ⋃ w ∈ closedBall x (1 / ε), closedBall (f w) ε := by
  have hsub : Subtype.instMeasurableSpace (p := (· ∈ closedBall x (1 / ε))) =
      borel (closedBall x (1 / ε)) := BorelSpace.measurable_eq
  have hY : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  simp only [isEpsIsometry_iff]; rw [← hsub, ← hY]; rfl

/-- If `pointedHausdorffDist z X Y < ε ≤ 1 / 2` and `X` is separable, there exists a
Borel-measurable map `f : X ∩ closedBall z (1 / ε) → Y` moving points by at most `ε` whose image
`2ε`-covers `Y ∩ closedBall z (1 / ε - ε)`. -/
theorem exists_borel_approx_of_pointedHausdorffDist_lt {Z : Type*} [PseudoMetricSpace Z]
    {z : Z} {X Y : Set Z} [SeparableSpace X] {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hlt : pointedHausdorffDist z X Y < ε) :
    ∃ f : ↑(X ∩ closedBall z (1 / ε)) → Y,
      @Measurable ↑(X ∩ closedBall z (1 / ε)) Y (borel _) (borel Y) f ∧
      (∀ u : ↑(X ∩ closedBall z (1 / ε)), dist (f u).1 u.1 ≤ ε) ∧
      Y ∩ closedBall z (1 / ε - ε) ⊆
        ⋃ u : ↑(X ∩ closedBall z (1 / ε)), closedBall (f u).1 (2 * ε) := by
  obtain ⟨η, hη0, hηε, -, hap⟩ := exists_isPointedHausdorffApprox_of_pointedHausdorffDist_lt hlt
    hεhalf
  set A : Set Z := X ∩ closedBall z (1 / ε)
  let _ : MeasurableSpace A := borel A; have : BorelSpace A := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  have hY_mem : ∀ v, v ∈ Y ∩ closedBall z (1 / ε - ε) → ∃ u ∈ A, dist v u ≤ η := fun v hv ↦ by
    have hv_η : dist v z ≤ 1 / η := (mem_closedBall.1 hv.2).trans
      ((sub_le_self (1 / ε) hε0.le).trans (one_div_le_one_div_of_le hη0 hηε.le))
    obtain ⟨u, huX, hvu⟩ := hap.2 v ⟨hv.1, hv_η⟩
    exact ⟨u, ⟨huX, mem_closedBall.2 <| (dist_triangle u v z).trans
      (by rw [dist_comm u v]; linarith [mem_closedBall.1 hv.2])⟩, hvu⟩
  by_cases hAne : A.Nonempty
  · have : SeparableSpace A := ((IsSeparable.of_subtype X).mono inter_subset_left).separableSpace
    have : Nonempty A := hAne.to_subtype
    let center : ℕ → A := TopologicalSpace.denseSeq A
    set r : ℝ := (ε - η) / 2
    have hr0 : 0 < r := by positivity
    classical
    have hcover : ∀ u : A, ∃ n : ℕ, dist u.1 (center n).1 < r := fun u ↦ by
      obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.1
        (TopologicalSpace.denseRange_denseSeq A u) r hr0
      exact ⟨n, by simpa [Subtype.dist_eq] using hn⟩
    have hy_ex : ∀ n : ℕ, ∃ y : Y, dist (center n).1 y.1 ≤ η := fun n ↦ by
      obtain ⟨y, hyY, hdy⟩ := hap.1 (center n).1 ⟨(center n).2.1,
        (mem_closedBall.1 (center n).2.2).trans (one_div_le_one_div_of_le hη0 hηε.le)⟩
      exact ⟨⟨y, hyY⟩, hdy⟩
    choose yseq hyseq using hy_ex
    let idx : A → ℕ := fun u ↦ Nat.find (hcover u); let f : A → Y := fun u ↦ yseq (idx u)
    have hUopen : ∀ n : ℕ, IsOpen {u : A | dist u.1 (center n).1 < r} := fun n ↦ by
      simpa [Subtype.dist_eq, Metric.ball] using Metric.isOpen_ball (x := center n) (ε := r)
    have hEmeas : ∀ n : ℕ, MeasurableSet {u : A | idx u = n} := fun n ↦ by
      have heq : {u : A | idx u = n} = {u : A | dist u.1 (center n).1 < r} \
          ⋃ k : Fin n, {u : A | dist u.1 (center k.1).1 < r} := Set.ext fun u ↦
        ⟨fun (h : Nat.find (hcover u) = n) ↦ ⟨h ▸ Nat.find_spec (hcover u), fun hmem ↦ by
          obtain ⟨k, hk⟩ := mem_iUnion.1 hmem; exact Nat.find_min (hcover u) (h ▸ k.2) hk⟩,
        fun ⟨hu_n, hu_min⟩ ↦ le_antisymm (Nat.find_min' (hcover u) hu_n) <| by
          by_contra! hlt_k; exact hu_min (mem_iUnion.2 ⟨⟨_, hlt_k⟩, Nat.find_spec (hcover u)⟩)⟩
      rw [heq]
      exact (hUopen n).measurableSet.diff (MeasurableSet.iUnion fun k ↦ (hUopen k.1).measurableSet)
    have hf_meas : Measurable f := by
      intro s _
      have hpre : f ⁻¹' s = ⋃ n : ℕ, if yseq n ∈ s then {u : A | idx u = n} else ∅ :=
        Set.ext fun u ↦ ⟨fun (hu : yseq (idx u) ∈ s) ↦ mem_iUnion.2 ⟨idx u, by simp [hu]⟩,
          fun hu ↦ by
            obtain ⟨n, hn⟩ := mem_iUnion.1 hu
            by_cases hys : yseq n ∈ s
            · simp only [hys, ↓reduceIte] at hn
              change yseq (idx u) ∈ s; rwa [show idx u = n from hn]
            · simp [hys] at hn⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun n ↦ by split_ifs; exacts [hEmeas n, MeasurableSet.empty]
    have hf_dist : ∀ u : A, dist (f u).1 u.1 ≤ ε := fun u ↦ by
      have hr_def : r = (ε - η) / 2 := rfl
      rw [dist_comm]
      linarith [hr_def, dist_triangle u.1 (center (idx u)).1 (yseq (idx u)).1,
        Nat.find_spec (hcover u), hyseq (idx u)]
    refine ⟨f, hf_meas, hf_dist, fun v hv ↦ ?_⟩
    obtain ⟨u, huA, hvu⟩ := hY_mem v hv
    exact mem_iUnion.2 ⟨⟨u, huA⟩, mem_closedBall.2 <|
      (dist_triangle v u (f ⟨u, huA⟩).1).trans (by rw [dist_comm u]; linarith [hf_dist ⟨u, huA⟩])⟩
  · have : IsEmpty A := ⟨fun u ↦ hAne ⟨u.1, u.2⟩⟩
    refine ⟨isEmptyElim, by
        intro t _; rw [Set.eq_empty_of_isEmpty (isEmptyElim ⁻¹' t)]; exact MeasurableSet.empty,
      fun u ↦ isEmptyElim u, fun v hv ↦ ?_⟩
    obtain ⟨u, huA, -⟩ := hY_mem v hv; exact (hAne ⟨u, huA⟩).elim

/-- Given a pointed isometric coupling `ιX : (X, x) → (Z, z)` and `ιY : (Y, y) → (Z, z)` with
`X` separable and `pointedHausdorffDist z (range ιX) (range ιY) < ε ≤ 1 / 2`, there exists a
globally Borel-measurable pointed `2ε`-isometry `f : X → Y` satisfying
`dist (ιX u) (ιY (f u)) ≤ ε` on `closedBall x (1 / ε)`. -/
theorem exists_isEpsIsometry_of_pointed_coupling {X Y Z : Type*} [MetricSpace X] [SeparableSpace X]
    [MetricSpace Y] [PseudoMetricSpace Z] {x : X} {y : Y} {z : Z} {ιX : X → Z} {ιY : Y → Z}
    (hιX : Isometry ιX) (hιY : Isometry ιY) (hx : ιX x = z) (hy : ιY y = z)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hlt : pointedHausdorffDist z (range ιX) (range ιY) < ε) :
    ∃ f : X → Y, @Measurable X Y (borel X) (borel Y) f ∧ IsEpsIsometry (2 * ε) x y f ∧
      ∀ u ∈ closedBall x (1 / ε), dist (ιX u) (ιY (f u)) ≤ ε := by
  let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y; have : BorelSpace Y := ⟨rfl⟩
  have : SeparableSpace (range ιX) := (isSeparable_range hιX.continuous).separableSpace
  obtain ⟨g₀, hg₀_meas, hg₀_dist, -⟩ :=
    exists_borel_approx_of_pointedHausdorffDist_lt hε0 hεhalf hlt
  set B₁ : Set X := closedBall x (1 / ε)
  let A : Set Z := range ιX ∩ closedBall z (1 / ε)
  let _ : MeasurableSpace A := borel A; have : BorelSpace A := ⟨rfl⟩
  let _ : MeasurableSpace (range ιY) := borel (range ιY); have : BorelSpace (range ιY) := ⟨rfl⟩
  let j : B₁ → A := fun u ↦
    ⟨ιX u.1, ⟨u.1, rfl⟩, mem_closedBall.2 (by rw [← hx, hιX.dist_eq]; exact mem_closedBall.1 u.2)⟩
  have hj_cont : Continuous j := (hιX.continuous.comp continuous_subtype_val).subtype_mk _
  let eY : range ιY ≃ᵢ Y := hιY.isometryEquivOnRange.symm
  have heY_val : ∀ w : range ιY, ιY (eY w) = w.1 := fun w ↦
    congr_arg Subtype.val (hιY.isometryEquivOnRange.apply_symm_apply w)
  let f₀ : B₁ → Y := fun u ↦ eY (g₀ (j u))
  have hf₀_meas : Measurable f₀ :=
    eY.continuous.measurable.comp (hg₀_meas.comp hj_cont.measurable)
  classical
  let f₁ : X → Y := fun u ↦ if hu : u ∈ B₁ then f₀ ⟨u, hu⟩ else y
  have hf₁_meas : Measurable f₁ := by
    intro s hs; obtain ⟨U, hUm, hUeq⟩ := hf₀_meas hs
    have hpre : f₁ ⁻¹' s = (U ∩ B₁) ∪ (if y ∈ s then B₁ᶜ else ∅) := Set.ext fun u ↦ by
      by_cases hu : u ∈ B₁
      · have hmem : f₀ ⟨u, hu⟩ ∈ s ↔ u ∈ U := by
          change ⟨u, hu⟩ ∈ f₀ ⁻¹' s ↔ u ∈ U; rw [← hUeq]; rfl
        by_cases hys : y ∈ s <;> simp [f₁, hu, hys, hmem]
      · simp [f₁, hu]
    rw [hpre]
    refine (hUm.inter isClosed_closedBall.measurableSet).union ?_
    split_ifs; exacts [isClosed_closedBall.measurableSet.compl, MeasurableSet.empty]
  let f : X → Y := fun u ↦ if u = x then y else f₁ u
  have hf_meas : Measurable f :=
    Measurable.piecewise (isClosed_singleton (x := x)).measurableSet measurable_const hf₁_meas
  have hfx : f x = y := by simp [f]
  have hf_close : ∀ u ∈ B₁, dist (ιX u) (ιY (f u)) ≤ ε := fun u hu ↦ by
    by_cases hux : u = x
    · subst hux; simp [hfx, hx, hy, hε0.le]
    · rw [show f u = f₀ ⟨u, hu⟩ by simp [f, hux, f₁, hu], dist_comm]
      simpa [f₀, heY_val, j] using hg₀_dist (j ⟨u, hu⟩)
  refine ⟨f, hf_meas, (isEpsIsometry_iff_measurable_domRestrict _ _ _ _).2
    ⟨by positivity, hf_meas.comp continuous_subtype_val.measurable, hfx, ?_, ?_⟩, hf_close⟩
  · intro u hu u' hu'
    have hrad : 1 / (2 * ε) ≤ 1 / ε := one_div_le_one_div_of_le hε0 (by linarith)
    have hu1 := hf_close u (hu.trans hrad); have hu2 := hf_close u' (hu'.trans hrad)
    rw [← hιY.dist_eq, ← hιX.dist_eq, abs_le]
    have htri1 := dist_triangle4 (ιY (f u)) (ιX u) (ιX u') (ιY (f u'))
    have htri2 := dist_triangle4 (ιX u) (ιY (f u)) (ιY (f u')) (ιX u')
    rw [dist_comm (ιY (f u)) (ιX u)] at htri1; rw [dist_comm (ιY (f u')) (ιX u')] at htri2
    exact ⟨by linarith, by linarith⟩
  · intro v hv
    have hrad_v : dist (ιY v) z ≤ 1 / ε := by
      rw [← hy, hιY.dist_eq]
      exact (mem_closedBall.1 hv).trans
        ((sub_le_self _ (by positivity)).trans (one_div_le_one_div_of_le hε0 (by linarith)))
    obtain ⟨_, ⟨u, rfl⟩, hvu⟩ :=
      (isPointedHausdorffApprox_of_pointedHausdorffDist_lt hlt hεhalf).2 (ιY v) ⟨⟨v, rfl⟩, hrad_v⟩
    have hu_rad : dist u x ≤ 1 / (2 * ε) := by
      rw [← hιX.dist_eq, hx]
      have hv' : dist (ιY v) z ≤ 1 / (2 * ε) - 2 * ε := by
        rw [← hy, hιY.dist_eq]; exact mem_closedBall.1 hv
      have htri := dist_triangle (ιX u) (ιY v) z; rw [dist_comm (ιX u) (ιY v)] at htri; linarith
    have hu_B₁ : u ∈ B₁ :=
      mem_closedBall.2 (hu_rad.trans (one_div_le_one_div_of_le hε0 (by linarith)))
    refine mem_iUnion₂.2 ⟨u, mem_closedBall.2 hu_rad, mem_closedBall.2 ?_⟩
    rw [← hιY.dist_eq]; linarith [dist_triangle (ιY v) (ιX u) (ιY (f u)), hf_close u hu_B₁]

/-- If `pointedGHDist x y < ε ≤ 1 / 2` and `X` is separable, there exists a globally
Borel-measurable pointed `2ε`-isometry `f : X → Y`. -/
theorem exists_isEpsIsometry_of_pointedGHDist_lt {X : Type u} {Y : Type v} [MetricSpace X]
    [SeparableSpace X] [MetricSpace Y] {x : X} {y : Y} {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hlt : pointedGHDist x y < ε) :
    ∃ f : X → Y, @Measurable X Y (borel X) (borel Y) f ∧ IsEpsIsometry (2 * ε) x y f := by
  obtain ⟨Z, instZ, z, ιX, ιY, hιX, hιY, hx, hy, hH, -⟩ :=
    exists_pointed_coupling_of_pointedGHDist_lt hlt
  let _ : MetricSpace Z := instZ
  obtain ⟨f, hfm, hf, -⟩ := exists_isEpsIsometry_of_pointed_coupling hιX hιY hx hy hε0 hεhalf hH
  exact ⟨f, hfm, hf⟩

/-- Any pointed `ε`-isometry `f : (X, x) → (Y, y)` (for arbitrary `ε > 0`) induces a pointed metric
coupling `(Z, z)` with `dist (ιX u) (ιY (f u)) ≤ ε` on `closedBall x (1 / ε)` and
`pointedHausdorffDist z (range ιX) (range ιY) ≤ 2 * ε`. -/
theorem IsEpsIsometry.exists_pointed_coupling {X : Type u} {Y : Type v} [MetricSpace X]
    [MetricSpace Y] {ε : ℝ} {x : X} {y : Y} {f : X → Y} (hf : IsEpsIsometry ε x y f) :
    ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (z : Z) (ιX : X → Z) (ιY : Y → Z),
      Isometry ιX ∧ Isometry ιY ∧ ιX x = z ∧ ιY y = z ∧
      (∀ u ∈ closedBall x (1 / ε), dist (ιX u) (ιY (f u)) ≤ ε) ∧
      pointedHausdorffDist z (range ιX) (range ιY) ≤ 2 * ε ∧
      ((SeparableSpace X ∧ SeparableSpace Y) → SeparableSpace Z) := by
  obtain ⟨hε0, -, hfx, hdist, hcov⟩ := hf
  set B : Set X := closedBall x (1 / ε)
  have hxB : x ∈ B := mem_closedBall_self (by positivity)
  have : Nonempty B := ⟨⟨x, hxB⟩⟩
  let Φ : B → X := Subtype.val; let Ψ : B → Y := fun p ↦ f p.1
  have H : ∀ p q : B, |dist (Φ p) (Φ q) - dist (Ψ p) (Ψ q)| ≤ 2 * ε := fun p q ↦ by
    rw [abs_sub_comm]; exact (hdist p.1 p.2 q.1 q.2).trans (by linarith)
  let m : PseudoMetricSpace (X ⊕ Y) := (glueMetricApprox Φ Ψ ε hε0 H).toPseudoMetricSpace
  have hdomX : ∀ u : X, @dist (X ⊕ Y) m.toDist (.inl u) (.inl x) ≤
      @dist (X ⊕ Y) m.toDist (.inl u) (.inr y) := fun u ↦ by
    change dist u x ≤ (⨅ p : B, dist u p.1 + dist y (f p.1)) + ε
    rw [← sub_le_iff_le_add]; refine le_ciInf fun p ↦ ?_
    have hd := (abs_le.1 (hdist p.1 p.2 x hxB)).1
    rw [hfx, dist_comm (f p.1) y] at hd; linarith [dist_triangle u p.1 x]
  have hdomY : ∀ v : Y, @dist (X ⊕ Y) m.toDist (.inr v) (.inr y) ≤
      @dist (X ⊕ Y) m.toDist (.inr v) (.inl x) := fun v ↦ by
    change dist v y ≤ (⨅ p : B, dist x p.1 + dist v (f p.1)) + ε
    rw [← sub_le_iff_le_add]; refine le_ciInf fun p ↦ ?_
    have hd := (abs_le.1 (hdist p.1 p.2 x hxB)).2
    rw [hfx, dist_comm p.1 x] at hd; linarith [dist_triangle v (f p.1) y]
  obtain ⟨Z, instZ, ιX, ιY, hιX, hιY, hxy, hcross, hsep⟩ :=
    exists_metricSpace_quot_same_basepoint m x y
      (@Isometry.of_dist_eq X (X ⊕ Y) _ m Sum.inl fun _ _ ↦ rfl)
      (@Isometry.of_dist_eq Y (X ⊕ Y) _ m Sum.inr fun _ _ ↦ rfl) hdomX hdomY
  let _ : MetricSpace Z := instZ
  have hclose : ∀ u ∈ B, dist (ιX u) (ιY (f u)) ≤ ε := fun u hu ↦
    (hcross u (f u)).trans_eq (glueDist_glued_points Φ Ψ ε ⟨u, hu⟩)
  refine ⟨Z, instZ, ιX x, ιX, ιY, hιX, hιY, rfl, hxy.symm, hclose, ?_, hsep⟩
  by_cases hlt : 2 * ε < 1 / 2
  · have hrad1 : 1 / (2 * ε) ≤ 1 / ε := one_div_le_one_div_of_le hε0 (by linarith)
    have hrad2 : 1 / (2 * ε) ≤ 1 / ε - ε := by
      have hnum : (1 / ε - ε) - 1 / (2 * ε) = (1 - 2 * ε ^ 2) / (2 * ε) := by field_simp; ring
      rw [← sub_nonneg, hnum]; exact div_nonneg (by nlinarith) (by positivity)
    refine pointedHausdorffDist_le_of_isPointedHausdorffApprox (by positivity) ⟨?_, ?_⟩
    · rintro _ ⟨⟨u, rfl⟩, hu⟩
      have huB : u ∈ B := by
        rw [mem_closedBall, ← hιX.dist_eq]; exact (mem_closedBall.1 hu).trans hrad1
      exact ⟨ιY (f u), ⟨f u, rfl⟩, (hclose u huB).trans (by linarith)⟩
    · rintro _ ⟨⟨v, rfl⟩, hv⟩
      have hv_cov : v ∈ closedBall y (1 / ε - ε) := by
        rw [mem_closedBall, ← hιY.dist_eq, ← hxy]; exact (mem_closedBall.1 hv).trans hrad2
      obtain ⟨w, hwB, hvw⟩ := mem_iUnion₂.1 (hcov hv_cov)
      refine ⟨ιX w, ⟨w, rfl⟩, ?_⟩
      have htri := dist_triangle (ιY v) (ιY (f w)) (ιX w)
      rw [hιY.dist_eq, dist_comm (ιY (f w))] at htri; linarith [mem_closedBall.1 hvw, hclose w hwB]
  · exact (pointedHausdorffDist_le_half _ _ _).trans (not_lt.1 hlt)

/-- Any pointed `ε`-isometry `f : (X, x) → (Y, y)` bounds `pointedGHDist x y ≤ 2 * ε`. -/
theorem IsEpsIsometry.pointedGHDist_le {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {ε : ℝ} {x : X} {y : Y} {f : X → Y} (hf : IsEpsIsometry ε x y f) :
    pointedGHDist x y ≤ 2 * ε := by
  obtain ⟨Z, instZ, z, ιX, ιY, hιX, hιY, hx, hy, -, hH, -⟩ := hf.exists_pointed_coupling
  let _ : MetricSpace Z := instZ
  exact (pointedGHDist_le_pointedHausdorffDist hιX hιY hx hy).trans hH

/-- Sharpness witness for `Metric.IsEpsIsometry.pointedGHDist_le`: on `{0, 1 / 10} ⊂ ℝ` and
`{0, 2 / 10, 3 / 10} ⊂ ℝ` based at `0` with `ε = 1 / 10`, `pointedGHDist = 2 * ε` is attained. -/
theorem exists_isEpsIsometry_pointedGHDist_eq_two_mul :
    let X : Set ℝ := ({0, 1 / 10} : Set ℝ)
    let Y : Set ℝ := ({0, 2 / 10, 3 / 10} : Set ℝ)
    let x₀ : X := ⟨0, Or.inl rfl⟩
    let y₀ : Y := ⟨0, Or.inl rfl⟩
    ∃ f : X → Y, IsEpsIsometry (1 / 10) x₀ y₀ f ∧ pointedGHDist x₀ y₀ = 2 * (1 / 10) := by
  intro X Y x₀ y₀
  let x₁ : X := ⟨1 / 10, Or.inr rfl⟩
  let y₂ : Y := ⟨2 / 10, Or.inr (Or.inl rfl)⟩; let y₃ : Y := ⟨3 / 10, Or.inr (Or.inr rfl)⟩
  classical
  let f : X → Y := fun u ↦ if u = x₀ then y₀ else y₂
  have hf₀ : f x₀ = y₀ := by simp [f]
  have hf₁ : f x₁ = y₂ := by
    have hne : x₁ ≠ x₀ := by intro h; have := congr_arg Subtype.val h; norm_num [x₀, x₁] at this
    simp [f, hne]
  have hf_eps : IsEpsIsometry (1 / 10) x₀ y₀ f := by
    let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
    let _ : MeasurableSpace Y := borel Y; have : BorelSpace Y := ⟨rfl⟩
    rw [isEpsIsometry_iff_measurable_domRestrict]
    refine ⟨by norm_num, (Measurable.piecewise (isClosed_singleton (x := x₀)).measurableSet
      measurable_const measurable_const).comp continuous_subtype_val.measurable, hf₀, ?_, ?_⟩
    · rintro ⟨a, ha⟩ - ⟨b, hb⟩ -
      have ha' : (⟨a, ha⟩ : X) = x₀ ∨ (⟨a, ha⟩ : X) = x₁ := by
        rcases ha with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hb' : (⟨b, hb⟩ : X) = x₀ ∨ (⟨b, hb⟩ : X) = x₁ := by
        rcases hb with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> rw [h1, h2] <;>
        simp only [hf₀, hf₁, Subtype.dist_eq, Real.dist_eq, x₀, x₁, y₀, y₂] <;> norm_num
    · rintro ⟨b, rfl | rfl | rfl⟩ -
      · exact mem_iUnion₂.2 ⟨x₀, by simp [x₀], by simp [hf₀, y₀]⟩
      · exact mem_iUnion₂.2
          ⟨x₁, by norm_num [mem_closedBall, Subtype.dist_eq, Real.dist_eq, x₀, x₁],
            by simp [hf₁, y₂]⟩
      · exact mem_iUnion₂.2
          ⟨x₁, by norm_num [mem_closedBall, Subtype.dist_eq, Real.dist_eq, x₀, x₁],
            by norm_num [hf₁, mem_closedBall, Subtype.dist_eq, Real.dist_eq, y₂]⟩
  refine ⟨f, hf_eps,
    le_antisymm hf_eps.pointedGHDist_le (le_csInf (pointedGHImage_nonempty x₀ y₀) ?_)⟩
  rintro _ ⟨m, ⟨hinl, hinr, hxy0⟩, rfl⟩
  refine @le_pointedHausdorffDist_of_forall (X ⊕ Y) m (.inl x₀) (range Sum.inl) (range Sum.inr)
    (2 * (1 / 10)) (by norm_num) fun ε hε0 _ hap ↦ ?_
  by_contra! hlt
  have hd30 : @dist (X ⊕ Y) m.toDist (.inr y₃) (.inr y₀) = 3 / 10 := by
    rw [@Isometry.dist_eq Y (X ⊕ Y) _ m Sum.inr hinr]
    norm_num [Subtype.dist_eq, Real.dist_eq, y₃, y₀]
  have hrad : @dist (X ⊕ Y) m.toDist (.inr y₃) (.inl x₀) ≤ 1 / ε := by
    have htri := @dist_triangle (X ⊕ Y) m (.inr y₃) (.inr y₀) (.inl x₀)
    have hxy0' : @dist (X ⊕ Y) m.toDist (.inr y₀) (.inl x₀) = 0 := by rwa [@dist_comm (X ⊕ Y) m]
    have h5 : (5 : ℝ) ≤ 1 / ε := by rw [le_one_div _ hε0] <;> linarith
    linarith
  obtain ⟨_, ⟨u, rfl⟩, hdu⟩ := hap.2 (.inr y₃) ⟨⟨y₃, rfl⟩, hrad⟩
  have hu0 : @dist (X ⊕ Y) m.toDist (.inl u) (.inl x₀) ≤ 1 / 10 := by
    rw [@Isometry.dist_eq X (X ⊕ Y) _ m Sum.inl hinl]
    rcases u with ⟨uval, rfl | rfl⟩ <;> norm_num [Subtype.dist_eq, Real.dist_eq, x₀]
  linarith [@dist_triangle4 (X ⊕ Y) m (.inr y₃) (.inl u) (.inl x₀) (.inr y₀)]

end PointedGHDist

/-! ### Subsection 4a: Completeness of `pointedGHDist`, properness rigidity, and Arzelà–Ascoli -/

section CompletenessAndProperness

/-- Cauchy completeness of `Metric.pointedGHDist`: every `pointedGHDist`-Cauchy sequence
`((X n, x n))` of pointed metric spaces converges with respect to `pointedGHDist` to a complete
pointed metric space `(L, zL)`, which is separable whenever every `X n` is separable. -/
theorem exists_complete_limit_of_pointedGHDist_cauchy {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    (x : ∀ n, X n)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, pointedGHDist (x m) (x n) < ε) :
    ∃ (L : Type u) (instL : MetricSpace L) (_ : @CompleteSpace L instL.toUniformSpace) (zL : L),
      ((∀ n, SeparableSpace (X n)) →
        @SeparableSpace L instL.toUniformSpace.toTopologicalSpace) ∧
      Tendsto (fun n ↦ @pointedGHDist (X n) L _ instL.toPseudoMetricSpace (x n) zL)
        atTop (𝓝 0) := by
  let B : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i + 2)
  have hBpos : ∀ i, 0 < B i := fun _ ↦ by positivity
  choose idx hidx using fun i ↦ hcauchy (B i) (hBpos i)
  let k : ℕ → ℕ := fun i ↦ Nat.recOn i (idx 0) fun j prev ↦ max (prev + 1) (idx (j + 1))
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun i ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hk_ge : ∀ i, idx i ≤ k i := fun i ↦ by cases i <;> simp [k]
  have hstep_lt : ∀ i, pointedGHDist (x (k i)) (x (k (i + 1))) < B i := fun i ↦
    hidx i (k i) (hk_ge i) (k (i + 1))
      ((hk_ge i).trans (hk_mono.monotone (Nat.le_succ i)))
  have hcoup : ∀ i, ∃ (Zi : Type u) (_ : MetricSpace Zi) (zi : Zi)
      (fi : X (k i) → Zi) (gi : X (k (i + 1)) → Zi),
      Isometry fi ∧ Isometry gi ∧ fi (x (k i)) = zi ∧ gi (x (k (i + 1))) = zi ∧
      pointedHausdorffDist zi (range fi) (range gi) < B i := fun i ↦ by
    obtain ⟨Zi, instZi, zi, fi, gi, hfi, hgi, hfx, hgx, hH, -⟩ :=
      exists_pointed_coupling_of_pointedGHDist_lt (hstep_lt i)
    exact ⟨Zi, instZi, zi, fi, gi, hfi, hgi, hfx, hgx, hH⟩
  choose Z_pair instZp z_pair f_pair g_pair hf_pair hg_pair hfx_pair hgx_pair hH_pair using hcoup
  let _ : ∀ i, MetricSpace (Z_pair i) := instZp
  obtain ⟨Z₀, instZ₀, φ, hφ, hconsec, -, hsepZ₀, hbase⟩ :=
    exists_metricSpace_glue_seq_consecutive (X := fun i ↦ X (k i)) f_pair g_pair hf_pair hg_pair
  let _ : MetricSpace Z₀ := instZ₀
  have hzero_chain : ∀ i, dist (f_pair i (x (k i))) (g_pair i (x (k (i + 1)))) = 0 := fun i ↦ by
    rw [hfx_pair i, hgx_pair i, dist_self]
  have hφ_base : ∀ i, φ i (x (k i)) = φ 0 (x (k 0)) := hbase (fun i ↦ x (k i)) hzero_chain
  let Zhat : Type u := UniformSpace.Completion Z₀
  let coeZ : Z₀ → Zhat := UniformSpace.Completion.coe'
  have hcoe : Isometry coeZ := UniformSpace.Completion.coe_isometry
  let ψ : ∀ i, X (k i) → Zhat := fun i ↦ coeZ ∘ φ i
  have hψ : ∀ i, Isometry (ψ i) := fun i ↦ hcoe.comp (hφ i)
  let z : Zhat := ψ 0 (x (k 0))
  have hψ_base : ∀ i, ψ i (x (k i)) = z := fun i ↦ congr_arg coeZ (hφ_base i)
  let S : ℕ → Set Zhat := fun i ↦ closure (range (ψ i))
  have hzS : ∀ i, z ∈ S i := fun i ↦ subset_closure ⟨x (k i), hψ_base i⟩
  have hS_step : ∀ i, pointedHausdorffDist z (S i) (S (i + 1)) < B i := fun i ↦ by
    rw [pointedHausdorffDist_closure_left, pointedHausdorffDist_closure_right]
    have hle := pointedHausdorffDist_range_le_of_dist_le (hψ i) (hψ (i + 1)) (hf_pair i) (hg_pair i)
      (hψ_base i) (hψ_base (i + 1)) (hfx_pair i) (hgx_pair i) fun u v ↦ by
        simp only [ψ, Function.comp_apply, hcoe.dist_eq, hconsec i u v, le_rfl]
    exact hle.trans_lt (hH_pair i)
  have hS_cauchy : CauchySeq (fun i ↦ (⟨⟨S i, isClosed_closure⟩⟩ : PointedCloseds z)) := by
    refine cauchySeq_of_le_geometric (1 / 2) (1 / 4) (by norm_num) fun i ↦ ?_
    change pointedHausdorffDist z (S i) (S (i + 1)) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i
    exact (hS_step i).le.trans_eq (by simp [B, pow_add]; ring)
  set Lset : Set Zhat := ⋂ N : ℕ, closure (⋃ m ≥ N, S m)
  have hLclosed : IsClosed Lset := isClosed_iInter fun _ ↦ isClosed_closure
  have hzL : z ∈ Lset := mem_iInter_closure_iUnion_of_forall_mem hzS
  have hL_lim : Tendsto (fun i ↦ pointedHausdorffDist z (S i) Lset) atTop (𝓝 0) :=
    tendsto_pointedHausdorffDist_limsup_of_cauchy z S fun ε hε ↦
      Metric.cauchySeq_iff.1 hS_cauchy ε hε
  let L : Type u := Lset
  let zL : L := ⟨z, hzL⟩
  have : CompleteSpace L := hLclosed.completeSpace_coe
  have hsepL : (∀ n, SeparableSpace (X n)) → SeparableSpace L := fun hs ↦ by
    have : SeparableSpace Z₀ := hsepZ₀ fun i ↦ hs (k i)
    have : SeparableSpace Zhat := UniformSpace.Completion.separableSpace_completion
    exact (IsSeparable.of_subtype Lset).separableSpace
  have hsub_tendsto : Tendsto (fun i ↦ pointedGHDist (x (k i)) zL) atTop (𝓝 0) :=
    squeeze_zero (fun i ↦ pointedGHDist_nonneg (x (k i)) zL) (fun i ↦ by
      have hle := pointedGHDist_le_pointedHausdorffDist (x := x (k i)) (y := zL) (z := z)
        (hψ i) (isometry_subtype_coe : Isometry (Subtype.val : L → Zhat)) (hψ_base i) rfl
      have hrng : range (Subtype.val : L → Zhat) = Lset := Subtype.range_coe
      rw [hrng, ← pointedHausdorffDist_closure_left] at hle
      exact hle) hL_lim
  refine ⟨L, inferInstance, inferInstance, zL, hsepL, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 2) (half_pos hε)
  obtain ⟨I, hI⟩ := (Metric.tendsto_atTop.1 hsub_tendsto (ε / 2) (half_pos hε))
  let I₀ := max N₁ I
  have hkI₀ : N₁ ≤ k I₀ := (le_max_left N₁ I).trans (hk_mono.id_le I₀)
  refine eventually_atTop.2 ⟨N₁, fun n hn ↦ ?_⟩
  have hd1 : pointedGHDist (x n) (x (k I₀)) < ε / 2 := hN₁ n hn (k I₀) hkI₀
  have hd2 : pointedGHDist (x (k I₀)) zL < ε / 2 := by
    have := hI I₀ (le_max_right N₁ I)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pointedGHDist_nonneg _ _)] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pointedGHDist_nonneg _ _)]
  exact lt_of_le_of_lt (pointedGHDist_triangle (x n) (x (k I₀)) zL) (by linarith)

private structure StarStage (X : Type u) [MetricSpace X] (Y : ℕ → Type u)
    [∀ n, MetricSpace (Y n)] (n : ℕ) : Type (u + 1) where
  W : Type u
  instMetric : MetricSpace W
  ψX : X → W
  isom_ψX : @Isometry X W _ instMetric.toPseudoMetricSpace.toPseudoEMetricSpace ψX
  sep_W : SeparableSpace X → (∀ k, SeparableSpace (Y k)) →
    @SeparableSpace W instMetric.toUniformSpace.toTopologicalSpace

attribute [local instance] StarStage.instMetric

private structure StarStep {X : Type u} [MetricSpace X] {Y : ℕ → Type u} [∀ n, MetricSpace (Y n)]
    {Z_n : ℕ → Type u} [∀ n, MetricSpace (Z_n n)]
    (f : ∀ n, X → Z_n n) (g : ∀ n, Y n → Z_n n) (n : ℕ) (st : StarStage X Y n) : Type (u + 1) where
  next : StarStage X Y (n + 1)
  σ : st.W → next.W
  ψY : Y n → next.W
  isom_σ : @Isometry st.W next.W st.instMetric.toPseudoMetricSpace.toPseudoEMetricSpace
    next.instMetric.toPseudoMetricSpace.toPseudoEMetricSpace σ
  isom_ψY : @Isometry (Y n) next.W _ next.instMetric.toPseudoMetricSpace.toPseudoEMetricSpace ψY
  comm_X : next.ψX = σ ∘ st.ψX
  dist_XY : ∀ (u : X) (v : Y n),
    @dist next.W next.instMetric.toDist (next.ψX u) (ψY v) = dist (f n u) (g n v)

private def mkStarStep {X : Type u} [MetricSpace X] [Nonempty X]
    {Y : ℕ → Type u} [∀ n, MetricSpace (Y n)] {Z_n : ℕ → Type u} [∀ n, MetricSpace (Z_n n)]
    (f : ∀ n, X → Z_n n) (g : ∀ n, Y n → Z_n n)
    (hf : ∀ n, Isometry (f n)) (hg : ∀ n, Isometry (g n))
    (hZsep : ∀ n, SeparableSpace X → SeparableSpace (Y n) → SeparableSpace (Z_n n))
    (n : ℕ) (st : StarStage X Y n) : StarStep f g n st := by
  let Gn := GlueSpace st.isom_ψX (hf n)
  let σ : st.W → Gn := toGlueL st.isom_ψX (hf n)
  let τ : Z_n n → Gn := toGlueR st.isom_ψX (hf n)
  have hσ : Isometry σ := toGlueL_isometry st.isom_ψX (hf n)
  have hτ : Isometry τ := toGlueR_isometry st.isom_ψX (hf n)
  have hcomm : σ ∘ st.ψX = τ ∘ f n := toGlue_commute st.isom_ψX (hf n)
  refine ⟨⟨Gn, inferInstance, σ ∘ st.ψX, hσ.comp st.isom_ψX, fun hXs hYs ↦ ?_⟩,
    σ, τ ∘ g n, hσ, hτ.comp (hg n), rfl, fun u v ↦ ?_⟩
  · have : SeparableSpace st.W := st.sep_W hXs hYs
    have : SeparableSpace (Z_n n) := hZsep n hXs (hYs n)
    exact separableSpace_separationQuotient_sum (gluePremetric st.isom_ψX (hf n))
      hσ.continuous hτ.continuous
  · have hcu := congr_fun hcomm u
    dsimp only [Function.comp_apply] at hcu ⊢
    rw [hcu, hτ.dist_eq]

/-- For separable pointed metric spaces `((X n, x n))` and `(X, x)`, convergence
`pointedGHDist (x n) x → 0` holds if and only if there exist a complete separable metric space `Z`,
a basepoint `z : Z`, and pointed isometric embeddings `φ n : X n → Z` and `φ : X → Z` such that
`pointedHausdorffDist z (range (φ n)) (range φ) → 0`. -/
theorem tendsto_pointedGHDist_zero_iff_exists_complete_separable_coupling
    {Xn : ℕ → Type u} {X : Type u} [∀ n, MetricSpace (Xn n)] [∀ n, SeparableSpace (Xn n)]
    [MetricSpace X] [SeparableSpace X] (xn : ∀ n, Xn n) (x : X) :
    Tendsto (fun n ↦ pointedGHDist (xn n) x) atTop (𝓝 0) ↔
      ∃ (Z : Type u) (instZ : MetricSpace Z) (_ : @CompleteSpace Z instZ.toUniformSpace)
        (_ : @SeparableSpace Z instZ.toUniformSpace.toTopologicalSpace) (z : Z)
        (φn : ∀ n, Xn n → Z) (φ : X → Z),
        (∀ n, @Isometry (Xn n) Z _ instZ.toPseudoMetricSpace.toPseudoEMetricSpace (φn n)) ∧
        @Isometry X Z _ instZ.toPseudoMetricSpace.toPseudoEMetricSpace φ ∧
        (∀ n, φn n (xn n) = z) ∧ φ x = z ∧
        Tendsto (fun n ↦ @pointedHausdorffDist Z instZ.toPseudoMetricSpace z
          (range (φn n)) (range φ)) atTop (𝓝 0) := by
  refine ⟨fun hlim ↦ ?_, ?_⟩
  · have : Nonempty X := ⟨x⟩
    have hcoup : ∀ n : ℕ, ∃ (Zn : Type u) (_ : MetricSpace Zn) (zn : Zn)
        (fn : X → Zn) (gn : Xn n → Zn),
        Isometry fn ∧ Isometry gn ∧ fn x = zn ∧ gn (xn n) = zn ∧
        pointedHausdorffDist zn (range fn) (range gn) < pointedGHDist x (xn n) + 1 / (n + 1 : ℝ) ∧
        (SeparableSpace X → SeparableSpace (Xn n) → SeparableSpace Zn) := fun n ↦ by
      have hpos : 0 < (1 / (n + 1 : ℝ)) := by positivity
      obtain ⟨Zn, instZn, zn, fn, gn, hfn, hgn, hfx, hgx, hH, hsep⟩ :=
        exists_pointed_coupling_of_pointedGHDist_lt (x := x) (y := xn n)
          (ε := pointedGHDist x (xn n) + 1 / (n + 1 : ℝ)) (by linarith)
      exact ⟨Zn, instZn, zn, fn, gn, hfn, hgn, hfx, hgx, hH, fun h1 h2 ↦ hsep ⟨h1, h2⟩⟩
    choose Zn instZn zn fn gn hfn hgn hfx hgx hHn hZsep using hcoup
    let _ : ∀ n, MetricSpace (Zn n) := instZn
    let stages : ∀ n : ℕ, StarStage X Xn n := fun n ↦
      Nat.recOn n ⟨X, inferInstance, id, isometry_id, fun hXs _ ↦ hXs⟩ fun k st ↦
        (mkStarStep fn gn hfn hgn hZsep k st).next
    let Wfam : ℕ → Type u := fun n ↦ (stages n).W
    let instW : ∀ n, MetricSpace (Wfam n) := fun n ↦ (stages n).instMetric
    let σ : ∀ n, Wfam n → Wfam (n + 1) := fun n ↦ (mkStarStep fn gn hfn hgn hZsep n (stages n)).σ
    have hσ : ∀ n, @Isometry (Wfam n) (Wfam (n + 1))
        (instW n).toPseudoMetricSpace.toPseudoEMetricSpace
        (instW (n + 1)).toPseudoMetricSpace.toPseudoEMetricSpace (σ n) :=
      fun n ↦ (mkStarStep fn gn hfn hgn hZsep n (stages n)).isom_σ
    let Z₀ : Type u := @InductiveLimit Wfam instW σ hσ
    let ι : ∀ n, Wfam n → Z₀ := @toInductiveLimit Wfam instW σ hσ
    have hι : ∀ n, @Isometry (Wfam n) Z₀
        (instW n).toPseudoMetricSpace.toPseudoEMetricSpace _ (ι n) :=
      @toInductiveLimit_isometry Wfam instW σ hσ
    have hι_ψX : ∀ n, ι n ∘ (stages n).ψX = ι 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ k ih =>
        have hstep_comm : (stages (k + 1)).ψX = σ k ∘ (stages k).ψX :=
          (mkStarStep fn gn hfn hgn hZsep k (stages k)).comm_X
        have hind_comm : ι (k + 1) ∘ σ k = ι k := @toInductiveLimit_commute Wfam instW σ hσ k
        rw [hstep_comm, ← Function.comp_assoc, hind_comm, ih]
    let hsW : ∀ n, @SeparableSpace (Wfam n) (instW n).toUniformSpace.toTopologicalSpace :=
      fun n ↦ (stages n).sep_W inferInstance inferInstance
    have : SeparableSpace Z₀ := @separableSpaceInductiveLimit_of_separableSpace Wfam instW hsW σ hσ
    let Z : Type u := UniformSpace.Completion Z₀
    let coeZ : Z₀ → Z := UniformSpace.Completion.coe'
    have hcoe : Isometry coeZ := UniformSpace.Completion.coe_isometry
    have : SeparableSpace Z := UniformSpace.Completion.separableSpace_completion
    let φ : X → Z := coeZ ∘ ι 0
    have hφ : Isometry φ := hcoe.comp (hι 0)
    let φn : ∀ n, Xn n → Z := fun n ↦
      coeZ ∘ ι (n + 1) ∘ (mkStarStep fn gn hfn hgn hZsep n (stages n)).ψY
    have hφn : ∀ n, Isometry (φn n) := fun n ↦
      hcoe.comp <| @Isometry.comp (Xn n) (Wfam (n + 1)) Z₀ _
        (instW (n + 1)).toPseudoMetricSpace.toPseudoEMetricSpace _ (ι (n + 1)) _ (hι (n + 1))
        (mkStarStep fn gn hfn hgn hZsep n (stages n)).isom_ψY
    have hdist_eq : ∀ n (u : X) (v : Xn n), dist (φ u) (φn n v) = dist (fn n u) (gn n v) :=
      fun n u v ↦ by
        have h1 : φ u = coeZ (ι (n + 1) ((stages (n + 1)).ψX u)) :=
          congr_arg coeZ (congr_fun (hι_ψX (n + 1)).symm u)
        rw [h1]
        change dist (coeZ (ι (n + 1) ((stages (n + 1)).ψX u)))
          (coeZ (ι (n + 1) ((mkStarStep fn gn hfn hgn hZsep n (stages n)).ψY v))) = _
        rw [hcoe.dist_eq, (hι (n + 1)).dist_eq]
        exact (mkStarStep fn gn hfn hgn hZsep n (stages n)).dist_XY u v
    let z : Z := φ x
    have hφn_base : ∀ n, φn n (xn n) = z := fun n ↦
      eq_of_dist_eq_zero (by rw [dist_comm, hdist_eq n x (xn n), hfx n, hgx n, dist_self])
    refine ⟨Z, inferInstance, inferInstance, inferInstance, z, φn, φ, hφn, hφ, hφn_base, rfl, ?_⟩
    have hbound : ∀ n, pointedHausdorffDist z (range (φn n)) (range φ) ≤
        pointedGHDist (xn n) x + 1 / (n + 1 : ℝ) := fun n ↦ by
      rw [pointedHausdorffDist_comm]
      have hle := pointedHausdorffDist_range_le_of_dist_le hφ (hφn n) (hfn n) (hgn n)
        rfl (hφn_base n) (hfx n) (hgx n) fun u v ↦ (hdist_eq n u v).le
      exact hle.trans ((hHn n).le.trans_eq (by rw [pointedGHDist_comm]))
    have hrhs : Tendsto (fun n : ℕ ↦ pointedGHDist (xn n) x + 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa using hlim.add tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun n ↦ pointedHausdorffDist_nonneg _ _ _) hbound hrhs
  · rintro ⟨Z, instZ, _, _, z, φn, φ, hφn, hφ, hφnx, hφx, hHlim⟩
    let _ : MetricSpace Z := instZ
    exact squeeze_zero (fun n ↦ pointedGHDist_nonneg (xn n) x)
      (fun n ↦ pointedGHDist_le_pointedHausdorffDist (hφn n) hφ (hφnx n) hφx) hHlim

/-- Properness rigidity: if `(X n, x n)` are proper pointed metric spaces and `(Y, y)` is a
complete pointed metric space with `pointedGHDist (x n) y → 0`, then `Y` is a `ProperSpace`. -/
theorem properSpace_of_tendsto_pointedGHDist_zero {Xn : ℕ → Type u} {Y : Type v}
    [∀ n, MetricSpace (Xn n)] [∀ n, ProperSpace (Xn n)] [MetricSpace Y] [CompleteSpace Y]
    (xn : ∀ n, Xn n) (y : Y) (hlim : Tendsto (fun n ↦ pointedGHDist (xn n) y) atTop (𝓝 0)) :
    ProperSpace Y := by
  refine ⟨fun y' R ↦ ?_⟩
  set r : ℝ := max (R + dist y' y) 1
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub_ball : closedBall y' R ⊆ closedBall y r := fun v hv ↦
    mem_closedBall.2 <| (dist_triangle v y' y).trans
      ((add_le_add (mem_closedBall.1 hv) le_rfl).trans (le_max_left _ _))
  suffices htb : TotallyBounded (closedBall y r) from
    (TotallyBounded.subset hsub_ball htb).isCompact_of_isClosed isClosed_closedBall
  refine Metric.totallyBounded_iff.2 fun η hη ↦ ?_
  set δ : ℝ := min (min (η / 8) (1 / 8)) (1 / (4 * (r + 1)))
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ8 : δ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hδhalf : δ ≤ 1 / 2 := hδ8.trans (by norm_num)
  have hδη : δ ≤ η / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hrad : r ≤ 1 / (2 * δ) - 2 * δ := by
    have h4r : 4 * (r + 1) ≤ 1 / δ := by
      have h4 := one_div_le_one_div_of_le hδ0 (min_le_right _ _)
      rwa [one_div_one_div] at h4
    have h2 : 1 / (2 * δ) = (1 / δ) / 2 := by ring
    linarith
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hlim δ hδ0
  have hlt : pointedGHDist (xn n) y < δ := by
    have h' := hn n le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pointedGHDist_nonneg _ _)] at h'
  obtain ⟨f, -, hf⟩ := exists_isEpsIsometry_of_pointedGHDist_lt hδ0 hδhalf hlt
  obtain ⟨-, -, -, hdist, hcov⟩ := hf
  have hK : IsCompact (closedBall (xn n) (1 / (2 * δ))) := isCompact_closedBall (xn n) _
  obtain ⟨t, htf, htcov⟩ :=
    Metric.totallyBounded_iff.1 hK.totallyBounded (η / 4) (by positivity)
  classical
  let valid : Set (Xn n) :=
    {w | w ∈ t ∧ (ball w (η / 4) ∩ closedBall (xn n) (1 / (2 * δ))).Nonempty}
  have hvalid_fin : valid.Finite := htf.subset fun _ hw ↦ hw.1
  have : Finite valid := hvalid_fin.to_subtype
  have hchoose : ∀ w : valid, ∃ u ∈ closedBall (xn n) (1 / (2 * δ)), dist u w.1 < η / 4 :=
    fun ⟨w, _, u, hu1, hu2⟩ ↦ ⟨u, hu2, mem_ball.1 hu1⟩
  choose u_pick hu_ball hu_dist using hchoose
  refine ⟨range (fun w : valid ↦ f (u_pick w)), Set.finite_range _, fun v hv ↦ ?_⟩
  have hv_cov : v ∈ closedBall y (1 / (2 * δ) - 2 * δ) :=
    mem_closedBall.2 ((mem_closedBall.1 hv).trans hrad)
  obtain ⟨u, huB, hvu⟩ := mem_iUnion₂.1 (hcov hv_cov)
  obtain ⟨w, hwt, huw⟩ := mem_iUnion₂.1 (htcov huB)
  have hw_val : w ∈ valid := ⟨hwt, u, huw, huB⟩
  refine mem_iUnion₂.2 ⟨f (u_pick ⟨w, hw_val⟩), ⟨⟨w, hw_val⟩, rfl⟩, mem_ball.2 ?_⟩
  have hu_pick_u : dist u (u_pick ⟨w, hw_val⟩) < η / 2 :=
    (dist_triangle u w (u_pick ⟨w, hw_val⟩)).trans_lt <| by
      rw [dist_comm w]; linarith [mem_ball.1 huw, hu_dist ⟨w, hw_val⟩]
  have hfu : dist (f u) (f (u_pick ⟨w, hw_val⟩)) ≤ dist u (u_pick ⟨w, hw_val⟩) + 2 * δ := by
    have hd := (abs_le.1 (hdist u huB (u_pick ⟨w, hw_val⟩) (hu_ball ⟨w, hw_val⟩))).2
    linarith
  linarith [mem_closedBall.1 hvu, dist_triangle v (f u) (f (u_pick ⟨w, hw_val⟩))]

/-- Arzelà–Ascoli extraction for pointed `ε i`-isometries between proper pointed metric spaces:
if `ε i > 0`, `ε i → 0`, and `f i : X → Y` is a pointed `ε i`-isometry from `(X, x)` to `(Y, y)`
for each `i`, then there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a surjective
isometry `e : X ≃ᵢ Y` with `e x = y` such that `f (φ i)` converges uniformly to `e` on every
closed ball `closedBall x r`. -/
theorem exists_subseq_isometryEquiv_of_isEpsIsometry_tendsto_zero {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {x : X} {y : Y} {ε : ℕ → ℝ} {f : ℕ → X → Y}
    (hlim : Tendsto ε atTop (𝓝 0)) (hf : ∀ i, IsEpsIsometry (ε i) x y (f i)) :
    ∃ (φ : ℕ → ℕ) (e : X ≃ᵢ Y), StrictMono φ ∧ e x = y ∧
      ∀ r > 0, ∀ δ > 0, ∃ I, ∀ i ≥ I, ∀ w ∈ closedBall x r, dist (f (φ i) w) (e w) < δ := by
  have : Nonempty X := ⟨x⟩
  let a0 : ℕ → X := TopologicalSpace.denseSeq X
  let a : ℕ → X := fun n ↦ Nat.casesOn n x fun k ↦ a0 k
  have ha0 : a 0 = x := rfl
  have ha_dense : Dense (range a) := (TopologicalSpace.denseRange_denseSeq X).mono fun w ↦ by
    rintro ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
  have hε0 : ∀ i, 0 < ε i := fun i ↦ (hf i).1
  let K : ℕ → Set Y := fun n ↦ closedBall y (dist (a n) x + 1)
  have _ : ∀ n, CompactSpace (K n) := fun n ↦ isCompact_iff_compactSpace.1
    (isCompact_closedBall y _)
  have hyK : ∀ n, y ∈ K n := fun n ↦ mem_closedBall_self (by positivity)
  have hev_mem : ∀ n, ∀ᶠ i in atTop, f i (a n) ∈ K n := fun n ↦ by
    have h1 : ∀ᶠ i in atTop, ε i < min 1 (1 / (dist (a n) x + 1)) :=
      (tendsto_order.1 hlim).2 _ (lt_min zero_lt_one (by positivity))
    refine h1.mono fun i hi ↦ mem_closedBall.2 ?_
    have hε1 : ε i ≤ 1 := (lt_min_iff.1 hi).1.le
    have hrad : dist (a n) x ≤ 1 / ε i := by
      have hdiv := one_div_le_one_div_of_le (hε0 i) (lt_min_iff.1 hi).2.le
      rw [one_div_one_div] at hdiv; linarith
    have hxB : x ∈ closedBall x (1 / ε i) :=
      mem_closedBall_self (one_div_nonneg.2 (hε0 i).le)
    have hd := (abs_le.1 ((hf i).2.2.2.1 (a n) hrad x hxB)).2
    rw [(hf i).2.2.1] at hd; linarith
  classical
  let P := ∀ n : ℕ, K n
  let seqP : ℕ → P := fun i n ↦
    if h : f i (a n) ∈ K n then ⟨f i (a n), h⟩ else ⟨y, hyK n⟩
  obtain ⟨limP, -, φ, hφ_mono, hφ_lim⟩ :=
    IsCompact.tendsto_subseq (isCompact_univ : IsCompact (univ : Set P)) fun i ↦ mem_univ (seqP i)
  let b : ℕ → Y := fun n ↦ (limP n).1
  have hb_lim : ∀ n, Tendsto (fun i ↦ f (φ i) (a n)) atTop (𝓝 (b n)) := fun n ↦ by
    have hcoord : Tendsto (fun i ↦ (seqP (φ i) n).1) atTop (𝓝 (b n)) :=
      continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.1 hφ_lim) n)
    refine hcoord.congr' ?_
    exact ((hφ_mono.tendsto_atTop.eventually (hev_mem n)).mono fun i hi ↦ by simp [seqP, hi])
  have hb0 : b 0 = y := tendsto_nhds_unique (hb_lim 0)
    (Tendsto.congr (fun i ↦ ((hf (φ i)).2.2.1).symm) tendsto_const_nhds)
  have hb_dist : ∀ m n, dist (b m) (b n) = dist (a m) (a n) := fun m n ↦ by
    have hlim_d : Tendsto (fun i ↦ dist (f (φ i) (a m)) (f (φ i) (a n))) atTop
        (𝓝 (dist (b m) (b n))) := (hb_lim m).dist (hb_lim n)
    have hlim_rhs : Tendsto (fun i ↦ dist (f (φ i) (a m)) (f (φ i) (a n))) atTop
        (𝓝 (dist (a m) (a n))) := by
      refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
      have hev : ∀ᶠ i in atTop,
          ε (φ i) < min δ (1 / (max (dist (a m) x) (dist (a n) x) + 1)) :=
        (tendsto_order.1 (hlim.comp hφ_mono.tendsto_atTop)).2 _
          (lt_min hδ (by positivity))
      refine hev.mono fun i hi ↦ ?_
      have hrad_max : max (dist (a m) x) (dist (a n) x) ≤ 1 / ε (φ i) := by
        have hdiv := one_div_le_one_div_of_le (hε0 (φ i)) (lt_min_iff.1 hi).2.le
        rw [one_div_one_div] at hdiv; linarith
      have hmB : a m ∈ closedBall x (1 / ε (φ i)) :=
        mem_closedBall.2 ((le_max_left _ _).trans hrad_max)
      have hnB : a n ∈ closedBall x (1 / ε (φ i)) :=
        mem_closedBall.2 ((le_max_right _ _).trans hrad_max)
      rw [Real.dist_eq]
      exact ((hf (φ i)).2.2.2.1 (a m) hmB (a n) hnB).trans_lt (lt_min_iff.1 hi).1
    exact tendsto_nhds_unique hlim_d hlim_rhs
  let g_sub : range a → Y := fun w ↦ b (Classical.choose w.2)
  have hg_isom : Isometry g_sub := Isometry.of_dist_eq fun u v ↦ by
    change dist (b (Classical.choose u.2)) (b (Classical.choose v.2)) = dist u.1 v.1
    rw [hb_dist, Classical.choose_spec u.2, Classical.choose_spec v.2]
  have hg_eq : ∀ n, g_sub ⟨a n, ⟨n, rfl⟩⟩ = b n := fun n ↦
    eq_of_dist_eq_zero (by
      change dist (b (Classical.choose _)) (b n) = 0
      rw [hb_dist, Classical.choose_spec (⟨n, rfl⟩ : a n ∈ range a), dist_self])
  let ι : X → Y := ha_dense.extend g_sub
  have hι_cont : Continuous ι :=
    (ha_dense.uniformContinuous_extend hg_isom.uniformContinuous).continuous
  have hι_on : ∀ n, ι (a n) = b n := fun n ↦
    (ha_dense.extend_of_ind hg_isom.uniformContinuous ⟨a n, ⟨n, rfl⟩⟩).trans (hg_eq n)
  have hι_x : ι x = y := by rw [← ha0, hι_on 0, hb0]
  have hι_isom : Isometry ι := Isometry.of_dist_eq fun u₁ u₂ ↦ by
    have hclosed : IsClosed {p : X × X | dist (ι p.1) (ι p.2) = dist p.1 p.2} :=
      isClosed_eq ((hι_cont.comp continuous_fst).dist (hι_cont.comp continuous_snd))
        (continuous_fst.dist continuous_snd)
    have hdense_prod : Dense (range a ×ˢ range a) := ha_dense.prod ha_dense
    exact closure_minimal (by
      rintro ⟨_, _⟩ ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
      simp only [Set.mem_ofPred_eq, hι_on, hb_dist]) hclosed (hdense_prod (u₁, u₂))
  have hunif : ∀ r > 0, ∀ δ > 0, ∃ I, ∀ i ≥ I, ∀ w ∈ closedBall x r, dist (f (φ i) w) (ι w) < δ :=
    fun r hr δ hδ ↦ by
      have hK_x : IsCompact (closedBall x r) := isCompact_closedBall x r
      have hcov_open : closedBall x r ⊆ ⋃ n : ℕ, ball (a n) (δ / 4) := fun w _ ↦ by
        obtain ⟨_, ⟨n, rfl⟩, hwn⟩ := Metric.mem_closure_iff.1 (ha_dense w) (δ / 4) (by positivity)
        exact mem_iUnion.2 ⟨n, mem_ball.2 hwn⟩
      obtain ⟨F, hFcov⟩ := hK_x.elim_finite_subcover (fun n : ℕ ↦ ball (a n) (δ / 4))
        (fun _ ↦ isOpen_ball) hcov_open
      have hR_bound : ∃ R_max : ℝ, 0 ≤ R_max ∧ ∀ n ∈ F, dist (a n) x ≤ R_max := by
        by_cases hFne : F.Nonempty
        · exact ⟨F.sup' hFne fun n ↦ dist (a n) x,
            dist_nonneg.trans (Finset.le_sup' (fun n ↦ dist (a n) x) hFne.choose_spec),
            fun n hn ↦ Finset.le_sup' (fun n ↦ dist (a n) x) hn⟩
        · exact ⟨0, le_rfl, fun n hn ↦ (hFne ⟨n, hn⟩).elim⟩
      obtain ⟨R_max, hR0, hR⟩ := hR_bound
      have hev_ε : ∀ᶠ i in atTop, ε (φ i) < min (δ / 4) (1 / (max r R_max + 1)) :=
        (tendsto_order.1 (hlim.comp hφ_mono.tendsto_atTop)).2 _
          (lt_min (by positivity) (by positivity))
      have hev_F : ∀ᶠ i in atTop, ∀ n ∈ F, dist (f (φ i) (a n)) (ι (a n)) < δ / 4 := by
        rw [Filter.eventually_all_finset]
        intro n _; rw [hι_on n]
        exact Metric.tendsto_nhds.1 (hb_lim n) (δ / 4) (by positivity)
      obtain ⟨I, hI⟩ := (hev_ε.and hev_F).exists_forall_of_atTop
      refine ⟨I, fun i hi w hw ↦ ?_⟩
      obtain ⟨hεi, hFi⟩ := hI i hi
      obtain ⟨n, hnF, hwn⟩ := mem_iUnion₂.1 (hFcov hw)
      have hrad_bound : max r R_max ≤ 1 / ε (φ i) := by
        have hdiv := one_div_le_one_div_of_le (hε0 (φ i)) (lt_min_iff.1 hεi).2.le
        rw [one_div_one_div] at hdiv; linarith
      have hwB : w ∈ closedBall x (1 / ε (φ i)) :=
        mem_closedBall.2 ((mem_closedBall.1 hw).trans ((le_max_left _ _).trans hrad_bound))
      have hanB : a n ∈ closedBall x (1 / ε (φ i)) :=
        mem_closedBall.2 ((hR n hnF).trans ((le_max_right _ _).trans hrad_bound))
      have hd_f : dist (f (φ i) w) (f (φ i) (a n)) ≤ dist w (a n) + ε (φ i) := by
        have hd := (abs_le.1 ((hf (φ i)).2.2.2.1 w hwB (a n) hanB)).2; linarith
      have hd_ι : dist (ι (a n)) (ι w) = dist (a n) w := hι_isom.dist_eq (a n) w
      have htri := dist_triangle4 (f (φ i) w) (f (φ i) (a n)) (ι (a n)) (ι w)
      rw [hd_ι, dist_comm (a n) w] at htri
      linarith [mem_ball.1 hwn, (lt_min_iff.1 hεi).1, hFi n hnF]
  have hι_surj : Function.Surjective ι := fun v ↦ by
    have hclosed_range : IsClosed (range ι) :=
      hι_isom.isUniformInducing.isComplete_range.isClosed
    suffices hv_cl : v ∈ closure (range ι) by
      obtain ⟨u, hu⟩ := hclosed_range.closure_eq ▸ hv_cl; exact ⟨u, hu⟩
    refine Metric.mem_closure_iff.2 fun δ hδ ↦ ?_
    set r : ℝ := dist v y + 2
    have hr0 : 0 < r := by positivity
    obtain ⟨I₁, hI₁⟩ := hunif r hr0 (δ / 2) (half_pos hδ)
    have hev_ε : ∀ᶠ i in atTop,
        ε (φ i) < min (min (δ / 2) 1) (1 / (dist v y + 2)) :=
      (tendsto_order.1 (hlim.comp hφ_mono.tendsto_atTop)).2 _
        (lt_min (lt_min (half_pos hδ) zero_lt_one) (by positivity))
    obtain ⟨I₂, hI₂⟩ := hev_ε.exists_forall_of_atTop
    let i := max I₁ I₂
    have hi2 := hI₂ i (le_max_right _ _)
    have hε_1 : ε (φ i) < 1 := (lt_min_iff.1 (lt_min_iff.1 hi2).1).2
    have hε_δ : ε (φ i) < δ / 2 := (lt_min_iff.1 (lt_min_iff.1 hi2).1).1
    have hrad_vy : dist v y + 2 ≤ 1 / ε (φ i) := by
      have hdiv := one_div_le_one_div_of_le (hε0 (φ i)) (lt_min_iff.1 hi2).2.le
      rwa [one_div_one_div] at hdiv
    have hv_ball : v ∈ closedBall y (1 / ε (φ i) - ε (φ i)) :=
      mem_closedBall.2 (by linarith)
    obtain ⟨w, hwB, hvw⟩ := mem_iUnion₂.1 ((hf (φ i)).2.2.2.2 hv_ball)
    have hw_r : w ∈ closedBall x r := mem_closedBall.2 <| by
      have hxB : x ∈ closedBall x (1 / ε (φ i)) :=
        mem_closedBall_self (one_div_nonneg.2 (hε0 (φ i)).le)
      have hd := (abs_le.1 ((hf (φ i)).2.2.2.1 w hwB x hxB)).1
      rw [(hf (φ i)).2.2.1] at hd
      have htri := dist_triangle (f (φ i) w) v y
      rw [dist_comm (f (φ i) w) v] at htri
      linarith [mem_closedBall.1 hvw]
    have hfi_ι : dist (f (φ i) w) (ι w) < δ / 2 := hI₁ i (le_max_left _ _) w hw_r
    exact ⟨ι w, ⟨w, rfl⟩, (dist_triangle v (f (φ i) w) (ι w)).trans_lt
      (by linarith [mem_closedBall.1 hvw])⟩
  let e : X ≃ᵢ Y :=
    { toEquiv := Equiv.ofBijective ι ⟨hι_isom.injective, hι_surj⟩
      isometry_toFun := hι_isom }
  exact ⟨φ, e, hφ_mono, hι_x, hunif⟩

/-- For proper pointed metric spaces `(X, x)` and `(Y, y)`, `pointedGHDist x y = 0` holds if and
only if there exists a pointed surjective isometry `e : X ≃ᵢ Y` sending `x` to `y`. -/
theorem pointedGHDist_eq_zero_iff_nonempty_pointed_isometryEquiv {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y] (x : X) (y : Y) :
    pointedGHDist x y = 0 ↔ Nonempty {e : X ≃ᵢ Y // e x = y} := by
  refine ⟨fun h0 ↦ ?_, fun ⟨⟨e, he⟩⟩ ↦ pointedGHDist_eq_zero_of_isometryEquiv e he⟩
  have hex : ∀ i : ℕ, ∃ f : X → Y, IsEpsIsometry (2 * (1 / (i + 4 : ℝ))) x y f := fun i ↦ by
    have hpos : 0 < (1 / (i + 4 : ℝ)) := by positivity
    have hle : (1 / (i + 4 : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    obtain ⟨f, -, hf⟩ := exists_isEpsIsometry_of_pointedGHDist_lt hpos hle (h0 ▸ hpos)
    exact ⟨f, hf⟩
  choose f hf using hex
  have hlim : Tendsto (fun i : ℕ ↦ 2 * (1 / (i + 4 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ ↦ 1 / ((i + 3 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)
    have h2 : (fun i : ℕ ↦ 2 * (1 / (i + 4 : ℝ))) =
        fun i : ℕ ↦ 2 * (1 / ((i + 3 : ℕ) + 1 : ℝ)) := by
      ext i; push_cast; ring
    rw [h2]; simpa using h1.const_mul 2
  obtain ⟨_, e, -, hex_x, -⟩ := exists_subseq_isometryEquiv_of_isEpsIsometry_tendsto_zero hlim hf
  exact ⟨⟨e, hex_x⟩⟩

end CompletenessAndProperness

end Metric
