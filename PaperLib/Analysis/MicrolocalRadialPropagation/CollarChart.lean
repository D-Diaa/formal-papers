module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BChartAtlas

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Collar Charts, Exponential Localization, and Compact-Support Reconstruction

Constructs the logarithmic collar coordinate charts $(x, z) \in (-\infty, \log \varepsilon) \times
U_i \subset \mathbb{R}^{n+1}$ (with $\rho = e^x$) for a `BChartAtlas c` on a compact smooth
$(n + 1)$-manifold with boundary $(X, \rho)$, together with:

1. Inverse smooth coordinate maps `collarRawParam` and `collarLogCoord` between
   `collarLogOpen c atlas i` and `collarChartSource atlas i`;
2. Exponentially weighted Schwartz localization `bCollarLocSchwartz` (with rapid decay as $x \to
   -\infty$ proved via `divRhoPow`);
3. Compact-support reconstruction `bCollarReconSmooth` into $\dot{C}^\infty(X; \mathbb{C})$.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace Manifold Topology SchwartzMap
open Bundle MeasureTheory Set Filter

noncomputable section

namespace Microlocal

open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

/-! ### Section 1: Log-Collar Charts, Localization, and Reconstruction -/

section CollarCharts

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Smooth projection `c.collarOpens → ∂X` induced by the collar diffeomorphism. -/
def collarBdryProj (c : RhoCollar ρ) (x : c.collarOpens) : ↥((𝓡∂ (n + 1)).boundary X) :=
  (c.toDiffeomorph x).1

lemma contMDiff_collarBdryProj (c : RhoCollar ρ) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡 n) ∞ (collarBdryProj c) :=
  contMDiff_fst.comp c.toDiffeomorph.contMDiff

lemma collarParam_mem_collarOpens (c : RhoCollar ρ) (y : ↥((𝓡∂ (n + 1)).boundary X))
    {t : ℝ} (ht : t ∈ Ico 0 c.eps) : collarParam c y ht ∈ (c.collarOpens : Set X) := by
  rw [c.collarOpens_eq]
  change ρ (collarParam c y ht) < c.eps
  rw [rho_collarParam c y ht]
  exact ht.2

@[simp] lemma collarBdryProj_collarParam (c : RhoCollar ρ) (y : ↥((𝓡∂ (n + 1)).boundary X))
    {t : ℝ} (ht : t ∈ Ico 0 c.eps) :
    collarBdryProj c ⟨collarParam c y ht, collarParam_mem_collarOpens c y ht⟩ = y := by
  unfold collarBdryProj
  have hsub : (⟨collarParam c y ht, collarParam_mem_collarOpens c y ht⟩ : c.collarOpens) =
      c.toDiffeomorph.symm (y, ⟨TauCeti.EuclideanHalfSpace.normalRay t, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1]
        exact ht.2⟩) := Subtype.ext (collarParam_eq c y ht)
  rw [hsub, c.toDiffeomorph.apply_symm_apply]

lemma collarParam_collarBdryProj (c : RhoCollar ρ) (x : c.collarOpens)
    (h0 : 0 ≤ ρ x.1) :
    have ht : ρ x.1 ∈ Ico 0 c.eps := ⟨h0, by
      have hx : x.1 ∈ (c.collarOpens : Set X) := x.2
      rwa [c.collarOpens_eq] at hx⟩
    collarParam c (collarBdryProj c x) ht = x.1 := by
  intro ht
  have h2 : ((c.toDiffeomorph x).2 : NormalHalf c.eps) =
      ⟨TauCeti.EuclideanHalfSpace.normalRay (ρ x.1), by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1]
        exact ht.2⟩ := by
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i
    simpa [TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1] using c.snd_eq_rho x
  have hpair : c.toDiffeomorph x =
      (collarBdryProj c x, ⟨TauCeti.EuclideanHalfSpace.normalRay (ρ x.1), by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1]
        exact ht.2⟩) := Prod.ext rfl h2
  rw [collarParam_eq, ← hpair, c.toDiffeomorph.symm_apply_apply]

variable [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]

/-- Open log-collar chart domain `(-∞, log c.eps) × e_i.target ⊆ CoordinateSpace (n + 1)`. -/
def collarLogOpen (c : RhoCollar ρ) (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) :
    Set (TauCeti.CoordinateSpace (n + 1)) :=
  {p | p 0 < Real.log c.eps ∧
    tailCoord p ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target}

lemma isOpen_collarLogOpen (c : RhoCollar ρ) (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) : IsOpen (collarLogOpen c atlas i) :=
  (isOpen_lt (headCLM n).continuous continuous_const).inter
    ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).open_target.preimage
      (tailCLM n).continuous)

/-- Open collar chart source in `X` corresponding to `collarLogOpen c atlas i`. -/
def collarChartSource {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) :
    Set X :=
  {x : X | 0 < ρ x ∧ ∃ hx : x ∈ (c.collarOpens : Set X),
    collarBdryProj c ⟨x, hx⟩ ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).source}

lemma isOpen_collarChartSource {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) : IsOpen (collarChartSource atlas i) := by
  let U : Set X := {x : X | 0 < ρ x}
  let V : Set c.collarOpens :=
    (collarBdryProj c) ⁻¹' (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).source
  have hV_open : IsOpen V :=
    (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).open_source.preimage
      (contMDiff_collarBdryProj c).continuous
  have himg_open : IsOpen ((Subtype.val : c.collarOpens → X) '' V) :=
    c.collarOpens.isOpen.isOpenMap_subtype_val V hV_open
  have hEq : collarChartSource atlas i = U ∩ ((Subtype.val : c.collarOpens → X) '' V) := by
    ext x
    constructor
    · rintro ⟨hpos, hx, hmem⟩
      exact ⟨hpos, ⟨⟨x, hx⟩, hmem, rfl⟩⟩
    · rintro ⟨hpos, ⟨⟨y, hy⟩, hmem, rfl⟩⟩
      exact ⟨hpos, hy, hmem⟩
  rw [hEq]
  exact (isOpen_lt continuous_const ρ.contMDiff.continuous).inter himg_open

/-- Log-collar parametrization `CoordinateSpace (n + 1) → X` mapping `(x, z)` to `Φ⁻¹(e_i⁻¹ z, e^x)`
on `collarLogOpen c atlas i`. -/
def collarRawParam {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (p : TauCeti.CoordinateSpace (n + 1)) : X :=
  if hp : p 0 < Real.log c.eps then
    collarParam c
      ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p))
      (Set.mem_Ico.mpr ⟨(Real.exp_pos (p 0)).le, by
        calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hp
          _ = c.eps := Real.exp_log c.eps_pos⟩)
  else
    (atlas.bdryCov.center i).1

lemma collarRawParam_of_lt {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    {p : TauCeti.CoordinateSpace (n + 1)} (hp : p 0 < Real.log c.eps) :
    collarRawParam atlas i p =
      collarParam c
        ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p))
        (Set.mem_Ico.mpr ⟨(Real.exp_pos (p 0)).le, by
          calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hp
            _ = c.eps := Real.exp_log c.eps_pos⟩) :=
  dite_eq_left hp

lemma rho_collarRawParam {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    {p : TauCeti.CoordinateSpace (n + 1)} (hp : p 0 < Real.log c.eps) :
    ρ (collarRawParam atlas i p) = Real.exp (p 0) := by
  rw [collarRawParam_of_lt atlas i hp]
  exact rho_collarParam c _ _

lemma collarRawParam_mem_collarChartSource {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) {p : TauCeti.CoordinateSpace (n + 1)}
    (hp : p ∈ collarLogOpen c atlas i) :
    collarRawParam atlas i p ∈ collarChartSource atlas i := by
  have hlt : p 0 < Real.log c.eps := hp.1
  have hpos : 0 < ρ (collarRawParam atlas i p) := by
    rw [rho_collarRawParam atlas i hlt]
    exact Real.exp_pos _
  have ht : Real.exp (p 0) ∈ Ico (0 : ℝ) c.eps :=
    ⟨(Real.exp_pos (p 0)).le, by
      calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hlt
        _ = c.eps := Real.exp_log c.eps_pos⟩
  have hcol : collarRawParam atlas i p ∈ (c.collarOpens : Set X) := by
    rw [collarRawParam_of_lt atlas i hlt]
    exact collarParam_mem_collarOpens c _ ht
  refine ⟨hpos, hcol, ?_⟩
  have hproj : collarBdryProj c ⟨collarRawParam atlas i p, hcol⟩ =
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p) := by
    have hsub : (⟨collarRawParam atlas i p, hcol⟩ : c.collarOpens) =
        ⟨collarParam c
          ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p)) ht,
          collarParam_mem_collarOpens c _ ht⟩ := Subtype.ext (collarRawParam_of_lt atlas i hlt)
    rw [hsub]
    exact collarBdryProj_collarParam c _ ht
  rw [hproj]
  exact (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).map_target hp.2

/-- Inverse log-collar coordinate map `X → CoordinateSpace (n + 1)` on `collarChartSource atlas i`.
-/
def collarLogCoord {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (x : X) : TauCeti.CoordinateSpace (n + 1) :=
  let _ := Classical.dec (x ∈ (c.collarOpens : Set X))
  if hx : x ∈ (c.collarOpens : Set X) then
    consCoord (Real.log (ρ x))
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i) (collarBdryProj c ⟨x, hx⟩))
  else 0

lemma collarLogCoord_of_mem {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    {x : X} (hx : x ∈ (c.collarOpens : Set X)) :
    collarLogCoord atlas i x =
      consCoord (Real.log (ρ x))
        (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i) (collarBdryProj c ⟨x, hx⟩)) :=
  dite_eq_left hx

lemma collarLogCoord_mem_collarLogOpen {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) {x : X} (hx : x ∈ collarChartSource atlas i) :
    collarLogCoord atlas i x ∈ collarLogOpen c atlas i := by
  rcases hx with ⟨hpos, hcol, hsrc⟩
  rw [collarLogCoord_of_mem atlas i hcol]
  refine ⟨?_, ?_⟩
  · rw [consCoord_zero]
    have hlt : ρ x < c.eps := by rwa [c.collarOpens_eq] at hcol
    exact Real.log_lt_log hpos hlt
  · rw [tailCoord_consCoord]
    exact (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).map_source hsrc

@[simp] lemma collarLogCoord_collarRawParam {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) {p : TauCeti.CoordinateSpace (n + 1)}
    (hp : p ∈ collarLogOpen c atlas i) :
    collarLogCoord atlas i (collarRawParam atlas i p) = p := by
  have hlt : p 0 < Real.log c.eps := hp.1
  have ht : Real.exp (p 0) ∈ Ico (0 : ℝ) c.eps :=
    ⟨(Real.exp_pos (p 0)).le, by
      calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hlt
        _ = c.eps := Real.exp_log c.eps_pos⟩
  have hmem := collarRawParam_mem_collarChartSource atlas i hp
  rcases hmem with ⟨_, hcol, _⟩
  rw [collarLogCoord_of_mem atlas i hcol, rho_collarRawParam atlas i hlt, Real.log_exp]
  have hsub : (⟨collarRawParam atlas i p, hcol⟩ : c.collarOpens) =
      ⟨collarParam c
        ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p)) ht,
        collarParam_mem_collarOpens c _ ht⟩ := Subtype.ext (collarRawParam_of_lt atlas i hlt)
  have hbp : collarBdryProj c ⟨collarRawParam atlas i p, hcol⟩ =
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p) := by
    rw [hsub]
    exact collarBdryProj_collarParam c _ ht
  rw [hbp, (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).right_inv hp.2,
    consCoord_head_tail]

@[simp] lemma collarRawParam_collarLogCoord {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) {x : X} (hx : x ∈ collarChartSource atlas i) :
    collarRawParam atlas i (collarLogCoord atlas i x) = x := by
  have hp := collarLogCoord_mem_collarLogOpen atlas i hx
  have hlt : (collarLogCoord atlas i x) 0 < Real.log c.eps := hp.1
  rcases hx with ⟨hpos, hcol, hsrc⟩
  rw [collarRawParam_of_lt atlas i hlt]
  have hhead : (collarLogCoord atlas i x) 0 = Real.log (ρ x) := by
    rw [collarLogCoord_of_mem atlas i hcol, consCoord_zero]
  have htail : tailCoord (collarLogCoord atlas i x) =
      chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i) (collarBdryProj c ⟨x, hcol⟩) := by
    rw [collarLogCoord_of_mem atlas i hcol, tailCoord_consCoord]
  have hsymm : (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
      (tailCoord (collarLogCoord atlas i x)) = collarBdryProj c ⟨x, hcol⟩ := by
    rw [htail, (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).left_inv hsrc]
  have hexp : Real.exp ((collarLogCoord atlas i x) 0) = ρ x := by
    rw [hhead, Real.exp_log hpos]
  have hρ_mem : ρ x ∈ Ico (0 : ℝ) c.eps :=
    Set.mem_Ico.mpr ⟨hpos.le, by rwa [c.collarOpens_eq] at hcol⟩
  calc collarParam c
        ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
          (tailCoord (collarLogCoord atlas i x)))
        (Set.mem_Ico.mpr ⟨(Real.exp_pos _).le, by
          calc Real.exp ((collarLogCoord atlas i x) 0) < Real.exp (Real.log c.eps) :=
                Real.exp_lt_exp.mpr hlt
            _ = c.eps := Real.exp_log c.eps_pos⟩)
      = collarParam c (collarBdryProj c ⟨x, hcol⟩) hρ_mem := by
        rw [collarParam_eq, collarParam_eq]
        congr 2
        refine Prod.ext hsymm (Subtype.ext (Subtype.ext ?_))
        ext j; fin_cases j
        simp [TauCeti.EuclideanHalfSpace.normalRay_coe_apply, hexp, hpos.le]
    _ = x := collarParam_collarBdryProj c ⟨x, hcol⟩ hpos.le

lemma contMDiffOn_normalRay_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {S : Set E} (hf : ContDiffOn ℝ ∞ f S) (hnn : ∀ x ∈ S, 0 ≤ f x) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 1) ∞ (fun x ↦ TauCeti.EuclideanHalfSpace.normalRay (f x)) S := by
  intro x hx
  rw [contMDiffWithinAt_iff]
  refine ⟨TauCeti.EuclideanHalfSpace.continuous_normalRay.continuousAt.comp_continuousWithinAt
    (hf.continuousOn x hx), ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
    Function.comp_id, modelWithCornersSelf_coe, range_id, inter_univ, preimage_id_eq]
  have hlin : ContDiffOn ℝ ∞ (fun q : E ↦ EuclideanSpace.single (0 : Fin 1) (f q)) S :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).contDiff.comp_contDiffOn hf |>.congr
      fun q _ ↦ by ext i; fin_cases i; simp
  refine (hlin x hx).congr ?_ ?_
  · intro q hq
    have hq0 : 0 ≤ f q := hnn q hq
    ext i; fin_cases i
    simp [extChartAt, chartAt_self_eq, TauCeti.EuclideanHalfSpace.normalRay_coe_apply,
      max_eq_left hq0]
  · ext i; fin_cases i
    simp [extChartAt, chartAt_self_eq, TauCeti.EuclideanHalfSpace.normalRay_coe_apply,
      max_eq_left (hnn x hx)]

lemma contMDiffOn_collarRawParam {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) :
    ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)) ∞
      (collarRawParam atlas i) (collarLogOpen c atlas i) := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let tFun : TauCeti.CoordinateSpace (n + 1) → NormalHalf c.eps := fun p ↦
    if hp : p 0 < Real.log c.eps then
      ⟨TauCeti.EuclideanHalfSpace.normalRay (Real.exp (p 0)), by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left (Real.exp_pos _).le]
        calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hp
          _ = c.eps := Real.exp_log c.eps_pos⟩
    else
      ⟨TauCeti.EuclideanHalfSpace.normalRay 0, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_self]
        exact c.eps_pos⟩
  have ht_md : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ 1) ∞
      tFun (collarLogOpen c atlas i) := by
    intro p hp
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    have hbase := contMDiffOn_normalRay_of_nonneg (S := collarLogOpen c atlas i)
      (Real.contDiff_exp.comp (headCLM n).contDiff).contDiffOn
      (fun _ _ ↦ (Real.exp_pos _).le) p hp
    refine hbase.congr (fun q hq ↦ ?_) ?_
    · change (tFun q).1 = _
      simp [tFun, hq.1]
    · change (tFun p).1 = _
      simp [tFun, hp.1]
  have hy_md : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡 n) ∞
      (fun p ↦ ei.symm (tailCoord p)) (collarLogOpen c atlas i) := by
    have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
      simpa [extChartAt, ei] using
        contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
    exact hsymm.comp (tailCLM n).contDiff.contMDiff.contMDiffOn fun _ hq ↦ hq.2
  have hcomp : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)) ∞
      (fun p ↦ (c.toDiffeomorph.symm (ei.symm (tailCoord p), tFun p)).1)
      (collarLogOpen c atlas i) :=
    (contMDiff_subtype_val.comp c.toDiffeomorph.symm.contMDiff).comp_contMDiffOn
      (hy_md.prodMk ht_md)
  refine hcomp.congr fun p hp ↦ ?_
  have hlt : p 0 < Real.log c.eps := hp.1
  rw [collarRawParam_of_lt atlas i hlt, collarParam_eq]
  simp [tFun, hlt, ei]

lemma contMDiffOn_collarLogCoord {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ∞
      (collarLogCoord atlas i) (collarChartSource atlas i) := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  intro x hx
  rcases hx with ⟨hpos, hcol, hsrc⟩
  have hlog : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y : X ↦ Real.log (ρ y)) x :=
    (Real.contDiffAt_log.mpr hpos.ne').contMDiffAt.comp x (ρ.contMDiff x)
  have hcol_open : IsOpen (c.collarOpens : Set X) := c.collarOpens.isOpen
  let projX : X → ↥((𝓡∂ (n + 1)).boundary X) := fun y ↦
    let _ := Classical.dec (y ∈ (c.collarOpens : Set X))
    if hy : y ∈ (c.collarOpens : Set X) then collarBdryProj c ⟨y, hy⟩ else atlas.bdryCov.center i
  have hproj_at : ContMDiffAt (𝓡∂ (n + 1)) (𝓡 n) ∞ projX x := by
    let incl : X → c.collarOpens := fun y ↦
      let _ := Classical.dec (y ∈ (c.collarOpens : Set X))
      if hy : y ∈ (c.collarOpens : Set X) then ⟨y, hy⟩ else ⟨x, hcol⟩
    have hincl : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ incl (c.collarOpens : Set X) := by
      intro y hy
      rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
      refine contMDiffWithinAt_id.congr (fun z hz ↦ ?_) ?_
      · change (incl z).1 = z; dsimp only [incl]; rw [dite_eq_left hz]
      · change (incl y).1 = y; dsimp only [incl]; rw [dite_eq_left hy]
    have hcomp := ((contMDiff_collarBdryProj c).comp_contMDiffOn hincl).contMDiffAt
      (hcol_open.mem_nhds hcol)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hcol_open.mem_nhds hcol] with y hy
    change projX y = collarBdryProj c (incl y)
    dsimp only [projX, incl]
    rw [dite_eq_left hy, dite_eq_left hy]
  have hei_at : ContMDiffAt (𝓡 n) 𝓘(ℝ, TauCeti.CoordinateSpace n) ∞ ei (projX x) := by
    have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, TauCeti.CoordinateSpace n) ∞ ei ei.source := by
      simpa [extChartAt, ei] using
        contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := atlas.bdryCov.center i)
    have hpx : projX x ∈ ei.source := by
      dsimp only [projX]; rw [dite_eq_left hcol]; exact hsrc
    exact h1.contMDiffAt (ei.open_source.mem_nhds hpx)
  let e0L : ℝ →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
  let tailL : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ consCoord 0 z
        map_add' := fun z₁ z₂ ↦ by
          ext k; refine Fin.cases (by simp [consCoord_zero]) (fun j ↦ by simp [consCoord_succ]) k
        map_smul' := fun r z ↦ by
          ext k; refine Fin.cases (by simp [consCoord_zero]) (fun j ↦ by simp [consCoord_succ]) k }
  have hsum_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ∞
      (fun y : X ↦ e0L (Real.log (ρ y)) + tailL (ei (projX y))) x :=
    (e0L.contDiff.contMDiff.contMDiffAt.comp x hlog).add
      (tailL.contDiff.contMDiff.contMDiffAt.comp x (hei_at.comp x hproj_at))
  refine hsum_at.contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨hpos, hcol, hsrc⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hcol_open.mem_nhds hcol)] with y hy
  rw [collarLogCoord_of_mem atlas i hy]
  have hpy : projX y = collarBdryProj c ⟨y, hy⟩ := by dsimp only [projX]; rw [dite_eq_left hy]
  rw [hpy]
  ext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp [consCoord_zero, e0L, tailL]
  · simp [consCoord_succ, e0L, tailL, ei]

variable [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]

/-- Exponentially weighted log-collar localization of `u ∈ vanishingToInfiniteOrder ρ` in boundary
chart `i` with weight `ℓ : ℝ`. -/
def bCollarLocFun {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (ℓ : ℝ) (u : vanishingToInfiniteOrder ρ) : TauCeti.CoordinateSpace (n + 1) → ℂ :=
  (collarLogOpen c atlas i).indicator fun p ↦
    let y := (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p)
    ((Real.exp (-ℓ * p 0) * radCutVal0 c (Real.exp (p 0)) *
      atlas.bdryCov.cutoff i y * √(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℝ) : ℂ) *
      u.1 (collarRawParam atlas i p)

lemma bCollarLocFun_apply_of_mem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ) (u : vanishingToInfiniteOrder ρ)
    {p : TauCeti.CoordinateSpace (n + 1)} (hp : p ∈ collarLogOpen c atlas i) :
    bCollarLocFun atlas i ℓ u p =
      ((Real.exp (-ℓ * p 0) * radCutVal0 c (Real.exp (p 0)) *
        atlas.bdryCov.cutoff i
          ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p)) *
        √(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℝ) : ℂ) *
        u.1 (collarRawParam atlas i p) :=
  Set.indicator_of_mem hp _

lemma bCollarLocFun_apply_of_notMem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ) (u : vanishingToInfiniteOrder ρ)
    {p : TauCeti.CoordinateSpace (n + 1)} (hp : p ∉ collarLogOpen c atlas i) :
    bCollarLocFun atlas i ℓ u p = 0 :=
  Set.indicator_of_notMem hp _

lemma bCollarLocFun_eq_zero_of_ge {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ) (u : vanishingToInfiniteOrder ρ)
    {p : TauCeti.CoordinateSpace (n + 1)} (hp : Real.log (c.eps / 5) ≤ p 0) :
    bCollarLocFun atlas i ℓ u p = 0 := by
  by_cases ho : p ∈ collarLogOpen c atlas i
  · have hge : c.eps / 5 ≤ Real.exp (p 0) := by
      have hpos : 0 < c.eps / 5 := by linarith [c.eps_pos]
      calc c.eps / 5 = Real.exp (Real.log (c.eps / 5)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (p 0) := Real.exp_le_exp.mpr hp
    rw [bCollarLocFun_apply_of_mem atlas i ℓ u ho, radCutVal0_eq_zero_of_le c hge]
    simp
  · exact bCollarLocFun_apply_of_notMem atlas i ℓ u ho

lemma bCollarLocFun_eq_zero_of_tail_notMem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ) (u : vanishingToInfiniteOrder ρ)
    {p : TauCeti.CoordinateSpace (n + 1)}
    (hp : tailCoord p ∉ closedChartCompact atlas.bdryCov i) :
    bCollarLocFun atlas i ℓ u p = 0 := by
  by_cases ho : p ∈ collarLogOpen c atlas i
  · have hy : (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p) ∉
        tsupport (atlas.bdryCov.cutoff i : ↥((𝓡∂ (n + 1)).boundary X) → ℝ) := fun hm ↦
      hp ⟨_, hm, (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).right_inv ho.2⟩
    rw [bCollarLocFun_apply_of_mem atlas i ℓ u ho, image_eq_zero_of_notMem_tsupport hy]
    simp
  · exact bCollarLocFun_apply_of_notMem atlas i ℓ u ho

private lemma iteratedFDeriv_const_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (x : E) : iteratedFDeriv ℝ j (fun _ : E ↦ (0 : ℂ)) x = 0 := by
  cases j with
  | zero =>
    ext m; simp
  | succ k =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]

private lemma iteratedFDerivWithin_const_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (S : Set E) (x : E) : iteratedFDerivWithin ℝ j (fun _ : E ↦ (0 : ℂ)) S x = 0 := by
  cases j with
  | zero =>
    ext m; simp
  | succ k =>
    rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]

private lemma iteratedDeriv_real_exp_const_mul (δ : ℝ) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ Real.exp (δ * t)) = fun t : ℝ ↦ δ ^ j * Real.exp (δ * t) := by
  induction j with
  | zero =>
    ext t; simp
  | succ k ih =>
    ext t
    rw [iteratedDeriv_succ, ih]
    have hd : HasDerivAt (fun s : ℝ ↦ δ ^ k * Real.exp (δ * s))
        (δ ^ k * (Real.exp (δ * t) * δ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ δ * s) δ t := by
        simpa using (hasDerivAt_id t).const_mul δ
      exact (h1.exp).const_mul (δ ^ k)
    rw [hd.deriv, pow_succ]
    ring

omit [IsManifold (𝓡 n) ∞ ↑((𝓡∂ (n + 1)).boundary X)]
    [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma bounded_poly_iteratedFDeriv_exp_radCut0 (c : RhoCollar ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ k j : ℕ, ∃ C : ℝ, ∀ t : ℝ,
      (1 + |t|) ^ k *
        ‖iteratedFDeriv ℝ j (fun s : ℝ ↦ ((Real.exp (δ * s) * radCutVal0 c (Real.exp s) : ℝ) : ℂ))
          t‖ ≤ C := by
  let a : ℝ → ℂ := fun s ↦ ((Real.exp (δ * s) * radCutVal0 c (Real.exp s) : ℝ) : ℂ)
  have ha_cd : ContDiff ℝ ∞ a :=
    Complex.ofRealCLM.contDiff.comp
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
        ((contDiff_radCutVal0 c).comp Real.contDiff_exp))
  have hexp_bd : ∀ j : ℕ, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j a t‖ ≤ C₀ * Real.exp (δ * t) := by
    intro j
    let a0 : ℝ := Real.log (c.eps / 10)
    let b0 : ℝ := Real.log (c.eps / 5)
    have hcont : Continuous (fun t : ℝ ↦ ‖iteratedFDeriv ℝ j a t‖ * Real.exp (-(δ * t))) :=
      ((ha_cd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
    obtain ⟨M, hM⟩ := isCompact_Icc (a := a0) (b := b0).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max (max M 0) (|δ| ^ j), by positivity, fun t ↦ ?_⟩
    by_cases h1 : t < a0
    · have hev : a =ᶠ[𝓝 t] fun s ↦ (Real.exp (δ * s) : ℂ) := by
        filter_upwards [Iio_mem_nhds h1] with s hs
        have hpos : 0 < c.eps / 10 := by linarith [c.eps_pos]
        have hle : Real.exp s ≤ c.eps / 10 := by
          calc Real.exp s ≤ Real.exp a0 := Real.exp_le_exp.mpr hs.le
            _ = c.eps / 10 := Real.exp_log hpos
        simp [a, radCutVal0_eq_one_of_le c hle]
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      have hnorm_ofReal : ‖iteratedFDeriv ℝ j (fun s : ℝ ↦ (Real.exp (δ * s) : ℂ)) t‖ =
          ‖iteratedFDeriv ℝ j (fun s : ℝ ↦ Real.exp (δ * s)) t‖ :=
        Complex.ofRealLI.norm_iteratedFDeriv_comp_left
          (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
          (by exact_mod_cast le_top)
      rw [hnorm_ofReal, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_real_exp_const_mul δ j, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · by_cases h2 : b0 < t
      · have hev : a =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
          filter_upwards [Ioi_mem_nhds h2] with s hs
          have hpos : 0 < c.eps / 5 := by linarith [c.eps_pos]
          have hge : c.eps / 5 ≤ Real.exp s := by
            calc c.eps / 5 = Real.exp b0 := (Real.exp_log hpos).symm
              _ ≤ Real.exp s := Real.exp_le_exp.mpr hs.le
          simp [a, radCutVal0_eq_zero_of_le c hge]
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_zero, norm_zero]
        positivity
      · push Not at h1 h2
        have htM := hM t ⟨h1, h2⟩
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)] at htM
        have hmul : ‖iteratedFDeriv ℝ j a t‖ =
            (‖iteratedFDeriv ℝ j a t‖ * Real.exp (-(δ * t))) * Real.exp (δ * t) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rw [hmul]
        exact mul_le_mul_of_nonneg_right
          ((htM.trans (le_max_left _ _)).trans (le_max_left _ _)) (Real.exp_pos _).le
  have hpoly_exp : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ Real.log (c.eps / 4),
      (1 + |t|) ^ k * Real.exp (δ * t) ≤ B := by
    intro k
    have htend : Tendsto (fun s : ℝ ↦ s ^ k * Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp htend 1 zero_lt_one)
    let L : ℝ := max 0 (max R (δ * |Real.log (c.eps / 4)|))
    let lo : ℝ := -((L + 1) / δ)
    let hi : ℝ := Real.log (c.eps / 4)
    have hcont : Continuous (fun t : ℝ ↦ (1 + |t|) ^ k * Real.exp (δ * t)) :=
      ((continuous_const.add continuous_abs).pow k).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    obtain ⟨M, hM⟩ := isCompact_Icc (a := min lo hi) (b := hi).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max (max M 0) ((2 / δ) ^ k * Real.exp δ), by positivity, fun t ht ↦ ?_⟩
    by_cases hlt : t < min lo hi
    · have htlo : t < lo := lt_of_lt_of_le hlt (min_le_left _ _)
      have ht_neg : t < 0 := by
        have hlo_neg : lo < 0 := by
          have : 0 < (L + 1) / δ := div_pos (by linarith [le_max_left 0 (max R (δ * |hi|))]) hδ
          linarith
        linarith
      have hts : δ * (-t) ≥ R := by
        have h1 : (L + 1) / δ < -t := by linarith
        have h2 : L + 1 < δ * (-t) := by linarith [(div_lt_iff₀ hδ).mp h1]
        linarith [le_max_left R (δ * |hi|), le_max_right 0 (max R (δ * |hi|))]
      have hs_R : δ * (1 - t) ≥ R := by nlinarith
      have hdist := hR (δ * (1 - t)) hs_R
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (by nlinarith) k)
        (Real.exp_pos _).le)] at hdist
      have h1 : (1 + |t|) ^ k * Real.exp (δ * t) =
          (1 / δ) ^ k * Real.exp δ * ((δ * (1 - t)) ^ k * Real.exp (-(δ * (1 - t)))) := by
        rw [abs_of_neg ht_neg]
        have hpow : (1 / δ) ^ k * (δ * (1 - t)) ^ k = (1 + -t) ^ k := by
          rw [← mul_pow]; congr 1; field_simp; ring
        have hexp : Real.exp δ * Real.exp (-(δ * (1 - t))) = Real.exp (δ * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (1 + -t) ^ k * Real.exp (δ * t)
            = ((1 / δ) ^ k * (δ * (1 - t)) ^ k) * (Real.exp δ * Real.exp (-(δ * (1 - t)))) := by
              rw [hpow, hexp]
          _ = (1 / δ) ^ k * Real.exp δ * ((δ * (1 - t)) ^ k * Real.exp (-(δ * (1 - t)))) := by
              ring
      rw [h1]
      have h2 : (1 / δ) ^ k * Real.exp δ * ((δ * (1 - t)) ^ k * Real.exp (-(δ * (1 - t)))) ≤
          (1 / δ) ^ k * Real.exp δ * 1 :=
        mul_le_mul_of_nonneg_left hdist.le (by positivity)
      have h3 : (1 / δ) ^ k ≤ (2 / δ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) k
      have h4 : (1 / δ) ^ k * Real.exp δ ≤ (2 / δ) ^ k * Real.exp δ :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      linarith [le_max_right (max M 0) ((2 / δ) ^ k * Real.exp δ)]
    · push Not at hlt
      have htM := hM t ⟨hlt, ht⟩
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) k) (Real.exp_pos _).le)]
        at htM
      exact (htM.trans (le_max_left _ _)).trans (le_max_left _ _)
  intro k j
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hexp_bd j
  obtain ⟨B, hB_nn, hB⟩ := hpoly_exp k
  refine ⟨B * C₀, fun t ↦ ?_⟩
  by_cases ht : t ≤ Real.log (c.eps / 4)
  · calc (1 + |t|) ^ k * ‖iteratedFDeriv ℝ j a t‖
        ≤ (1 + |t|) ^ k * (C₀ * Real.exp (δ * t)) :=
          mul_le_mul_of_nonneg_left (hC₀ t) (pow_nonneg (by positivity) k)
      _ = ((1 + |t|) ^ k * Real.exp (δ * t)) * C₀ := by ring
      _ ≤ B * C₀ := mul_le_mul_of_nonneg_right (hB t ht) hC₀_nn
  · have hgt : Real.log (c.eps / 5) < t := by
      have hlt' : Real.log (c.eps / 5) < Real.log (c.eps / 4) :=
        Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])
      linarith
    have hev : a =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      have hpos : 0 < c.eps / 5 := by linarith [c.eps_pos]
      have hge : c.eps / 5 ≤ Real.exp s := by
        calc c.eps / 5 = Real.exp (Real.log (c.eps / 5)) := (Real.exp_log hpos).symm
          _ ≤ Real.exp s := Real.exp_le_exp.mpr hs.le
      simp [a, radCutVal0_eq_zero_of_le c hge]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_zero, norm_zero, mul_zero]
    positivity

/-- Pointwise log-collar reconstruction from a Schwartz function `w` in boundary chart `i` with
weight `ℓ : ℝ`. -/
def bCollarReconFunVal {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (ℓ : ℝ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) : X → ℂ :=
  (collarChartSource atlas i).indicator fun x ↦
    let p := collarLogCoord atlas i x
    let y := (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p)
    ((Real.exp (ℓ * p 0) * radCut0 c x * atlas.bdryCov.cutoff i y *
      (√(closedChartDensity atlas.bdryCov i (tailCoord p)))⁻¹ : ℝ) : ℂ) * w p

lemma bCollarReconFunVal_apply_of_mem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
    {x : X} (hx : x ∈ collarChartSource atlas i) :
    bCollarReconFunVal atlas i ℓ w x =
      ((Real.exp (ℓ * (collarLogCoord atlas i x) 0) * radCut0 c x *
        atlas.bdryCov.cutoff i
          ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
            (tailCoord (collarLogCoord atlas i x))) *
        (√(closedChartDensity atlas.bdryCov i
          (tailCoord (collarLogCoord atlas i x))))⁻¹ : ℝ) : ℂ) *
        w (collarLogCoord atlas i x) :=
  Set.indicator_of_mem hx _

lemma bCollarReconFunVal_apply_of_notMem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
    {x : X} (hx : x ∉ collarChartSource atlas i) :
    bCollarReconFunVal atlas i ℓ w x = 0 :=
  Set.indicator_of_notMem hx _

lemma bCollarReconFunVal_eq_zero_of_rho_le {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ) {w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)}
    {R : ℝ} (hwR : ∀ p, R < ‖p‖ → w p = 0) {x : X} (hx : ρ x < Real.exp (-max R 0 - 1)) :
    bCollarReconFunVal atlas i ℓ w x = 0 := by
  by_cases hsrc : x ∈ collarChartSource atlas i
  · rw [bCollarReconFunVal_apply_of_mem atlas i ℓ w hsrc]
    have hpos : 0 < ρ x := hsrc.1
    have hcol : x ∈ (c.collarOpens : Set X) := hsrc.2.choose
    have hhead : (collarLogCoord atlas i x) 0 = Real.log (ρ x) := by
      rw [collarLogCoord_of_mem atlas i hcol, consCoord_zero]
    have hlog_lt : Real.log (ρ x) < -max R 0 - 1 := by
      calc Real.log (ρ x) < Real.log (Real.exp (-max R 0 - 1)) := Real.log_lt_log hpos hx
        _ = -max R 0 - 1 := Real.log_exp _
    have hnorm_gt : R < ‖collarLogCoord atlas i x‖ := by
      have habs : |(collarLogCoord atlas i x) 0| ≤ ‖collarLogCoord atlas i x‖ :=
        PiLp.norm_apply_le (collarLogCoord atlas i x) 0
      rw [hhead] at habs
      have h1 : max R 0 + 1 < |Real.log (ρ x)| := by
        rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith
      linarith [le_max_left R 0]
    rw [hwR _ hnorm_gt, mul_zero]
  · exact bCollarReconFunVal_apply_of_notMem atlas i ℓ w hsrc

variable [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]

lemma contDiff_bCollarLocFun [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) (ℓ : ℝ)
    (u : vanishingToInfiniteOrder ρ) : ContDiff ℝ ∞ (bCollarLocFun atlas i ℓ u) := by
  have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases ho : p ∈ collarLogOpen c atlas i
  · let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
    have hraw := contMDiffOn_collarRawParam atlas i
    have h1 : ContDiffOn ℝ ∞ (fun q : TauCeti.CoordinateSpace (n + 1) ↦
        Real.exp (-ℓ * q 0) * radCutVal0 c (Real.exp (q 0))) (collarLogOpen c atlas i) :=
      ((Real.contDiff_exp.comp (contDiff_const.mul (headCLM n).contDiff)).mul
        ((contDiff_radCutVal0 c).comp (Real.contDiff_exp.comp (headCLM n).contDiff))).contDiffOn
    have hy_md : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡 n) ∞
        (fun q ↦ ei.symm (tailCoord q)) (collarLogOpen c atlas i) := by
      have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
        simpa [extChartAt, ei] using
          contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
      exact hsymm.comp (tailCLM n).contDiff.contMDiff.contMDiffOn fun _ hq ↦ hq.2
    have hcut_cd : ContDiffOn ℝ ∞
        (fun q : TauCeti.CoordinateSpace (n + 1) ↦ atlas.bdryCov.cutoff i (ei.symm (tailCoord q)))
        (collarLogOpen c atlas i) :=
      contMDiffOn_iff_contDiffOn.mp ((atlas.bdryCov.cutoff i).contMDiff.comp_contMDiffOn hy_md)
    have hdens_cd : ContDiffOn ℝ ∞
        (fun q : TauCeti.CoordinateSpace (n + 1) ↦
          √(closedChartDensity atlas.bdryCov i (tailCoord q))) (collarLogOpen c atlas i) :=
      (contDiffOn_sqrt_closedChartDensity atlas.bdryCov i).comp (tailCLM n).contDiff.contDiffOn
        fun _ hq ↦ hq.2
    have hu_cd : ContDiffOn ℝ ∞
        (fun q : TauCeti.CoordinateSpace (n + 1) ↦ u.1 (collarRawParam atlas i q))
        (collarLogOpen c atlas i) :=
      contMDiffOn_iff_contDiffOn.mp (u.1.contMDiff.comp_contMDiffOn hraw)
    have hprod : ContDiffOn ℝ ∞
        (fun q : TauCeti.CoordinateSpace (n + 1) ↦
          ((Real.exp (-ℓ * q 0) * radCutVal0 c (Real.exp (q 0)) *
            atlas.bdryCov.cutoff i (ei.symm (tailCoord q)) *
            √(closedChartDensity atlas.bdryCov i (tailCoord q)) : ℝ) : ℂ) *
            u.1 (collarRawParam atlas i q)) (collarLogOpen c atlas i) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn ((h1.mul hcut_cd).mul hdens_cd)).mul hu_cd
    refine (hprod.contDiffAt ((isOpen_collarLogOpen c atlas i).mem_nhds ho)).congr_of_eventuallyEq
      ?_
    filter_upwards [(isOpen_collarLogOpen c atlas i).mem_nhds ho] with q hq
    exact bCollarLocFun_apply_of_mem atlas i ℓ u hq
  · by_cases ht : tailCoord p ∈ closedChartCompact atlas.bdryCov i
    · have hge : Real.log c.eps ≤ p 0 := by
        by_contra hlt
        exact ho ⟨lt_of_not_ge hlt, closedChartCompact_subset_target atlas.bdryCov i ht⟩
      have hgt : Real.log (c.eps / 5) < p 0 := by
        have hlt : Real.log (c.eps / 5) < Real.log c.eps :=
          Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])
        linarith
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (headCLM n).continuous).mem_nhds hgt] with q hq
      exact bCollarLocFun_eq_zero_of_ge atlas i ℓ u (le_of_lt hq)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hop : IsOpen {q : TauCeti.CoordinateSpace (n + 1) |
          tailCoord q ∉ closedChartCompact atlas.bdryCov i} :=
        (isCompact_closedChartCompact atlas.bdryCov i).isClosed.isOpen_compl.preimage
          (tailCLM n).continuous
      filter_upwards [hop.mem_nhds ht] with q hq
      exact bCollarLocFun_eq_zero_of_tail_notMem atlas i ℓ u hq

lemma decay_bCollarLocFun [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) (ℓ : ℝ)
    (u : vanishingToInfiniteOrder ρ) :
    ∀ k m : ℕ, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
      ‖p‖ ^ k * ‖iteratedFDeriv ℝ m (bCollarLocFun atlas i ℓ u) p‖ ≤ C := by
  have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let N : ℕ := Nat.ceil (max ℓ 0) + 1
  have hδ : 0 < (N : ℝ) - ℓ := by
    have h1 : max ℓ 0 ≤ (Nat.ceil (max ℓ 0) : ℝ) := Nat.le_ceil _
    have h2 : ℓ ≤ max ℓ 0 := le_max_left _ _
    have hN : (N : ℝ) = (Nat.ceil (max ℓ 0) : ℝ) + 1 := by simp [N]
    linarith
  let δ : ℝ := (N : ℝ) - ℓ
  let v : vanishingToInfiniteOrder ρ := divRhoPow hρ N u
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let K : Set (TauCeti.CoordinateSpace n) := closedChartCompact atlas.bdryCov i
  let S : Set (ℝ × TauCeti.CoordinateSpace n) := Icc (0 : ℝ) (c.eps / 4) ×ˢ univ
  let F : ℝ × TauCeti.CoordinateSpace n → ℂ := fun q ↦
    let _ := Classical.dec (q.2 ∈ ei.target)
    if hz : q.2 ∈ ei.target then
      if ht : q.1 ∈ Ico (0 : ℝ) c.eps then
        ((atlas.bdryCov.cutoff i (ei.symm q.2) *
          √(closedChartDensity atlas.bdryCov i q.2) : ℝ) : ℂ) *
          v.1 (collarParam c (ei.symm q.2) ht)
      else 0
    else 0
  have hF_zero_of_notK : ∀ r : ℝ × TauCeti.CoordinateSpace n, r.2 ∉ K → F r = 0 := fun r hr ↦ by
    dsimp only [F]
    by_cases hrt : r.2 ∈ ei.target
    · rw [dite_eq_left hrt]
      by_cases htm : r.1 ∈ Ico (0 : ℝ) c.eps
      · rw [dite_eq_left htm]
        have hy : ei.symm r.2 ∉
            tsupport (atlas.bdryCov.cutoff i : ↥((𝓡∂ (n + 1)).boundary X) → ℝ) := fun hm ↦
          hr ⟨_, hm, ei.right_inv hrt⟩
        rw [image_eq_zero_of_notMem_tsupport hy]
        simp
      · exact dite_eq_right htm
    · exact dite_eq_right hrt
  have hS_ud : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (by linarith [c.eps_pos])).prod uniqueDiffOn_univ
  have hF_cd : ContDiffOn ℝ ∞ F S := by
    intro q hq
    by_cases hzt : q.2 ∈ ei.target
    · let S_loc : Set (ℝ × TauCeti.CoordinateSpace n) := Icc (0 : ℝ) (c.eps / 4) ×ˢ ei.target
      let tMap : ℝ × TauCeti.CoordinateSpace n → NormalHalf c.eps := fun r ↦
        if hr : r.1 ∈ Ico (0 : ℝ) c.eps then
          ⟨TauCeti.EuclideanHalfSpace.normalRay r.1, by
            rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
              TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hr.1]
            exact hr.2⟩
        else
          ⟨TauCeti.EuclideanHalfSpace.normalRay 0, by
            rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
              TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_self]
            exact c.eps_pos⟩
      have ht_md : ContMDiffOn 𝓘(ℝ, ℝ × TauCeti.CoordinateSpace n) (𝓡∂ 1) ∞ tMap S_loc := by
        intro r hr
        rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
        have hbase := contMDiffOn_normalRay_of_nonneg (S := S_loc) contDiff_fst.contDiffOn
          (fun w hw ↦ hw.1.1) r hr
        have hmem : ∀ w ∈ S_loc, w.1 ∈ Ico (0 : ℝ) c.eps := fun w hw ↦
          ⟨hw.1.1, by linarith [c.eps_pos, hw.1.2]⟩
        refine hbase.congr (fun w hw ↦ ?_) ?_
        · change (tMap w).1 = _; dsimp only [tMap]; rw [dite_eq_left (hmem w hw)]
        · change (tMap r).1 = _; dsimp only [tMap]; rw [dite_eq_left (hmem r hr)]
      have hy_md : ContMDiffOn 𝓘(ℝ, ℝ × TauCeti.CoordinateSpace n) (𝓡 n) ∞
          (fun r ↦ ei.symm r.2) S_loc := by
        have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
          simpa [extChartAt, ei] using
            contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
        exact hsymm.comp contDiff_snd.contMDiff.contMDiffOn fun _ hr ↦ hr.2
      have hv_cd : ContDiffOn ℝ ∞
          (fun r ↦ v.1 (c.toDiffeomorph.symm (ei.symm r.2, tMap r)).1) S_loc :=
        contMDiffOn_iff_contDiffOn.mp <|
          (v.1.contMDiff.comp
            (contMDiff_subtype_val.comp c.toDiffeomorph.symm.contMDiff)).comp_contMDiffOn
            (hy_md.prodMk ht_md)
      have hcut_cd : ContDiffOn ℝ ∞ (fun r : ℝ × TauCeti.CoordinateSpace n ↦
          atlas.bdryCov.cutoff i (ei.symm r.2)) S_loc :=
        contMDiffOn_iff_contDiffOn.mp ((atlas.bdryCov.cutoff i).contMDiff.comp_contMDiffOn hy_md)
      have hdens_cd : ContDiffOn ℝ ∞ (fun r : ℝ × TauCeti.CoordinateSpace n ↦
          √(closedChartDensity atlas.bdryCov i r.2)) S_loc :=
        (contDiffOn_sqrt_closedChartDensity atlas.bdryCov i).comp contDiff_snd.contDiffOn
          fun _ hr ↦ hr.2
      have hloc_cd : ContDiffOn ℝ ∞ F S_loc := by
        refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hcut_cd.mul hdens_cd)).mul hv_cd).congr
          fun r hr ↦ ?_
        have hmem : r.1 ∈ Ico (0 : ℝ) c.eps := ⟨hr.1.1, by linarith [c.eps_pos, hr.1.2]⟩
        dsimp only [F, tMap]
        rw [dite_eq_left hr.2, dite_eq_left hmem, dite_eq_left hmem, collarParam_eq]
        rfl
      have hmem_nhds : S_loc ∈ 𝓝[S] q := by
        rw [mem_nhdsWithin]
        exact ⟨univ ×ˢ ei.target, isOpen_univ.prod ei.open_target, ⟨trivial, hzt⟩,
          fun r ⟨hr1, hr2⟩ ↦ ⟨hr2.1, hr1.2⟩⟩
      exact (hloc_cd q ⟨hq.1, hzt⟩).mono_of_mem_nhdsWithin hmem_nhds
    · have hnotK : q.2 ∉ K := fun hm ↦ hzt (closedChartCompact_subset_target atlas.bdryCov i hm)
      have hop : IsOpen (univ ×ˢ Kᶜ : Set (ℝ × TauCeti.CoordinateSpace n)) :=
        isOpen_univ.prod (isCompact_closedChartCompact atlas.bdryCov i).isClosed.isOpen_compl
      refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        (hF_zero_of_notK q hnotK)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hop.mem_nhds ⟨trivial, hnotK⟩)] with r hr
      exact hF_zero_of_notK r hr.2
  have hF_bd : ∀ j : ℕ, ∃ C_F : ℝ, 0 ≤ C_F ∧ ∀ q ∈ S, ‖iteratedFDerivWithin ℝ j F S q‖ ≤ C_F := by
    intro j
    have hcont : ContinuousOn (fun q ↦ ‖iteratedFDerivWithin ℝ j F S q‖) S :=
      (hF_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hS_ud).norm
    have hK_cpt : IsCompact (Icc (0 : ℝ) (c.eps / 4) ×ˢ K) :=
      isCompact_Icc.prod (isCompact_closedChartCompact atlas.bdryCov i)
    obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn
      (hcont.mono (prod_mono Subset.rfl (subset_univ _)))
    refine ⟨max M 0, le_max_right _ _, fun q hq ↦ ?_⟩
    by_cases hqK : q.2 ∈ K
    · have hqM := hM q ⟨hq.1, hqK⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hqM
      exact hqM.trans (le_max_left _ _)
    · have hop : IsOpen (univ ×ˢ Kᶜ : Set (ℝ × TauCeti.CoordinateSpace n)) :=
        isOpen_univ.prod (isCompact_closedChartCompact atlas.bdryCov i).isClosed.isOpen_compl
      have hev : F =ᶠ[𝓝[S] q] fun _ ↦ (0 : ℂ) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hop.mem_nhds ⟨trivial, hqK⟩)] with r hr
        exact hF_zero_of_notK r hr.2
      have hzero : iteratedFDerivWithin ℝ j F S q = 0 := by
        rw [hev.iteratedFDerivWithin_eq (hF_zero_of_notK q hqK)]
        exact iteratedFDerivWithin_const_zero j S q
      rw [hzero, norm_zero]
      exact le_max_right _ _
  let U₀ : Set (TauCeti.CoordinateSpace (n + 1)) := {p | p 0 < Real.log (c.eps / 4)}
  have hU₀_open : IsOpen U₀ := isOpen_lt (headCLM n).continuous continuous_const
  let Φ : TauCeti.CoordinateSpace (n + 1) → ℝ × TauCeti.CoordinateSpace n :=
    fun p ↦ (Real.exp (p 0), tailCoord p)
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    (Real.contDiff_exp.comp (headCLM n).contDiff).prodMk (tailCLM n).contDiff
  have hΦ_maps : MapsTo Φ U₀ S := fun p hp ↦ by
    refine ⟨⟨(Real.exp_pos _).le, ?_⟩, trivial⟩
    have hpos : 0 < c.eps / 4 := by linarith [c.eps_pos]
    calc Real.exp (p 0) ≤ Real.exp (Real.log (c.eps / 4)) := Real.exp_le_exp.mpr hp.le
      _ = c.eps / 4 := Real.exp_log hpos
  let D : ℝ := max 1 (c.eps / 4 + 1)
  have hD_ge1 : 1 ≤ D := le_max_left _ _
  have hΦ_bd : ∀ j : ℕ, 1 ≤ j → ∀ p ∈ U₀, ‖iteratedFDerivWithin ℝ j Φ U₀ p‖ ≤ D ^ j := by
    intro j hj p hp
    rw [iteratedFDerivWithin_of_isOpen j hU₀_open hp]
    have hsplit : Φ = (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n) ∘
        fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) +
        (ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)).comp (tailCLM n) := by
      funext q; ext <;> simp [Φ]
    have hexp_cd : ContDiff ℝ ∞ (fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) :=
      Real.contDiff_exp.comp (headCLM n).contDiff
    have h1_cd : ContDiff ℝ ∞ (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n) ∘
        fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) :=
      (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n)).contDiff.comp hexp_cd
    have h2_cd : ContDiff ℝ ∞
        (((ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)).comp (tailCLM n) :
          TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ × TauCeti.CoordinateSpace n) :
          TauCeti.CoordinateSpace (n + 1) → ℝ × TauCeti.CoordinateSpace n) :=
      ContinuousLinearMap.contDiff _
    rw [hsplit, iteratedFDeriv_add (h1_cd.of_le (by exact_mod_cast le_top))
      (h2_cd.of_le (by exact_mod_cast le_top))]
    have hpart1 : ‖iteratedFDeriv ℝ j
        (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n) ∘
          fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) p‖ ≤ c.eps / 4 := by
      rw [(ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n)).iteratedFDeriv_comp_left
        hexp_cd.contDiffAt (by exact_mod_cast le_top)]
      have hle1 := ContinuousLinearMap.norm_compContinuousMultilinearMap_le
        (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n))
        (iteratedFDeriv ℝ j (fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) p)
      have hinl : ‖ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          simp [Prod.norm_def]
      have hhead : ‖iteratedFDeriv ℝ j (fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0))
          p‖ ≤ Real.exp (p 0) := by
        change ‖iteratedFDeriv ℝ j (Real.exp ∘ headCLM n) p‖ ≤ _
        rw [(headCLM n).iteratedFDeriv_comp_right Real.contDiff_exp p (by exact_mod_cast le_top)]
        calc ‖(iteratedFDeriv ℝ j Real.exp (p 0)).compContinuousLinearMap fun _ ↦ headCLM n‖
            ≤ ‖iteratedFDeriv ℝ j Real.exp (p 0)‖ * ∏ _ : Fin j, ‖headCLM n‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖iteratedFDeriv ℝ j Real.exp (p 0)‖ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact pow_le_one₀ (norm_nonneg _) (norm_headCLM_le n)
          _ = Real.exp (p 0) := by
              rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
              have hexp_d : iteratedDeriv j Real.exp (p 0) = Real.exp (p 0) := by
                have := iteratedDeriv_real_exp_const_mul 1 j
                simpa using congrFun this (p 0)
              rw [hexp_d, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hpos : 0 < c.eps / 4 := by linarith [c.eps_pos]
      have hexp_le : Real.exp (p 0) ≤ c.eps / 4 := by
        calc Real.exp (p 0) ≤ Real.exp (Real.log (c.eps / 4)) := Real.exp_le_exp.mpr hp.le
          _ = c.eps / 4 := Real.exp_log hpos
      calc ‖_‖ ≤ ‖ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n)‖ *
              ‖iteratedFDeriv ℝ j (fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) p‖ :=
            hle1
        _ ≤ 1 * Real.exp (p 0) := mul_le_mul hinl hhead (norm_nonneg _) zero_le_one
        _ ≤ c.eps / 4 := by linarith
    have hpart2 : ‖iteratedFDeriv ℝ j
        (((ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)).comp (tailCLM n) :
          TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ × TauCeti.CoordinateSpace n) :
          TauCeti.CoordinateSpace (n + 1) → ℝ × TauCeti.CoordinateSpace n) p‖ ≤ 1 := by
      cases j with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
          have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
              simp [Prod.norm_def]
          calc ‖(ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)).comp (tailCLM n)‖
              ≤ ‖ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)‖ * ‖tailCLM n‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ 1 * 1 := mul_le_mul hinr (norm_tailCLM_le n) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        | succ m =>
          let L := (ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)).comp (tailCLM n)
          rw [← norm_iteratedFDeriv_fderiv]
          have hfderiv : fderiv ℝ (L : TauCeti.CoordinateSpace (n + 1) →
              ℝ × TauCeti.CoordinateSpace n) = fun _ ↦ L := by
            funext q; exact L.fderiv
          rw [hfderiv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
          exact zero_le_one
    have hsum_le : ‖iteratedFDeriv ℝ j
        (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n) ∘
          fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) p +
        iteratedFDeriv ℝ j
        (((ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)).comp (tailCLM n) :
          TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ × TauCeti.CoordinateSpace n) :
          TauCeti.CoordinateSpace (n + 1) → ℝ × TauCeti.CoordinateSpace n) p‖ ≤ D :=
      (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans (le_max_right _ _))
    exact hsum_le.trans (le_self_pow₀ hD_ge1 (by omega))
  have hH_bd : ∀ j : ℕ, ∃ B_H : ℝ, 0 ≤ B_H ∧ ∀ p ∈ U₀,
      ‖iteratedFDeriv ℝ j (F ∘ Φ) p‖ ≤ B_H := by
    intro j
    choose C_F hC_F_nn hC_F using hF_bd
    let Cmax : ℝ := ∑ r ∈ Finset.range (j + 1), C_F r
    have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun r _ ↦ hC_F_nn r
    refine ⟨(j.factorial : ℝ) * Cmax * D ^ j, by positivity, fun p hp ↦ ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen j hU₀_open hp]
    refine norm_iteratedFDerivWithin_comp_le hF_cd hΦ_cd.contDiffOn (by exact_mod_cast le_top)
      hS_ud hU₀_open.uniqueDiffOn hΦ_maps hp (fun r hr ↦ ?_) (fun r hr1 _ ↦ hΦ_bd r hr1 p hp)
    calc ‖iteratedFDerivWithin ℝ r F S (Φ p)‖
        ≤ C_F r := hC_F r (Φ p) (hΦ_maps hp)
      _ ≤ Cmax := Finset.single_le_sum (fun m _ ↦ hC_F_nn m) (Finset.mem_range.mpr (by omega))
  obtain ⟨R, hR⟩ := (isCompact_closedChartCompact atlas.bdryCov i).isBounded.subset_closedBall 0
  let R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right _ _
  have ha_p_bd : ∀ k j : ℕ, ∃ C_a : ℝ, 0 ≤ C_a ∧ ∀ p : TauCeti.CoordinateSpace (n + 1),
      (1 + |p 0|) ^ k *
        ‖iteratedFDeriv ℝ j
          (fun q : TauCeti.CoordinateSpace (n + 1) ↦
            ((Real.exp (δ * q 0) * radCutVal0 c (Real.exp (q 0)) : ℝ) : ℂ)) p‖ ≤ C_a := by
    intro k j
    obtain ⟨C, hC⟩ := bounded_poly_iteratedFDeriv_exp_radCut0 c hδ k j
    let a : ℝ → ℂ := fun s ↦ ((Real.exp (δ * s) * radCutVal0 c (Real.exp s) : ℝ) : ℂ)
    have ha_cd : ContDiff ℝ ∞ a :=
      Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
          ((contDiff_radCutVal0 c).comp Real.contDiff_exp))
    refine ⟨max C 0, le_max_right _ _, fun p ↦ ?_⟩
    have hcomp : ‖iteratedFDeriv ℝ j (a ∘ headCLM n) p‖ ≤ ‖iteratedFDeriv ℝ j a (p 0)‖ := by
      rw [(headCLM n).iteratedFDeriv_comp_right ha_cd p (by exact_mod_cast le_top)]
      calc ‖(iteratedFDeriv ℝ j a (p 0)).compContinuousLinearMap fun _ ↦ headCLM n‖
          ≤ ‖iteratedFDeriv ℝ j a (p 0)‖ * ∏ _ : Fin j, ‖headCLM n‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedFDeriv ℝ j a (p 0)‖ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) (norm_headCLM_le n)
        _ = ‖iteratedFDeriv ℝ j a (p 0)‖ := mul_one _
    calc (1 + |p 0|) ^ k * ‖iteratedFDeriv ℝ j (a ∘ headCLM n) p‖
        ≤ (1 + |p 0|) ^ k * ‖iteratedFDeriv ℝ j a (p 0)‖ :=
          mul_le_mul_of_nonneg_left hcomp (pow_nonneg (by positivity) k)
      _ ≤ C := hC (p 0)
      _ ≤ max C 0 := le_max_left _ _
  intro k m
  choose C_a hC_a_nn hC_a using ha_p_bd k
  choose B_H hB_H_nn hB_H using hH_bd
  let Ctot : ℝ := (1 + R₀) ^ k *
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * C_a j * B_H (m - j)
  refine ⟨Ctot, fun p ↦ ?_⟩
  by_cases hpU : p ∈ U₀
  · by_cases hpK : tailCoord p ∈ K
    · have hnorm_p : ‖p‖ ≤ (1 + R₀) * (1 + |p 0|) := by
        have htail_le : ‖tailCoord p‖ ≤ R₀ := by
          have := hR hpK
          rw [Metric.mem_closedBall, dist_zero_right] at this
          exact this.trans (le_max_left _ _)
        have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + ‖tailCoord p‖ ^ 2 := by
          have := norm_consCoord_sq (p 0) (tailCoord p)
          rwa [consCoord_head_tail] at this
        have hle : ‖p‖ ≤ |p 0| + ‖tailCoord p‖ := by
          nlinarith [norm_nonneg p, abs_nonneg (p 0), norm_nonneg (tailCoord p), sq_abs (p 0)]
        nlinarith [abs_nonneg (p 0), hR₀_nn]
      let aP : TauCeti.CoordinateSpace (n + 1) → ℂ :=
        fun q ↦ ((Real.exp (δ * q 0) * radCutVal0 c (Real.exp (q 0)) : ℝ) : ℂ)
      have hev : bCollarLocFun atlas i ℓ u =ᶠ[𝓝 p] fun q ↦ aP q * (F ∘ Φ) q := by
        filter_upwards [hU₀_open.mem_nhds hpU] with q hq
        have hlt_eps : q 0 < Real.log c.eps :=
          lt_trans hq (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos]))
        by_cases hqt : tailCoord q ∈ ei.target
        · have hqo : q ∈ collarLogOpen c atlas i := ⟨hlt_eps, hqt⟩
          have hmem_t : Real.exp (q 0) ∈ Ico (0 : ℝ) c.eps := ⟨(Real.exp_pos _).le, by
            calc Real.exp (q 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hlt_eps
              _ = c.eps := Real.exp_log c.eps_pos⟩
          rw [bCollarLocFun_apply_of_mem atlas i ℓ u hqo]
          have huv := apply_eq_pow_mul_divRhoPow hρ N u (collarRawParam atlas i q)
          rw [rho_collarRawParam atlas i hlt_eps] at huv
          rw [huv]
          have hcp : collarRawParam atlas i q = collarParam c (ei.symm (tailCoord q)) hmem_t :=
            collarRawParam_of_lt atlas i hlt_eps
          have hexp_pow : Real.exp (-ℓ * q 0) * (Real.exp (q 0)) ^ N = Real.exp (δ * q 0) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; dsimp only [δ]; ring
          dsimp only [aP, Function.comp_apply, F, Φ]
          rw [dite_eq_left hqt, dite_eq_left hmem_t, hcp]
          have hpowC : ((Real.exp (q 0) : ℂ) ^ N) = (((Real.exp (q 0)) ^ N : ℝ) : ℂ) :=
            (Complex.ofReal_pow _ N).symm
          rw [hpowC]
          have heqC : ((Real.exp (-ℓ * q 0) * radCutVal0 c (Real.exp (q 0)) *
                atlas.bdryCov.cutoff i (ei.symm (tailCoord q)) *
                √(closedChartDensity atlas.bdryCov i (tailCoord q)) : ℝ) : ℂ) *
                ((((Real.exp (q 0)) ^ N : ℝ) : ℂ) *
                  v.1 (collarParam c (ei.symm (tailCoord q)) hmem_t)) =
              ((Real.exp (δ * q 0) * radCutVal0 c (Real.exp (q 0)) : ℝ) : ℂ) *
                (((atlas.bdryCov.cutoff i (ei.symm (tailCoord q)) *
                  √(closedChartDensity atlas.bdryCov i (tailCoord q)) : ℝ) : ℂ) *
                  v.1 (collarParam c (ei.symm (tailCoord q)) hmem_t)) := by
            rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
            congr 2
            have hr : Real.exp (-ℓ * q 0) * radCutVal0 c (Real.exp (q 0)) *
                  atlas.bdryCov.cutoff i (ei.symm (tailCoord q)) *
                  √(closedChartDensity atlas.bdryCov i (tailCoord q)) * (Real.exp (q 0)) ^ N =
                (Real.exp (-ℓ * q 0) * (Real.exp (q 0)) ^ N) * radCutVal0 c (Real.exp (q 0)) *
                  (atlas.bdryCov.cutoff i (ei.symm (tailCoord q)) *
                  √(closedChartDensity atlas.bdryCov i (tailCoord q))) := by ring
            rw [hr, hexp_pow]
          exact heqC
        · have hnot : q ∉ collarLogOpen c atlas i := fun hm ↦ hqt hm.2
          rw [bCollarLocFun_apply_of_notMem atlas i ℓ u hnot]
          dsimp only [Function.comp_apply, F, Φ]
          rw [dite_eq_right hqt, mul_zero]
      have haP_cd : ContDiffOn ℝ ∞ aP U₀ :=
        (Complex.ofRealCLM.contDiff.comp
          ((Real.contDiff_exp.comp (contDiff_const.mul (headCLM n).contDiff)).mul
            ((contDiff_radCutVal0 c).comp
              (Real.contDiff_exp.comp (headCLM n).contDiff)))).contDiffOn
      have hH_cd : ContDiffOn ℝ ∞ (F ∘ Φ) U₀ := hF_cd.comp hΦ_cd.contDiffOn hΦ_maps
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      have hleib : ‖iteratedFDeriv ℝ m (fun q ↦ aP q * (F ∘ Φ) q) p‖ ≤
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j aP p‖ * ‖iteratedFDeriv ℝ (m - j) (F ∘ Φ) p‖ := by
        rw [← iteratedFDerivWithin_of_isOpen m hU₀_open hpU]
        refine (norm_iteratedFDerivWithin_mul_le haP_cd hH_cd hU₀_open.uniqueDiffOn hpU
          (by exact_mod_cast le_top)).trans_eq ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [iteratedFDerivWithin_of_isOpen j hU₀_open hpU,
          iteratedFDerivWithin_of_isOpen (m - j) hU₀_open hpU]
      calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ m (fun q ↦ aP q * (F ∘ Φ) q) p‖
          ≤ ((1 + R₀) * (1 + |p 0|)) ^ k *
              ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
                ‖iteratedFDeriv ℝ j aP p‖ * ‖iteratedFDeriv ℝ (m - j) (F ∘ Φ) p‖ :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_p k) hleib (norm_nonneg _)
              (pow_nonneg (by positivity) k)
        _ = (1 + R₀) ^ k * ∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℝ) * ((1 + |p 0|) ^ k * ‖iteratedFDeriv ℝ j aP p‖) *
                ‖iteratedFDeriv ℝ (m - j) (F ∘ Φ) p‖ := by
            rw [mul_pow, mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ Ctot := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
              (pow_nonneg (by positivity) k)
            have h1 : (1 + |p 0|) ^ k * ‖iteratedFDeriv ℝ j aP p‖ ≤ C_a j := hC_a j p
            have h2 : ‖iteratedFDeriv ℝ (m - j) (F ∘ Φ) p‖ ≤ B_H (m - j) := hB_H (m - j) p hpU
            have h3 : (m.choose j : ℝ) * ((1 + |p 0|) ^ k * ‖iteratedFDeriv ℝ j aP p‖) ≤
                (m.choose j : ℝ) * C_a j :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
            exact mul_le_mul h3 h2 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC_a_nn j))
    · have hop : IsOpen {q : TauCeti.CoordinateSpace (n + 1) | tailCoord q ∉ K} :=
        (isCompact_closedChartCompact atlas.bdryCov i).isClosed.isOpen_compl.preimage
          (tailCLM n).continuous
      have hev : bCollarLocFun atlas i ℓ u =ᶠ[𝓝 p] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hop.mem_nhds hpK] with q hq
        exact bCollarLocFun_eq_zero_of_tail_notMem atlas i ℓ u hq
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_const_zero, norm_zero, mul_zero]
      refine mul_nonneg (pow_nonneg (by positivity) k) (Finset.sum_nonneg fun j _ ↦ ?_)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC_a_nn j)) (hB_H_nn (m - j))
  · have hgt : Real.log (c.eps / 5) < p 0 := by
      have hge : Real.log (c.eps / 4) ≤ p 0 := le_of_not_gt hpU
      have hlt : Real.log (c.eps / 5) < Real.log (c.eps / 4) :=
        Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])
      linarith
    have hev : bCollarLocFun atlas i ℓ u =ᶠ[𝓝 p] fun _ ↦ (0 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const (headCLM n).continuous).mem_nhds hgt] with q hq
      exact bCollarLocFun_eq_zero_of_ge atlas i ℓ u (le_of_lt hq)
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_const_zero, norm_zero, mul_zero]
    refine mul_nonneg (pow_nonneg (by positivity) k) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC_a_nn j)) (hB_H_nn (m - j))

/-- Exponentially weighted log-collar localization as a $\mathbb{C}$-linear map into Schwartz
space $\mathcal{S}(\mathbb{R}^{n+1}, \mathbb{C})$. -/
def bCollarLocSchwartz [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) (ℓ : ℝ) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) where
  toFun u := ⟨bCollarLocFun atlas i ℓ u, contDiff_bCollarLocFun hρ atlas i ℓ u,
    decay_bCollarLocFun hρ atlas i ℓ u⟩
  map_add' u₁ u₂ := by
    ext p
    change bCollarLocFun atlas i ℓ (u₁ + u₂) p =
      bCollarLocFun atlas i ℓ u₁ p + bCollarLocFun atlas i ℓ u₂ p
    by_cases ho : p ∈ collarLogOpen c atlas i
    · rw [bCollarLocFun_apply_of_mem atlas i ℓ _ ho, bCollarLocFun_apply_of_mem atlas i ℓ _ ho,
        bCollarLocFun_apply_of_mem atlas i ℓ _ ho]
      simp only [Submodule.coe_add, ContMDiffMap.coe_add, Pi.add_apply]
      ring
    · simp [bCollarLocFun_apply_of_notMem atlas i ℓ _ ho]
  map_smul' k u := by
    ext p
    rw [RingHom.id_apply, smul_apply, smul_eq_mul]
    change bCollarLocFun atlas i ℓ (k • u) p = k * bCollarLocFun atlas i ℓ u p
    by_cases ho : p ∈ collarLogOpen c atlas i
    · rw [bCollarLocFun_apply_of_mem atlas i ℓ _ ho, bCollarLocFun_apply_of_mem atlas i ℓ _ ho]
      simp only [Submodule.coe_smul_of_tower, ContMDiffMap.complex_smul_apply]
      ring
    · simp [bCollarLocFun_apply_of_notMem atlas i ℓ _ ho]

lemma bCollarLocSchwartz_apply [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) (ℓ : ℝ)
    (u : vanishingToInfiniteOrder ρ) (p : TauCeti.CoordinateSpace (n + 1)) :
    bCollarLocSchwartz hρ atlas i ℓ u p = bCollarLocFun atlas i ℓ u p := rfl

lemma contMDiff_bCollarReconFunVal {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ) {w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)}
    (hw : HasCompactSupport w) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞ (bCollarReconFunVal atlas i ℓ w) := by
  obtain ⟨R, hR⟩ := hw.isCompact.isBounded.subset_closedBall 0
  have hwR : ∀ p, R < ‖p‖ → w p = 0 := fun p hp ↦ by
    by_contra hne
    have hmem := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  intro x
  by_cases hx : x ∈ collarChartSource atlas i
  · have hopen := isOpen_collarChartSource atlas i
    have hcoord := contMDiffOn_collarLogCoord atlas i
    have hmaps : MapsTo (collarLogCoord atlas i) (collarChartSource atlas i)
        (collarLogOpen c atlas i) := fun _ hy ↦ collarLogCoord_mem_collarLogOpen atlas i hy
    have hexp_md : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
        (fun y ↦ Real.exp (ℓ * (collarLogCoord atlas i y) 0)) (collarChartSource atlas i) :=
      (Real.contDiff_exp.comp (contDiff_const.mul (headCLM n).contDiff)).contMDiff.comp_contMDiffOn
        hcoord
    have hy_md : ContMDiffOn (𝓡∂ (n + 1)) (𝓡 n) ∞
        (fun y ↦ ei.symm (tailCoord (collarLogCoord atlas i y))) (collarChartSource atlas i) := by
      have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
        simpa [extChartAt, ei] using
          contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
      exact hsymm.comp ((tailCLM n).contDiff.contMDiff.comp_contMDiffOn hcoord)
        fun _ hy ↦ (hmaps hy).2
    have hcut_md : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
        (fun y ↦ atlas.bdryCov.cutoff i (ei.symm (tailCoord (collarLogCoord atlas i y))))
        (collarChartSource atlas i) :=
      (atlas.bdryCov.cutoff i).contMDiff.comp_contMDiffOn hy_md
    have hinv_md : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
        (fun y ↦ (√(closedChartDensity atlas.bdryCov i (tailCoord (collarLogCoord atlas i y))))⁻¹)
        (collarChartSource atlas i) :=
      (contDiffOn_inv_sqrt_closedChartDensity atlas.bdryCov i).contMDiffOn.comp
        ((tailCLM n).contDiff.contMDiff.comp_contMDiffOn hcoord) fun _ hy ↦ (hmaps hy).2
    have hw_md : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞
        (fun y ↦ w (collarLogCoord atlas i y)) (collarChartSource atlas i) :=
      w.smooth'.contMDiff.comp_contMDiffOn hcoord
    have hprod : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞
        (fun y ↦ ((Real.exp (ℓ * (collarLogCoord atlas i y) 0) * radCut0 c y *
          atlas.bdryCov.cutoff i (ei.symm (tailCoord (collarLogCoord atlas i y))) *
          (√(closedChartDensity atlas.bdryCov i
            (tailCoord (collarLogCoord atlas i y))))⁻¹ : ℝ) : ℂ) *
          w (collarLogCoord atlas i y)) (collarChartSource atlas i) :=
      (Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn
        (((hexp_md.mul (radCut0 c).contMDiff.contMDiffOn).mul hcut_md).mul hinv_md)).mul hw_md
    refine (hprod.contMDiffAt (hopen.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact bCollarReconFunVal_apply_of_mem atlas i ℓ w hy
  · by_cases hpos : 0 < ρ x
    · by_cases hlt : ρ x < c.eps / 4
      · have hcol : x ∈ (c.collarOpens : Set X) := by
          rw [c.collarOpens_eq]; change ρ x < c.eps; linarith [c.eps_pos]
        have hnsrc : collarBdryProj c ⟨x, hcol⟩ ∉ ei.source := fun hs ↦ hx ⟨hpos, hcol, hs⟩
        have hnot_supp : collarBdryProj c ⟨x, hcol⟩ ∉
            tsupport (atlas.bdryCov.cutoff i : ↥((𝓡∂ (n + 1)).boundary X) → ℝ) := fun hm ↦
          hnsrc (atlas.bdryCov.tsupport_cutoff_subset i hm)
        let V : Set c.collarOpens := (collarBdryProj c) ⁻¹'
          (tsupport (atlas.bdryCov.cutoff i : ↥((𝓡∂ (n + 1)).boundary X) → ℝ))ᶜ
        have hV_open : IsOpen V :=
          (isClosed_tsupport _).isOpen_compl.preimage (contMDiff_collarBdryProj c).continuous
        have hU_open : IsOpen ((Subtype.val : c.collarOpens → X) '' V) :=
          c.collarOpens.isOpen.isOpenMap_subtype_val V hV_open
        refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [hU_open.mem_nhds ⟨⟨x, hcol⟩, hnot_supp, rfl⟩] with y hy
        rcases hy with ⟨⟨z, hz⟩, hzn, rfl⟩
        by_cases hys : z ∈ collarChartSource atlas i
        · rw [bCollarReconFunVal_apply_of_mem atlas i ℓ w hys]
          have htail : tailCoord (collarLogCoord atlas i z) = ei (collarBdryProj c ⟨z, hz⟩) := by
            rw [collarLogCoord_of_mem atlas i hz, tailCoord_consCoord]
          have hsymm : ei.symm (tailCoord (collarLogCoord atlas i z)) =
              collarBdryProj c ⟨z, hz⟩ := by
            rw [htail, ei.left_inv (by
              rcases hys with ⟨_, hz', hzs⟩
              have hsub : (⟨z, hz'⟩ : c.collarOpens) = ⟨z, hz⟩ := Subtype.ext rfl
              rwa [← hsub])]
          change ((Real.exp (ℓ * (collarLogCoord atlas i z) 0) * radCut0 c z *
            atlas.bdryCov.cutoff i (ei.symm (tailCoord (collarLogCoord atlas i z))) *
            (√(closedChartDensity atlas.bdryCov i
              (tailCoord (collarLogCoord atlas i z))))⁻¹ : ℝ) : ℂ) *
            w (collarLogCoord atlas i z) = 0
          rw [hsymm, image_eq_zero_of_notMem_tsupport hzn]
          simp
        · exact bCollarReconFunVal_apply_of_notMem atlas i ℓ w hys
      · have hgt : c.eps / 5 < ρ x := by linarith [c.eps_pos, le_of_not_gt hlt]
        refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const ρ.contMDiff.continuous).mem_nhds hgt] with y hy
        by_cases hys : y ∈ collarChartSource atlas i
        · rw [bCollarReconFunVal_apply_of_mem atlas i ℓ w hys, radCut0_apply,
            radCutVal0_eq_zero_of_le c (le_of_lt hy)]
          simp
        · exact bCollarReconFunVal_apply_of_notMem atlas i ℓ w hys
    · have hlt : ρ x < Real.exp (-max R 0 - 1) :=
        lt_of_le_of_lt (le_of_not_gt hpos) (Real.exp_pos _)
      refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt ρ.contMDiff.continuous continuous_const).mem_nhds hlt] with y hy
      exact bCollarReconFunVal_eq_zero_of_rho_le atlas i ℓ hwR hy

/-- Smooth log-collar reconstruction into `vanishingToInfiniteOrder ρ` for compactly supported
Schwartz functions `w`. -/
def bCollarReconSmooth {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (ℓ : ℝ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (hw : HasCompactSupport w) :
    vanishingToInfiniteOrder ρ :=
  let f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨bCollarReconFunVal atlas i ℓ w, contMDiff_bCollarReconFunVal atlas i ℓ hw⟩
  ⟨f, mem_vanishingToInfiniteOrder_of_tsupport_subset_pos f <| by
    obtain ⟨R, hR⟩ := hw.isCompact.isBounded.subset_closedBall 0
    have hwR : ∀ p, R < ‖p‖ → w p = 0 := fun p hp ↦ by
      by_contra hne
      have hmem := hR (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      linarith
    refine (closure_minimal (fun x hx ↦ ?_)
      (isClosed_le continuous_const ρ.contMDiff.continuous)).trans
      fun x hx ↦ lt_of_lt_of_le (Real.exp_pos (-max R 0 - 1)) hx
    by_contra hlt
    exact hx (bCollarReconFunVal_eq_zero_of_rho_le atlas i ℓ hwR (lt_of_not_ge hlt))⟩

lemma bCollarReconSmooth_apply {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
    (hw : HasCompactSupport w) (x : X) :
    (bCollarReconSmooth atlas i ℓ w hw).1 x = bCollarReconFunVal atlas i ℓ w x := rfl

end CollarCharts

end Microlocal
