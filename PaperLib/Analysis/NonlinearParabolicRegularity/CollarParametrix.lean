module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParametrixPieces
import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceGreen
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Boundary Collar Parabolic Neumann Parametrix Pieces

Constructs the boundary collar half-space parametrix pieces `bdyPiece{Cyl,Dt,Tm,Sp}`,
their principal and lower-order commutator defects, the exact collar piece PDE,
the uniform finite-overlap `O(ε)` principal defect bound, and the `O(λ^{-1/2} + λ⁻¹)`
lower-order defect bounds.
-/

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open PaperLib.PDE
open PaperLib.Analysis.NonlinearParabolicRegularity (NormalCollarChart NormalCollarBounds)
open scoped ContDiff ENNReal RealInnerProductSpace Distributions

namespace TauCeti.PDE

public section

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Boundary Collar Parametrix Pieces -/

section BoundaryPieces

private lemma clm_comp_comp_apply {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Z →L[ℝ] W) (M : Y →L[ℝ] Z) (K : X →L[ℝ] Y) (x : X) :
    (L.comp (M.comp K)) x = L (M (K x)) := rfl

private lemma clm_add_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L₁ L₂ : X →L[ℝ] Y) (x : X) :
    (L₁ + L₂) x = L₁ x + L₂ x := rfl

private def bdyChartRHSL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T) :=
  let hB := exists_bound_of_hasCompactSupport_continuous (A.hχBdy_smooth j).continuous
    (A.hχBdy_cpt j)
  chartPullbackCylL (A.chart j) (A.chartBounds j) T p hB.choose_spec.1
    (A.hχBdy_smooth j).continuous.aestronglyMeasurable (ae_of_all _ hB.choose_spec.2)

private lemma bdyChartRHSL_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bdyChartRHSL A T p j f =
      let hB := exists_bound_of_hasCompactSupport_continuous (A.hχBdy_smooth j).continuous
        (A.hχBdy_cpt j)
      chartPullbackCylL (A.chart j) (A.chartBounds j) T p hB.choose_spec.1
        (A.hχBdy_smooth j).continuous.aestronglyMeasurable (ae_of_all _ hB.choose_spec.2) f := rfl

private def bdyPieceWeightCylL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    Lp ℝ p (parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T) :=
  smulBddLpL (parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T) p zero_le_one
    ((measurable_gridPartWeight cfg j m).comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun z => by
      change ‖gridPartWeight cfg j m z.1‖ ≤ 1
      rw [Real.norm_of_nonneg (gridPartWeight_nonneg cfg j m z.1)]
      exact gridPartWeight_le_one cfg j hm z.1)

private lemma coeFn_bdyPieceWeightCylL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (g : Lp ℝ p (parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T)) :
    (bdyPieceWeightCylL cfg T p j hm g : Euc N × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T]
        fun z => gridPartWeight cfg j m z.1 * g z := by
  filter_upwards [coeFn_smulBddLpL
    (parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T) p zero_le_one
    ((measurable_gridPartWeight cfg j m).comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun z => by
      change ‖gridPartWeight cfg j m z.1‖ ≤ 1
      rw [Real.norm_of_nonneg (gridPartWeight_nonneg cfg j m z.1)]
      exact gridPartWeight_le_one cfg j hm z.1) g] with z hz
  exact hz

private def bdyPieceRHSL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T) :=
  (bdyPieceWeightCylL cfg T p j hm).comp (bdyChartRHSL A T p j)

private lemma norm_bdyPieceRHSL_le {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    ‖bdyPieceRHSL cfg T p j hm f‖ ≤ ‖bdyChartRHSL A T p j f‖ := by
  have h1 := norm_smulBddLpL_le
    (parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T) p zero_le_one
    ((measurable_gridPartWeight cfg j m).comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun z => by
      change ‖gridPartWeight cfg j m z.1‖ ≤ 1
      rw [Real.norm_of_nonneg (gridPartWeight_nonneg cfg j m z.1)]
      exact gridPartWeight_le_one cfg j hm z.1)
    (bdyChartRHSL A T p j f)
  rwa [one_mul] at h1

/-- Boundary collar parametrix cylinder piece `L^p(Q_T) →L L^p(Q_T)`. -/
def bdyPieceCyl {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure Ω.1 T) :=
  (chartPushforwardCylL (A.chart j) (A.chartBounds j) T p (contDiff_gridEta δ m)
      (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)).comp
    ((halfSpaceResolventCyl hN (fderivPsiEquivAux (A.chart j) (cfg.hcenter j m hm))
        T lam p hpt).comp (bdyPieceRHSL cfg T p j hm))

/-- Boundary collar parametrix time-derivative piece `L^p(Q_T) →L L^p(Q_T)`. -/
def bdyPieceDt {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure Ω.1 T) :=
  (chartPushforwardCylL (A.chart j) (A.chartBounds j) T p (contDiff_gridEta δ m)
      (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)).comp
    ((halfSpaceResolventDt hN (fderivPsiEquivAux (A.chart j) (cfg.hcenter j m hm))
        T lam hlam p hpt).comp (bdyPieceRHSL cfg T p j hm))

/-- Boundary collar parametrix Bochner-`W^{1,p}` time trajectory piece. -/
def bdyPieceTm {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      BochnerW1p T p (Lp ℝ p (volume.restrict Ω.1)) :=
  (bochnerW1pMapL T p (chartPushforwardSpaceL (A.chart j) (A.chartBounds j) p (contDiff_gridEta δ m)
      (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm))).comp
    ((halfSpaceResolventTm hN (fderivPsiEquivAux (A.chart j) (cfg.hcenter j m hm))
        T lam hlam p hpt).comp (bdyPieceRHSL cfg T p j hm))

/-- Boundary collar parametrix spatial `L^p(0, T; W^{2,p}(Ω))` piece. -/
def bdyPieceSp {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((chartPushforwardWkp2L (A.chart j) (A.chartBounds j) hpt (contDiff_gridEta δ m)
      (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))).comp
    ((halfSpaceResolventSp hN (fderivPsiEquivAux (A.chart j) (cfg.hcenter j m hm))
        T lam hlam p hpt).comp (bdyPieceRHSL cfg T p j hm))

/-- Main right-hand side contribution of a boundary collar parametrix piece. -/
def bdyPieceMainCyl {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure Ω.1 T) :=
  (chartPushforwardCylL (A.chart j) (A.chartBounds j) T p (contDiff_gridEta δ m)
      (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)).comp
    (bdyPieceRHSL cfg T p j hm)

theorem bochnerW1pValue_bdyPieceTm {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pValue (bdyPieceTm cfg T lam hlam p hpt.ne j hm f) =
      curryCylOpenL Ω T p (bdyPieceCyl cfg T lam p hpt.ne j hm f) := by
  let e := fderivPsiEquivAux (A.chart j) (cfg.hcenter j m hm)
  let fm := bdyPieceRHSL cfg T p j hm f
  let P_sp := chartPushforwardSpaceL (A.chart j) (A.chartBounds j) p (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
  let P_cyl := chartPushforwardCylL (A.chart j) (A.chartBounds j) T p (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
  have hval_hs : bochnerW1pValue (halfSpaceResolventTm hN e T lam hlam p hpt.ne fm) =
      curryCylOpenL (upperHalfSpaceOpen N hN) T p
        (halfSpaceResolventCyl hN e T lam p hpt.ne fm) :=
    eq_curryCylOpenL_of_ae_slice hpt.ne
      (bochnerW1pValue_halfSpaceResolventTm_ae hN e hlam hp1 hpt fm)
  have htm := clm_comp_comp_apply (bochnerW1pMapL T p P_sp)
    (halfSpaceResolventTm hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  have hcyl := clm_comp_comp_apply P_cyl
    (halfSpaceResolventCyl hN e T lam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  exact (congrArg bochnerW1pValue htm).trans
    ((bochnerW1pValue_bochnerW1pMapL P_sp _).trans
      ((congrArg (P_sp.compLpL p (volume.restrict (Ioo (0 : ℝ) T))) hval_hs).trans
        ((curryCylOpenL_chartPushforwardCylL (A.chart j) (A.chartBounds j) hpt.ne
          (contDiff_gridEta δ m) (hasCompactSupport_gridEta cfg.hδ m)
          (cfg.hsupp j m hm) _).trans
          (congrArg (curryCylOpenL Ω T p) hcyl).symm)))

theorem bochnerW1pDeriv_bdyPieceTm {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pDeriv (bdyPieceTm cfg T lam hlam p hpt.ne j hm f) =
      curryCylOpenL Ω T p (bdyPieceDt cfg T lam hlam p hpt.ne j hm f) := by
  let e := fderivPsiEquivAux (A.chart j) (cfg.hcenter j m hm)
  let fm := bdyPieceRHSL cfg T p j hm f
  let P_sp := chartPushforwardSpaceL (A.chart j) (A.chartBounds j) p (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
  let P_cyl := chartPushforwardCylL (A.chart j) (A.chartBounds j) T p (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
  have hder_hs : bochnerW1pDeriv (halfSpaceResolventTm hN e T lam hlam p hpt.ne fm) =
      curryCylOpenL (upperHalfSpaceOpen N hN) T p
        (halfSpaceResolventDt hN e T lam hlam p hpt.ne fm) :=
    eq_curryCylOpenL_of_ae_slice hpt.ne
      (bochnerW1pDeriv_halfSpaceResolventTm_ae hN e hlam hp1 hpt fm)
  have htm := clm_comp_comp_apply (bochnerW1pMapL T p P_sp)
    (halfSpaceResolventTm hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  have hdt := clm_comp_comp_apply P_cyl
    (halfSpaceResolventDt hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  exact (congrArg bochnerW1pDeriv htm).trans
    ((bochnerW1pDeriv_bochnerW1pMapL P_sp _).trans
      ((congrArg (P_sp.compLpL p (volume.restrict (Ioo (0 : ℝ) T))) hder_hs).trans
        ((curryCylOpenL_chartPushforwardCylL (A.chart j) (A.chartBounds j) hpt.ne
          (contDiff_gridEta δ m) (hasCompactSupport_gridEta cfg.hδ m)
          (cfg.hsupp j m hm) _).trans
          (congrArg (curryCylOpenL Ω T p) hdt).symm)))

theorem valueL_compLpL_bdyPieceSp {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    (wkp2ValL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (bdyPieceSp cfg T lam hlam p hpt.ne j hm f) =
      curryCylOpenL Ω T p (bdyPieceCyl cfg T lam p hpt.ne j hm f) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let H := upperHalfSpaceOpen N hN
  let e := fderivPsiEquivAux (A.chart j) (cfg.hcenter j m hm)
  let fm := bdyPieceRHSL cfg T p j hm f
  let uSp := halfSpaceResolventSp hN e T lam hlam p hpt.ne fm
  let P_w := chartPushforwardWkp2L (A.chart j) (A.chartBounds j) hpt.ne (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
  let P_sp := chartPushforwardSpaceL (A.chart j) (A.chartBounds j) p (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
  let P_cyl := chartPushforwardCylL (A.chart j) (A.chartBounds j) T p (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
  have hsp : bdyPieceSp cfg T lam hlam p hpt.ne j hm f = P_w.compLpL p ν uSp :=
    clm_comp_comp_apply (P_w.compLpL p ν)
      (halfSpaceResolventSp hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  have hcyl : bdyPieceCyl cfg T lam p hpt.ne j hm f =
      P_cyl (halfSpaceResolventCyl hN e T lam p hpt.ne fm) :=
    clm_comp_comp_apply P_cyl
      (halfSpaceResolventCyl hN e T lam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  have hcomm : (wkp2ValL Ω p).compLpL p ν (P_w.compLpL p ν uSp) =
      P_sp.compLpL p ν ((wkp2ValL H p).compLpL p ν uSp) := by
    refine Lp.ext ?_
    filter_upwards [(wkp2ValL Ω p).coeFn_compLpL (P_w.compLpL p ν uSp), P_w.coeFn_compLpL uSp,
      P_sp.coeFn_compLpL ((wkp2ValL H p).compLpL p ν uSp), (wkp2ValL H p).coeFn_compLpL uSp] with
      t h1 h2 h3 h4
    exact h1.trans ((congrArg (wkp2ValL Ω p) h2).trans
      ((valueL_comp_chartPushforwardWkp2L (A.chart j) (A.chartBounds j) hpt.ne
        (contDiff_gridEta δ m) (hasCompactSupport_gridEta cfg.hδ m)
        (cfg.hsupp j m hm) (uSp t)).trans
        ((congrArg P_sp h4.symm).trans h3.symm)))
  have hval_hs : (wkp2ValL H p).compLpL p ν uSp =
      curryCylOpenL H T p (halfSpaceResolventCyl hN e T lam p hpt.ne fm) := by
    refine eq_curryCylOpenL_of_ae_slice hpt.ne ?_
    filter_upwards [(wkp2ValL H p).coeFn_compLpL uSp,
      value_halfSpaceResolventSp_ae hN e hlam hp1 hpt fm] with t ht1 ht2
    have h' : (((wkp2ValL H p).compLpL p ν uSp t : Lp ℝ p (volume.restrict H.1)) : Euc N → ℝ) =
        (TauCeti.Wkp.value 2 (uSp t) : Euc N → ℝ) :=
      congrArg (fun x : Lp ℝ p (volume.restrict H.1) => (x : Euc N → ℝ))
        (ht1.trans (wkp2ValL_apply (uSp t)))
    exact (Filter.EventuallyEq.of_eq h').trans ht2
  have hpush : P_sp.compLpL p ν
      (curryCylOpenL H T p (halfSpaceResolventCyl hN e T lam p hpt.ne fm)) =
      curryCylOpenL Ω T p (P_cyl (halfSpaceResolventCyl hN e T lam p hpt.ne fm)) :=
    curryCylOpenL_chartPushforwardCylL (A.chart j) (A.chartBounds j) hpt.ne
      (contDiff_gridEta δ m) (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
      (halfSpaceResolventCyl hN e T lam p hpt.ne fm)
  exact (congrArg ((wkp2ValL Ω p).compLpL p ν) hsp).trans
    (hcomm.trans ((congrArg (P_sp.compLpL p ν) hval_hs).trans
      (hpush.trans (congrArg (curryCylOpenL Ω T p) hcyl.symm))))

theorem bochnerW1pHasTraceZero_bdyPieceTm {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hpt : p < ⊤) (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pHasTraceZero (bdyPieceTm cfg T lam hlam p hpt.ne j hm f) 0 := by
  let P_sp := chartPushforwardSpaceL (A.chart j) (A.chartBounds j) p (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
  let e := fderivPsiEquivAux (A.chart j) (cfg.hcenter j m hm)
  let fm := bdyPieceRHSL cfg T p j hm f
  let U := bochnerW1pMapL T p P_sp (halfSpaceResolventTm hN e T lam hlam p hpt.ne fm)
  have htm : bdyPieceTm cfg T lam hlam p hpt.ne j hm f = U :=
    clm_comp_comp_apply (bochnerW1pMapL T p P_sp)
      (halfSpaceResolventTm hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  have h0 : bochnerW1pHasTraceZero U (P_sp 0) :=
    bochnerW1pHasTraceZero_bochnerW1pMapL P_sp
      (bochnerW1pHasTraceZero_halfSpaceResolventTm hN e hT hlam hp1 hpt fm)
  have h0' : bochnerW1pHasTraceZero U 0 :=
    Eq.subst (motive := fun x => bochnerW1pHasTraceZero U x) (map_zero P_sp) h0
  exact Eq.subst (motive := fun V => bochnerW1pHasTraceZero V 0) htm.symm h0'

theorem isNeumannCompatibleW2p_bdyPieceSp {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω.1) {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      IsNeumannCompatibleW2p Ω p (bdyPieceSp cfg T lam hlam p hpt.ne j hm f t) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let C := A.chart j
  let CB := A.chartBounds j
  let e := fderivPsiEquivAux C (cfg.hcenter j m hm)
  let fm := bdyPieceRHSL cfg T p j hm f
  let uSp := halfSpaceResolventSp hN e T lam hlam p hpt.ne fm
  let P_w := chartPushforwardWkp2L C CB hpt.ne (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
  have hsp : bdyPieceSp cfg T lam hlam p hpt.ne j hm f = P_w.compLpL p ν uSp :=
    clm_comp_comp_apply (P_w.compLpL p ν)
      (halfSpaceResolventSp hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  refine Eq.subst (motive := fun U : Lp (TauCeti.Wkp volume Ω p 2) p ν =>
      ∀ᵐ t ∂ν, IsNeumannCompatibleW2p Ω p (U t)) hsp.symm ?_
  by_cases hm0 : m ⟨0, hN⟩ = 0
  · have hyc0 : gridCenter δ m ⟨0, hN⟩ = 0 := by
      rw [gridCenter_apply, hm0, Int.cast_zero, mul_zero]
    have he_eq : ((e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint) =
        C.metricOp (gridCenter δ m) := fderivPsiEquivAux_comp_adjoint C (cfg.hcenter j m hm)
    have hcomm : (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap ∘L
          ((e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint) =
        ((e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint) ∘L
          (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap := by
      rw [he_eq]; exact C.metricOp_comm_reflect0 (cfg.hcenter j m hm) hyc0 _ (reflect0_apply hN)
    filter_upwards [P_w.coeFn_compLpL uSp,
      halfSpaceResolventSp_conormal_green_ibp hN e hcomm hlam hp1 hpt fm] with t ht hgreen
    refine Eq.subst (motive := fun w => IsNeumannCompatibleW2p Ω p w) ht.symm ?_
    refine isNeumannCompatibleW2p_chart_pushforward hΩ C CB hpt.ne (cfg.hcenter j m hm) hyc0 ?_
      (contDiff_gridEta δ m) (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
      (fun y _ hy0 => fderiv_gridEta_e0_eq_zero hN cfg.hδ m hy0)
    intro ψ
    simpa only [he_eq] using hgreen ψ
  · have hm1 : 1 ≤ m ⟨0, hN⟩ := by
      have hge := cfg.hnonneg j m hm; omega
    let K : Set (Euc N) := C.Φ '' tsupport (gridEta δ m)
    have hK_cpt : IsCompact K :=
      (hasCompactSupport_gridEta cfg.hδ m).isCompact.image_of_continuousOn
        (C.hΦ_smooth.continuousOn.mono (cfg.hsupp j m hm))
    have hK_sub : K ⊆ Ω.1 := by
      rintro x ⟨y, hy, rfl⟩
      exact (C.hmem y (cfg.hsupp j m hm hy)).2
        (lt_of_lt_of_le (by have hδ := cfg.hδ; positivity)
          (pos_of_mem_tsupport_gridEta_of_pos hN cfg.hδ hm1 hy))
    filter_upwards [P_w.coeFn_compLpL uSp] with t ht
    refine Eq.subst (motive := fun w => IsNeumannCompatibleW2p Ω p w) ht.symm ?_
    refine isNeumannCompatibleW2p_interior hΩ hK_cpt hK_sub ?_
    filter_upwards [value_chartPushforwardWkp2L_ae C CB hpt.ne (contDiff_gridEta δ m)
      (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm) (uSp t)] with x hx hxK
    rw [hx]
    by_cases hxUΩ : x ∈ (C.U ⊓ Ω : Opens (Euc N)).1
    · rw [Set.indicator_of_mem hxUΩ]
      have hnot : C.Ψ x ∉ tsupport (gridEta δ m) := fun hmem =>
        hxK ⟨C.Ψ x, hmem, C.hright hxUΩ.1⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    · rw [Set.indicator_of_notMem hxUΩ]

end BoundaryPieces

/-! ### Section 2: Boundary Commutator Operators and Exact Piece PDE -/

section BoundaryCommutator

private def traceCompCLM {N : ℕ} (D : Euc N →L[ℝ] Euc N) : (Euc N →L[ℝ] Euc N) →L[ℝ] ℝ :=
  (TauCeti.traceCLM ℝ (Euc N)).comp (ContinuousLinearMap.compL ℝ (Euc N) (Euc N) (Euc N) D)

private lemma traceCompCLM_apply {N : ℕ} (D L : Euc N →L[ℝ] Euc N) :
    traceCompCLM D L = LinearMap.trace ℝ (Euc N) (D ∘L L) := by
  simp only [traceCompCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    TauCeti.traceCLM_apply]

private lemma continuous_traceCompCLM {N : ℕ} :
    Continuous (traceCompCLM (N := N)) :=
  ((ContinuousLinearMap.compL ℝ (Euc N →L[ℝ] Euc N) (Euc N →L[ℝ] Euc N) ℝ
      (TauCeti.traceCLM ℝ (Euc N))).comp
    (ContinuousLinearMap.compL ℝ (Euc N) (Euc N) (Euc N))).continuous

private lemma norm_trace_comp_le {N : ℕ} (D L : Euc N →L[ℝ] Euc N) :
    ‖LinearMap.trace ℝ (Euc N) (D ∘L L)‖ ≤ (N : ℝ) * ‖D‖ * ‖L‖ := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  rw [LinearMap.trace_eq_sum_inner _ e]
  calc ‖∑ i : Fin N, ⟪e i, (D ∘L L) (e i)⟫_ℝ‖
      ≤ ∑ i : Fin N, ‖⟪e i, (D ∘L L) (e i)⟫_ℝ‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖D‖ * ‖L‖ := Finset.sum_le_sum fun i _ => by
        have h1 := norm_inner_le_norm (𝕜 := ℝ) (e i) ((D ∘L L) (e i))
        have hei : ‖e i‖ = 1 := e.orthonormal.1 i
        have h2 : ‖(D ∘L L) (e i)‖ ≤ ‖D‖ * ‖L‖ := by
          calc ‖(D ∘L L) (e i)‖ ≤ ‖D ∘L L‖ * ‖e i‖ := (D ∘L L).le_opNorm (e i)
            _ = ‖D ∘L L‖ := by rw [hei, mul_one]
            _ ≤ ‖D‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le D L
        rw [hei, one_mul] at h1
        exact h1.trans h2
    _ = (N : ℝ) * ‖D‖ * ‖L‖ := by simp [mul_assoc]

private lemma norm_traceCompCLM_le {N : ℕ} (D : Euc N →L[ℝ] Euc N) :
    ‖traceCompCLM D‖ ≤ (N : ℝ) * ‖D‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg N) (norm_nonneg D))
    fun L => by rw [traceCompCLM_apply]; exact norm_trace_comp_le D L

private def chartApplyCLMSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : Euc N → (F →L[ℝ] ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hgm : AEStronglyMeasurable g (volume.restrict (C.U ⊓ Ω : Opens (Euc N)).1))
    (hgb : ∀ᵐ x ∂volume.restrict (C.U ⊓ Ω : Opens (Euc N)).1, ‖g x‖ ≤ B) :
    Lp F p (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N))) →L[ℝ]
      Lp ℝ p (volume.restrict Ω.1) :=
  (applyBddCLMSpaceL (C.U ⊓ Ω) Ω p hB hgm hgb).comp
    ((compCovSpaceL (normalCollar_cov_domain_to_halfSpace CB) p).comp
      (restrictVecSpaceL (inf_le_right : C.W ⊓ upperHalfSpaceOpen N hN ≤ _) p))

private lemma coeFn_chartApplyCLMSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : Euc N → (F →L[ℝ] ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hgm : AEStronglyMeasurable g (volume.restrict (C.U ⊓ Ω : Opens (Euc N)).1))
    (hgb : ∀ᵐ x ∂volume.restrict (C.U ⊓ Ω : Opens (Euc N)).1, ‖g x‖ ≤ B)
    (u : Lp F p (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N)))) :
    (chartApplyCLMSpaceL C CB p hB hgm hgb u : Euc N → ℝ)
      =ᵐ[volume.restrict Ω.1]
        (C.U ⊓ Ω : Opens (Euc N)).1.indicator fun x => g x (u (C.Ψ x)) := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  have h1 := coeFn_applyBddCLMSpaceL UΩ Ω p hB hgm hgb
    (compCovSpaceL (normalCollar_cov_domain_to_halfSpace CB) p
      (restrictVecSpaceL (inf_le_right : WH ≤ _) p u))
  have h2 := ae_restrict_of_ae (s := Ω.1) ((ae_restrict_iff' UΩ.isOpen.measurableSet).1
    (coeFn_compCovSpaceL (normalCollar_cov_domain_to_halfSpace CB) p
      (restrictVecSpaceL (inf_le_right : WH ≤ _) p u)))
  have h3 := ae_restrict_of_ae (s := Ω.1) ((ae_restrict_iff' UΩ.isOpen.measurableSet).1
    ((normalCollar_cov_domain_to_halfSpace CB).ae_comp
      (coeFn_restrictVecSpaceL (inf_le_right : WH ≤ _) p u)))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change ((applyBddCLMSpaceL UΩ Ω p hB hgm hgb)
    ((compCovSpaceL (normalCollar_cov_domain_to_halfSpace CB) p)
      ((restrictVecSpaceL (inf_le_right : WH ≤ _) p) u)) : Euc N → ℝ) x = _
  rw [hx1]
  by_cases hx : x ∈ UΩ.1
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hx2 hx, hx3 hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

private lemma opNorm_chartApplyCLMSpaceL_le {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (hcL : CB.cLower = 1 / 2)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : Euc N → (F →L[ℝ] ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hgm : AEStronglyMeasurable g (volume.restrict (C.U ⊓ Ω : Opens (Euc N)).1))
    (hgb : ∀ᵐ x ∂volume.restrict (C.U ⊓ Ω : Opens (Euc N)).1, ‖g x‖ ≤ B) :
    ‖chartApplyCLMSpaceL C CB p hB hgm hgb‖ ≤
      B * (((ENNReal.ofReal (1 / 2 : ℝ))⁻¹) ^ (1 / p).toReal).toReal := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  let K : ℝ := (((ENNReal.ofReal (1 / 2 : ℝ))⁻¹) ^ (1 / p).toReal).toReal
  have h1 := opNorm_applyBddCLMSpaceL_le UΩ Ω p hB hgm hgb
  have h2 : ‖compCovSpaceL (normalCollar_cov_domain_to_halfSpace CB) p (E := F)‖ ≤ K := by
    have h2' := opNorm_compCovSpaceL_le (normalCollar_cov_domain_to_halfSpace CB) p (E := F)
    simpa only [hcL] using h2'
  have h3 := opNorm_restrictVecSpaceL_le (inf_le_right : WH ≤ _) p (E := F)
  calc ‖chartApplyCLMSpaceL C CB p hB hgm hgb‖
      ≤ ‖applyBddCLMSpaceL UΩ Ω p hB hgm hgb‖ *
          ‖(compCovSpaceL (normalCollar_cov_domain_to_halfSpace CB) p (E := F)).comp
            (restrictVecSpaceL (inf_le_right : WH ≤ _) p)‖ := opNorm_comp_le _ _
    _ ≤ ‖applyBddCLMSpaceL UΩ Ω p hB hgm hgb‖ *
          (‖compCovSpaceL (normalCollar_cov_domain_to_halfSpace CB) p (E := F)‖ *
            ‖restrictVecSpaceL (inf_le_right : WH ≤ _) p (E := F)‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ B * (K * 1) :=
        mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) ENNReal.toReal_nonneg)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB
    _ = B * K := by rw [mul_one]

private lemma contDiff_gradient_of_contDiff {N : ℕ} {ψ : Euc N → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (gradient ψ) :=
  ((InnerProductSpace.toDual ℝ (Euc N)).symm.contDiff).comp (hψ.fderiv_right (by simp))

private def bdyPiecePrinField {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (_cfg : CollarGridConfig A δ ε)
    (j : Fin A.nBdy) (m : Fin N → ℤ) (x : Euc N) : (Euc N →L[ℝ] Euc N) →L[ℝ] ℝ :=
  gridEta δ m ((A.chart j).Ψ x) •
    traceCompCLM ((A.chart j).metricOp ((A.chart j).Ψ x) -
      (A.chart j).metricOp (gridCenter δ m))

private lemma aestronglyMeasurable_bdyPiecePrinField {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (j : Fin A.nBdy) (m : Fin N → ℤ) :
    AEStronglyMeasurable (bdyPiecePrinField cfg j m)
      (volume.restrict ((A.chart j).U ⊓ Ω : Opens (Euc N)).1) := by
  let C := A.chart j
  have hΨ : ContinuousOn C.Ψ (C.U ⊓ Ω : Opens (Euc N)).1 :=
    C.hΨ_smooth.continuousOn.mono Set.inter_subset_left
  have hmaps : MapsTo C.Ψ (C.U ⊓ Ω : Opens (Euc N)).1 C.W.1 :=
    fun x hx => C.hmaps_Ψ hx.1
  have hcont : ContinuousOn (bdyPiecePrinField cfg j m) (C.U ⊓ Ω : Opens (Euc N)).1 :=
    ((contDiff_gridEta δ m).continuous.comp_continuousOn hΨ).smul
      (continuous_traceCompCLM.comp_continuousOn
        ((C.contDiffOn_metricOp.continuousOn.comp hΨ hmaps).sub continuousOn_const))
  exact hcont.aestronglyMeasurable (C.U ⊓ Ω).isOpen.measurableSet

private lemma norm_bdyPiecePrinField_le {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) (x : Euc N) :
    ‖bdyPiecePrinField cfg j m x‖ ≤ (N : ℝ) * ε := by
  dsimp only [bdyPiecePrinField]
  by_cases hmem : (A.chart j).Ψ x ∈ tsupport (gridEta δ m)
  · have hη1 : ‖gridEta δ m ((A.chart j).Ψ x)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (gridEta_nonneg δ m _)]
      exact gridEta_le_one δ m _
    have hosc := cfg.hosc j m hm ((A.chart j).Ψ x) hmem
    calc ‖gridEta δ m ((A.chart j).Ψ x) •
            traceCompCLM ((A.chart j).metricOp ((A.chart j).Ψ x) -
              (A.chart j).metricOp (gridCenter δ m))‖
        = ‖gridEta δ m ((A.chart j).Ψ x)‖ *
            ‖traceCompCLM ((A.chart j).metricOp ((A.chart j).Ψ x) -
              (A.chart j).metricOp (gridCenter δ m))‖ := norm_smul _ _
      _ ≤ 1 * ((N : ℝ) * ε) :=
          mul_le_mul hη1
            ((norm_traceCompCLM_le _).trans
              (mul_le_mul_of_nonneg_left hosc (Nat.cast_nonneg N)))
            (norm_nonneg _) zero_le_one
      _ = (N : ℝ) * ε := one_mul _
  · rw [image_eq_zero_of_notMem_tsupport hmem, zero_smul, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg N) cfg.hε.le

private def bdyPiecePrinSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    Lp (Euc N →L[ℝ] Euc N) p (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N))) →L[ℝ]
      Lp ℝ p (volume.restrict Ω.1) :=
  chartApplyCLMSpaceL (A.chart j) (A.chartBounds j) p
    (mul_nonneg (Nat.cast_nonneg N) cfg.hε.le)
    (aestronglyMeasurable_bdyPiecePrinField cfg j m)
    (ae_of_all _ fun x => norm_bdyPiecePrinField_le cfg j hm x)

private lemma coeFn_bdyPiecePrinSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (u : Lp (Euc N →L[ℝ] Euc N) p (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N)))) :
    (bdyPiecePrinSpaceL cfg p j hm u : Euc N → ℝ)
      =ᵐ[volume.restrict Ω.1]
        ((A.chart j).U ⊓ Ω : Opens (Euc N)).1.indicator fun x =>
          gridEta δ m ((A.chart j).Ψ x) *
            LinearMap.trace ℝ (Euc N)
              (((A.chart j).metricOp ((A.chart j).Ψ x) -
                (A.chart j).metricOp (gridCenter δ m)) ∘L u ((A.chart j).Ψ x)) := by
  filter_upwards [coeFn_chartApplyCLMSpaceL (A.chart j) (A.chartBounds j) p
    (mul_nonneg (Nat.cast_nonneg N) cfg.hε.le)
    (aestronglyMeasurable_bdyPiecePrinField cfg j m)
    (ae_of_all _ fun x => norm_bdyPiecePrinField_le cfg j hm x) u] with x hx
  dsimp only [bdyPiecePrinSpaceL]
  rw [hx]
  by_cases hmem : x ∈ ((A.chart j).U ⊓ Ω : Opens (Euc N)).1
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    simp only [bdyPiecePrinField, smul_apply, traceCompCLM_apply, smul_eq_mul]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]

private lemma opNorm_bdyPiecePrinSpaceL_le {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    ‖bdyPiecePrinSpaceL cfg p j hm‖ ≤
      ((N : ℝ) * ε) * (((ENNReal.ofReal (1 / 2 : ℝ))⁻¹) ^ (1 / p).toReal).toReal :=
  opNorm_chartApplyCLMSpaceL_le (A.chart j) (A.chartBounds j) (A.hchart_cLower j) p
    (mul_nonneg (Nat.cast_nonneg N) cfg.hε.le)
    (aestronglyMeasurable_bdyPiecePrinField cfg j m)
    (ae_of_all _ fun x => norm_bdyPiecePrinField_le cfg j hm x)

private def bdyPieceLowGradField {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (δ : ℝ) (j : Fin A.nBdy) (m : Fin N → ℤ) (x : Euc N) :
    Euc N →L[ℝ] ℝ :=
  innerSL ℝ ((2 : ℝ) • (A.chart j).metricOp ((A.chart j).Ψ x)
      (gradient (gridEta δ m) ((A.chart j).Ψ x)) +
    gridEta δ m ((A.chart j).Ψ x) • Laplacian.laplacian (A.chart j).Ψ x)

private lemma aestronglyMeasurable_bdyPieceLowGradField {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (δ : ℝ) (j : Fin A.nBdy) (m : Fin N → ℤ) :
    AEStronglyMeasurable (bdyPieceLowGradField A δ j m)
      (volume.restrict ((A.chart j).U ⊓ Ω : Opens (Euc N)).1) := by
  let C := A.chart j
  have hΨ : ContinuousOn C.Ψ (C.U ⊓ Ω : Opens (Euc N)).1 :=
    C.hΨ_smooth.continuousOn.mono Set.inter_subset_left
  have hmaps : MapsTo C.Ψ (C.U ⊓ Ω : Opens (Euc N)).1 C.W.1 := fun x hx => C.hmaps_Ψ hx.1
  have hmet : ContinuousOn (fun x => C.metricOp (C.Ψ x)) (C.U ⊓ Ω : Opens (Euc N)).1 :=
    C.contDiffOn_metricOp.continuousOn.comp hΨ hmaps
  have hgrad : ContinuousOn (fun x => gradient (gridEta δ m) (C.Ψ x))
      (C.U ⊓ Ω : Opens (Euc N)).1 :=
    (contDiff_gradient_of_contDiff (contDiff_gridEta δ m)).continuous.comp_continuousOn hΨ
  have hlap : ContinuousOn (Laplacian.laplacian C.Ψ) (C.U ⊓ Ω : Opens (Euc N)).1 :=
    ((C.hΨ_smooth.of_le (by simp)).continuousOn_laplacian C.U.isOpen).mono Set.inter_subset_left
  have hvec : ContinuousOn (fun x => (2 : ℝ) • C.metricOp (C.Ψ x)
        (gradient (gridEta δ m) (C.Ψ x)) +
      gridEta δ m (C.Ψ x) • Laplacian.laplacian C.Ψ x) (C.U ⊓ Ω : Opens (Euc N)).1 :=
    ((hmet.clm_apply hgrad).const_smul (2 : ℝ)).add
      (((contDiff_gridEta δ m).continuous.comp_continuousOn hΨ).smul hlap)
  exact ((innerSL ℝ (E := Euc N)).continuous.comp_continuousOn hvec).aestronglyMeasurable
    (C.U ⊓ Ω).isOpen.measurableSet

private lemma exists_bound_bdyPieceLowGradField {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) {δ : ℝ} (hδ : 0 < δ) (j : Fin A.nBdy) (m : Fin N → ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ ((A.chart j).U ⊓ Ω : Opens (Euc N)).1,
      ‖bdyPieceLowGradField A δ j m x‖ ≤ B := by
  let C := A.chart j
  let CB := A.chartBounds j
  have hCL0 : 0 ≤ CB.L := by linarith [CB.hL]
  have hgc : HasCompactSupport (gradient (gridEta δ m)) :=
    HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_gridEta hδ m).isCompact
      ((subset_tsupport _).trans (lsu_tsupp_grad_subset _))
  obtain ⟨Bg, hBg0, hBg⟩ := exists_bound_of_hasCompactSupport_continuous
    (contDiff_gradient_of_contDiff (contDiff_gridEta δ m)).continuous hgc
  refine ⟨2 * CB.L ^ 2 * Bg + (N : ℝ) * CB.L, by positivity, fun x hx => ?_⟩
  let w : Euc N := (2 : ℝ) • C.metricOp (C.Ψ x) (gradient (gridEta δ m) (C.Ψ x)) +
    gridEta δ m (C.Ψ x) • Laplacian.laplacian C.Ψ x
  have hnorm_inner : ‖bdyPieceLowGradField A δ j m x‖ ≤ ‖w‖ := by
    change ‖innerSL ℝ w‖ ≤ ‖w‖
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun v => by
      simpa only [innerSL_apply_apply] using norm_inner_le_norm (𝕜 := ℝ) w v
  have h1 : ‖(2 : ℝ) • C.metricOp (C.Ψ x) (gradient (gridEta δ m) (C.Ψ x))‖ ≤
      2 * CB.L ^ 2 * Bg := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    have hm := norm_metricOp_le C CB (C.hmaps_Ψ hx.1)
    have ha := (C.metricOp (C.Ψ x)).le_opNorm (gradient (gridEta δ m) (C.Ψ x))
    have hmul : ‖C.metricOp (C.Ψ x)‖ * ‖gradient (gridEta δ m) (C.Ψ x)‖ ≤ CB.L ^ 2 * Bg :=
      mul_le_mul hm (hBg _) (norm_nonneg _) (sq_nonneg CB.L)
    linarith [ha.trans hmul]
  have h2 : ‖gridEta δ m (C.Ψ x) • Laplacian.laplacian C.Ψ x‖ ≤ (N : ℝ) * CB.L := by
    rw [norm_smul, Real.norm_of_nonneg (gridEta_nonneg δ m _)]
    have hη1 : gridEta δ m (C.Ψ x) ≤ 1 := gridEta_le_one δ m _
    have hlap := norm_laplacian_Psi_le C CB hx.1
    exact (mul_le_mul hη1 hlap (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact hnorm_inner.trans ((norm_add_le _ _).trans (add_le_add h1 h2))

private def bdyPieceLowGradSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) {δ : ℝ} (hδ : 0 < δ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : Fin A.nBdy) (m : Fin N → ℤ) :
    Lp (Euc N) p (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N))) →L[ℝ]
      Lp ℝ p (volume.restrict Ω.1) :=
  let hB := exists_bound_bdyPieceLowGradField A hδ j m
  chartApplyCLMSpaceL (A.chart j) (A.chartBounds j) p hB.choose_spec.1
    (aestronglyMeasurable_bdyPieceLowGradField A δ j m)
    ((ae_restrict_iff' ((A.chart j).U ⊓ Ω).isOpen.measurableSet).2
      (ae_of_all _ hB.choose_spec.2))

private lemma coeFn_bdyPieceLowGradSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) {δ : ℝ} (hδ : 0 < δ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : Fin A.nBdy) (m : Fin N → ℤ)
    (u : Lp (Euc N) p (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N)))) :
    (bdyPieceLowGradSpaceL A hδ p j m u : Euc N → ℝ)
      =ᵐ[volume.restrict Ω.1]
        ((A.chart j).U ⊓ Ω : Opens (Euc N)).1.indicator fun x =>
          2 * ⟪(A.chart j).metricOp ((A.chart j).Ψ x)
              (gradient (gridEta δ m) ((A.chart j).Ψ x)), u ((A.chart j).Ψ x)⟫_ℝ +
            gridEta δ m ((A.chart j).Ψ x) *
              ⟪u ((A.chart j).Ψ x), Laplacian.laplacian (A.chart j).Ψ x⟫_ℝ := by
  let hB := exists_bound_bdyPieceLowGradField A hδ j m
  filter_upwards [coeFn_chartApplyCLMSpaceL (A.chart j) (A.chartBounds j) p hB.choose_spec.1
    (aestronglyMeasurable_bdyPieceLowGradField A δ j m)
    ((ae_restrict_iff' ((A.chart j).U ⊓ Ω).isOpen.measurableSet).2
      (ae_of_all _ hB.choose_spec.2)) u] with x hx
  dsimp only [bdyPieceLowGradSpaceL]
  rw [hx]
  by_cases hmem : x ∈ ((A.chart j).U ⊓ Ω : Opens (Euc N)).1
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    simp only [bdyPieceLowGradField, innerSL_apply_apply, inner_add_left, inner_smul_left,
      conj_trivial, real_inner_comm (Laplacian.laplacian (A.chart j).Ψ x) (u ((A.chart j).Ψ x))]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]

private def bdyPieceLowValCoeff {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (δ : ℝ) (j : Fin A.nBdy) (m : Fin N → ℤ) (x : Euc N) : ℝ :=
  LinearMap.trace ℝ (Euc N)
      ((A.chart j).metricOp ((A.chart j).Ψ x) ∘L
        fderiv ℝ (gradient (gridEta δ m)) ((A.chart j).Ψ x)) +
    ⟪gradient (gridEta δ m) ((A.chart j).Ψ x), Laplacian.laplacian (A.chart j).Ψ x⟫_ℝ

private def bdyPieceLowValField {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (δ : ℝ) (j : Fin A.nBdy) (m : Fin N → ℤ) (x : Euc N) :
    ℝ →L[ℝ] ℝ :=
  bdyPieceLowValCoeff A δ j m x • ContinuousLinearMap.id ℝ ℝ

private lemma aestronglyMeasurable_bdyPieceLowValField {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (δ : ℝ) (j : Fin A.nBdy) (m : Fin N → ℤ) :
    AEStronglyMeasurable (bdyPieceLowValField A δ j m)
      (volume.restrict ((A.chart j).U ⊓ Ω : Opens (Euc N)).1) := by
  let C := A.chart j
  have hΨ : ContinuousOn C.Ψ (C.U ⊓ Ω : Opens (Euc N)).1 :=
    C.hΨ_smooth.continuousOn.mono Set.inter_subset_left
  have hmaps : MapsTo C.Ψ (C.U ⊓ Ω : Opens (Euc N)).1 C.W.1 := fun x hx => C.hmaps_Ψ hx.1
  have hmet : ContinuousOn (fun x => C.metricOp (C.Ψ x)) (C.U ⊓ Ω : Opens (Euc N)).1 :=
    C.contDiffOn_metricOp.continuousOn.comp hΨ hmaps
  have hgrad : ContinuousOn (fun x => gradient (gridEta δ m) (C.Ψ x))
      (C.U ⊓ Ω : Opens (Euc N)).1 :=
    (contDiff_gradient_of_contDiff (contDiff_gridEta δ m)).continuous.comp_continuousOn hΨ
  have hhess : ContinuousOn (fun x => fderiv ℝ (gradient (gridEta δ m)) (C.Ψ x))
      (C.U ⊓ Ω : Opens (Euc N)).1 :=
    ((contDiff_gradient_of_contDiff (contDiff_gridEta δ m)).continuous_fderiv
      (by simp)).comp_continuousOn hΨ
  have hlap : ContinuousOn (Laplacian.laplacian C.Ψ) (C.U ⊓ Ω : Opens (Euc N)).1 :=
    ((C.hΨ_smooth.of_le (by simp)).continuousOn_laplacian C.U.isOpen).mono Set.inter_subset_left
  have htr : ContinuousOn (fun x => traceCompCLM (C.metricOp (C.Ψ x))
      (fderiv ℝ (gradient (gridEta δ m)) (C.Ψ x))) (C.U ⊓ Ω : Opens (Euc N)).1 :=
    (continuous_traceCompCLM.comp_continuousOn hmet).clm_apply hhess
  have hcoeff : ContinuousOn (bdyPieceLowValCoeff A δ j m) (C.U ⊓ Ω : Opens (Euc N)).1 :=
    (htr.add (hgrad.inner hlap)).congr fun x _ => by
      simp only [bdyPieceLowValCoeff, Pi.add_apply, traceCompCLM_apply]; rfl
  exact (hcoeff.smul continuousOn_const).aestronglyMeasurable (C.U ⊓ Ω).isOpen.measurableSet

private lemma exists_bound_bdyPieceLowValField {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) {δ : ℝ} (hδ : 0 < δ) (j : Fin A.nBdy) (m : Fin N → ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ ((A.chart j).U ⊓ Ω : Opens (Euc N)).1,
      ‖bdyPieceLowValField A δ j m x‖ ≤ B := by
  let C := A.chart j
  let CB := A.chartBounds j
  have hCL0 : 0 ≤ CB.L := by linarith [CB.hL]
  have hgc : HasCompactSupport (gradient (gridEta δ m)) :=
    HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_gridEta hδ m).isCompact
      ((subset_tsupport _).trans (lsu_tsupp_grad_subset _))
  have hhc : HasCompactSupport (fderiv ℝ (gradient (gridEta δ m))) :=
    HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_gridEta hδ m).isCompact
      ((subset_tsupport _).trans (tsupport_fderiv_gradient_subset _))
  obtain ⟨Bg, hBg0, hBg⟩ := exists_bound_of_hasCompactSupport_continuous
    (contDiff_gradient_of_contDiff (contDiff_gridEta δ m)).continuous hgc
  obtain ⟨Bh, hBh0, hBh⟩ := exists_bound_of_hasCompactSupport_continuous
    ((contDiff_gradient_of_contDiff (contDiff_gridEta δ m)).continuous_fderiv (by simp)) hhc
  refine ⟨(N : ℝ) * CB.L ^ 2 * Bh + Bg * ((N : ℝ) * CB.L), by positivity, fun x hx => ?_⟩
  have hid : ‖bdyPieceLowValField A δ j m x‖ ≤ ‖bdyPieceLowValCoeff A δ j m x‖ := by
    dsimp only [bdyPieceLowValField]
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_id_le)
  have h1 : ‖LinearMap.trace ℝ (Euc N)
        (C.metricOp (C.Ψ x) ∘L fderiv ℝ (gradient (gridEta δ m)) (C.Ψ x))‖ ≤
      (N : ℝ) * CB.L ^ 2 * Bh := by
    have ht := norm_trace_comp_le (C.metricOp (C.Ψ x)) (fderiv ℝ (gradient (gridEta δ m)) (C.Ψ x))
    have hm := norm_metricOp_le C CB (C.hmaps_Ψ hx.1)
    have hmul : (N : ℝ) * ‖C.metricOp (C.Ψ x)‖ ≤ (N : ℝ) * CB.L ^ 2 :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)
    exact ht.trans (mul_le_mul hmul (hBh _) (norm_nonneg _) (by positivity))
  have h2 : ‖⟪gradient (gridEta δ m) (C.Ψ x), Laplacian.laplacian C.Ψ x⟫_ℝ‖ ≤
      Bg * ((N : ℝ) * CB.L) :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul (hBg _) (norm_laplacian_Psi_le C CB hx.1) (norm_nonneg _) hBg0)
  exact hid.trans ((norm_add_le _ _).trans (add_le_add h1 h2))

private def bdyPieceLowValSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) {δ : ℝ} (hδ : 0 < δ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : Fin A.nBdy) (m : Fin N → ℤ) :
    Lp ℝ p (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N))) →L[ℝ]
      Lp ℝ p (volume.restrict Ω.1) :=
  let hB := exists_bound_bdyPieceLowValField A hδ j m
  chartApplyCLMSpaceL (A.chart j) (A.chartBounds j) p hB.choose_spec.1
    (aestronglyMeasurable_bdyPieceLowValField A δ j m)
    ((ae_restrict_iff' ((A.chart j).U ⊓ Ω).isOpen.measurableSet).2
      (ae_of_all _ hB.choose_spec.2))

private lemma coeFn_bdyPieceLowValSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) {δ : ℝ} (hδ : 0 < δ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : Fin A.nBdy) (m : Fin N → ℤ)
    (u : Lp ℝ p (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N)))) :
    (bdyPieceLowValSpaceL A hδ p j m u : Euc N → ℝ)
      =ᵐ[volume.restrict Ω.1]
        ((A.chart j).U ⊓ Ω : Opens (Euc N)).1.indicator fun x =>
          u ((A.chart j).Ψ x) * bdyPieceLowValCoeff A δ j m x := by
  let hB := exists_bound_bdyPieceLowValField A hδ j m
  filter_upwards [coeFn_chartApplyCLMSpaceL (A.chart j) (A.chartBounds j) p hB.choose_spec.1
    (aestronglyMeasurable_bdyPieceLowValField A δ j m)
    ((ae_restrict_iff' ((A.chart j).U ⊓ Ω).isOpen.measurableSet).2
      (ae_of_all _ hB.choose_spec.2)) u] with x hx
  dsimp only [bdyPieceLowValSpaceL]
  rw [hx]
  by_cases hmem : x ∈ ((A.chart j).U ⊓ Ω : Opens (Euc N)).1
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    simp only [bdyPieceLowValField, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]

private def bdyPieceLowSpaceOp {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) {δ : ℝ} (hδ : 0 < δ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : Fin A.nBdy) (m : Fin N → ℤ) :
    TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2 →L[ℝ] Lp ℝ p (volume.restrict Ω.1) :=
  (bdyPieceLowGradSpaceL A hδ p j m).comp (wkp2GradL (upperHalfSpaceOpen N hN) p) +
    (bdyPieceLowValSpaceL A hδ p j m).comp (wkp2ValL (upperHalfSpaceOpen N hN) p)

/-- Principal metric-oscillation defect of a boundary collar parametrix piece. -/
def bdyPiecePrinCurried {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp (Lp ℝ p (volume.restrict Ω.1)) p (volume.restrict (Ioo (0 : ℝ) T)) :=
  (((bdyPiecePrinSpaceL cfg p j hm).comp
      (wkp2HessL (upperHalfSpaceOpen N hN) p)).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
    ((halfSpaceResolventSp hN (fderivPsiEquivAux (A.chart j) (cfg.hcenter j m hm))
        T lam hlam p hpt).comp (bdyPieceRHSL cfg T p j hm))

/-- Lower-order commutator defect of a boundary collar parametrix piece. -/
def bdyPieceLowCurried {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp (Lp ℝ p (volume.restrict Ω.1)) p (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((bdyPieceLowSpaceOp A cfg.hδ p j m).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
    ((halfSpaceResolventSp hN (fderivPsiEquivAux (A.chart j) (cfg.hcenter j m hm))
        T lam hlam p hpt).comp (bdyPieceRHSL cfg T p j hm))

/-- Total commutator defect of a boundary collar parametrix piece. -/
def bdyPieceErrCurried {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp (Lp ℝ p (volume.restrict Ω.1)) p (volume.restrict (Ioo (0 : ℝ) T)) :=
  bdyPiecePrinCurried cfg T lam hlam p hpt j hm + bdyPieceLowCurried cfg T lam hlam p hpt j hm


@[simp]
theorem bdyPieceErrCurried_eq {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    bdyPieceErrCurried cfg T lam hlam p hpt j hm =
      bdyPiecePrinCurried cfg T lam hlam p hpt j hm +
        bdyPieceLowCurried cfg T lam hlam p hpt j hm := by
  rw [bdyPieceErrCurried]

private lemma indicator_comm_helper {α : Type*} {s : Set α} {x : α}
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ}
    (hmem : x ∈ s → f₁ x = f₂ x + f₃ x + (f₄ x + f₅ x)) :
    s.indicator f₁ x =
      s.indicator f₂ x + s.indicator f₃ x + (s.indicator f₄ x + s.indicator f₅ x) := by
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx]; exact hmem hx
  · simp only [Set.indicator_of_notMem hx]; norm_num

private lemma bdyPiece_comm_alg {N : ℕ} (M M₀ H_w hess_η : Euc N →L[ℝ] Euc N)
    (hMsym : M.toLinearMap.IsSymmetric) (η_v w_v : ℝ) (g_η g_w lapΨ : Euc N) :
    LinearMap.trace ℝ (Euc N)
        (M ∘L (η_v • H_w + ContinuousLinearMap.smulRight (innerSL ℝ g_η) g_w +
          ContinuousLinearMap.smulRight (innerSL ℝ g_w) g_η + w_v • hess_η)) +
      ⟪η_v • g_w + w_v • g_η, lapΨ⟫_ℝ =
    η_v * LinearMap.trace ℝ (Euc N) (M₀ ∘L H_w) +
      η_v * LinearMap.trace ℝ (Euc N) ((M - M₀) ∘L H_w) +
      ((2 * ⟪M g_η, g_w⟫_ℝ + η_v * ⟪g_w, lapΨ⟫_ℝ) +
        w_v * (LinearMap.trace ℝ (Euc N) (M ∘L hess_η) + ⟪g_η, lapΨ⟫_ℝ)) := by
  have htr_leib := trace_comp_hess_mulCpt_pointwise M hMsym η_v H_w g_η g_w w_v hess_η
  have hsplit : LinearMap.trace ℝ (Euc N) (M ∘L H_w) =
      LinearMap.trace ℝ (Euc N) (M₀ ∘L H_w) +
        LinearMap.trace ℝ (Euc N) ((M - M₀) ∘L H_w) := by
    have hop : M ∘L H_w = M₀ ∘L H_w + (M - M₀) ∘L H_w := by ext u; simp
    rw [hop, ContinuousLinearMap.toLinearMap_add, map_add]
  rw [htr_leib, hsplit, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  ring

private lemma bdyPiece_laplacian_commutator {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2) :
    wkpWeakLaplacianL Ω p (chartPushforwardWkp2L (A.chart j) (A.chartBounds j) hpt
        (contDiff_gridEta δ m) (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm) w) =
      chartPushforwardSpaceL (A.chart j) (A.chartBounds j) p (contDiff_gridEta δ m)
          (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
          (wkpTraceOperatorL (upperHalfSpaceOpen N hN)
            ((A.chart j).metricOp (gridCenter δ m)) p w) +
        bdyPiecePrinSpaceL cfg p j hm (wkp2HessL (upperHalfSpaceOpen N hN) p w) +
        bdyPieceLowSpaceOp A cfg.hδ p j m w := by
  let C := A.chart j
  let CB := A.chartBounds j
  let H := upperHalfSpaceOpen N hN
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let WH : Opens (Euc N) := C.W ⊓ H
  let M₀ := C.metricOp (gridCenter δ m)
  have hcov_ae : ∀ {P : Euc N → Prop}, (∀ᵐ y ∂volume.restrict H.1, P y) →
      ∀ᵐ x ∂volume.restrict Ω.1, x ∈ UΩ.1 → P (C.Ψ x) := fun hP =>
    ae_restrict_of_ae ((ae_restrict_iff' UΩ.isOpen.measurableSet).1
      ((normalCollar_cov_domain_to_halfSpace CB).ae_comp
        (ae_restrict_of_ae_restrict_of_subset (inf_le_right : WH ≤ H) hP)))
  refine Lp.ext ?_
  rw [wkpWeakLaplacianL_apply]
  filter_upwards [wkpWeakLaplacian_chartPushforwardWkp2L_ae C CB hpt (contDiff_gridEta δ m)
      (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm) w,
    hcov_ae (hess_mulCptWkp2L_ae H p (contDiff_gridEta δ m) (hasCompactSupport_gridEta cfg.hδ m) w),
    hcov_ae (grad_mulCptWkp2L_ae H p (contDiff_gridEta δ m) (hasCompactSupport_gridEta cfg.hδ m) w),
    hcov_ae (coeFn_wkpTraceOperatorL H M₀ w),
    Lp.coeFn_add (chartPushforwardSpaceL C CB p (contDiff_gridEta δ m)
        (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm) (wkpTraceOperatorL H M₀ p w) +
      bdyPiecePrinSpaceL cfg p j hm (wkp2HessL H p w)) (bdyPieceLowSpaceOp A cfg.hδ p j m w),
    Lp.coeFn_add (chartPushforwardSpaceL C CB p (contDiff_gridEta δ m)
        (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm) (wkpTraceOperatorL H M₀ p w))
      (bdyPiecePrinSpaceL cfg p j hm (wkp2HessL H p w)),
    Lp.coeFn_add (bdyPieceLowGradSpaceL A cfg.hδ p j m (wkp2GradL H p w))
      (bdyPieceLowValSpaceL A cfg.hδ p j m (wkp2ValL H p w)),
    coeFn_chartPushforwardSpaceL C CB p (contDiff_gridEta δ m)
      (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm) (wkpTraceOperatorL H M₀ p w),
    coeFn_bdyPiecePrinSpaceL cfg p j hm (wkp2HessL H p w),
    coeFn_bdyPieceLowGradSpaceL A cfg.hδ p j m (wkp2GradL H p w),
    coeFn_bdyPieceLowValSpaceL A cfg.hδ p j m (wkp2ValL H p w)]
    with x h1 h2 h3 h4 hadd1 hadd2 hadd3 hpf hpr hlg hlv
  have hlow : (bdyPieceLowSpaceOp A cfg.hδ p j m w : Euc N → ℝ) x =
      (bdyPieceLowGradSpaceL A cfg.hδ p j m (wkp2GradL H p w) : Euc N → ℝ) x +
        (bdyPieceLowValSpaceL A cfg.hδ p j m (wkp2ValL H p w) : Euc N → ℝ) x := hadd3
  have hrhs :
      (((chartPushforwardSpaceL C CB p (contDiff_gridEta δ m)
          (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm) (wkpTraceOperatorL H M₀ p w) +
        bdyPiecePrinSpaceL cfg p j hm (wkp2HessL H p w) +
        bdyPieceLowSpaceOp A cfg.hδ p j m w : Lp ℝ p (volume.restrict Ω.1)) : Euc N → ℝ) x) =
      UΩ.1.indicator (fun x => gridEta δ m (C.Ψ x) * wkpTraceOperatorL H M₀ p w (C.Ψ x)) x +
        UΩ.1.indicator (fun x => gridEta δ m (C.Ψ x) *
          LinearMap.trace ℝ (Euc N)
            ((C.metricOp (C.Ψ x) - M₀) ∘L (wkp2HessL H p w) (C.Ψ x))) x +
        (UΩ.1.indicator (fun x =>
          2 * ⟪C.metricOp (C.Ψ x) (gradient (gridEta δ m) (C.Ψ x)), (wkp2GradL H p w) (C.Ψ x)⟫_ℝ +
          gridEta δ m (C.Ψ x) * ⟪(wkp2GradL H p w) (C.Ψ x), Laplacian.laplacian C.Ψ x⟫_ℝ) x +
          UΩ.1.indicator (fun x => (wkp2ValL H p w) (C.Ψ x) * bdyPieceLowValCoeff A δ j m x) x) :=
    hadd1.trans (congrArg₂ (· + ·) (hadd2.trans (congrArg₂ (· + ·) hpf hpr))
      (hlow.trans (congrArg₂ (· + ·) hlg hlv)))
  refine h1.trans (Eq.trans ?_ hrhs.symm)
  refine indicator_comm_helper fun hxUΩ => ?_
  dsimp only [bdyPieceLowValCoeff]
  rw [h2 hxUΩ, h3 hxUΩ, h4 hxUΩ, wkp2HessL_apply, wkp2GradL_apply, wkp2ValL_apply]
  exact bdyPiece_comm_alg (C.metricOp (C.Ψ x)) M₀
    (TauCeti.Wkp.iteratedGradient 1 w (C.Ψ x)) (fderiv ℝ (gradient (gridEta δ m)) (C.Ψ x))
    (C.metricOp_isSymmetric (C.Ψ x)) (gridEta δ m (C.Ψ x)) (TauCeti.Wkp.value 2 w (C.Ψ x))
    (gradient (gridEta δ m) (C.Ψ x)) (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) (C.Ψ x))
    (Laplacian.laplacian C.Ψ x)

private lemma halfSpaceResolvent_pde_curried {N : ℕ} (hN : 1 ≤ N)
    (e : Euc N ≃L[ℝ] Euc N) {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤)
    (g : Lp ℝ p (parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T)) :
    bochnerW1pDeriv (halfSpaceResolventTm hN e T lam hlam p hpt.ne g) +
        lam • bochnerW1pValue (halfSpaceResolventTm hN e T lam hlam p hpt.ne g) -
        (wkpTraceOperatorL (upperHalfSpaceOpen N hN)
            ((e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (halfSpaceResolventSp hN e T lam hlam p hpt.ne g) =
      curryCylOpenL (upperHalfSpaceOpen N hN) T p g := by
  let H := upperHalfSpaceOpen N hN
  let A : Euc N →L[ℝ] Euc N := (e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint
  let uTm := halfSpaceResolventTm hN e T lam hlam p hpt.ne g
  let uSp := halfSpaceResolventSp hN e T lam hlam p hpt.ne g
  let L := wkpTraceOperatorL H A p
  let uD := bochnerW1pDeriv uTm
  let uV := bochnerW1pValue uTm
  let uL := L.compLpL p (volume.restrict (Ioo (0 : ℝ) T)) uSp
  refine eq_curryCylOpenL_of_ae_slice hpt.ne ?_
  filter_upwards [Lp.coeFn_sub (uD + lam • uV) uL, Lp.coeFn_add uD (lam • uV),
    Lp.coeFn_smul lam uV, L.coeFn_compLpL uSp,
    halfSpaceResolvent_pde hN e hlam hp1 hpt g] with t hsub hadd hsmul htr hpde
  have hpt_eq : ((uD + lam • uV - uL : Lp (Lp ℝ p (volume.restrict H.1)) p _) t :
      Lp ℝ p (volume.restrict H.1)) = uD t + lam • uV t - L (uSp t) :=
    hsub.trans (congrArg₂ Sub.sub (hadd.trans (congrArg₂ HAdd.hAdd rfl hsmul)) htr)
  exact (EventuallyEq.of_eq (congrArg (fun h : Lp ℝ p (volume.restrict H.1) => (h : Euc N → ℝ))
    hpt_eq)).trans hpde

theorem bdyPiece_pde {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pDeriv (bdyPieceTm cfg T lam hlam p hpt.ne j hm f) +
        lam • bochnerW1pValue (bdyPieceTm cfg T lam hlam p hpt.ne j hm f) -
        (wkpWeakLaplacianL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (bdyPieceSp cfg T lam hlam p hpt.ne j hm f) +
        bdyPieceErrCurried cfg T lam hlam p hpt.ne j hm f =
      curryCylOpenL Ω T p (bdyPieceMainCyl cfg T p j hm f) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let C := A.chart j
  let CB := A.chartBounds j
  let H := upperHalfSpaceOpen N hN
  let e := fderivPsiEquivAux C (cfg.hcenter j m hm)
  let M₀ := C.metricOp (gridCenter δ m)
  let fm := bdyPieceRHSL cfg T p j hm f
  let uTm := halfSpaceResolventTm hN e T lam hlam p hpt.ne fm
  let uSp := halfSpaceResolventSp hN e T lam hlam p hpt.ne fm
  let P_sp := chartPushforwardSpaceL C CB p (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
  let P_w := chartPushforwardWkp2L C CB hpt.ne (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm)
  let S := P_sp.compLpL p ν
  have htm_eq : bdyPieceTm cfg T lam hlam p hpt.ne j hm f = bochnerW1pMapL T p P_sp uTm :=
    clm_comp_comp_apply (bochnerW1pMapL T p P_sp)
      (halfSpaceResolventTm hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  have htm_d : bochnerW1pDeriv (bdyPieceTm cfg T lam hlam p hpt.ne j hm f) =
      S (bochnerW1pDeriv uTm) :=
    (congrArg bochnerW1pDeriv htm_eq).trans (bochnerW1pDeriv_bochnerW1pMapL P_sp uTm)
  have htm_v : bochnerW1pValue (bdyPieceTm cfg T lam hlam p hpt.ne j hm f) =
      S (bochnerW1pValue uTm) :=
    (congrArg bochnerW1pValue htm_eq).trans (bochnerW1pValue_bochnerW1pMapL P_sp uTm)
  have hsp_eq : bdyPieceSp cfg T lam hlam p hpt.ne j hm f = P_w.compLpL p ν uSp :=
    clm_comp_comp_apply (P_w.compLpL p ν)
      (halfSpaceResolventSp hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  have hprin_eq : bdyPiecePrinCurried cfg T lam hlam p hpt.ne j hm f =
      ((bdyPiecePrinSpaceL cfg p j hm).comp (wkp2HessL H p)).compLpL p ν uSp :=
    clm_comp_comp_apply (((bdyPiecePrinSpaceL cfg p j hm).comp (wkp2HessL H p)).compLpL p ν)
      (halfSpaceResolventSp hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  have hlow_eq : bdyPieceLowCurried cfg T lam hlam p hpt.ne j hm f =
      (bdyPieceLowSpaceOp A cfg.hδ p j m).compLpL p ν uSp :=
    clm_comp_comp_apply ((bdyPieceLowSpaceOp A cfg.hδ p j m).compLpL p ν)
      (halfSpaceResolventSp hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f
  have herr_eq : bdyPieceErrCurried cfg T lam hlam p hpt.ne j hm f =
      ((bdyPiecePrinSpaceL cfg p j hm).comp (wkp2HessL H p)).compLpL p ν uSp +
        (bdyPieceLowSpaceOp A cfg.hδ p j m).compLpL p ν uSp :=
    (clm_add_apply (bdyPiecePrinCurried cfg T lam hlam p hpt.ne j hm)
      (bdyPieceLowCurried cfg T lam hlam p hpt.ne j hm) f).trans
      (congrArg₂ (· + ·) hprin_eq hlow_eq)
  have hlap_eq : (wkpWeakLaplacianL Ω p).compLpL p ν
        (bdyPieceSp cfg T lam hlam p hpt.ne j hm f) =
      S ((wkpTraceOperatorL H M₀ p).compLpL p ν uSp) +
        bdyPieceErrCurried cfg T lam hlam p hpt.ne j hm f := by
    have h1 := compLpL_add_add_eq (μ := ν) (p := p) (wkpWeakLaplacianL Ω p) P_w
      (P_sp.comp (wkpTraceOperatorL H M₀ p))
      ((bdyPiecePrinSpaceL cfg p j hm).comp (wkp2HessL H p))
      (bdyPieceLowSpaceOp A cfg.hδ p j m)
      (fun w => bdyPiece_laplacian_commutator cfg hpt.ne j hm w) uSp
    have h2 : (P_sp.comp (wkpTraceOperatorL H M₀ p)).compLpL p ν uSp +
        (((bdyPiecePrinSpaceL cfg p j hm).comp (wkp2HessL H p)).compLpL p ν uSp +
          (bdyPieceLowSpaceOp A cfg.hδ p j m).compLpL p ν uSp) =
        S ((wkpTraceOperatorL H M₀ p).compLpL p ν uSp) +
          bdyPieceErrCurried cfg T lam hlam p hpt.ne j hm f :=
      congrArg₂ (· + ·) (compLpL_comp_eq P_sp (wkpTraceOperatorL H M₀ p) uSp) herr_eq.symm
    exact (congrArg ((wkpWeakLaplacianL Ω p).compLpL p ν) hsp_eq).trans (h1.trans h2)
  have hpde_hs : bochnerW1pDeriv uTm + lam • bochnerW1pValue uTm -
        (wkpTraceOperatorL H M₀ p).compLpL p ν uSp = curryCylOpenL H T p fm :=
    Eq.subst (motive := fun M : Euc N →L[ℝ] Euc N =>
        bochnerW1pDeriv uTm + lam • bochnerW1pValue uTm -
          (wkpTraceOperatorL H M p).compLpL p ν uSp = curryCylOpenL H T p fm)
      (fderivPsiEquivAux_comp_adjoint C (cfg.hcenter j m hm))
      (halfSpaceResolvent_pde_curried hN e hlam hp1 hpt fm)
  exact (clm_pde_sub_add S htm_d htm_v hlap_eq).trans
    ((congrArg S hpde_hs).trans
      (curryCylOpenL_chartPushforwardCylL C CB hpt.ne (contDiff_gridEta δ m)
        (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm) fm))

end BoundaryCommutator

/-! ### Section 3: Uniform Principal Overlap Bound and Lower-Order Bounds -/

section BoundaryBounds

private lemma ae_zero_bdyPiecePrin_outside {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    ∀ᵐ z ∂parabolicCylinderMeasure Ω.1 T,
      (z.1 ∉ (A.chart j).U.1 ∨ gridEta δ m ((A.chart j).Ψ z.1) = 0) →
        uncurryCylOpenL Ω T p hpt (bdyPiecePrinCurried cfg T lam hlam p hpt j hm f) z = 0 := by
  let C := A.chart j
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let H := upperHalfSpaceOpen N hN
  let e := fderivPsiEquivAux C (cfg.hcenter j m hm)
  let uSp := halfSpaceResolventSp hN e T lam hlam p hpt (bdyPieceRHSL cfg T p j hm f)
  let G := uncurryCylOpenL Ω T p hpt (bdyPiecePrinCurried cfg T lam hlam p hpt j hm f)
  let Sm : Set (Euc N) := C.U.1 ∩ (fun x => gridEta δ m (C.Ψ x)) ⁻¹' ({0}ᶜ : Set ℝ)
  have hSm_open : IsOpen Sm :=
    ((contDiff_gridEta δ m).continuous.comp_continuousOn
      C.hΨ_smooth.continuousOn).isOpen_inter_preimage C.U.isOpen isOpen_compl_singleton
  have hSm_meas : MeasurableSet (Sm ×ˢ (univ : Set ℝ)) :=
    hSm_open.measurableSet.prod MeasurableSet.univ
  have hprin_eq : bdyPiecePrinCurried cfg T lam hlam p hpt j hm f =
      ((bdyPiecePrinSpaceL cfg p j hm).comp (wkp2HessL H p)).compLpL p ν uSp :=
    clm_comp_comp_apply (((bdyPiecePrinSpaceL cfg p j hm).comp (wkp2HessL H p)).compLpL p ν)
      (halfSpaceResolventSp hN e T lam hlam p hpt) (bdyPieceRHSL cfg T p j hm) f
  have hslice : ∀ᵐ t ∂ν,
      (fun x => (G : Euc N × ℝ → ℝ) (x, t)) =ᵐ[volume.restrict Ω.1]
        fun x => (Sm ×ˢ (univ : Set ℝ)).indicator (G : Euc N × ℝ → ℝ) (x, t) := by
    have hcomp := (((bdyPiecePrinSpaceL cfg p j hm).comp (wkp2HessL H p)).coeFn_compLpL uSp)
    have hcomp' : (bdyPiecePrinCurried cfg T lam hlam p hpt j hm f : ℝ → _) =ᵐ[ν]
        fun t => bdyPiecePrinSpaceL cfg p j hm (wkp2HessL H p (uSp t)) :=
      Eq.subst (motive := fun U : Lp (Lp ℝ p (volume.restrict Ω.1)) p ν =>
        (U : ℝ → _) =ᵐ[ν] fun t => bdyPiecePrinSpaceL cfg p j hm (wkp2HessL H p (uSp t)))
        hprin_eq.symm hcomp
    filter_upwards [coeFn_uncurryCylOpenL_slice hpt
      (bdyPiecePrinCurried cfg T lam hlam p hpt j hm f), hcomp'] with t ht1 ht2
    have ht1' : (fun x => (G : Euc N × ℝ → ℝ) (x, t)) =ᵐ[volume.restrict Ω.1]
        (bdyPiecePrinSpaceL cfg p j hm (wkp2HessL H p (uSp t)) : Euc N → ℝ) := by
      have heq := congrArg (fun g : Lp ℝ p (volume.restrict Ω.1) => (g : Euc N → ℝ)) ht2
      exact ht1.symm.trans (EventuallyEq.of_eq heq)
    filter_upwards [ht1', coeFn_bdyPiecePrinSpaceL cfg p j hm (wkp2HessL H p (uSp t))]
      with x hx1 hx2
    by_cases hmem : (x, t) ∈ Sm ×ˢ (univ : Set ℝ)
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, hx1, hx2]
      by_cases hxUΩ : x ∈ (C.U ⊓ Ω : Opens (Euc N)).1
      · rw [Set.indicator_of_mem hxUΩ]
        have h0 : gridEta δ m (C.Ψ x) = 0 := by
          by_contra hne
          exact hmem ⟨⟨hxUΩ.1, hne⟩, trivial⟩
        rw [h0, zero_mul]
      · rw [Set.indicator_of_notMem hxUΩ]
  have hind := ae_eq_parabolicCylinderMeasure_of_slice_ae (Lp.aestronglyMeasurable G)
    ((Lp.aestronglyMeasurable G).indicator hSm_meas) hslice
  filter_upwards [hind] with z hz hcond
  rw [hz]
  refine Set.indicator_of_notMem (fun hmem => ?_) _
  rcases hcond with hnotU | h0
  · exact hnotU hmem.1.1
  · exact hmem.1.2 h0

theorem exists_uniform_bdyPrin_const {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (j : Fin A.nBdy) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
      {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)),
      ‖∑ m ∈ (cfg.S j).attach,
          bdyPiecePrinCurried cfg T lam hlam p hpt.ne j m.2 f‖ ≤ C * ε * ‖f‖ := by
  let C_ch := A.chart j
  let B_ch := A.chartBounds j
  obtain ⟨Chess, hChess0, hChess⟩ := exists_norm_hess_halfSpaceResolventSp_le N hN hp1 hpt
  let hBχ := exists_bound_of_hasCompactSupport_continuous (A.hχBdy_smooth j).continuous
    (A.hχBdy_cpt j)
  let Bχ := hBχ.choose
  have hBχ0 : 0 ≤ Bχ := hBχ.choose_spec.1
  let Kcov : ℝ := (((ENNReal.ofReal (1 / 2 : ℝ))⁻¹) ^ (1 / p).toReal).toReal
  have hKcov0 : 0 ≤ Kcov := ENNReal.toReal_nonneg
  let K₁ : ℝ := (N : ℝ) * Kcov * Chess * B_ch.L ^ 2
  have hK₁0 : 0 ≤ K₁ := by positivity
  let C : ℝ := ((2 ^ N : ℕ) : ℝ) * K₁ * (Kcov * Bχ) + 1
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun {δ ε} cfg {T lam} hlam f => ?_⟩
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let H := upperHalfSpaceOpen N hN
  let G : {m // m ∈ cfg.S j} → Lp ℝ p (parabolicCylinderMeasure Ω.1 T) :=
    fun m => uncurryCylOpenL Ω T p hpt.ne (bdyPiecePrinCurried cfg T lam hlam p hpt.ne j m.2 f)
  have hnorm_sum : ‖∑ m ∈ (cfg.S j).attach,
        bdyPiecePrinCurried cfg T lam hlam p hpt.ne j m.2 f‖ =
      ‖∑ m ∈ (cfg.S j).attach, G m‖ := by
    rw [← norm_uncurryCylOpenL hpt.ne, map_sum]
  rw [hnorm_sum]
  have hzero_all : ∀ᵐ z ∂parabolicCylinderMeasure Ω.1 T, ∀ m ∈ (cfg.S j).attach,
      (z.1 ∉ C_ch.U.1 ∨ gridEta δ m.1 (C_ch.Ψ z.1) = 0) → G m z = 0 :=
    (ae_ball_iff (cfg.S j).attach.countable_toSet).2 fun m _ =>
      ae_zero_bdyPiecePrin_outside cfg hlam hpt.ne j m.2 f
  have hcard : ∀ᵐ z ∂parabolicCylinderMeasure Ω.1 T,
      ∃ F ⊆ (cfg.S j).attach, F.card ≤ 2 ^ N ∧ ∀ m ∈ (cfg.S j).attach, m ∉ F → G m z = 0 := by
    filter_upwards [hzero_all] with z hz
    by_cases hzU : z.1 ∈ C_ch.U.1
    · classical
      let F := (cfg.S j).attach.filter fun m => gridEta δ m.1 (C_ch.Ψ z.1) ≠ 0
      refine ⟨F, Finset.filter_subset _ _, ?_, fun m hm hnotF => ?_⟩
      · have hmap : F.image Subtype.val =
            (cfg.S j).filter fun m => gridEta δ m (C_ch.Ψ z.1) ≠ 0 := by
          ext k
          simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
            Subtype.exists]
          exact ⟨fun ⟨m, hm, hne, hmk⟩ => hmk ▸ ⟨hm, hne⟩, fun ⟨hk, hne⟩ => ⟨k, hk, hne, rfl⟩⟩
        rw [← Finset.card_image_of_injective F Subtype.val_injective, hmap]
        exact card_filter_gridEta_ne_zero_le (cfg.S j) (C_ch.Ψ z.1)
      · have h0 : gridEta δ m.1 (C_ch.Ψ z.1) = 0 := by
          by_contra hne
          exact hnotF (Finset.mem_filter.2 ⟨hm, hne⟩)
        exact hz m hm (Or.inr h0)
    · exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, fun m hm _ => hz m hm (Or.inl hzU)⟩
  have hoverlap := norm_sum_le_of_ae_card_support_le hpt.ne (cfg.S j).attach (2 ^ N) G hcard
  have hG_bd : ∀ m ∈ (cfg.S j).attach,
      ‖G m‖ ≤ (K₁ * ε) * ‖bdyPieceRHSL cfg T p j m.2 f‖ := fun m _ => by
    let e := fderivPsiEquivAux C_ch (cfg.hcenter j m.1 m.2)
    let fm := bdyPieceRHSL cfg T p j m.2 f
    let uSp := halfSpaceResolventSp hN e T lam hlam p hpt.ne fm
    have hprin_eq : bdyPiecePrinCurried cfg T lam hlam p hpt.ne j m.2 f =
        (bdyPiecePrinSpaceL cfg p j m.2).compLpL p ν ((wkp2HessL H p).compLpL p ν uSp) :=
      (clm_comp_comp_apply (((bdyPiecePrinSpaceL cfg p j m.2).comp (wkp2HessL H p)).compLpL p ν)
        (halfSpaceResolventSp hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j m.2) f).trans
        (compLpL_comp_eq (bdyPiecePrinSpaceL cfg p j m.2) (wkp2HessL H p) uSp)
    have h1 : ‖G m‖ = ‖(bdyPiecePrinSpaceL cfg p j m.2).compLpL p ν
        ((wkp2HessL H p).compLpL p ν uSp)‖ :=
      (norm_uncurryCylOpenL hpt.ne _).trans (congrArg norm hprin_eq)
    rw [h1]
    have h2 := norm_compLpL_le_of_opNorm (bdyPiecePrinSpaceL cfg p j m.2)
      (opNorm_bdyPiecePrinSpaceL_le cfg p j m.2) ((wkp2HessL H p).compLpL p ν uSp)
    have h3 := hChess e hlam fm
    have h4 : ‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2 ≤ B_ch.L ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_fderivPsiEquivAux_symm_le C_ch B_ch (cfg.hcenter j m.1 m.2)) 2
    have h3' : ‖(wkp2HessL H p).compLpL p ν uSp‖ ≤ Chess * B_ch.L ^ 2 * ‖fm‖ :=
      h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hChess0.le)
        (norm_nonneg fm))
    have hcoeff : 0 ≤ ((N : ℝ) * ε) * Kcov :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg N) cfg.hε.le) hKcov0
    exact (h2.trans (mul_le_mul_of_nonneg_left h3' hcoeff)).trans_eq (by dsimp only [K₁]; ring)
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hpt.ne
  have hsum_rhs : ∑ m ∈ (cfg.S j).attach, ‖bdyPieceRHSL cfg T p j m.2 f‖ ^ p.toReal ≤
      ‖bdyChartRHSL A T p j f‖ ^ p.toReal := by
    refine sum_norm_rpow_le_of_ae_weight hpt.ne (cfg.S j).attach
      (w := fun m z => gridPartWeight cfg j m.1 z.1)
      (fun m _ => ae_of_all _ fun z => gridPartWeight_nonneg cfg j m.1 z.1)
      (ae_of_all _ fun z => by
        rw [Finset.sum_attach (cfg.S j) (fun m => gridPartWeight cfg j m z.1)]
        exact sum_gridPartWeight_le_one cfg j z.1)
      (fun m _ => ?_)
    filter_upwards [coeFn_bdyPieceWeightCylL cfg T p j m.2 (bdyChartRHSL A T p j f)] with z hz
    change ‖(bdyPieceWeightCylL cfg T p j m.2 (bdyChartRHSL A T p j f) : Euc N × ℝ → ℝ) z‖ ≤ _
    rw [hz, norm_mul, Real.norm_of_nonneg (gridPartWeight_nonneg cfg j m.1 z.1)]
  have hsum_G : (∑ m ∈ (cfg.S j).attach, ‖G m‖ ^ p.toReal) ^ p.toReal⁻¹ ≤
      (K₁ * ε) * ‖bdyChartRHSL A T p j f‖ := by
    have hKε : 0 ≤ K₁ * ε := mul_nonneg hK₁0 cfg.hε.le
    have hstep1 : ∑ m ∈ (cfg.S j).attach, ‖G m‖ ^ p.toReal ≤
        (K₁ * ε) ^ p.toReal * ‖bdyChartRHSL A T p j f‖ ^ p.toReal := by
      calc ∑ m ∈ (cfg.S j).attach, ‖G m‖ ^ p.toReal
          ≤ ∑ m ∈ (cfg.S j).attach, ((K₁ * ε) * ‖bdyPieceRHSL cfg T p j m.2 f‖) ^ p.toReal :=
            Finset.sum_le_sum fun m hm =>
              Real.rpow_le_rpow (norm_nonneg _) (hG_bd m hm) hpr.le
        _ = (K₁ * ε) ^ p.toReal *
              ∑ m ∈ (cfg.S j).attach, ‖bdyPieceRHSL cfg T p j m.2 f‖ ^ p.toReal := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => Real.mul_rpow hKε (norm_nonneg _)
        _ ≤ (K₁ * ε) ^ p.toReal * ‖bdyChartRHSL A T p j f‖ ^ p.toReal :=
            mul_le_mul_of_nonneg_left hsum_rhs (Real.rpow_nonneg hKε _)
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun m _ => Real.rpow_nonneg (norm_nonneg _) _) hstep1 (inv_nonneg.2 hpr.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hKε _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul hKε, ← Real.rpow_mul (norm_nonneg _),
      mul_inv_cancel₀ hpr.ne', Real.rpow_one, Real.rpow_one] at hpow
    exact hpow
  have hchart : ‖bdyChartRHSL A T p j f‖ ≤ Kcov * Bχ * ‖f‖ := by
    rw [bdyChartRHSL_apply]
    exact norm_chartPullbackCylL_le C_ch B_ch (A.hchart_cLower j) T p hBχ0
      (A.hχBdy_smooth j).continuous.aestronglyMeasurable (ae_of_all _ hBχ.choose_spec.2) f
  have hKε0 : 0 ≤ K₁ * ε := mul_nonneg hK₁0 cfg.hε.le
  calc ‖∑ m ∈ (cfg.S j).attach, G m‖
      ≤ ((2 ^ N : ℕ) : ℝ) * (∑ m ∈ (cfg.S j).attach, ‖G m‖ ^ p.toReal) ^ p.toReal⁻¹ := hoverlap
    _ ≤ ((2 ^ N : ℕ) : ℝ) * ((K₁ * ε) * ‖bdyChartRHSL A T p j f‖) :=
        mul_le_mul_of_nonneg_left hsum_G (Nat.cast_nonneg _)
    _ ≤ ((2 ^ N : ℕ) : ℝ) * ((K₁ * ε) * (Kcov * Bχ * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hchart hKε0) (Nat.cast_nonneg _)
    _ = (((2 ^ N : ℕ) : ℝ) * K₁ * (Kcov * Bχ)) * (ε * ‖f‖) := by ring
    _ ≤ C * (ε * ‖f‖) := by
        have hle : ((2 ^ N : ℕ) : ℝ) * K₁ * (Kcov * Bχ) ≤ C := by dsimp only [C]; linarith
        exact mul_le_mul_of_nonneg_right hle (mul_nonneg cfg.hε.le (norm_nonneg f))
    _ = C * ε * ‖f‖ := by ring

private lemma compLpL_add_comp {W X Y Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (A₁ : X →L[ℝ] Z) (B₁ : W →L[ℝ] X)
    (A₂ : Y →L[ℝ] Z) (B₂ : W →L[ℝ] Y) (u : Lp W p μ) :
    (A₁.comp B₁ + A₂.comp B₂).compLpL p μ u =
      A₁.compLpL p μ (B₁.compLpL p μ u) + A₂.compLpL p μ (B₂.compLpL p μ u) := by
  refine Lp.ext ?_
  filter_upwards [(A₁.comp B₁ + A₂.comp B₂).coeFn_compLpL u,
    Lp.coeFn_add (A₁.compLpL p μ (B₁.compLpL p μ u)) (A₂.compLpL p μ (B₂.compLpL p μ u)),
    A₁.coeFn_compLpL (B₁.compLpL p μ u), B₁.coeFn_compLpL u,
    A₂.coeFn_compLpL (B₂.compLpL p μ u), B₂.coeFn_compLpL u] with t h1 h2 h3 h4 h5 h6
  rw [h1, h2, Pi.add_apply, h3, h4, h5, h6]; rfl

theorem exists_norm_bdyLow_le {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)),
      ‖bdyPieceLowCurried cfg T lam hlam p hpt.ne j hm f‖ ≤
        C * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ := by
  let C_ch := A.chart j
  let B_ch := A.chartBounds j
  let H := upperHalfSpaceOpen N hN
  let e := fderivPsiEquivAux C_ch (cfg.hcenter j m hm)
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_grad_halfSpaceResolventSp_le N hN hp1 hpt
  let hBχ := exists_bound_of_hasCompactSupport_continuous (A.hχBdy_smooth j).continuous
    (A.hχBdy_cpt j)
  let Bχ := hBχ.choose
  have hBχ0 : 0 ≤ Bχ := hBχ.choose_spec.1
  let Kcov : ℝ := (((ENNReal.ofReal (1 / 2 : ℝ))⁻¹) ^ (1 / p).toReal).toReal
  have hKcov0 : 0 ≤ Kcov := ENNReal.toReal_nonneg
  have hCL0 : 0 ≤ B_ch.L := by linarith [B_ch.hL]
  let Mg := ‖bdyPieceLowGradSpaceL A cfg.hδ p j m‖
  let Mv := ‖bdyPieceLowValSpaceL A cfg.hδ p j m‖
  let C : ℝ := (Mg * Cg * B_ch.L + Mv * 2) * (Kcov * Bχ) + 1
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun {T lam} hlam f => ?_⟩
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let fm := bdyPieceRHSL cfg T p j hm f
  let uSp := halfSpaceResolventSp hN e T lam hlam p hpt.ne fm
  have hfm : ‖fm‖ ≤ Kcov * Bχ * ‖f‖ :=
    (norm_bdyPieceRHSL_le cfg T p j hm f).trans (by
      rw [bdyChartRHSL_apply]
      exact norm_chartPullbackCylL_le C_ch B_ch (A.hchart_cLower j) T p hBχ0
        (A.hχBdy_smooth j).continuous.aestronglyMeasurable (ae_of_all _ hBχ.choose_spec.2) f)
  have hsplit : bdyPieceLowCurried cfg T lam hlam p hpt.ne j hm f =
      (bdyPieceLowGradSpaceL A cfg.hδ p j m).compLpL p ν ((wkp2GradL H p).compLpL p ν uSp) +
        (bdyPieceLowValSpaceL A cfg.hδ p j m).compLpL p ν ((wkp2ValL H p).compLpL p ν uSp) :=
    (clm_comp_comp_apply ((bdyPieceLowSpaceOp A cfg.hδ p j m).compLpL p ν)
      (halfSpaceResolventSp hN e T lam hlam p hpt.ne) (bdyPieceRHSL cfg T p j hm) f).trans
      (compLpL_add_comp (bdyPieceLowGradSpaceL A cfg.hδ p j m) (wkp2GradL H p)
        (bdyPieceLowValSpaceL A cfg.hδ p j m) (wkp2ValL H p) uSp)
  have h1 : ‖(bdyPieceLowGradSpaceL A cfg.hδ p j m).compLpL p ν
      ((wkp2GradL H p).compLpL p ν uSp)‖ ≤ Mg * (Cg * B_ch.L * lam ^ (-1 / 2 : ℝ) * ‖fm‖) := by
    have hg1 := hCg e hlam fm
    have heL := norm_fderivPsiEquivAux_symm_le C_ch B_ch (cfg.hcenter j m hm)
    have hg2 : ‖(wkp2GradL H p).compLpL p ν uSp‖ ≤ Cg * B_ch.L * lam ^ (-1 / 2 : ℝ) * ‖fm‖ :=
      hg1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heL hCg0.le)
          (Real.rpow_nonneg hlam.le _))
        (norm_nonneg fm))
    exact (norm_compLpL_le_of_opNorm (bdyPieceLowGradSpaceL A cfg.hδ p j m) le_rfl _).trans
      (mul_le_mul_of_nonneg_left hg2 (norm_nonneg _))
  have h2_val : ‖(wkp2ValL H p).compLpL p ν uSp‖ ≤ 2 * lam⁻¹ * ‖fm‖ := by
    have hval_hs : (wkp2ValL H p).compLpL p ν uSp =
        curryCylOpenL H T p (halfSpaceResolventCyl hN e T lam p hpt.ne fm) := by
      refine eq_curryCylOpenL_of_ae_slice hpt.ne ?_
      filter_upwards [(wkp2ValL H p).coeFn_compLpL uSp,
        value_halfSpaceResolventSp_ae hN e hlam hp1 hpt fm] with t ht1 ht2
      rw [ht1, wkp2ValL_apply]; exact ht2
    exact (le_of_eq ((congrArg norm hval_hs).trans (norm_curryCylOpenL hpt.ne _))).trans
      (norm_halfSpaceResolventCyl_le hN e hlam hpt.ne fm)
  have h2 : ‖(bdyPieceLowValSpaceL A cfg.hδ p j m).compLpL p ν
      ((wkp2ValL H p).compLpL p ν uSp)‖ ≤ Mv * (2 * lam⁻¹ * ‖fm‖) :=
    (norm_compLpL_le_of_opNorm (bdyPieceLowValSpaceL A cfg.hδ p j m) le_rfl _).trans
      (mul_le_mul_of_nonneg_left h2_val (norm_nonneg _))
  have hpow : 0 ≤ lam ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hlam.le _
  have hinv : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
  have h3a : Mg * (Cg * B_ch.L * lam ^ (-1 / 2 : ℝ) * ‖fm‖) ≤
      (Mg * Cg * B_ch.L) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖fm‖ := by
    have hle : lam ^ (-1 / 2 : ℝ) ≤ lam ^ (-1 / 2 : ℝ) + lam⁻¹ := le_add_of_nonneg_right hinv
    have hnn : 0 ≤ Mg * Cg * B_ch.L := by
      have hL : 0 ≤ B_ch.L := by linarith [B_ch.hL]
      positivity
    calc Mg * (Cg * B_ch.L * lam ^ (-1 / 2 : ℝ) * ‖fm‖)
        = (Mg * Cg * B_ch.L) * lam ^ (-1 / 2 : ℝ) * ‖fm‖ := by ring
      _ ≤ (Mg * Cg * B_ch.L) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖fm‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hnn) (norm_nonneg _)
  have h3b : Mv * (2 * lam⁻¹ * ‖fm‖) ≤ (Mv * 2) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖fm‖ := by
    have hle : lam⁻¹ ≤ lam ^ (-1 / 2 : ℝ) + lam⁻¹ := le_add_of_nonneg_left hpow
    calc Mv * (2 * lam⁻¹ * ‖fm‖) = (Mv * 2) * lam⁻¹ * ‖fm‖ := by ring
      _ ≤ (Mv * 2) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖fm‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
            (norm_nonneg _)
  refine (le_of_eq (congrArg norm hsplit)).trans ?_
  calc ‖(bdyPieceLowGradSpaceL A cfg.hδ p j m).compLpL p ν ((wkp2GradL H p).compLpL p ν uSp) +
          (bdyPieceLowValSpaceL A cfg.hδ p j m).compLpL p ν ((wkp2ValL H p).compLpL p ν uSp)‖
      ≤ ‖(bdyPieceLowGradSpaceL A cfg.hδ p j m).compLpL p ν ((wkp2GradL H p).compLpL p ν uSp)‖ +
          ‖(bdyPieceLowValSpaceL A cfg.hδ p j m).compLpL p ν ((wkp2ValL H p).compLpL p ν uSp)‖ :=
        norm_add_le _ _
    _ ≤ Mg * (Cg * B_ch.L * lam ^ (-1 / 2 : ℝ) * ‖fm‖) + Mv * (2 * lam⁻¹ * ‖fm‖) :=
        add_le_add h1 h2
    _ ≤ (Mg * Cg * B_ch.L + Mv * 2) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖fm‖ :=
        (add_le_add h3a h3b).trans_eq (by ring)
    _ ≤ (Mg * Cg * B_ch.L + Mv * 2) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * (Kcov * Bχ * ‖f‖) :=
        mul_le_mul_of_nonneg_left hfm (by
          have hL : 0 ≤ B_ch.L := by linarith [B_ch.hL]
          positivity)
    _ ≤ C * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ := by
        have hle : (Mg * Cg * B_ch.L + Mv * 2) * (Kcov * Bχ) ≤ C := by dsimp only [C]; linarith
        calc (Mg * Cg * B_ch.L + Mv * 2) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * (Kcov * Bχ * ‖f‖)
            = ((Mg * Cg * B_ch.L + Mv * 2) * (Kcov * Bχ)) *
                ((lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖) := by ring
          _ ≤ C * ((lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = C * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ := by ring

end BoundaryBounds

/-! ### Section 4: Boundary Chart Main-Term Assembly -/

section CollarMainTerm

private lemma coeFn_bdyPieceMainCyl {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    (bdyPieceMainCyl cfg T p j hm f : Euc N × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure Ω.1 T]
        fun z => ((A.chart j).U ⊓ Ω : Opens (Euc N)).1.indicator
          (fun x => gridPartWeight cfg j m ((A.chart j).Ψ x) * (A.χBdy j x * f (x, z.2))) z.1 := by
  let C := A.chart j
  let CB := A.chartBounds j
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  let H := upperHalfSpaceOpen N hN
  let hBχ := exists_bound_of_hasCompactSupport_continuous (A.hχBdy_smooth j).continuous
    (A.hχBdy_cpt j)
  have hH_le : parabolicCylinderMeasure WH.1 T ≤ parabolicCylinderMeasure H.1 T := by
    rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
    exact Measure.prod_mono (Measure.restrict_mono (inf_le_right : WH ≤ H) le_rfl) le_rfl
  have h1_WH : (bdyPieceRHSL cfg T p j hm f : Euc N × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure WH.1 T]
        fun z => gridPartWeight cfg j m z.1 * (A.χBdy j (C.Φ z.1) * f (C.Φ z.1, z.2)) := by
    have hpb := coeFn_chartPullbackCylL C CB T p hBχ.choose_spec.1
      (A.hχBdy_smooth j).continuous.aestronglyMeasurable (ae_of_all _ hBχ.choose_spec.2) f
    filter_upwards [ae_mono hH_le (coeFn_bdyPieceWeightCylL cfg T p j hm (bdyChartRHSL A T p j f)),
      ae_mono hH_le hpb, ae_mem_cyl_fst WH T] with z hz1 hz2 hzm
    change (bdyPieceWeightCylL cfg T p j hm (bdyChartRHSL A T p j f) : Euc N × ℝ → ℝ) z = _
    rw [hz1, bdyChartRHSL_apply, hz2, Set.indicator_of_mem hzm]
  have h1_UΩ := ae_comp_cyl_of_cov (normalCollar_cov_domain_to_halfSpace CB) T h1_WH
  have hS_meas : MeasurableSet (UΩ.1 ×ˢ (univ : Set ℝ)) :=
    UΩ.isOpen.measurableSet.prod MeasurableSet.univ
  have hprod_eq : (volume.prod (volume.restrict (Ioo (0 : ℝ) T))).restrict
      (UΩ.1 ×ˢ (univ : Set ℝ)) = parabolicCylinderMeasure UΩ.1 T := by
    rw [parabolicCylinderMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ]
  have hΩ_le : parabolicCylinderMeasure Ω.1 T ≤
      volume.prod (volume.restrict (Ioo (0 : ℝ) T)) := by
    rw [parabolicCylinderMeasure_def]; exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have h1_UΩ' : ∀ᵐ z ∂(volume.prod (volume.restrict (Ioo (0 : ℝ) T))).restrict
      (UΩ.1 ×ˢ (univ : Set ℝ)),
      (bdyPieceRHSL cfg T p j hm f : Euc N × ℝ → ℝ) (C.Ψ z.1, z.2) =
        gridPartWeight cfg j m (C.Ψ z.1) *
          (A.χBdy j (C.Φ (C.Ψ z.1)) * f (C.Φ (C.Ψ z.1), z.2)) := by
    rw [hprod_eq]; exact h1_UΩ
  have h1_Ω : ∀ᵐ z ∂parabolicCylinderMeasure Ω.1 T, z.1 ∈ UΩ.1 →
      (bdyPieceRHSL cfg T p j hm f : Euc N × ℝ → ℝ) (C.Ψ z.1, z.2) =
        gridPartWeight cfg j m (C.Ψ z.1) *
          (A.χBdy j (C.Φ (C.Ψ z.1)) * f (C.Φ (C.Ψ z.1), z.2)) :=
    Filter.Eventually.mono (ae_mono hΩ_le ((ae_restrict_iff' hS_meas).1 h1_UΩ')) fun z hz hx =>
      hz ⟨hx, trivial⟩
  filter_upwards [coeFn_chartPushforwardCylL C CB T p (contDiff_gridEta δ m)
      (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm) (bdyPieceRHSL cfg T p j hm f),
    h1_Ω] with z hz1 hz2
  change (chartPushforwardCylL C CB T p (contDiff_gridEta δ m)
    (hasCompactSupport_gridEta cfg.hδ m) (cfg.hsupp j m hm) (bdyPieceRHSL cfg T p j hm f) :
      Euc N × ℝ → ℝ) z = _
  rw [hz1]
  by_cases hx : z.1 ∈ UΩ.1
  · have hx' : z.1 ∈ ((A.chart j).U ⊓ Ω : Opens (Euc N)).1 := hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', hz2 hx, C.hright hx.1,
      ← mul_assoc, gridEta_mul_gridPartWeight]
  · have hx' : z.1 ∉ ((A.chart j).U ⊓ Ω : Opens (Euc N)).1 := hx
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

theorem coeFn_bdyChartMain {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin A.nBdy)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    ((∑ m ∈ (cfg.S j).attach, bdyPieceMainCyl cfg T p j m.2 f :
        Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure Ω.1 T] fun z => A.χBdy j z.1 * f z := by
  let C := A.chart j
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  have hall : ∀ᵐ z ∂parabolicCylinderMeasure Ω.1 T, ∀ m ∈ (cfg.S j).attach,
      (bdyPieceMainCyl cfg T p j m.2 f : Euc N × ℝ → ℝ) z =
        UΩ.1.indicator
          (fun x => gridPartWeight cfg j m.1 (C.Ψ x) * (A.χBdy j x * f (x, z.2))) z.1 :=
    (ae_ball_iff (cfg.S j).attach.countable_toSet).2 fun m _ =>
      coeFn_bdyPieceMainCyl cfg T p j m.2 f
  filter_upwards [coeFn_finset_sum_lp (cfg.S j).attach (fun m => bdyPieceMainCyl cfg T p j m.2 f),
    hall, ae_mem_cyl_fst Ω T] with z hsum hterms hzΩ
  rw [hsum, Finset.sum_congr rfl fun m hm => hterms m hm]
  by_cases hxUΩ : z.1 ∈ UΩ.1
  · simp_rw [Set.indicator_of_mem hxUΩ]
    rw [← Finset.sum_mul, Finset.sum_attach (cfg.S j) (fun m => gridPartWeight cfg j m (C.Ψ z.1))]
    by_cases h0 : A.χBdy j z.1 = 0
    · simp [h0]
    · have hy_mem : C.Ψ z.1 ∈ C.Ψ '' tsupport (A.χBdy j) := ⟨z.1, subset_tsupport _ h0, rfl⟩
      have hy0 : 0 ≤ C.Ψ z.1 ⟨0, hN⟩ :=
        ((C.hmem (C.Ψ z.1) (C.hmaps_Ψ hxUΩ.1)).1 ((C.hright hxUΩ.1).symm ▸ hxUΩ.2)).le
      rw [sum_gridPartWeight_eq_one cfg j hy_mem hy0, one_mul]
  · simp_rw [Set.indicator_of_notMem hxUΩ, Finset.sum_const_zero]
    have hnotU : z.1 ∉ C.U.1 := fun hU => hxUΩ ⟨hU, hzΩ⟩
    have h0 : A.χBdy j z.1 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hsupp => hnotU (A.hχBdy_supp j hsupp)
    rw [h0, zero_mul]

end CollarMainTerm

end
end TauCeti.PDE
