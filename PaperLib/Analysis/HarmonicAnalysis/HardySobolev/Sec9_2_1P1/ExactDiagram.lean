module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P1.PaleyWiener

/-!
# Commutative Exact Diagram for $b$-Line Hardy–Sobolev and Paley–Wiener Spaces

This module assembles the commutative diagram of continuous linear operators with linearly short
exact rows relating the multiplicative support decomposition of $W_b^{2N, 2}(\mathbb{R}_{>0})$
to the Mellin-side Paley–Wiener and half-plane Hardy–Sobolev spaces:

* **Top row**:
  $$0 \longrightarrow M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})
      \longrightarrow M_{\rho_{a,+}} W_b^{2N, 2}(\mathbb{R}_{>0})
      \longrightarrow M_{\rho_{1,+}} W_b^{2N, 2}(\mathbb{R}_{>0})
      \longrightarrow 0.$$
* **Bottom row**:
  $$0 \longrightarrow \mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)
      \xrightarrow{\;\mathrm{paleyWienerBottomIncl}\;}
      \mathrm{HS}_b^{2N, 2}(\mathbb{C}, (1/a, +\infty))
      \xrightarrow{\;\mathrm{paleyWienerBottomProj}\;}
      H^{2N, 2}(\mathbb{C}_{< b})
      \longrightarrow 0.$$
* **Vertical arrows**: the linear isometric isomorphisms `mellinPaleyWienerEquiv`,
  `bLineMellinUpperEquiv`, and `mellinLeftHalfPlaneEquiv` induced by the Mellin transform.

## Main declarations

* `PaperLib.HardySobolev.bLineSobolevTopIncl`, `PaperLib.HardySobolev.bLineSobolevTopProj`,
  `PaperLib.HardySobolev.bLineSobolevTopSection`.
* `PaperLib.HardySobolev.bLineSobolevTopIncl_isometry`,
  `PaperLib.HardySobolev.bLineSobolevTopIncl_injective`,
  `PaperLib.HardySobolev.isClosed_range_bLineSobolevTopIncl`,
  `PaperLib.HardySobolev.bLineSobolevTopProj_comp_section`,
  `PaperLib.HardySobolev.bLineSobolevTopProj_surjective`,
  `PaperLib.HardySobolev.ker_bLineSobolevTopProj_eq_range_topIncl`,
  `PaperLib.HardySobolev.isOpenMap_bLineSobolevTopProj`.
* `PaperLib.HardySobolev.paleyWienerBottomIncl`, `PaperLib.HardySobolev.paleyWienerBottomProj`.
* `PaperLib.HardySobolev.paleyWienerDiagram_comm_left`,
  `PaperLib.HardySobolev.paleyWienerDiagram_comm_right`.
* `PaperLib.HardySobolev.paleyWienerBottomIncl_isometry`,
  `PaperLib.HardySobolev.paleyWienerBottomIncl_injective`,
  `PaperLib.HardySobolev.isClosed_range_paleyWienerBottomIncl`.
* `PaperLib.HardySobolev.paleyWienerBottomProj_surjective`,
  `PaperLib.HardySobolev.isOpenMap_paleyWienerBottomProj`.
* `PaperLib.HardySobolev.ker_paleyWienerBottomProj_eq_range_bottomIncl`.
-/

public section

noncomputable section

open MeasureTheory Set

open HardySobolev

namespace PaperLib.HardySobolev

/-! ### Top-row support splitting operators and short exactness -/

section TopRowSplitting

/-- Continuous inclusion $M_{[1/a, 1]} W_b^{2N,2}(\mathbb{R}_{>0}) \hookrightarrow
M_{\rho_{a,+}} W_b^{2N,2}(\mathbb{R}_{>0})$. -/
def bLineSobolevTopIncl (b : ℝ) (N : ℕ) (a : ℝ) :
    bLineSobolevIntervalSubmodule b N a →L[ℂ] bLineSobolevUpperSubmodule b N a :=
  lpSupportIncl (bLinePolyMeasure b N) measurableSet_Icc measurableSet_Ici
    Set.Icc_subset_Ici_self

/-- Underlying `BLineSobolevSpace b N` coercion of `bLineSobolevTopIncl`. -/
@[simp]
theorem bLineSobolevTopIncl_coe (b : ℝ) (N : ℕ) (a : ℝ)
    (f : bLineSobolevIntervalSubmodule b N a) :
    (bLineSobolevTopIncl b N a f : BLineSobolevSpace b N) = f.1 :=
  lpSupportIncl_coe (bLinePolyMeasure b N) (measurableSet_Icc (a := a⁻¹) (b := 1))
    (measurableSet_Ici (a := a⁻¹)) Set.Icc_subset_Ici_self f

/-- Continuous projection $M_{\rho_{a,+}} W_b^{2N,2}(\mathbb{R}_{>0}) \twoheadrightarrow
M_{\rho_{1,+}} W_b^{2N,2}(\mathbb{R}_{>0})$ given by $M_{\rho_{1,+}}$. -/
def bLineSobolevTopProj (b : ℝ) (N : ℕ) (a : ℝ) :
    bLineSobolevUpperSubmodule b N a →L[ℂ] bLineSobolevUpperSubmodule b N 1 :=
  lpSupportProj (bLinePolyMeasure b N) measurableSet_Ici
    (measurableSet_Ici (a := (1 : ℝ)⁻¹))

/-- Underlying `BLineSobolevSpace b N` coercion of `bLineSobolevTopProj`. -/
@[simp]
theorem bLineSobolevTopProj_coe (b : ℝ) (N : ℕ) (a : ℝ)
    (f : bLineSobolevUpperSubmodule b N a) :
    (bLineSobolevTopProj b N a f : BLineSobolevSpace b N) =
      bLineSobolevIndicatorProj b N (measurableSet_Ici (a := (1 : ℝ)⁻¹)) f.1 :=
  lpSupportProj_coe (bLinePolyMeasure b N) (measurableSet_Ici (a := a⁻¹))
    (measurableSet_Ici (a := (1 : ℝ)⁻¹)) f

/-- Continuous right inverse section $M_{\rho_{1,+}} W_b^{2N,2}(\mathbb{R}_{>0}) \hookrightarrow
M_{\rho_{a,+}} W_b^{2N,2}(\mathbb{R}_{>0})$ for $a > 1$. -/
def bLineSobolevTopSection (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    bLineSobolevUpperSubmodule b N 1 →L[ℂ] bLineSobolevUpperSubmodule b N a :=
  lpSupportIncl (bLinePolyMeasure b N) (measurableSet_Ici (a := (1 : ℝ)⁻¹)) measurableSet_Ici
    (Set.Ici_subset_Ici.mpr (by simpa only [inv_one] using (inv_lt_one_of_one_lt₀ ha).le))

/-- Underlying `BLineSobolevSpace b N` coercion of `bLineSobolevTopSection`. -/
@[simp]
theorem bLineSobolevTopSection_coe (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (g : bLineSobolevUpperSubmodule b N 1) :
    (bLineSobolevTopSection b N ha g : BLineSobolevSpace b N) = g.1 :=
  lpSupportIncl_coe (bLinePolyMeasure b N) (measurableSet_Ici (a := (1 : ℝ)⁻¹))
    (measurableSet_Ici (a := a⁻¹))
    (Set.Ici_subset_Ici.mpr (by simpa only [inv_one] using (inv_lt_one_of_one_lt₀ ha).le)) g

/-- `bLineSobolevTopIncl b N a` is an isometry. -/
theorem bLineSobolevTopIncl_isometry (b : ℝ) (N : ℕ) (a : ℝ) :
    Isometry (bLineSobolevTopIncl b N a) :=
  lpSupportIncl_isometry (bLinePolyMeasure b N) (measurableSet_Icc (a := a⁻¹) (b := 1))
    (measurableSet_Ici (a := a⁻¹)) Set.Icc_subset_Ici_self

/-- Injectivity of `bLineSobolevTopIncl b N a`. -/
theorem bLineSobolevTopIncl_injective (b : ℝ) (N : ℕ) (a : ℝ) :
    Function.Injective (bLineSobolevTopIncl b N a) :=
  (bLineSobolevTopIncl_isometry b N a).injective

/-- Closedness of the range of `bLineSobolevTopIncl b N a`. -/
theorem isClosed_range_bLineSobolevTopIncl (b : ℝ) (N : ℕ) (a : ℝ) :
    IsClosed (Set.range (bLineSobolevTopIncl b N a)) :=
  (bLineSobolevTopIncl_isometry b N a).isClosedEmbedding.isClosed_range

/-- Right inverse splitting relation `bLineSobolevTopProj ∘ bLineSobolevTopSection = id`. -/
theorem bLineSobolevTopProj_comp_section {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (g : bLineSobolevUpperSubmodule b N 1) :
    bLineSobolevTopProj b N a (bLineSobolevTopSection b N ha g) = g :=
  lpSupportProj_comp_incl_right (bLinePolyMeasure b N) (measurableSet_Ici (a := a⁻¹))
    (measurableSet_Ici (a := (1 : ℝ)⁻¹))
    (Set.Ici_subset_Ici.mpr (by simpa only [inv_one] using (inv_lt_one_of_one_lt₀ ha).le)) g

/-- Surjectivity of the top-row projection `bLineSobolevTopProj` for $a > 1$. -/
theorem bLineSobolevTopProj_surjective {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a) :
    Function.Surjective (bLineSobolevTopProj b N a) :=
  lpSupportProj_surjective (bLinePolyMeasure b N) (measurableSet_Ici (a := a⁻¹))
    (measurableSet_Ici (a := (1 : ℝ)⁻¹))
    (Set.Ici_subset_Ici.mpr (by simpa only [inv_one] using (inv_lt_one_of_one_lt₀ ha).le))

/-- Exactness of the top row at the middle term:
$\ker(M_{\rho_{1,+}}|_{M_{\rho_{a,+}} W_b^{2N,2}}) =
\mathrm{im}(M_{[1/a, 1]} \hookrightarrow M_{\rho_{a,+}})$. -/
theorem ker_bLineSobolevTopProj_eq_range_topIncl {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a) :
    LinearMap.ker (bLineSobolevTopProj b N a).toLinearMap =
      LinearMap.range (bLineSobolevTopIncl b N a).toLinearMap := by
  have hdisj : bLinePolyMeasure b N (Icc a⁻¹ 1 ∩ Ici (1 : ℝ)⁻¹) = 0 :=
    measure_mono_null (fun t ht ↦ by
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, inv_one,
        Set.mem_singleton_iff] at ht ⊢
      exact le_antisymm ht.1.2 ht.2) (bLinePolyMeasure_singleton b N 1)
  have hunion_set : Icc a⁻¹ 1 ∪ Ici (1 : ℝ)⁻¹ = Ici a⁻¹ := by
    have h1a : a⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ ha).le
    ext t
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici, inv_one]
    constructor
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact h1a.trans ht
    · intro ht
      rcases le_or_gt t 1 with hle | hgt
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr hgt.le
  have hunion : Ici a⁻¹ =ᵐ[bLinePolyMeasure b N] Icc a⁻¹ 1 ∪ Ici (1 : ℝ)⁻¹ := by
    rw [hunion_set]
  exact ker_lpSupportProj_eq_range_lpSupportIncl (bLinePolyMeasure b N)
    (measurableSet_Icc (a := a⁻¹) (b := 1)) (measurableSet_Ici (a := (1 : ℝ)⁻¹))
    (measurableSet_Ici (a := a⁻¹)) Set.Icc_subset_Ici_self hdisj hunion

/-- Open mapping property of the top-row projection $M_{\rho_{1,+}}$ (via its isometric right
inverse). -/
theorem isOpenMap_bLineSobolevTopProj {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a) :
    IsOpenMap (bLineSobolevTopProj b N a) :=
  isOpenMap_lpSupportProj (bLinePolyMeasure b N) (measurableSet_Ici (a := a⁻¹))
    (measurableSet_Ici (a := (1 : ℝ)⁻¹))
    (Set.Ici_subset_Ici.mpr (by simpa only [inv_one] using (inv_lt_one_of_one_lt₀ ha).le))

end TopRowSplitting

/-! ### Commutative diagram with short exact rows -/

section CommutativeDiagram

/-- Leftmost horizontal arrow in the bottom row of the Paley–Wiener diagram:
continuous linear inclusion
$\mathrm{PW}_b^{2N, 2}(\mathbb{C}, a) \hookrightarrow
\mathrm{HS}_b^{2N, 2}(\mathbb{C}, (1/a, +\infty))$. -/
def paleyWienerBottomIncl (b : ℝ) (N : ℕ) (a : ℝ) :
    PaleyWienerBLine b N a →L[ℂ] bLineHardySobolevUpperSubmodule b N a :=
  (bLineMellinUpperEquiv b N a).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((bLineSobolevTopIncl b N a).comp
      (mellinPaleyWienerEquiv b N a).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Underlying `BLineHardySobolev b N` coercion of `paleyWienerBottomIncl`. -/
@[simp]
theorem paleyWienerBottomIncl_coe (b : ℝ) (N : ℕ) (a : ℝ) (Φ : PaleyWienerBLine b N a) :
    ((paleyWienerBottomIncl b N a Φ : bLineHardySobolevUpperSubmodule b N a) :
      BLineHardySobolev b N) = Φ.1 := by
  change ((bLineMellinUpperEquiv b N a
      (bLineSobolevTopIncl b N a ((mellinPaleyWienerEquiv b N a).symm Φ)) :
    bLineHardySobolevUpperSubmodule b N a) : BLineHardySobolev b N) = Φ.1
  rw [bLineMellinUpperEquiv_coe, bLineSobolevTopIncl_coe]
  exact (bLineMellinEquiv b N).apply_symm_apply Φ.1

/-- Rightmost horizontal arrow in the bottom row of the Paley–Wiener diagram:
continuous linear surjection
$\mathrm{HS}_b^{2N, 2}(\mathbb{C}, (1/a, +\infty)) \twoheadrightarrow
H^{2N, 2}(\mathbb{C}_{< b})$. -/
def paleyWienerBottomProj (b : ℝ) (N : ℕ) (a : ℝ) :
    bLineHardySobolevUpperSubmodule b N a →L[ℂ] LeftHalfPlaneHardySobolev b N :=
  (mellinLeftHalfPlaneEquiv b N).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((bLineSobolevTopProj b N a).comp
      (bLineMellinUpperEquiv b N a).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- **Left square commutativity** in the Paley–Wiener diagram:
`paleyWienerBottomIncl ∘ mellinPaleyWienerEquiv = bLineMellinUpperEquiv ∘ bLineSobolevTopIncl`. -/
theorem paleyWienerDiagram_comm_left (b : ℝ) (N : ℕ) (a : ℝ)
    (u : bLineSobolevIntervalSubmodule b N a) :
    paleyWienerBottomIncl b N a (mellinPaleyWienerEquiv b N a u) =
      bLineMellinUpperEquiv b N a (bLineSobolevTopIncl b N a u) := by
  simp [paleyWienerBottomIncl]

/-- **Right square commutativity** in the Paley–Wiener diagram:
`paleyWienerBottomProj ∘ bLineMellinUpperEquiv = mellinLeftHalfPlaneEquiv ∘ bLineSobolevTopProj`. -/
theorem paleyWienerDiagram_comm_right (b : ℝ) (N : ℕ) (a : ℝ)
    (f : bLineSobolevUpperSubmodule b N a) :
    paleyWienerBottomProj b N a (bLineMellinUpperEquiv b N a f) =
      mellinLeftHalfPlaneEquiv b N (bLineSobolevTopProj b N a f) := by
  simp [paleyWienerBottomProj]

/-- The bottom-left arrow `paleyWienerBottomIncl` is an isometry, hence injective with closed
range. -/
theorem paleyWienerBottomIncl_isometry (b : ℝ) (N : ℕ) (a : ℝ) :
    Isometry (paleyWienerBottomIncl b N a) := by
  have hfn : (paleyWienerBottomIncl b N a :
      PaleyWienerBLine b N a → bLineHardySobolevUpperSubmodule b N a) =
      (bLineMellinUpperEquiv b N a) ∘ (bLineSobolevTopIncl b N a) ∘
        (mellinPaleyWienerEquiv b N a).symm := by
    ext Φ; rfl
  rw [hfn]
  exact (bLineMellinUpperEquiv b N a).isometry.comp
    ((bLineSobolevTopIncl_isometry b N a).comp (mellinPaleyWienerEquiv b N a).symm.isometry)

/-- Injectivity of the bottom-left inclusion `paleyWienerBottomIncl`. -/
theorem paleyWienerBottomIncl_injective (b : ℝ) (N : ℕ) (a : ℝ) :
    Function.Injective (paleyWienerBottomIncl b N a) :=
  (paleyWienerBottomIncl_isometry b N a).injective

/-- The range of `paleyWienerBottomIncl` is closed in
$\mathrm{HS}_b^{2N, 2}(\mathbb{C}, (1/a, +\infty))$. -/
theorem isClosed_range_paleyWienerBottomIncl (b : ℝ) (N : ℕ) (a : ℝ) :
    IsClosed (Set.range (paleyWienerBottomIncl b N a)) :=
  (paleyWienerBottomIncl_isometry b N a).isClosedEmbedding.isClosed_range

/-- The bottom-right arrow `paleyWienerBottomProj` is surjective for $a > 1$. -/
theorem paleyWienerBottomProj_surjective {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a) :
    Function.Surjective (paleyWienerBottomProj b N a) := by
  have hfn : (paleyWienerBottomProj b N a :
      bLineHardySobolevUpperSubmodule b N a → LeftHalfPlaneHardySobolev b N) =
      (mellinLeftHalfPlaneEquiv b N) ∘ (bLineSobolevTopProj b N a) ∘
        (bLineMellinUpperEquiv b N a).symm := by
    ext Φ; rfl
  rw [hfn]
  exact (mellinLeftHalfPlaneEquiv b N).surjective.comp
    ((bLineSobolevTopProj_surjective ha).comp (bLineMellinUpperEquiv b N a).symm.surjective)

/-- The bottom-right arrow `paleyWienerBottomProj` is an open map for $a > 1$. -/
theorem isOpenMap_paleyWienerBottomProj {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a) :
    IsOpenMap (paleyWienerBottomProj b N a) := by
  have hfn : (paleyWienerBottomProj b N a :
      bLineHardySobolevUpperSubmodule b N a → LeftHalfPlaneHardySobolev b N) =
      (mellinLeftHalfPlaneEquiv b N).toHomeomorph ∘ (bLineSobolevTopProj b N a) ∘
        (bLineMellinUpperEquiv b N a).symm.toHomeomorph := by
    ext Φ; rfl
  rw [hfn]
  exact (mellinLeftHalfPlaneEquiv b N).toHomeomorph.isOpenMap.comp
    ((isOpenMap_bLineSobolevTopProj ha).comp
      (bLineMellinUpperEquiv b N a).symm.toHomeomorph.isOpenMap)

/-- **Exactness of the bottom row** of the Paley–Wiener diagram at the middle term:
$$\ker\big(\mathrm{HS}_b^{2N,2}(\mathbb{C}, (1/a, +\infty)) \to H^{2N,2}(\mathbb{C}_{< b})\big)
  = \mathrm{im}\big(\mathrm{PW}_b^{2N,2}(\mathbb{C}, a) \hookrightarrow
    \mathrm{HS}_b^{2N,2}(\mathbb{C}, (1/a, +\infty))\big).$$ -/
theorem ker_paleyWienerBottomProj_eq_range_bottomIncl {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a) :
    LinearMap.ker (paleyWienerBottomProj b N a).toLinearMap =
      LinearMap.range (paleyWienerBottomIncl b N a).toLinearMap := by
  ext Φ
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  constructor
  · intro hΦ
    have htop_ker : bLineSobolevTopProj b N a ((bLineMellinUpperEquiv b N a).symm Φ) = 0 := by
      apply (mellinLeftHalfPlaneEquiv b N).injective
      simpa [paleyWienerBottomProj] using hΦ
    have hmem_range : (bLineMellinUpperEquiv b N a).symm Φ ∈
        LinearMap.range (bLineSobolevTopIncl b N a).toLinearMap := by
      rw [← ker_bLineSobolevTopProj_eq_range_topIncl ha]
      exact htop_ker
    rcases hmem_range with ⟨u, hu⟩
    have hu' : bLineSobolevTopIncl b N a u = (bLineMellinUpperEquiv b N a).symm Φ := hu
    refine ⟨mellinPaleyWienerEquiv b N a u, ?_⟩
    rw [paleyWienerDiagram_comm_left, hu', LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨Ψ, rfl⟩
    let u := (mellinPaleyWienerEquiv b N a).symm Ψ
    have h1 : paleyWienerBottomIncl b N a Ψ =
        bLineMellinUpperEquiv b N a (bLineSobolevTopIncl b N a u) := by
      simp [paleyWienerBottomIncl, u]
    rw [h1, paleyWienerDiagram_comm_right]
    have h0 : bLineSobolevTopProj b N a (bLineSobolevTopIncl b N a u) = 0 := by
      have hmem : bLineSobolevTopIncl b N a u ∈
          LinearMap.ker (bLineSobolevTopProj b N a).toLinearMap := by
        rw [ker_bLineSobolevTopProj_eq_range_topIncl ha]
        exact ⟨u, rfl⟩
      exact hmem
    rw [h0, map_zero]

end CommutativeDiagram

end PaperLib.HardySobolev
