module

public import PaperLib.Geometry.Integral.FavardLength
public import PaperLib.Geometry.Integral.HadwigerEuler

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Crofton Perimeter, Unit-Square Grid Telescoping, and Hadwiger Valuation Witnesses

Under standard Lean axioms, continuation of `PaperLib.Geometry.Integral.HadwigerEuler`
(re-exported publicly)
completing Hadwiger's additive valuations on the 2D convex ring $\mathcal{R}(\mathbb{R}^2)$
(`EuclideanSpace ℝ (Fin 2)`):

- **Crofton / Hadwiger perimeter** `croftonPerimeter` ($= 2 V_1(K)$), defined as the angular
  integral over $\theta \in (0, \pi)$ of $\int_{\mathbb{R}} \chi_1(K \cap \ell_{\theta, s})\,ds$:
  Cauchy--Favard bridge `croftonPerimeter_of_isCompact_convex`, inclusion--exclusion nerve formula,
  nonnegativity, valuation additivity, unconditional translation invariance, full rigid-motion
  invariance under affine and linear isometries, exact evaluations on closed disks (`2 * π * r`),
  closed axis-aligned rectangles (`2 * (b - a) + 2 * (d - c)`), unit squares (`4`), horizontal and
  vertical line segments (`2 * length`), subadditivity, and the linear disk-union bound
  `croftonPerimeter_biUnion_closedBall_le`.
- **Exact unit-square grid telescoping** (`valuation_bottomEdge_box_eq`,
  `valuation_leftEdge_box_eq`, `valuation_gridBox_eq`, `valuation_squareGrid_eq`) for arbitrary
  `AddCommGroup`-valued additive valuations on `IsConvexRing2D`, specialized to `hadwigerEuler`,
  `croftonPerimeter`, and `MeasureTheory.volume.real` (including the simplified area sum
  `volume_real_squareGrid_eq_sum`).
- **Concrete non-vacuity witnesses**: two disjoint closed unit disks (`hadwigerEuler = 2`), the
  square annulus `squareAnnulus` $= [0, 3]^2 \setminus (1, 2)^2$ (`hadwigerEuler = 0`,
  `croftonPerimeter = 16`), the closed unit disk (`hadwigerEuler = 1`, `croftonPerimeter = 2 * π`),
  and the unit square (`croftonPerimeter = 4`).

## Main declarations

- `planarRot`, `lineSlice`, `lineSliceEuler`, `croftonPerimeter`,
  `croftonPerimeter_of_isCompact_convex`, `croftonPerimeter_biUnion_eq_nerve`,
  `croftonPerimeter_nonneg_of_isClosed`, `croftonPerimeter_union_add_inter`,
  `croftonPerimeter_vadd`, `croftonPerimeter_image_affineIsometryEquiv`,
  `croftonPerimeter_image_linearIsometryEquiv`, `croftonPerimeter_image_planarRot`,
  `croftonPerimeter_closedBall`, `croftonPerimeter_closedRect`, `croftonPerimeter_unitSquare`,
  `croftonPerimeter_horizSegment`, `croftonPerimeter_vertSegment`,
  `croftonPerimeter_biUnion_closedBall_le`
- `gridBox`, `squareGrid`, `squareBox`, `squareBottomEdge`, `squareLeftEdge`,
  `valuation_bottomEdge_box_eq`, `valuation_leftEdge_box_eq`, `valuation_gridBox_eq`,
  `valuation_squareGrid_eq`, `hadwigerEuler_squareGrid_eq`, `croftonPerimeter_squareGrid_eq`,
  `volume_real_union_add_inter`, `volume_real_squareGrid_eq`, `volume_real_squareGrid_eq_sum`
- `hadwigerEuler_two_disjoint_balls`, `squareAnnulus`, `squareAnnulus_eq_diff`,
  `isConvexRing2D_squareAnnulus`, `hadwigerEuler_squareAnnulus`, `croftonPerimeter_squareAnnulus`,
  `hadwigerEuler_unitBall`, `croftonPerimeter_unitBall`, `croftonPerimeter_unitSquare_zero`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Pointwise

private lemma biInter_isCompact_convex_2d {ι : Type*} {s I : Finset ι}
    {F : ι → Set (EuclideanSpace ℝ (Fin 2))}
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i))
    (hI : I ∈ s.powerset.filter Finset.Nonempty) :
    IsCompact (⋂ i ∈ I, F i) ∧ Convex ℝ (⋂ i ∈ I, F i) := by
  rcases Finset.mem_filter.mp hI with ⟨hIpow, i₀, hi₀⟩
  have hsub := Finset.mem_powerset.mp hIpow
  exact ⟨(hF i₀ (hsub hi₀)).1.of_isClosed_subset
      (isClosed_biInter fun i hi ↦ (hF i (hsub hi)).1.isClosed) (Set.biInter_subset_of_mem hi₀),
    convex_iInter fun i ↦ convex_iInter fun hi ↦ (hF i (hsub hi)).2⟩

/-! ### Section 6: Crofton / Hadwiger Perimeter `croftonPerimeter` -/

section CroftonPerimeter

/-- Planar rotation by angle `θ` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRot (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (complexEuclideanEquiv.symm.trans (unitDirLinearIsometryEquiv θ)).trans complexEuclideanEquiv

lemma planarRot_def (θ : ℝ) : planarRot θ =
    (complexEuclideanEquiv.symm.trans (unitDirLinearIsometryEquiv θ)).trans
      complexEuclideanEquiv := rfl

@[simp, grind =] theorem planarRot_apply_planarPt (θ s y : ℝ) :
    planarRot θ (planarPt s y) =
      planarPt (s * Real.cos θ - y * Real.sin θ) (s * Real.sin θ + y * Real.cos θ) := by
  ext i; fin_cases i <;>
    simp [planarRot_def, planarPt_def, Complex.mul_re, Complex.mul_im] <;> ring

/-- 1D line slice of `K` along `{s * u_θ + y * u_θ^⊥ | y ∈ ℝ}`. -/
def lineSlice (K : Set (EuclideanSpace ℝ (Fin 2))) (θ s : ℝ) : Set ℝ :=
  {y | planarPt (s * Real.cos θ - y * Real.sin θ) (s * Real.sin θ + y * Real.cos θ) ∈ K}

lemma lineSlice_def (K : Set (EuclideanSpace ℝ (Fin 2))) (θ s : ℝ) : lineSlice K θ s =
    {y | planarPt (s * Real.cos θ - y * Real.sin θ) (s * Real.sin θ + y * Real.cos θ) ∈ K} := rfl

@[simp, grind =] theorem mem_lineSlice {K : Set (EuclideanSpace ℝ (Fin 2))} {θ s y : ℝ} :
    y ∈ lineSlice K θ s ↔
      planarPt (s * Real.cos θ - y * Real.sin θ) (s * Real.sin θ + y * Real.cos θ) ∈ K := Iff.rfl

theorem lineSlice_eq_slice2D_image_symm (K : Set (EuclideanSpace ℝ (Fin 2))) (θ s : ℝ) :
    lineSlice K θ s = slice2D ((planarRot θ).symm '' K) s := by
  ext y; simp only [mem_lineSlice, mem_slice2D, Set.mem_image]
  refine ⟨fun h ↦ ⟨_, h, ?_⟩, fun ⟨p, hp, hpe⟩ ↦ ?_⟩
  · rw [← planarRot_apply_planarPt, (planarRot θ).symm_apply_apply]
  · rw [← planarRot_apply_planarPt, ← hpe, (planarRot θ).apply_symm_apply]; exact hp

theorem isCompact_lineSlice {C : Set (EuclideanSpace ℝ (Fin 2))} (hc : IsCompact C) (θ s : ℝ) :
    IsCompact (lineSlice C θ s) := by
  rw [lineSlice_eq_slice2D_image_symm]
  exact isCompact_slice2D (hc.image (planarRot θ).symm.continuous) s

theorem convex_lineSlice {C : Set (EuclideanSpace ℝ (Fin 2))} (hcv : Convex ℝ C) (θ s : ℝ) :
    Convex ℝ (lineSlice C θ s) := by
  rw [lineSlice_eq_slice2D_image_symm]
  exact convex_slice2D (hcv.linear_image (planarRot θ).symm.toLinearMap) s

theorem isConvexRing1D_lineSlice {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexRing2D K)
    (θ s : ℝ) : IsConvexRing1D (lineSlice K θ s) := by
  rw [lineSlice_eq_slice2D_image_symm]
  exact isConvexRing1D_slice2D (hK.image_linearIsometryEquiv (planarRot θ).symm) s

theorem lineSlice_vadd (v : EuclideanSpace ℝ (Fin 2)) (K : Set (EuclideanSpace ℝ (Fin 2)))
    (θ s : ℝ) : lineSlice (v +ᵥ K) θ s =
      polarCoordProjOrth θ v +ᵥ lineSlice K θ (s - polarCoordProjUnit θ v) := by
  ext y; simp only [mem_lineSlice, Set.mem_vadd_set, vadd_eq_add]
  have hv0 : polarCoordProjUnit θ v * Real.cos θ - polarCoordProjOrth θ v * Real.sin θ = v 0 := by
    rw [polarCoordProjUnit_eq, polarCoordProjOrth_eq]
    linear_combination v 0 * Real.cos_sq_add_sin_sq θ
  have hv1 : polarCoordProjUnit θ v * Real.sin θ + polarCoordProjOrth θ v * Real.cos θ = v 1 := by
    rw [polarCoordProjUnit_eq, polarCoordProjOrth_eq]
    linear_combination v 1 * Real.cos_sq_add_sin_sq θ
  refine ⟨fun ⟨p, hp, hpe⟩ ↦ ⟨y - polarCoordProjOrth θ v, ?_, by ring⟩, fun ⟨z, hz, hze⟩ ↦ ?_⟩
  · have h0 : v 0 + p 0 = s * Real.cos θ - y * Real.sin θ := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hpe
    have h1 : v 1 + p 1 = s * Real.sin θ + y * Real.cos θ := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hpe
    rwa [show planarPt ((s - polarCoordProjUnit θ v) * Real.cos θ -
        (y - polarCoordProjOrth θ v) * Real.sin θ)
        ((s - polarCoordProjUnit θ v) * Real.sin θ +
        (y - polarCoordProjOrth θ v) * Real.cos θ) = p by
      ext i; fin_cases i
      · change (s - polarCoordProjUnit θ v) * Real.cos θ -
          (y - polarCoordProjOrth θ v) * Real.sin θ = p 0; linarith
      · change (s - polarCoordProjUnit θ v) * Real.sin θ +
          (y - polarCoordProjOrth θ v) * Real.cos θ = p 1; linarith]
  · refine ⟨_, hz, ?_⟩; ext i; fin_cases i
    · change v 0 + ((s - polarCoordProjUnit θ v) * Real.cos θ - z * Real.sin θ) =
        s * Real.cos θ - y * Real.sin θ
      linear_combination (hze ▸ rfl : polarCoordProjOrth θ v + z = y) * (-Real.sin θ) - hv0
    · change v 1 + ((s - polarCoordProjUnit θ v) * Real.sin θ + z * Real.cos θ) =
        s * Real.sin θ + y * Real.cos θ
      linear_combination (hze ▸ rfl : polarCoordProjOrth θ v + z = y) * Real.cos θ - hv1

/-- 1D Euler characteristic of `lineSlice K θ s`. -/
noncomputable def lineSliceEuler (K : Set (EuclideanSpace ℝ (Fin 2))) (θ s : ℝ) : ℤ :=
  eulerChar1D (lineSlice K θ s)

lemma lineSliceEuler_def (K : Set (EuclideanSpace ℝ (Fin 2))) (θ s : ℝ) :
    lineSliceEuler K θ s = eulerChar1D (lineSlice K θ s) := rfl

private lemma lineSlice_nonempty_iff_mem_lineProjCoord (C : Set (EuclideanSpace ℝ (Fin 2)))
    (θ s : ℝ) : (lineSlice C θ s).Nonempty ↔
      s ∈ lineProjCoord θ '' (complexEuclideanEquiv.symm '' C) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨complexEuclideanEquiv.symm _, ⟨_, hy, rfl⟩, ?_⟩
    rw [lineProjCoord_def, complexEuclideanEquiv_symm_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im, planarPt_apply_zero, planarPt_apply_one]
    linear_combination s * Real.cos_sq_add_sin_sq θ
  · rintro ⟨_, ⟨p, hp, rfl⟩, hsp⟩
    rw [lineProjCoord_def, complexEuclideanEquiv_symm_apply] at hsp
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add] at hsp
    refine ⟨polarCoordProjOrth θ p, ?_⟩
    have hp_eq : planarPt (s * Real.cos θ - polarCoordProjOrth θ p * Real.sin θ)
        (s * Real.sin θ + polarCoordProjOrth θ p * Real.cos θ) = p := by
      rw [← hsp, polarCoordProjOrth_eq]; ext i; fin_cases i
      · change (p 0 * Real.cos θ + p 1 * Real.sin θ) * Real.cos θ -
          (-p 0 * Real.sin θ + p 1 * Real.cos θ) * Real.sin θ = p 0
        linear_combination p 0 * Real.cos_sq_add_sin_sq θ
      · change (p 0 * Real.cos θ + p 1 * Real.sin θ) * Real.sin θ +
          (-p 0 * Real.sin θ + p 1 * Real.cos θ) * Real.cos θ = p 1
        linear_combination p 1 * Real.cos_sq_add_sin_sq θ
    change _ ∈ C; rwa [hp_eq]

theorem lineSliceEuler_of_isCompact_convex {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hc : IsCompact C) (hcv : Convex ℝ C) (θ s : ℝ) : (lineSliceEuler C θ s : ℝ) =
      (lineProjCoord θ '' (complexEuclideanEquiv.symm '' C)).indicator (fun _ ↦ (1 : ℝ)) s := by
  rw [lineSliceEuler_def, eulerChar1D_of_isCompact_convex (isCompact_lineSlice hc θ s)
    (convex_lineSlice hcv θ s)]
  by_cases hne : (lineSlice C θ s).Nonempty
  · rw [nonemptyIndicator_of_nonempty hne,
      Set.indicator_of_mem ((lineSlice_nonempty_iff_mem_lineProjCoord C θ s).mp hne)]; norm_num
  · rw [nonemptyIndicator_of_not_nonempty hne,
      Set.indicator_of_notMem (mt (lineSlice_nonempty_iff_mem_lineProjCoord C θ s).mpr hne)]
    norm_num

theorem integrable_lineSliceEuler_of_isCompact_convex {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hc : IsCompact C) (hcv : Convex ℝ C) (θ : ℝ) :
    Integrable (fun s : ℝ ↦ (lineSliceEuler C θ s : ℝ)) volume := by
  have hcp : IsCompact (lineProjCoord θ '' (complexEuclideanEquiv.symm '' C)) :=
    (hc.image complexEuclideanEquiv.symm.continuous).image (continuous_lineProjCoord θ)
  have hlt : volume (lineProjCoord θ '' (complexEuclideanEquiv.symm '' C)) < ⊤ :=
    hcp.measure_lt_top
  rw [show (fun s : ℝ ↦ (lineSliceEuler C θ s : ℝ)) =
      (lineProjCoord θ '' (complexEuclideanEquiv.symm '' C)).indicator (fun _ ↦ (1 : ℝ)) from
    funext (lineSliceEuler_of_isCompact_convex hc hcv θ)]
  exact (integrable_indicator_iff hcp.measurableSet).mpr
    (integrableOn_const (C := (1 : ℝ)) (hs := hlt.ne))

theorem integral_lineSliceEuler_of_isCompact_convex {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hc : IsCompact C) (hcv : Convex ℝ C) (θ : ℝ) :
    ∫ s : ℝ, (lineSliceEuler C θ s : ℝ) =
      volume.real (lineProjCoord θ '' (complexEuclideanEquiv.symm '' C)) := by
  have hcp : IsCompact (lineProjCoord θ '' (complexEuclideanEquiv.symm '' C)) :=
    (hc.image complexEuclideanEquiv.symm.continuous).image (continuous_lineProjCoord θ)
  rw [show (fun s : ℝ ↦ (lineSliceEuler C θ s : ℝ)) =
      (lineProjCoord θ '' (complexEuclideanEquiv.symm '' C)).indicator (fun _ ↦ (1 : ℝ)) from
    funext (lineSliceEuler_of_isCompact_convex hc hcv θ),
    integral_indicator hcp.measurableSet, setIntegral_const, smul_eq_mul, mul_one]

theorem lineSliceEuler_biUnion_eq_sum {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i)) (θ t : ℝ) :
    lineSliceEuler (⋃ i ∈ s, F i) θ t = ∑ I ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (I.card + 1) * lineSliceEuler (⋂ i ∈ I, F i) θ t := by
  have hun : lineSlice (⋃ i ∈ s, F i) θ t = ⋃ i ∈ s, lineSlice (F i) θ t := by ext; simp
  rw [lineSliceEuler_def, hun, eulerChar1D_biUnion_eq_nerve s (fun i ↦ lineSlice (F i) θ t)
    fun i hi ↦ ⟨isCompact_lineSlice (hF i hi).1 θ t, convex_lineSlice (hF i hi).2 θ t⟩]
  refine Finset.sum_congr rfl fun I hI ↦ congrArg _ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_2d hF hI
  rw [lineSliceEuler_def, eulerChar1D_of_isCompact_convex (isCompact_lineSlice hc θ t)
    (convex_lineSlice hcv θ t), show lineSlice (⋂ i ∈ I, F i) θ t =
      ⋂ i ∈ I, lineSlice (F i) θ t by ext; simp]

theorem integrable_lineSliceEuler {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexRing2D K)
    (θ : ℝ) : Integrable (fun s : ℝ ↦ (lineSliceEuler K θ s : ℝ)) volume := by
  rcases hK with ⟨s, hs, rfl⟩
  have hfun : (fun t : ℝ ↦ (lineSliceEuler (⋃ C ∈ s, C) θ t : ℝ)) = fun t ↦
      ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (I.card + 1) * (lineSliceEuler (⋂ C ∈ I, C) θ t : ℝ) := funext fun t ↦ by
    have h := lineSliceEuler_biUnion_eq_sum s id hs θ t
    exact_mod_cast h
  rw [hfun]
  exact integrable_finsetSum _ fun I hI ↦ let ⟨hc, hcv⟩ := biInter_isCompact_convex_2d hs hI
    (integrable_lineSliceEuler_of_isCompact_convex hc hcv θ).const_mul _

theorem integrableOn_integral_lineSliceEuler {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) :
    IntegrableOn (fun θ : ℝ ↦ ∫ s : ℝ, (lineSliceEuler K θ s : ℝ)) (Set.Ioo 0 Real.pi) volume := by
  rcases hK with ⟨s, hs, rfl⟩
  have hfun : (fun θ : ℝ ↦ ∫ t : ℝ, (lineSliceEuler (⋃ C ∈ s, C) θ t : ℝ)) = fun θ ↦
      ∑ I ∈ s.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (I.card + 1) *
        volume.real (lineProjCoord θ '' (complexEuclideanEquiv.symm '' (⋂ C ∈ I, C))) :=
    funext fun θ ↦ by
      have ht : (fun t : ℝ ↦ (lineSliceEuler (⋃ C ∈ s, C) θ t : ℝ)) = fun t ↦
          ∑ I ∈ s.powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (I.card + 1) * (lineSliceEuler (⋂ C ∈ I, C) θ t : ℝ) := funext fun t ↦ by
        have h := lineSliceEuler_biUnion_eq_sum s id hs θ t
        exact_mod_cast h
      rw [ht, integral_finsetSum _ fun I hI ↦ let ⟨hc, hcv⟩ := biInter_isCompact_convex_2d hs hI
        (integrable_lineSliceEuler_of_isCompact_convex hc hcv θ).const_mul _]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_2d hs hI
      rw [integral_const_mul, integral_lineSliceEuler_of_isCompact_convex hc hcv θ]
  rw [hfun]
  exact integrable_finsetSum _ fun I hI ↦
    let ⟨hc, _⟩ := biInter_isCompact_convex_2d hs hI
    ((integrableOn_volume_real_image_lineProjCoord_of_isCompact
      (hc.image complexEuclideanEquiv.symm.continuous)).mono_set
        Set.Ioo_subset_Icc_self).const_mul _

/-- Crofton / Hadwiger perimeter `= 2 V_1(K)` on `IsConvexRing2D`. -/
noncomputable def croftonPerimeter (K : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ θ in Set.Ioo 0 Real.pi, ∫ s : ℝ, (lineSliceEuler K θ s : ℝ)

lemma croftonPerimeter_def (K : Set (EuclideanSpace ℝ (Fin 2))) :
    croftonPerimeter K = ∫ θ in Set.Ioo 0 Real.pi, ∫ s : ℝ, (lineSliceEuler K θ s : ℝ) := rfl

@[simp, grind =] theorem croftonPerimeter_empty :
    croftonPerimeter (∅ : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  simp [croftonPerimeter_def, lineSliceEuler_def, lineSlice_def]

/-- Cauchy--Favard identity: for compact convex `C`, `croftonPerimeter C = π * Fav(C)`. -/
theorem croftonPerimeter_of_isCompact_convex {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hc : IsCompact C) (hcv : Convex ℝ C) :
    croftonPerimeter C = Real.pi * favardLength (complexEuclideanEquiv.symm '' C) := by
  have hcp := hc.image complexEuclideanEquiv.symm.continuous
  rw [croftonPerimeter_def, show (fun θ ↦ ∫ s : ℝ, (lineSliceEuler C θ s : ℝ)) =
      fun θ ↦ volume.real (lineProjCoord θ '' (complexEuclideanEquiv.symm '' C)) from
    funext (integral_lineSliceEuler_of_isCompact_convex hc hcv),
    setIntegral_congr_set Ioo_ae_eq_Icc, favardLength_eq_integral_of_isCompact hcp,
    ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]

@[simp, grind =] theorem croftonPerimeter_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    croftonPerimeter ({p} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  rw [croftonPerimeter_of_isCompact_convex isCompact_singleton (convex_singleton p),
    Set.image_singleton, favardLength_singleton, mul_zero]

/-- Exact inclusion--exclusion formula for `croftonPerimeter` on finite unions of convex bodies. -/
theorem croftonPerimeter_biUnion_eq_nerve {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i)) :
    croftonPerimeter (⋃ i ∈ s, F i) = ∑ I ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℝ) ^ (I.card + 1) * croftonPerimeter (⋂ i ∈ I, F i) := by
  have hθ : (fun θ ↦ ∫ t : ℝ, (lineSliceEuler (⋃ i ∈ s, F i) θ t : ℝ)) =
      fun θ ↦ ∑ I ∈ s.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (I.card + 1) *
        ∫ t : ℝ, (lineSliceEuler (⋂ i ∈ I, F i) θ t : ℝ) := funext fun θ ↦ by
    have ht : (fun t : ℝ ↦ (lineSliceEuler (⋃ i ∈ s, F i) θ t : ℝ)) = fun t ↦
        ∑ I ∈ s.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (I.card + 1) * (lineSliceEuler (⋂ i ∈ I, F i) θ t : ℝ) := funext fun t ↦ by
      have h := lineSliceEuler_biUnion_eq_sum s F hF θ t
      exact_mod_cast h
    rw [ht, integral_finsetSum _ fun I hI ↦ let ⟨hc, hcv⟩ := biInter_isCompact_convex_2d hF hI
      (integrable_lineSliceEuler_of_isCompact_convex hc hcv θ).const_mul _]
    exact Finset.sum_congr rfl fun I _ ↦ integral_const_mul _ _
  rw [croftonPerimeter_def, hθ, integral_finsetSum _ fun I hI ↦
    let ⟨hc, hcv⟩ := biInter_isCompact_convex_2d hF hI
    (integrableOn_integral_lineSliceEuler (isConvexRing_of_isCompact_convex hc hcv)).const_mul _]
  exact Finset.sum_congr rfl fun I _ ↦ integral_const_mul _ _

theorem croftonPerimeter_nonneg_of_isClosed {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsClosed K) : 0 ≤ croftonPerimeter K :=
  setIntegral_nonneg measurableSet_Ioo fun θ _ ↦ integral_nonneg fun s ↦ by
    have hcl : IsClosed (lineSlice K θ s) := by
      have hcont : Continuous (fun y : ℝ ↦ planarPt (s * Real.cos θ - y * Real.sin θ)
          (s * Real.sin θ + y * Real.cos θ)) := by fun_prop
      exact hK.preimage hcont
    simp only [Pi.zero_apply, lineSliceEuler_def]
    exact_mod_cast eulerChar1D_nonneg_of_isClosed hcl

theorem croftonPerimeter_nonneg {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexRing2D K) :
    0 ≤ croftonPerimeter K := croftonPerimeter_nonneg_of_isClosed hK.isClosed

/-- Valuation additivity of `croftonPerimeter` on `IsConvexRing2D`. -/
theorem croftonPerimeter_union_add_inter {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsConvexRing2D A) (hB : IsConvexRing2D B) :
    croftonPerimeter (A ∪ B) + croftonPerimeter (A ∩ B) =
      croftonPerimeter A + croftonPerimeter B := by
  simp only [croftonPerimeter_def]
  rw [← integral_add (integrableOn_integral_lineSliceEuler (hA.union hB))
        (integrableOn_integral_lineSliceEuler (hA.inter hB)),
      ← integral_add (integrableOn_integral_lineSliceEuler hA)
        (integrableOn_integral_lineSliceEuler hB)]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [← integral_add (integrable_lineSliceEuler (hA.union hB) θ)
        (integrable_lineSliceEuler (hA.inter hB) θ),
      ← integral_add (integrable_lineSliceEuler hA θ) (integrable_lineSliceEuler hB θ)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  have h := eulerChar1D_union_add_inter (isConvexRing1D_lineSlice hA θ s)
    (isConvexRing1D_lineSlice hB θ s)
  have hun : lineSlice (A ∪ B) θ s = lineSlice A θ s ∪ lineSlice B θ s := rfl
  have hin : lineSlice (A ∩ B) θ s = lineSlice A θ s ∩ lineSlice B θ s := rfl
  simp only [lineSliceEuler_def, hun, hin]; exact_mod_cast h

theorem croftonPerimeter_union_of_disjoint {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsConvexRing2D A) (hB : IsConvexRing2D B) (hd : Disjoint A B) :
    croftonPerimeter (A ∪ B) = croftonPerimeter A + croftonPerimeter B := by
  have h := croftonPerimeter_union_add_inter hA hB
  rw [hd.inter_eq, croftonPerimeter_empty, add_zero] at h; exact h

theorem croftonPerimeter_union_le {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsConvexRing2D A) (hB : IsConvexRing2D B) :
    croftonPerimeter (A ∪ B) ≤ croftonPerimeter A + croftonPerimeter B := by
  linarith [croftonPerimeter_union_add_inter hA hB, croftonPerimeter_nonneg (hA.inter hB)]

/-- Unconditional translation invariance of `croftonPerimeter`. -/
theorem croftonPerimeter_vadd (v : EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) : croftonPerimeter (v +ᵥ K) = croftonPerimeter K := by
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [show (fun s : ℝ ↦ (lineSliceEuler (v +ᵥ K) θ s : ℝ)) =
      fun s ↦ (lineSliceEuler K θ (s - polarCoordProjUnit θ v) : ℝ) from funext fun s ↦ by
    rw [lineSliceEuler_def, lineSliceEuler_def, lineSlice_vadd, eulerChar1D_vadd]]
  exact integral_sub_right_eq_self (fun s : ℝ ↦ (lineSliceEuler K θ s : ℝ))
    (polarCoordProjUnit θ v)

/-- Full rigid-motion invariance of `croftonPerimeter` on `IsConvexRing2D`. -/
theorem croftonPerimeter_image_affineIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    croftonPerimeter (e '' K) = croftonPerimeter K := by
  rcases hK with ⟨s, hs, rfl⟩
  have h1 := croftonPerimeter_biUnion_eq_nerve s (fun C ↦ e '' C)
    (fun C hC ↦ ⟨(hs C hC).1.image e.continuous, (hs C hC).2.affine_image e.toAffineMap⟩)
  have h2 := croftonPerimeter_biUnion_eq_nerve s id hs
  rw [Set.image_iUnion₂, h1, show croftonPerimeter (⋃ C ∈ s, C) =
      ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (I.card + 1) * croftonPerimeter (⋂ C ∈ I, C) from h2]
  refine Finset.sum_congr rfl fun I hI ↦ congrArg _ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_2d hs hI
  have himg : ⋂ C ∈ I, e '' C = e '' (⋂ C ∈ I, C) := by
    ext x; simp only [Set.mem_iInter, Set.mem_image]
    refine ⟨fun h ↦ ⟨e.symm x, fun C hC ↦ ?_, e.apply_symm_apply x⟩,
      fun ⟨y, hy, hyx⟩ C hC ↦ ⟨y, hy C hC, hyx⟩⟩
    rcases h C hC with ⟨y, hy, hyx⟩; simpa [← hyx] using hy
  rw [himg, croftonPerimeter_of_isCompact_convex (hc.image e.continuous)
      (hcv.affine_image e.toAffineMap), croftonPerimeter_of_isCompact_convex hc hcv]
  let fC : ℂ ≃ᵢ ℂ := (complexEuclideanEquiv.toIsometryEquiv.trans e.toIsometryEquiv).trans
    complexEuclideanEquiv.symm.toIsometryEquiv
  have hf : complexEuclideanEquiv.symm '' (e '' (⋂ C ∈ I, C)) =
      fC '' (complexEuclideanEquiv.symm '' (⋂ C ∈ I, C)) := by
    rw [← Set.image_comp, ← Set.image_comp]
    refine congrArg (· '' (⋂ C ∈ I, C)) (funext fun x ↦ ?_)
    change complexEuclideanEquiv.symm (e x) =
      complexEuclideanEquiv.symm (e (complexEuclideanEquiv (complexEuclideanEquiv.symm x)))
    rw [complexEuclideanEquiv.apply_symm_apply]
  rw [hf, favardLength_image_isometryEquiv]

theorem croftonPerimeter_image_linearIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    croftonPerimeter (e '' K) = croftonPerimeter K :=
  croftonPerimeter_image_affineIsometryEquiv hK e.toAffineIsometryEquiv

theorem croftonPerimeter_image_planarRot {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) (θ : ℝ) : croftonPerimeter (planarRot θ '' K) = croftonPerimeter K :=
  croftonPerimeter_image_linearIsometryEquiv hK (planarRot θ)

/-- Exact Crofton perimeter of a closed disk: `2 * π * r` for `0 ≤ r`. -/
theorem croftonPerimeter_closedBall (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    croftonPerimeter (Metric.closedBall x r) = 2 * Real.pi * r := by
  have himg : complexEuclideanEquiv.symm '' Metric.closedBall x r =
      Metric.closedBall (complexEuclideanEquiv.symm x) r :=
    complexEuclideanEquiv.symm.toIsometryEquiv.image_closedBall x r
  rw [croftonPerimeter_of_isCompact_convex (isCompact_closedBall x r) (convex_closedBall x r),
    himg, favardLength_closedBall_of_nonneg _ hr]; ring

private lemma max_zero_sub_min_zero (x : ℝ) : max x 0 - min x 0 = |x| := by
  rcases le_total x 0 with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg]

private lemma lineProjCoord_image_closedRect_zero {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) (θ : ℝ) :
    lineProjCoord θ '' (complexEuclideanEquiv.symm '' closedRect 0 L 0 H) =
      Set.Icc (min (L * Real.cos θ) 0 + min (H * Real.sin θ) 0)
        (max (L * Real.cos θ) 0 + max (H * Real.sin θ) 0) := by
  have hcv : Convex ℝ (lineProjCoord θ '' (complexEuclideanEquiv.symm '' closedRect 0 L 0 H)) :=
    ((convex_closedRect 0 L 0 H).linear_image complexEuclideanEquiv.symm.toLinearMap).linear_image
      (lineProjCoordCLM θ).toLinearMap
  have heval : ∀ x y, lineProjCoord θ (complexEuclideanEquiv.symm (planarPt x y)) =
      x * Real.cos θ + y * Real.sin θ := fun x y ↦ by
    simp [lineProjCoord_def, complexEuclideanEquiv_symm_apply, planarPt_def]
  have hlo : min (L * Real.cos θ) 0 + min (H * Real.sin θ) 0 ∈
      lineProjCoord θ '' (complexEuclideanEquiv.symm '' closedRect 0 L 0 H) := by
    let x := if 0 ≤ Real.cos θ then (0 : ℝ) else L
    let y := if 0 ≤ Real.sin θ then (0 : ℝ) else H
    have hmem : planarPt x y ∈ closedRect 0 L 0 H := by
      simp only [mem_closedRect, planarPt_apply_zero, planarPt_apply_one, x, y]
      exact ⟨by split_ifs <;> linarith, by split_ifs <;> linarith,
        by split_ifs <;> linarith, by split_ifs <;> linarith⟩
    refine ⟨_, ⟨planarPt x y, hmem, rfl⟩, ?_⟩
    rw [heval]; dsimp only [x, y]
    by_cases hc : 0 ≤ Real.cos θ <;> by_cases hs : 0 ≤ Real.sin θ
    · simp only [hc, hs, ↓reduceIte, zero_mul, add_zero, min_eq_right (mul_nonneg hL hc),
        min_eq_right (mul_nonneg hH hs)]
    · have hs' : H * Real.sin θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH (le_of_not_ge hs)
      simp only [hc, hs, ↓reduceIte, zero_mul, zero_add, min_eq_right (mul_nonneg hL hc),
        min_eq_left hs']
    · have hc' : L * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL (le_of_not_ge hc)
      simp only [hc, hs, ↓reduceIte, zero_mul, add_zero, min_eq_left hc',
        min_eq_right (mul_nonneg hH hs)]
    · have hc' : L * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL (le_of_not_ge hc)
      have hs' : H * Real.sin θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH (le_of_not_ge hs)
      simp only [hc, hs, ↓reduceIte, min_eq_left hc', min_eq_left hs']
  have hhi : max (L * Real.cos θ) 0 + max (H * Real.sin θ) 0 ∈
      lineProjCoord θ '' (complexEuclideanEquiv.symm '' closedRect 0 L 0 H) := by
    let x := if 0 ≤ Real.cos θ then L else (0 : ℝ)
    let y := if 0 ≤ Real.sin θ then H else (0 : ℝ)
    have hmem : planarPt x y ∈ closedRect 0 L 0 H := by
      simp only [mem_closedRect, planarPt_apply_zero, planarPt_apply_one, x, y]
      exact ⟨by split_ifs <;> linarith, by split_ifs <;> linarith,
        by split_ifs <;> linarith, by split_ifs <;> linarith⟩
    refine ⟨_, ⟨planarPt x y, hmem, rfl⟩, ?_⟩
    rw [heval]; dsimp only [x, y]
    by_cases hc : 0 ≤ Real.cos θ <;> by_cases hs : 0 ≤ Real.sin θ
    · simp only [hc, hs, ↓reduceIte, max_eq_left (mul_nonneg hL hc),
        max_eq_left (mul_nonneg hH hs)]
    · have hs' : H * Real.sin θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH (le_of_not_ge hs)
      simp only [hc, hs, ↓reduceIte, zero_mul, add_zero, max_eq_left (mul_nonneg hL hc),
        max_eq_right hs']
    · have hc' : L * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL (le_of_not_ge hc)
      simp only [hc, hs, ↓reduceIte, zero_mul, zero_add, max_eq_right hc',
        max_eq_left (mul_nonneg hH hs)]
    · have hc' : L * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL (le_of_not_ge hc)
      have hs' : H * Real.sin θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH (le_of_not_ge hs)
      simp only [hc, hs, ↓reduceIte, zero_mul, add_zero, max_eq_right hc', max_eq_right hs']
  refine Set.Subset.antisymm ?_ (hcv.ordConnected.out hlo hhi)
  rintro _ ⟨_, ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩, rfl⟩
  rw [← planarPt_eta p, heval]
  have hc : min (L * Real.cos θ) 0 ≤ p 0 * Real.cos θ ∧
      p 0 * Real.cos θ ≤ max (L * Real.cos θ) 0 := by
    by_cases h : 0 ≤ Real.cos θ
    · rw [min_eq_right (mul_nonneg hL h), max_eq_left (mul_nonneg hL h)]; constructor <;> nlinarith
    · push Not at h; rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
      constructor <;> nlinarith
  have hs : min (H * Real.sin θ) 0 ≤ p 1 * Real.sin θ ∧
      p 1 * Real.sin θ ≤ max (H * Real.sin θ) 0 := by
    by_cases h : 0 ≤ Real.sin θ
    · rw [min_eq_right (mul_nonneg hH h), max_eq_left (mul_nonneg hH h)]; constructor <;> nlinarith
    · push Not at h; rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
      constructor <;> nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Exact Crofton perimeter of a closed axis-aligned rectangle `[a, b] × [c, d]`. -/
theorem croftonPerimeter_closedRect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    croftonPerimeter (closedRect a b c d) = 2 * (b - a) + 2 * (d - c) := by
  set L := b - a; set H := d - c
  have hL : 0 ≤ L := sub_nonneg.mpr hab; have hH : 0 ≤ H := sub_nonneg.mpr hcd
  have htr : closedRect a b c d = planarPt a c +ᵥ closedRect 0 L 0 H := by
    ext p; simp only [mem_closedRect, Set.mem_vadd_set, vadd_eq_add]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨planarPt (p 0 - a) (p 1 - c), ?_,
      by ext i; fin_cases i <;> simp [planarPt_def]⟩, fun ⟨q, ⟨h1, h2, h3, h4⟩, hqe⟩ ↦ ?_⟩
    · simp only [planarPt_apply_zero, planarPt_apply_one]; exact ⟨by linarith, by linarith,
        by linarith, by linarith⟩
    · have h0 := congrArg (fun r : EuclideanSpace ℝ (Fin 2) ↦ r 0) hqe
      have h1' := congrArg (fun r : EuclideanSpace ℝ (Fin 2) ↦ r 1) hqe
      change a + q 0 = p 0 at h0; change c + q 1 = p 1 at h1'
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [htr, croftonPerimeter_vadd,
    croftonPerimeter_of_isCompact_convex (isCompact_closedRect 0 L 0 H) (convex_closedRect 0 L 0 H),
    favardLength_eq_integral_of_isCompact
      ((isCompact_closedRect 0 L 0 H).image complexEuclideanEquiv.symm.continuous),
    ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  let V : Set ℂ := (Complex.I * ·) '' horizSegment H
  have hVcp : IsCompact V := (isCompact_horizSegment H).image (by fun_prop)
  have hhor : ∀ θ, volume.real (lineProjCoord θ '' horizSegment L) = L * |Real.cos θ| := fun θ ↦ by
    have heq : horizSegment L = complexEuclideanEquiv.symm '' closedRect 0 L 0 0 := by
      ext z; simp only [horizSegment_def, Set.mem_image, Set.mem_Icc, mem_closedRect]
      refine ⟨fun ⟨x, ⟨h1, h2⟩, hzx⟩ ↦ ⟨planarPt x 0, ⟨by simpa using h1, by simpa using h2,
        le_rfl, le_rfl⟩, ?_⟩, fun ⟨p, ⟨h1, h2, h3, h4⟩, hzp⟩ ↦ ⟨p 0, ⟨h1, h2⟩, ?_⟩⟩
      · subst hzx; simp [complexEuclideanEquiv_symm_apply, planarPt_def]
      · rw [← hzp, complexEuclideanEquiv_symm_apply, le_antisymm h4 h3]; simp
    rw [heq, lineProjCoord_image_closedRect_zero hL le_rfl θ,
      Real.volume_real_Icc_of_le (add_le_add min_le_max min_le_max)]
    simp only [zero_mul, min_self, max_self, add_zero]
    rw [max_zero_sub_min_zero, abs_mul, abs_of_nonneg hL]
  have hver : ∀ θ, volume.real (lineProjCoord θ '' V) = H * |Real.sin θ| := fun θ ↦ by
    have heq : V = complexEuclideanEquiv.symm '' closedRect 0 0 0 H := by
      ext z; simp only [V, horizSegment_def, Set.mem_image, Set.mem_Icc, mem_closedRect]
      refine ⟨fun ⟨_, ⟨y, ⟨h1, h2⟩, rfl⟩, hzy⟩ ↦ ⟨planarPt 0 y, ⟨le_rfl, le_rfl, by simpa using h1,
        by simpa using h2⟩, ?_⟩, fun ⟨p, ⟨h1, h2, h3, h4⟩, hzp⟩ ↦ ⟨(p 1 : ℂ),
        ⟨p 1, ⟨h3, h4⟩, rfl⟩, ?_⟩⟩
      · subst hzy; simp [complexEuclideanEquiv_symm_apply, planarPt_def, mul_comm]
      · rw [← hzp, complexEuclideanEquiv_symm_apply, le_antisymm h2 h1]; simp [mul_comm]
    rw [heq, lineProjCoord_image_closedRect_zero le_rfl hH θ,
      Real.volume_real_Icc_of_le (add_le_add min_le_max min_le_max)]
    simp only [zero_mul, min_self, max_self, zero_add]
    rw [max_zero_sub_min_zero, abs_mul, abs_of_nonneg hH]
  have hsplit : ∀ θ, volume.real (lineProjCoord θ ''
      (complexEuclideanEquiv.symm '' closedRect 0 L 0 H)) =
      volume.real (lineProjCoord θ '' horizSegment L) + volume.real (lineProjCoord θ '' V) :=
    fun θ ↦ by
      rw [lineProjCoord_image_closedRect_zero hL hH θ, Real.volume_real_Icc_of_le
        (add_le_add min_le_max min_le_max), hhor θ, hver θ]
      have h1 := max_zero_sub_min_zero (L * Real.cos θ)
      have h2 := max_zero_sub_min_zero (H * Real.sin θ)
      rw [abs_mul, abs_of_nonneg hL] at h1; rw [abs_mul, abs_of_nonneg hH] at h2
      linarith
  simp_rw [hsplit]
  rw [integral_add (integrableOn_volume_real_image_lineProjCoord_of_isCompact
        (isCompact_horizSegment L))
      (integrableOn_volume_real_image_lineProjCoord_of_isCompact hVcp)]
  have h1 := favardLength_eq_integral_of_isCompact (isCompact_horizSegment L)
  have h2 := favardLength_eq_integral_of_isCompact hVcp
  rw [favardLength_horizSegment_of_nonneg hL] at h1
  rw [show favardLength V = 2 / Real.pi * H by
    rw [show V = (Complex.I * ·) '' horizSegment H from rfl, favardLength_image_mul_left,
      Complex.norm_I, one_mul, favardLength_horizSegment_of_nonneg hH]] at h2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at h1 h2; linarith

theorem croftonPerimeter_unitSquare (k : ℤ × ℤ) : croftonPerimeter (unitSquare k) = 4 := by
  rw [unitSquare_def, croftonPerimeter_closedRect (by linarith) (by linarith)]; ring

theorem croftonPerimeter_horizSegment {a b c : ℝ} (hab : a ≤ b) :
    croftonPerimeter (closedRect a b c c) = 2 * (b - a) := by
  rw [croftonPerimeter_closedRect hab le_rfl]; ring

theorem croftonPerimeter_vertSegment {a c d : ℝ} (hcd : c ≤ d) :
    croftonPerimeter (closedRect a a c d) = 2 * (d - c) := by
  rw [croftonPerimeter_closedRect le_rfl hcd]; ring

theorem croftonPerimeter_bottomEdge (k : ℤ × ℤ) : croftonPerimeter (bottomEdge k) = 2 := by
  rw [bottomEdge_def, croftonPerimeter_horizSegment (by linarith)]; ring

theorem croftonPerimeter_leftEdge (k : ℤ × ℤ) : croftonPerimeter (leftEdge k) = 2 := by
  rw [leftEdge_def, croftonPerimeter_vertSegment (by linarith)]; ring

/-- Linear perimeter bound on finite unions of equal-radius closed disks. -/
theorem croftonPerimeter_biUnion_closedBall_le (ω : Finset (EuclideanSpace ℝ (Fin 2))) {r : ℝ}
    (hr : 0 ≤ r) : croftonPerimeter (⋃ x ∈ ω, Metric.closedBall x r) ≤
      2 * Real.pi * r * (ω.card : ℝ) := by
  classical induction ω using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [show (⋃ y ∈ insert x s, Metric.closedBall y r) =
        Metric.closedBall x r ∪ ⋃ y ∈ s, Metric.closedBall y r by ext; simp,
      Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    have hle := croftonPerimeter_union_le (isConvexRing_closedBall x r)
      (isConvexRing2D_biUnion_closedBall s r)
    rw [croftonPerimeter_closedBall x hr] at hle; linarith

end CroftonPerimeter

/-! ### Section 7: Exact Unit-Square Grid Telescoping -/

section UnitSquareGridTelescoping

/-- Rectangular integer grid `[a, a + m) × [c, c + p)` of unit-square indices. -/
def gridBox (a c : ℤ) (m p : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico a (a + m) ×ˢ Finset.Ico c (c + p)

lemma gridBox_def (a c : ℤ) (m p : ℕ) :
    gridBox a c m p = Finset.Ico a (a + m) ×ˢ Finset.Ico c (c + p) := rfl

/-- Symmetric `[-n, n) × [-n, n)` grid of `(2n)²` unit squares tiling `[-n, n]²`. -/
def squareGrid (n : ℕ) : Finset (ℤ × ℤ) := gridBox (-n) (-n) (2 * n) (2 * n)

lemma squareGrid_def (n : ℕ) : squareGrid n = gridBox (-n) (-n) (2 * n) (2 * n) := rfl

/-- Closed square box `[-n, n]²` in `EuclideanSpace ℝ (Fin 2)`. -/
def squareBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect (-(n : ℝ)) (n : ℝ) (-(n : ℝ)) (n : ℝ)

lemma squareBox_def (n : ℕ) :
    squareBox n = closedRect (-(n : ℝ)) (n : ℝ) (-(n : ℝ)) (n : ℝ) := rfl

/-- Bottom boundary edge `[-n, n] × {-n}` of `squareBox n`. -/
def squareBottomEdge (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect (-(n : ℝ)) (n : ℝ) (-(n : ℝ)) (-(n : ℝ))

lemma squareBottomEdge_def (n : ℕ) :
    squareBottomEdge n = closedRect (-(n : ℝ)) (n : ℝ) (-(n : ℝ)) (-(n : ℝ)) := rfl

/-- Left boundary edge `{-n} × [-n, n]` of `squareBox n`. -/
def squareLeftEdge (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect (-(n : ℝ)) (-(n : ℝ)) (-(n : ℝ)) (n : ℝ)

lemma squareLeftEdge_def (n : ℕ) :
    squareLeftEdge n = closedRect (-(n : ℝ)) (-(n : ℝ)) (-(n : ℝ)) (n : ℝ) := rfl

private lemma closedRect_union_right {a b b' c d : ℝ} (hab : a ≤ b) (hbb : b ≤ b') :
    closedRect a b c d ∪ closedRect b b' c d = closedRect a b' c d := by
  ext p; simp only [Set.mem_union, mem_closedRect]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2.trans hbb, h3, h4⟩)
      (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨hab.trans h1, h2, h3, h4⟩),
    fun ⟨h1, h2, h3, h4⟩ ↦ (le_total (p 0) b).elim (fun h ↦ Or.inl ⟨h1, h, h3, h4⟩)
      (fun h ↦ Or.inr ⟨h, h2, h3, h4⟩)⟩

private lemma closedRect_inter_right {a b b' c d : ℝ} (hab : a ≤ b) (hbb : b ≤ b') :
    closedRect a b c d ∩ closedRect b b' c d = closedRect b b c d := by
  ext p; simp only [Set.mem_inter_iff, mem_closedRect]
  exact ⟨fun ⟨⟨_, h2, h3, h4⟩, ⟨h5, _, _, _⟩⟩ ↦ ⟨h5, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨hab.trans h1, h2, h3, h4⟩, ⟨h1, h2.trans hbb, h3, h4⟩⟩⟩

private lemma closedRect_union_top {a b c d d' : ℝ} (hcd : c ≤ d) (hdd : d ≤ d') :
    closedRect a b c d ∪ closedRect a b d d' = closedRect a b c d' := by
  ext p; simp only [Set.mem_union, mem_closedRect]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4.trans hdd⟩)
      (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, hcd.trans h3, h4⟩),
    fun ⟨h1, h2, h3, h4⟩ ↦ (le_total (p 1) d).elim (fun h ↦ Or.inl ⟨h1, h2, h3, h⟩)
      (fun h ↦ Or.inr ⟨h1, h2, h, h4⟩)⟩

private lemma closedRect_inter_top {a b c d d' : ℝ} (hcd : c ≤ d) (hdd : d ≤ d') :
    closedRect a b c d ∩ closedRect a b d d' = closedRect a b d d := by
  ext p; simp only [Set.mem_inter_iff, mem_closedRect]
  exact ⟨fun ⟨⟨h1, h2, _, h4⟩, ⟨_, _, h5, _⟩⟩ ↦ ⟨h1, h2, h5, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, hcd.trans h3, h4⟩, ⟨h1, h2, h3, h4.trans hdd⟩⟩⟩

private lemma closedRect_point (k : ℤ × ℤ) :
    closedRect (k.1 : ℝ) (k.1 : ℝ) (k.2 : ℝ) (k.2 : ℝ) = {gridCorner k} := by
  ext p; simp only [mem_closedRect, Set.mem_singleton_iff]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, fun h ↦ by subst h; simp [gridCorner_def]⟩
  ext i; fin_cases i <;> [exact le_antisymm h2 h1; exact le_antisymm h4 h3]

/-- Horizontal bottom-edge telescoping for any additive valuation `v` on `IsConvexRing2D`. -/
theorem valuation_bottomEdge_box_eq {G : Type*} [AddCommGroup G]
    (v : Set (EuclideanSpace ℝ (Fin 2)) → G)
    (hv : ∀ A B, IsConvexRing2D A → IsConvexRing2D B → v (A ∪ B) + v (A ∩ B) = v A + v B)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexRing2D K) (a c : ℤ) (m : ℕ) :
    v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) (c : ℝ)) =
      (∑ i ∈ Finset.Ico a (a + m),
        (v (K ∩ bottomEdge (i, c)) - v (K ∩ {gridCorner (i, c)}))) +
      v (K ∩ {gridCorner (a, c)}) := by
  induction m with
  | zero => simp [closedRect_point (a, c)]
  | succ m ih =>
    have hsplit : Finset.Ico a (a + ↑(m + 1)) = insert (a + m) (Finset.Ico a (a + m)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_succ]; omega
    have hnot : (a + (m : ℤ)) ∉ Finset.Ico a (a + m) := by simp
    have hle : (a : ℝ) ≤ (a : ℝ) + m := le_add_of_nonneg_right (Nat.cast_nonneg m)
    have h1 := hv (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) (c : ℝ))
      (K ∩ bottomEdge (a + m, c))
      (hK.inter (isConvexRing2D_closedRect _ _ _ _)) (hK.inter (isConvexRing2D_bottomEdge _))
    rw [← Set.inter_union_distrib_left, Set.inter_inter_inter_comm, Set.inter_self] at h1
    have hu : closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) (c : ℝ) ∪ bottomEdge (a + m, c) =
        closedRect (a : ℝ) ((a : ℝ) + ↑(m + 1)) (c : ℝ) (c : ℝ) := by
      rw [bottomEdge_def]; push_cast
      simpa [add_assoc] using closedRect_union_right (a := (a : ℝ)) (b := (a : ℝ) + m)
        (b' := (a : ℝ) + m + 1) (c := (c : ℝ)) (d := (c : ℝ)) hle (by linarith)
    have hi : closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) (c : ℝ) ∩ bottomEdge (a + m, c) =
        {gridCorner (a + m, c)} := by
      rw [bottomEdge_def, ← closedRect_point (a + m, c)]; push_cast
      exact closedRect_inter_right hle (by linarith)
    rw [hu, hi] at h1
    rw [hsplit, Finset.sum_insert hnot, eq_sub_of_add_eq h1, ih]; abel

/-- Vertical left-edge telescoping for any additive valuation `v` on `IsConvexRing2D`. -/
theorem valuation_leftEdge_box_eq {G : Type*} [AddCommGroup G]
    (v : Set (EuclideanSpace ℝ (Fin 2)) → G)
    (hv : ∀ A B, IsConvexRing2D A → IsConvexRing2D B → v (A ∪ B) + v (A ∩ B) = v A + v B)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexRing2D K) (a c : ℤ) (p : ℕ) :
    v (K ∩ closedRect (a : ℝ) (a : ℝ) (c : ℝ) ((c : ℝ) + p)) =
      (∑ j ∈ Finset.Ico c (c + p),
        (v (K ∩ leftEdge (a, j)) - v (K ∩ {gridCorner (a, j)}))) +
      v (K ∩ {gridCorner (a, c)}) := by
  induction p with
  | zero => simp [closedRect_point (a, c)]
  | succ p ih =>
    have hsplit : Finset.Ico c (c + ↑(p + 1)) = insert (c + p) (Finset.Ico c (c + p)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_succ]; omega
    have hnot : (c + (p : ℤ)) ∉ Finset.Ico c (c + p) := by simp
    have hle : (c : ℝ) ≤ (c : ℝ) + p := le_add_of_nonneg_right (Nat.cast_nonneg p)
    have h1 := hv (K ∩ closedRect (a : ℝ) (a : ℝ) (c : ℝ) ((c : ℝ) + p))
      (K ∩ leftEdge (a, c + p))
      (hK.inter (isConvexRing2D_closedRect _ _ _ _)) (hK.inter (isConvexRing2D_leftEdge _))
    rw [← Set.inter_union_distrib_left, Set.inter_inter_inter_comm, Set.inter_self] at h1
    have hu : closedRect (a : ℝ) (a : ℝ) (c : ℝ) ((c : ℝ) + p) ∪ leftEdge (a, c + p) =
        closedRect (a : ℝ) (a : ℝ) (c : ℝ) ((c : ℝ) + ↑(p + 1)) := by
      rw [leftEdge_def]; push_cast
      simpa [add_assoc] using closedRect_union_top (a := (a : ℝ)) (b := (a : ℝ))
        (c := (c : ℝ)) (d := (c : ℝ) + p) (d' := (c : ℝ) + p + 1) hle (by linarith)
    have hi : closedRect (a : ℝ) (a : ℝ) (c : ℝ) ((c : ℝ) + p) ∩ leftEdge (a, c + p) =
        {gridCorner (a, c + p)} := by
      rw [leftEdge_def, ← closedRect_point (a, c + p)]; push_cast
      exact closedRect_inter_top hle (by linarith)
    rw [hu, hi] at h1
    rw [hsplit, Finset.sum_insert hnot, eq_sub_of_add_eq h1, ih]; abel

/-- Exact rectangular grid telescoping (Dereudre Eq. 17) for ANY additive group valuation `v`. -/
theorem valuation_gridBox_eq {G : Type*} [AddCommGroup G]
    (v : Set (EuclideanSpace ℝ (Fin 2)) → G)
    (hv : ∀ A B, IsConvexRing2D A → IsConvexRing2D B → v (A ∪ B) + v (A ∩ B) = v A + v B)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexRing2D K) (a c : ℤ) (m p : ℕ) :
    v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) ((c : ℝ) + p)) =
      (∑ k ∈ gridBox a c m p, (v (K ∩ unitSquare k) - v (K ∩ lBoundary k))) +
      v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) (c : ℝ)) +
      v (K ∩ closedRect (a : ℝ) (a : ℝ) (c : ℝ) ((c : ℝ) + p)) -
      v (K ∩ {gridCorner (a, c)}) := by
  have hrow : ∀ j : ℤ,
      v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (j : ℝ) ((j : ℝ) + 1)) -
        v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (j : ℝ) (j : ℝ)) =
      (∑ i ∈ Finset.Ico a (a + m),
        (v (K ∩ unitSquare (i, j)) - v (K ∩ lBoundary (i, j)))) +
      (v (K ∩ leftEdge (a, j)) - v (K ∩ {gridCorner (a, j)})) := fun j ↦ by
    induction m with
    | zero => simp [leftEdge_def, closedRect_point (a, j)]
    | succ m ih =>
      have hsplit : Finset.Ico a (a + ↑(m + 1)) = insert (a + m) (Finset.Ico a (a + m)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_succ]; omega
      have hnot : (a + (m : ℤ)) ∉ Finset.Ico a (a + m) := by simp
      have hle : (a : ℝ) ≤ (a : ℝ) + m := le_add_of_nonneg_right (Nat.cast_nonneg m)
      have hR := hv (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (j : ℝ) ((j : ℝ) + 1))
        (K ∩ unitSquare (a + m, j))
        (hK.inter (isConvexRing2D_closedRect _ _ _ _)) (hK.inter (isConvexRing2D_unitSquare _))
      rw [← Set.inter_union_distrib_left, Set.inter_inter_inter_comm, Set.inter_self] at hR
      have huR : closedRect (a : ℝ) ((a : ℝ) + m) (j : ℝ) ((j : ℝ) + 1) ∪
          unitSquare (a + m, j) =
          closedRect (a : ℝ) ((a : ℝ) + ↑(m + 1)) (j : ℝ) ((j : ℝ) + 1) := by
        rw [unitSquare_def]; push_cast
        simpa [add_assoc] using closedRect_union_right (a := (a : ℝ)) (b := (a : ℝ) + m)
          (b' := (a : ℝ) + m + 1) (c := (j : ℝ)) (d := (j : ℝ) + 1) hle (by linarith)
      have hiR : closedRect (a : ℝ) ((a : ℝ) + m) (j : ℝ) ((j : ℝ) + 1) ∩
          unitSquare (a + m, j) = leftEdge (a + m, j) := by
        rw [unitSquare_def, leftEdge_def]; push_cast
        exact closedRect_inter_right hle (by linarith)
      rw [huR, hiR] at hR
      have hB := hv (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (j : ℝ) (j : ℝ))
        (K ∩ bottomEdge (a + m, j))
        (hK.inter (isConvexRing2D_closedRect _ _ _ _)) (hK.inter (isConvexRing2D_bottomEdge _))
      rw [← Set.inter_union_distrib_left, Set.inter_inter_inter_comm, Set.inter_self] at hB
      have huB : closedRect (a : ℝ) ((a : ℝ) + m) (j : ℝ) (j : ℝ) ∪ bottomEdge (a + m, j) =
          closedRect (a : ℝ) ((a : ℝ) + ↑(m + 1)) (j : ℝ) (j : ℝ) := by
        rw [bottomEdge_def]; push_cast
        simpa [add_assoc] using closedRect_union_right (a := (a : ℝ)) (b := (a : ℝ) + m)
          (b' := (a : ℝ) + m + 1) (c := (j : ℝ)) (d := (j : ℝ)) hle (by linarith)
      have hiB : closedRect (a : ℝ) ((a : ℝ) + m) (j : ℝ) (j : ℝ) ∩ bottomEdge (a + m, j) =
          {gridCorner (a + m, j)} := by
        rw [bottomEdge_def, ← closedRect_point (a + m, j)]; push_cast
        exact closedRect_inter_right hle (by linarith)
      rw [huB, hiB] at hB
      have hL := hv (K ∩ bottomEdge (a + m, j)) (K ∩ leftEdge (a + m, j))
        (hK.inter (isConvexRing2D_bottomEdge _)) (hK.inter (isConvexRing2D_leftEdge _))
      rw [← Set.inter_union_distrib_left, ← lBoundary_def, Set.inter_inter_inter_comm,
        Set.inter_self, bottomEdge_inter_leftEdge] at hL
      have hL' : v (K ∩ lBoundary (a + m, j)) = v (K ∩ bottomEdge (a + m, j)) +
          v (K ∩ leftEdge (a + m, j)) - v (K ∩ {gridCorner (a + m, j)}) := eq_sub_of_add_eq hL
      calc v (K ∩ closedRect (a : ℝ) ((a : ℝ) + ↑(m + 1)) (j : ℝ) ((j : ℝ) + 1)) -
            v (K ∩ closedRect (a : ℝ) ((a : ℝ) + ↑(m + 1)) (j : ℝ) (j : ℝ))
          = (v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (j : ℝ) ((j : ℝ) + 1)) -
              v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (j : ℝ) (j : ℝ))) +
            (v (K ∩ unitSquare (a + m, j)) - v (K ∩ lBoundary (a + m, j))) := by
              rw [eq_sub_of_add_eq hR, eq_sub_of_add_eq hB, hL']; abel
        _ = (∑ i ∈ Finset.Ico a (a + ↑(m + 1)),
              (v (K ∩ unitSquare (i, j)) - v (K ∩ lBoundary (i, j)))) +
            (v (K ∩ leftEdge (a, j)) - v (K ∩ {gridCorner (a, j)})) := by
              rw [ih, hsplit, Finset.sum_insert hnot]; abel
  induction p with
  | zero =>
    simp only [Nat.cast_zero, add_zero, gridBox_def, Finset.Ico_self, Finset.product_empty,
      Finset.sum_empty, zero_add, closedRect_point (a, c), add_sub_cancel_right]
  | succ p ih =>
    have hsplit : Finset.Ico c (c + ↑(p + 1)) = insert (c + p) (Finset.Ico c (c + p)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_succ]; omega
    have hnot : (c + (p : ℤ)) ∉ Finset.Ico c (c + p) := by simp
    have hle : (c : ℝ) ≤ (c : ℝ) + p := le_add_of_nonneg_right (Nat.cast_nonneg p)
    have hsum : ∑ k ∈ gridBox a c m (p + 1), (v (K ∩ unitSquare k) - v (K ∩ lBoundary k)) =
        (∑ k ∈ gridBox a c m p, (v (K ∩ unitSquare k) - v (K ∩ lBoundary k))) +
        ∑ i ∈ Finset.Ico a (a + m),
          (v (K ∩ unitSquare (i, c + p)) - v (K ∩ lBoundary (i, c + p))) := by
      simp only [gridBox_def, Finset.sum_product_right, hsplit, Finset.sum_insert hnot]; abel
    have hT := hv (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) ((c : ℝ) + p))
      (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) ((c + p : ℤ) : ℝ) (((c + p : ℤ) : ℝ) + 1))
      (hK.inter (isConvexRing2D_closedRect _ _ _ _))
      (hK.inter (isConvexRing2D_closedRect _ _ _ _))
    rw [← Set.inter_union_distrib_left, Set.inter_inter_inter_comm, Set.inter_self] at hT
    have huT : closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) ((c : ℝ) + p) ∪
        closedRect (a : ℝ) ((a : ℝ) + m) ((c + p : ℤ) : ℝ) (((c + p : ℤ) : ℝ) + 1) =
        closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) ((c : ℝ) + ↑(p + 1)) := by
      push_cast; simpa [add_assoc] using closedRect_union_top (a := (a : ℝ)) (b := (a : ℝ) + m)
        (c := (c : ℝ)) (d := (c : ℝ) + p) (d' := (c : ℝ) + p + 1) hle (by linarith)
    have hiT : closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) ((c : ℝ) + p) ∩
        closedRect (a : ℝ) ((a : ℝ) + m) ((c + p : ℤ) : ℝ) (((c + p : ℤ) : ℝ) + 1) =
        closedRect (a : ℝ) ((a : ℝ) + m) ((c + p : ℤ) : ℝ) ((c + p : ℤ) : ℝ) := by
      push_cast; exact closedRect_inter_top hle (by linarith)
    rw [huT, hiT] at hT
    have hE := valuation_leftEdge_box_eq v hv hK a c (p + 1)
    have hE0 := valuation_leftEdge_box_eq v hv hK a c p
    rw [hsplit, Finset.sum_insert hnot] at hE
    have hEdiff : v (K ∩ closedRect (a : ℝ) (a : ℝ) (c : ℝ) ((c : ℝ) + ↑(p + 1))) -
        v (K ∩ closedRect (a : ℝ) (a : ℝ) (c : ℝ) ((c : ℝ) + p)) =
        v (K ∩ leftEdge (a, c + p)) - v (K ∩ {gridCorner (a, c + p)}) := by
      rw [hE, hE0]; abel
    calc v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) ((c : ℝ) + ↑(p + 1)))
        = v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) ((c : ℝ) + p)) +
          (v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) ((c + p : ℤ) : ℝ) (((c + p : ℤ) : ℝ) + 1)) -
            v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) ((c + p : ℤ) : ℝ) ((c + p : ℤ) : ℝ))) := by
              rw [eq_sub_of_add_eq hT]; abel
      _ = (∑ k ∈ gridBox a c m (p + 1), (v (K ∩ unitSquare k) - v (K ∩ lBoundary k))) +
          v (K ∩ closedRect (a : ℝ) ((a : ℝ) + m) (c : ℝ) (c : ℝ)) +
          v (K ∩ closedRect (a : ℝ) (a : ℝ) (c : ℝ) ((c : ℝ) + ↑(p + 1))) -
          v (K ∩ {gridCorner (a, c)}) := by
            rw [ih, hrow (c + p), hsum, ← hEdiff]; abel

/-- Exact symmetric `[-n, n]²` grid telescoping (Dereudre Eq. 17) for any additive valuation `v`. -/
theorem valuation_squareGrid_eq {G : Type*} [AddCommGroup G]
    (v : Set (EuclideanSpace ℝ (Fin 2)) → G)
    (hv : ∀ A B, IsConvexRing2D A → IsConvexRing2D B → v (A ∪ B) + v (A ∩ B) = v A + v B)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexRing2D K) (n : ℕ) :
    v (K ∩ squareBox n) =
      (∑ k ∈ squareGrid n, (v (K ∩ unitSquare k) - v (K ∩ lBoundary k))) +
      v (K ∩ squareBottomEdge n) + v (K ∩ squareLeftEdge n) -
      v (K ∩ {gridCorner (-n, -n)}) := by
  have h := valuation_gridBox_eq v hv hK (-n) (-n) (2 * n) (2 * n)
  have hneg : ((-↑n : ℤ) : ℝ) = -(n : ℝ) := by simp
  have hring : -(n : ℝ) + ((2 * n : ℕ) : ℝ) = (n : ℝ) := by push_cast; ring
  rw [hneg, hring] at h
  exact h

/-- Exact `[-n, n]²` grid telescoping for `hadwigerEuler`. -/
theorem hadwigerEuler_squareGrid_eq {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) (n : ℕ) :
    hadwigerEuler (K ∩ squareBox n) =
      (∑ k ∈ squareGrid n, (hadwigerEuler (K ∩ unitSquare k) - hadwigerEuler (K ∩ lBoundary k))) +
      hadwigerEuler (K ∩ squareBottomEdge n) + hadwigerEuler (K ∩ squareLeftEdge n) -
      hadwigerEuler (K ∩ {gridCorner (-n, -n)}) :=
  valuation_squareGrid_eq hadwigerEuler (fun _ _ ↦ hadwigerEuler_union_add_inter) hK n

/-- Exact `[-n, n]²` grid telescoping for `croftonPerimeter`. -/
theorem croftonPerimeter_squareGrid_eq {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) (n : ℕ) :
    croftonPerimeter (K ∩ squareBox n) =
      (∑ k ∈ squareGrid n,
        (croftonPerimeter (K ∩ unitSquare k) - croftonPerimeter (K ∩ lBoundary k))) +
      croftonPerimeter (K ∩ squareBottomEdge n) + croftonPerimeter (K ∩ squareLeftEdge n) -
      croftonPerimeter (K ∩ {gridCorner (-n, -n)}) :=
  valuation_squareGrid_eq croftonPerimeter (fun _ _ ↦ croftonPerimeter_union_add_inter) hK n

theorem volume_real_union_add_inter {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsConvexRing2D A) (hB : IsConvexRing2D B) :
    volume.real (A ∪ B) + volume.real (A ∩ B) = volume.real A + volume.real B := by
  have h := measure_union_add_inter (μ := volume) A hB.isCompact.measurableSet
  have hneA : volume A ≠ ⊤ := hA.isCompact.measure_lt_top.ne
  have hneB : volume B ≠ ⊤ := hB.isCompact.measure_lt_top.ne
  have hneU : volume (A ∪ B) ≠ ⊤ := (hA.union hB).isCompact.measure_lt_top.ne
  have hneI : volume (A ∩ B) ≠ ⊤ := (hA.inter hB).isCompact.measure_lt_top.ne
  have hto := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_add hneU hneI, ENNReal.toReal_add hneA hneB] at hto

private lemma volume_closedRect_horiz_eq_zero (a b c : ℝ) :
    volume (closedRect a b c c) = 0 := by
  set S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have hne : S ≠ ⊤ := fun htop ↦ by
    have : planarPt 0 1 ∈ S := htop ▸ Submodule.mem_top
    change (1 : ℝ) = 0 at this; norm_num at this
  have hsub : closedRect a b c c ⊆ (planarPt 0 c + ·) '' (S : Set _) := fun p ⟨_, _, h3, h4⟩ ↦
    ⟨planarPt (p 0) 0, by change (0 : ℝ) = 0; rfl, by
      ext i; fin_cases i <;> [change 0 + p 0 = p 0; change c + 0 = p 1] <;> linarith⟩
  exact measure_mono_null hsub (by
    rw [image_add_left, measure_preimage_add]; exact Measure.addHaar_submodule volume S hne)

private lemma volume_closedRect_vert_eq_zero (a c d : ℝ) :
    volume (closedRect a a c d) = 0 := by
  set S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  have hne : S ≠ ⊤ := fun htop ↦ by
    have : planarPt 1 0 ∈ S := htop ▸ Submodule.mem_top
    change (1 : ℝ) = 0 at this; norm_num at this
  have hsub : closedRect a a c d ⊆ (planarPt a 0 + ·) '' (S : Set _) := fun p ⟨h1, h2, _, _⟩ ↦
    ⟨planarPt 0 (p 1), by change (0 : ℝ) = 0; rfl, by
      ext i; fin_cases i <;> [change a + 0 = p 0; change 0 + p 1 = p 1] <;> linarith⟩
  exact measure_mono_null hsub (by
    rw [image_add_left, measure_preimage_add]; exact Measure.addHaar_submodule volume S hne)

/-- Exact `[-n, n]²` grid telescoping for `MeasureTheory.volume.real`. -/
theorem volume_real_squareGrid_eq {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) (n : ℕ) :
    volume.real (K ∩ squareBox n) =
      (∑ k ∈ squareGrid n, (volume.real (K ∩ unitSquare k) - volume.real (K ∩ lBoundary k))) +
      volume.real (K ∩ squareBottomEdge n) + volume.real (K ∩ squareLeftEdge n) -
      volume.real (K ∩ {gridCorner (-n, -n)}) :=
  valuation_squareGrid_eq volume.real (fun _ _ ↦ volume_real_union_add_inter) hK n

/-- Simplified area decomposition: boundary/L-shape pieces have 2D Lebesgue measure `0`. -/
theorem volume_real_squareGrid_eq_sum {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) (n : ℕ) :
    volume.real (K ∩ squareBox n) = ∑ k ∈ squareGrid n, volume.real (K ∩ unitSquare k) := by
  rw [volume_real_squareGrid_eq hK n]
  have hbot : volume.real (K ∩ squareBottomEdge n) = 0 := by
    rw [Measure.real, squareBottomEdge_def,
      measure_mono_null Set.inter_subset_right (volume_closedRect_horiz_eq_zero _ _ _)]; simp
  have hleft : volume.real (K ∩ squareLeftEdge n) = 0 := by
    rw [Measure.real, squareLeftEdge_def,
      measure_mono_null Set.inter_subset_right (volume_closedRect_vert_eq_zero _ _ _)]; simp
  have hcor : volume.real (K ∩ {gridCorner (-n, -n)}) = 0 := by
    rw [Measure.real, measure_mono_null Set.inter_subset_right (measure_singleton _)]; simp
  have hl : ∀ k ∈ squareGrid n, volume.real (K ∩ lBoundary k) = 0 := fun k _ ↦ by
    have h0 : volume (lBoundary k) = 0 := by
      rw [lBoundary_def, bottomEdge_def, leftEdge_def]
      exact measure_union_null (volume_closedRect_horiz_eq_zero _ _ _)
        (volume_closedRect_vert_eq_zero _ _ _)
    rw [Measure.real, measure_mono_null Set.inter_subset_right h0]; simp
  rw [hbot, hleft, hcor, add_zero, add_zero, sub_zero]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hl k hk, sub_zero]

end UnitSquareGridTelescoping

/-! ### Section 8: Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Witness: two disjoint closed unit disks have `hadwigerEuler = 2`. -/
theorem hadwigerEuler_two_disjoint_balls :
    hadwigerEuler
      (Metric.closedBall (planarPt 0 0) 1 ∪ Metric.closedBall (planarPt 4 0) 1) = 2 := by
  have hdisj : Disjoint (Metric.closedBall (planarPt 0 0) 1) (Metric.closedBall (planarPt 4 0) 1) :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by
      have hd : dist (planarPt 0 0) (planarPt 4 0) ≤ 2 := by
        calc dist (planarPt 0 0) (planarPt 4 0) ≤
            dist (planarPt 0 0) p + dist p (planarPt 4 0) := dist_triangle _ _ _
          _ ≤ 1 + 1 := add_le_add (by simpa [dist_comm] using h1) h2
          _ = 2 := by norm_num
      have h4 : dist (planarPt 0 0) (planarPt 4 0) = 4 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp [planarPt_def, Real.dist_eq]
      linarith
  rw [hadwigerEuler_union_of_disjoint (isConvexRing_closedBall _ _) (isConvexRing_closedBall _ _)
    hdisj, hadwigerEuler_closedBall _ zero_le_one, hadwigerEuler_closedBall _ zero_le_one]
  norm_num

/-- Square annulus `[0, 3]² \ (1, 2)²` written as a union of four closed rectangles. -/
def squareAnnulus : Set (EuclideanSpace ℝ (Fin 2)) :=
  (closedRect 0 3 0 1 ∪ closedRect 0 3 2 3) ∪ (closedRect 0 1 0 3 ∪ closedRect 2 3 0 3)

lemma squareAnnulus_def : squareAnnulus =
    (closedRect 0 3 0 1 ∪ closedRect 0 3 2 3) ∪ (closedRect 0 1 0 3 ∪ closedRect 2 3 0 3) := rfl

theorem squareAnnulus_eq_diff : squareAnnulus =
    closedRect 0 3 0 3 \ {p | 1 < p 0 ∧ p 0 < 2 ∧ 1 < p 1 ∧ p 1 < 2} := by
  ext p; simp only [squareAnnulus_def, Set.mem_union, Set.mem_sdiff, mem_closedRect,
    Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) |
      (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)) <;>
      refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩ <;> intro h <;> linarith
  · rintro ⟨⟨h1, h2, h3, h4⟩, hn⟩
    by_cases hy1 : p 1 ≤ 1
    · exact Or.inl (Or.inl ⟨h1, h2, h3, hy1⟩)
    · by_cases hy2 : 2 ≤ p 1
      · exact Or.inl (Or.inr ⟨h1, h2, hy2, h4⟩)
      · by_cases hx1 : p 0 ≤ 1
        · exact Or.inr (Or.inl ⟨h1, hx1, h3, h4⟩)
        · by_cases hx2 : 2 ≤ p 0
          · exact Or.inr (Or.inr ⟨hx2, h2, h3, h4⟩)
          · exact (hn ⟨by linarith, by linarith, by linarith, by linarith⟩).elim

theorem isConvexRing2D_squareAnnulus : IsConvexRing2D squareAnnulus :=
  ((isConvexRing2D_closedRect _ _ _ _).union (isConvexRing2D_closedRect _ _ _ _)).union
    ((isConvexRing2D_closedRect _ _ _ _).union (isConvexRing2D_closedRect _ _ _ _))

private lemma squareAnnulus_decomp :
    Disjoint (closedRect 0 3 0 1) (closedRect 0 3 2 3) ∧
    Disjoint (closedRect 0 1 0 3) (closedRect 2 3 0 3) ∧
    (closedRect 0 3 0 1 ∪ closedRect 0 3 2 3) ∩ (closedRect 0 1 0 3 ∪ closedRect 2 3 0 3) =
      (closedRect 0 1 0 1 ∪ closedRect 2 3 0 1) ∪ (closedRect 0 1 2 3 ∪ closedRect 2 3 2 3) ∧
    Disjoint (closedRect 0 1 0 1) (closedRect 2 3 0 1) ∧
    Disjoint (closedRect 0 1 2 3) (closedRect 2 3 2 3) ∧
    Disjoint (closedRect 0 1 0 1 ∪ closedRect 2 3 0 1)
      (closedRect 0 1 2 3 ∪ closedRect 2 3 2 3) := by
  refine ⟨Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.2.2.2, h2.2.2.1],
    Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.2.1, h2.1], ?_,
    Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.2.1, h2.1],
    Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.2.1, h2.1],
    Set.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith [h1.2.2.2, h2.2.2.1]⟩
  ext p; simp only [Set.mem_inter_iff, Set.mem_union, mem_closedRect]
  constructor
  · rintro ⟨(⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩), (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩)⟩
    · exact Or.inl (Or.inl ⟨h1, g2, h3, h4⟩)
    · exact Or.inl (Or.inr ⟨g1, h2, h3, h4⟩)
    · exact Or.inr (Or.inl ⟨h1, g2, h3, h4⟩)
    · exact Or.inr (Or.inr ⟨g1, h2, h3, h4⟩)
  · rintro ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) | (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)) <;>
      exact ⟨by first | exact Or.inl ⟨by linarith, by linarith, h3, h4⟩
                      | exact Or.inr ⟨by linarith, by linarith, h3, h4⟩,
        by first | exact Or.inl ⟨h1, h2, by linarith, by linarith⟩
                 | exact Or.inr ⟨h1, h2, by linarith, by linarith⟩⟩

/-- Witness: the square annulus `[0, 3]² \ (1, 2)²` has Euler characteristic `0`. -/
theorem hadwigerEuler_squareAnnulus : hadwigerEuler squareAnnulus = 0 := by
  obtain ⟨hd1, hd2, hint, hd3, hd4, hd5⟩ := squareAnnulus_decomp
  have h := hadwigerEuler_union_add_inter
    ((isConvexRing2D_closedRect 0 3 0 1).union (isConvexRing2D_closedRect 0 3 2 3))
    ((isConvexRing2D_closedRect 0 1 0 3).union (isConvexRing2D_closedRect 2 3 0 3))
  rw [← squareAnnulus_def, hint,
    hadwigerEuler_union_of_disjoint (isConvexRing2D_closedRect _ _ _ _)
      (isConvexRing2D_closedRect _ _ _ _) hd1,
    hadwigerEuler_union_of_disjoint (isConvexRing2D_closedRect _ _ _ _)
      (isConvexRing2D_closedRect _ _ _ _) hd2,
    hadwigerEuler_union_of_disjoint
      ((isConvexRing2D_closedRect _ _ _ _).union (isConvexRing2D_closedRect _ _ _ _))
      ((isConvexRing2D_closedRect _ _ _ _).union (isConvexRing2D_closedRect _ _ _ _)) hd5,
    hadwigerEuler_union_of_disjoint (isConvexRing2D_closedRect _ _ _ _)
      (isConvexRing2D_closedRect _ _ _ _) hd3,
    hadwigerEuler_union_of_disjoint (isConvexRing2D_closedRect _ _ _ _)
      (isConvexRing2D_closedRect _ _ _ _) hd4] at h
  repeat rw [hadwigerEuler_closedRect (by norm_num) (by norm_num)] at h
  omega

/-- Witness: the square annulus `[0, 3]² \ (1, 2)²` has Crofton perimeter `12 + 4 = 16`. -/
theorem croftonPerimeter_squareAnnulus : croftonPerimeter squareAnnulus = 16 := by
  obtain ⟨hd1, hd2, hint, hd3, hd4, hd5⟩ := squareAnnulus_decomp
  have h := croftonPerimeter_union_add_inter
    ((isConvexRing2D_closedRect 0 3 0 1).union (isConvexRing2D_closedRect 0 3 2 3))
    ((isConvexRing2D_closedRect 0 1 0 3).union (isConvexRing2D_closedRect 2 3 0 3))
  rw [← squareAnnulus_def, hint,
    croftonPerimeter_union_of_disjoint (isConvexRing2D_closedRect _ _ _ _)
      (isConvexRing2D_closedRect _ _ _ _) hd1,
    croftonPerimeter_union_of_disjoint (isConvexRing2D_closedRect _ _ _ _)
      (isConvexRing2D_closedRect _ _ _ _) hd2,
    croftonPerimeter_union_of_disjoint
      ((isConvexRing2D_closedRect _ _ _ _).union (isConvexRing2D_closedRect _ _ _ _))
      ((isConvexRing2D_closedRect _ _ _ _).union (isConvexRing2D_closedRect _ _ _ _)) hd5,
    croftonPerimeter_union_of_disjoint (isConvexRing2D_closedRect _ _ _ _)
      (isConvexRing2D_closedRect _ _ _ _) hd3,
    croftonPerimeter_union_of_disjoint (isConvexRing2D_closedRect _ _ _ _)
      (isConvexRing2D_closedRect _ _ _ _) hd4] at h
  repeat rw [croftonPerimeter_closedRect (by norm_num) (by norm_num)] at h
  linarith

/-- Witness: closed unit disk has `hadwigerEuler = 1`. -/
theorem hadwigerEuler_unitBall : hadwigerEuler (Metric.closedBall (0 : _) 1) = 1 :=
  hadwigerEuler_closedBall 0 zero_le_one

/-- Witness: closed unit disk has `croftonPerimeter = 2 * π`. -/
theorem croftonPerimeter_unitBall :
    croftonPerimeter (Metric.closedBall (0 : _) 1) = 2 * Real.pi := by
  simpa using croftonPerimeter_closedBall (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one

/-- Witness: unit square `[0, 1]²` has `hadwigerEuler = 1`. -/
theorem hadwigerEuler_unitSquare_zero : hadwigerEuler (unitSquare (0, 0)) = 1 :=
  hadwigerEuler_unitSquare (0, 0)

/-- Witness: unit square `[0, 1]²` has `croftonPerimeter = 4`. -/
theorem croftonPerimeter_unitSquare_zero : croftonPerimeter (unitSquare (0, 0)) = 4 :=
  croftonPerimeter_unitSquare (0, 0)

end NonVacuityWitnesses
