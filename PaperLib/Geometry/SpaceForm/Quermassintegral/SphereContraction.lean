module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.BoundaryChart
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereGnomonicDuality
public import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereProfiles
public import PaperLib.Geometry.SpaceForm.RadialArea.Sphere

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Projective Gnomonic Contraction Family in $\mathbb{S}^{n+1}$

For a smooth strictly convex body $K_0$ contained in the open northern hemisphere
$\mathcal{H}(e_{\mathrm{last}}) \subset \mathbb{S}^{n+1}$ with interior point
$x_0 = g^{-1}(y_0) \in \mathrm{int}(K_0)$, the projective contraction maps
$f_s(x) = \|L_{s, y_0}(x)\|^{-1} L_{s, y_0}(x)$ ($s = 1 - t \in (0, 1]$) form a smooth
1-parameter family $K_t = f_{1 - t}(K_0)$ on $[0, 1)$ preserving strict convexity and
having strictly inward normal velocity everywhere on $\partial K_t$.

## Main declarations

* **Radial normalization**: `SpaceForm.sphereNormalizeVec`, `SpaceForm.norm_sphereNormalizeVec`,
  `SpaceForm.contDiffAt_sphereNormalizeVec`, `SpaceForm.fderiv_sphereNormalizeVec`,
  `SpaceForm.injective_fderiv_sphereNormalizeVec_comp`.
* **Projective gnomonic contraction**: `SpaceForm.sphereProjectiveContract`,
  `SpaceForm.sphereGnomonicNorth_sphereProjectiveContract`,
  `SpaceForm.sphereProjectiveContract_inv`,
  `SpaceForm.isSphereBoundaryChart_and_curv_image_sphereProjectiveContract`,
  `SpaceForm.isSphereStrictConvex_image_sphereProjectiveContract`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Radial Normalization on $\mathbb{R}^{n+2} \setminus \{0\}$ -/

/-- Radial normalization $v \mapsto \|v\|^{-1} v$ on $\mathbb{R}^{n+2}$. -/
@[expose] def sphereNormalizeVec {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  ‖v‖⁻¹ • v

theorem sphereNormalizeVec_def {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 2))) :
    sphereNormalizeVec v = ‖v‖⁻¹ • v := rfl

@[simp] theorem sphereNormalizeVec_of_norm_one {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 2))}
    (hv : ‖v‖ = 1) : sphereNormalizeVec v = v := by
  simp [sphereNormalizeVec_def, hv]

theorem norm_sphereNormalizeVec {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ≠ 0) :
    ‖sphereNormalizeVec v‖ = 1 := by
  rw [sphereNormalizeVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem contDiffAt_sphereNormalizeVec {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ≠ 0) :
    ContDiffAt ℝ ⊤ (sphereNormalizeVec (n := n)) v :=
  ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

theorem hasFDerivAt_sphereNormalizeVec {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ≠ 0) :
    HasFDerivAt (sphereNormalizeVec (n := n))
      (‖v‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 2))) -
        ((‖v‖ ^ 3)⁻¹ • ((innerSL ℝ v).smulRight v))) v := by
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 2)) ↦ ‖x‖)
      (‖v‖⁻¹ • innerSL ℝ v) v := TauCeti.hasFDerivAt_norm_of_ne hv
  have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 2)) ↦ ‖x‖⁻¹)
      (-(‖v‖ ^ 2)⁻¹ • (‖v‖⁻¹ • innerSL ℝ v)) v := by
    have h1 := HasDerivAt.comp_hasFDerivAt (x := v) (hasDerivAt_inv (norm_ne_zero_iff.mpr hv)) hnorm
    exact h1.congr_fderiv (by simp)
  have hsmul := hinv.smul (hasFDerivAt_id v)
  refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hc' : -(‖v‖ ^ 2)⁻¹ * ‖v‖⁻¹ * ⟪v, w⟫ = -((‖v‖ ^ 3)⁻¹ * ⟪v, w⟫) := by
    field_simp [hnv]
  rw [hc', neg_smul, ← sub_eq_add_neg]

theorem fderiv_sphereNormalizeVec {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ≠ 0)
    (w : EuclideanSpace ℝ (Fin (n + 2))) :
    fderiv ℝ (sphereNormalizeVec (n := n)) v w =
      ‖v‖⁻¹ • w - ((‖v‖ ^ 3)⁻¹ * ⟪v, w⟫) • v := by
  rw [(hasFDerivAt_sphereNormalizeVec hv).fderiv]
  simp [smul_smul]

/-- If `φ` is an immersion at `0` with `φ 0 ≠ 0` and `φ 0 ∉ range (fderiv ℝ φ 0)`, then
`sphereNormalizeVec ∘ φ` is also an immersion at `0`. -/
theorem injective_fderiv_sphereNormalizeVec_comp {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hφ_cd : ContDiffAt ℝ 1 φ 0) (hφ_ne : φ 0 ≠ 0)
    (hφ_inj : Injective (fderiv ℝ φ 0))
    (hφ_rad : φ 0 ∉ LinearMap.range (fderiv ℝ φ 0).toLinearMap) :
    Injective (fderiv ℝ (sphereNormalizeVec ∘ φ) 0) := by
  have hd_norm : DifferentiableAt ℝ (sphereNormalizeVec (n := n)) (φ 0) :=
    (contDiffAt_sphereNormalizeVec hφ_ne).differentiableAt (by simp)
  have hd_φ : DifferentiableAt ℝ φ 0 := hφ_cd.differentiableAt (by simp)
  have hcomp : fderiv ℝ (sphereNormalizeVec ∘ φ) 0 =
      (fderiv ℝ sphereNormalizeVec (φ 0)).comp (fderiv ℝ φ 0) :=
    fderiv_comp 0 hd_norm hd_φ
  intro u₁ u₂ hu₁₂
  set u := u₁ - u₂
  have hu : fderiv ℝ (sphereNormalizeVec ∘ φ) 0 u = 0 := by
    dsimp only [u]; rw [map_sub, hu₁₂, sub_self]
  rw [hcomp, ContinuousLinearMap.comp_apply, fderiv_sphereNormalizeVec hφ_ne] at hu
  have hnv : ‖φ 0‖ ≠ 0 := norm_ne_zero_iff.mpr hφ_ne
  have heq : fderiv ℝ φ 0 u = (‖φ 0‖ * ((‖φ 0‖ ^ 3)⁻¹ * ⟪φ 0, fderiv ℝ φ 0 u⟫)) • φ 0 := by
    have h1 : ‖φ 0‖⁻¹ • fderiv ℝ φ 0 u =
        ((‖φ 0‖ ^ 3)⁻¹ * ⟪φ 0, fderiv ℝ φ 0 u⟫) • φ 0 := sub_eq_zero.mp hu
    calc fderiv ℝ φ 0 u = ‖φ 0‖ • (‖φ 0‖⁻¹ • fderiv ℝ φ 0 u) := by
          rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
      _ = _ := by rw [h1, smul_smul]
  set c : ℝ := ‖φ 0‖ * ((‖φ 0‖ ^ 3)⁻¹ * ⟪φ 0, fderiv ℝ φ 0 u⟫)
  have hc0 : c = 0 := by
    by_contra hc
    exact hφ_rad ⟨c⁻¹ • u, by
      change fderiv ℝ φ 0 (c⁻¹ • u) = φ 0
      rw [map_smul, heq, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  rw [hc0, zero_smul] at heq
  exact sub_eq_zero.mp (hφ_inj (heq.trans (map_zero _).symm))

/-! ### 2. Projective Contraction Map on the Open Northern Hemisphere -/

private lemma inner_northPole_eq_last_s {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪v, ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ =
      v (Fin.last (n + 1)) := by
  rw [SphereSpace.coe_val_northPole, EuclideanSpace.inner_single_right]; simp

private lemma mem_sphereOpenHemisphere_northPole_iff {n : ℕ} {x : SphereAmbient n} :
    x ∈ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n) ↔
      0 < (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) := by
  rw [sphereOpenHemisphere_def, mem_ofPred_eq, inner_northPole_eq_last_s]

private lemma isOpen_sphereOpenHemisphere_s {n : ℕ} (z : SphereAmbient n) :
    IsOpen (sphereOpenHemisphere z) := by
  rw [sphereOpenHemisphere_def]
  exact isOpen_lt continuous_const ((continuous_sphereSpace_val (n + 1) 1).inner continuous_const)

private lemma sphereGnomonicContractLin_ne_zero_of_last_ne {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v (Fin.last (n + 1)) ≠ 0) :
    sphereGnomonicContractLin s y₀ v ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 2)) ↦ w (Fin.last (n + 1))) h0
  rw [sphereGnomonicContractLin_last] at h1
  exact hv h1

/-- Projective contraction map $x \mapsto \|L_{s, y_0}(x)\|^{-1} L_{s, y_0}(x)$ on the open
northern hemisphere of `SphereAmbient n` (extended as identity elsewhere). -/
def sphereProjectiveContract {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    (x : SphereAmbient n) : SphereAmbient n := by
  classical
  exact if hx : 0 < (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) then
    ⟨⟨sphereNormalizeVec (sphereGnomonicContractLin s y₀ x.val),
      mem_sphere_zero_iff_norm.mpr
        (norm_sphereNormalizeVec (sphereGnomonicContractLin_ne_zero_of_last_ne s y₀ hx.ne'))⟩⟩
  else x

theorem coe_sphereProjectiveContract_of_mem_hemisphere {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    {x : SphereAmbient n}
    (hx : x ∈ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) :
    ((sphereProjectiveContract s y₀ x).val : EuclideanSpace ℝ (Fin (n + 2))) =
      sphereNormalizeVec (sphereGnomonicContractLin s y₀ x.val) := by
  have hx' := mem_sphereOpenHemisphere_northPole_iff.mp hx
  simp [sphereProjectiveContract, hx']

theorem sphereProjectiveContract_mem_hemisphere {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    {x : SphereAmbient n}
    (hx : x ∈ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) :
    sphereProjectiveContract s y₀ x ∈
      sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n) := by
  rw [mem_sphereOpenHemisphere_northPole_iff,
    coe_sphereProjectiveContract_of_mem_hemisphere s y₀ hx, sphereNormalizeVec_def,
    PiLp.smul_apply, smul_eq_mul, sphereGnomonicContractLin_last]
  have hx' := mem_sphereOpenHemisphere_northPole_iff.mp hx
  have hne : sphereGnomonicContractLin s y₀ x.val ≠ 0 :=
    sphereGnomonicContractLin_ne_zero_of_last_ne s y₀ hx'.ne'
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) hx'

theorem sphereGnomonicNorth_sphereProjectiveContract {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n)
    {x : SphereAmbient n}
    (hx : x ∈ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) :
    sphereGnomonicNorth (sphereProjectiveContract s y₀ x) =
      s • sphereGnomonicNorth x + (1 - s) • y₀ := by
  have hx' := mem_sphereOpenHemisphere_northPole_iff.mp hx
  have hne : sphereGnomonicContractLin s y₀ x.val ≠ 0 :=
    sphereGnomonicContractLin_ne_zero_of_last_ne s y₀ hx'.ne'
  have hnr : 0 < ‖sphereGnomonicContractLin s y₀ x.val‖ := norm_pos_iff.mpr hne
  ext i
  rw [sphereGnomonicNorth_def, coe_sphereProjectiveContract_of_mem_hemisphere s y₀ hx,
    sphereNormalizeVec_def]
  set r : ℝ := ‖sphereGnomonicContractLin s y₀ x.val‖
  have hr_ne : r ≠ 0 := hnr.ne'
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
    sphereGnomonicContractLin_apply, sphereEquatorialLift_def, projFirstS_apply,
    Fin.snoc_castSucc, Fin.snoc_last, PiLp.single_apply, Fin.castSucc_ne_last, ↓reduceIte,
    mul_zero, add_zero, sphereGnomonicNorth_def]
  field_simp [hr_ne, hx'.ne']; ring

theorem sphereProjectiveContract_one {n : ℕ} (y₀ : EuclideanAmbient n)
    {x : SphereAmbient n}
    (hx : x ∈ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) :
    sphereProjectiveContract 1 y₀ x = x := by
  apply SphereSpace.ext; apply Subtype.ext
  rw [coe_sphereProjectiveContract_of_mem_hemisphere 1 y₀ hx]
  have hlin : sphereGnomonicContractLin 1 y₀ x.val = x.val := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · simp [sphereGnomonicContractLin_apply, sphereEquatorialLift_def, Fin.snoc_last]
    · intro j; simp [sphereGnomonicContractLin_apply, sphereEquatorialLift_def, projFirstS_apply,
        Fin.snoc_castSucc]
  rw [hlin, sphereNormalizeVec_of_norm_one x.norm_val]

theorem sphereProjectiveContract_inv {n : ℕ} {s : ℝ} (hs : s ≠ 0) (y₀ : EuclideanAmbient n)
    {x : SphereAmbient n}
    (hx : x ∈ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) :
    sphereProjectiveContract s⁻¹ y₀ (sphereProjectiveContract s y₀ x) = x := by
  have hx2 := sphereProjectiveContract_mem_hemisphere s y₀ hx
  have hx3 := sphereProjectiveContract_mem_hemisphere s⁻¹ y₀ hx2
  have h1 : 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
      ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
    rwa [sphereOpenHemisphere_def, mem_ofPred_eq] at hx
  have h2 : 0 < ⟪((sphereProjectiveContract s⁻¹ y₀ (sphereProjectiveContract s y₀ x)).val :
      EuclideanSpace ℝ (Fin (n + 2))),
      ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
    rwa [sphereOpenHemisphere_def, mem_ofPred_eq] at hx3
  calc sphereProjectiveContract s⁻¹ y₀ (sphereProjectiveContract s y₀ x)
      = sphereGnomonicNorthInv
          (sphereGnomonicNorth
            (sphereProjectiveContract s⁻¹ y₀ (sphereProjectiveContract s y₀ x))) :=
        (sphereGnomonicNorthInv_gnomonic h2).symm
    _ = sphereGnomonicNorthInv (sphereGnomonicNorth x) := by
        congr 1
        rw [sphereGnomonicNorth_sphereProjectiveContract s⁻¹ y₀ hx2,
          sphereGnomonicNorth_sphereProjectiveContract s y₀ hx, smul_add, smul_smul,
          inv_mul_cancel₀ hs, one_smul, smul_smul, add_assoc, ← add_smul]
        have hcoeff : s⁻¹ * (1 - s) + (1 - s⁻¹) = 0 := by field_simp [hs]; ring
        rw [hcoeff, zero_smul, add_zero]
    _ = x := sphereGnomonicNorthInv_gnomonic h1

theorem continuousOn_sphereProjectiveContract {n : ℕ} (s : ℝ) (y₀ : EuclideanAmbient n) :
    ContinuousOn (sphereProjectiveContract s y₀)
      (sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) := by
  let H := sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)
  let g : SphereAmbient n → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun z ↦ sphereNormalizeVec (sphereGnomonicContractLin s y₀ z.val)
  have hg_cont : ContinuousOn g H := fun x hx ↦ by
    have hx' := mem_sphereOpenHemisphere_northPole_iff.mp hx
    have hne : sphereGnomonicContractLin s y₀ x.val ≠ 0 :=
      sphereGnomonicContractLin_ne_zero_of_last_ne s y₀ hx'.ne'
    have h1 : ContinuousAt (fun z : SphereAmbient n ↦ sphereGnomonicContractLin s y₀ z.val) x :=
      ((sphereGnomonicContractLin s y₀).continuous.comp
        (continuous_sphereSpace_val (n + 1) 1)).continuousAt
    exact (ContinuousAt.comp (x := x) (contDiffAt_sphereNormalizeVec hne).continuousAt
      h1).continuousWithinAt
  have hval_cont : ContinuousOn (fun z : SphereAmbient n ↦
      ((sphereProjectiveContract s y₀ z).val : EuclideanSpace ℝ (Fin (n + 2)))) H :=
    hg_cont.congr fun z hz ↦ coe_sphereProjectiveContract_of_mem_hemisphere s y₀ hz
  have hsub_cont : ContinuousOn
      (fun z : SphereAmbient n ↦ (sphereProjectiveContract s y₀ z).val) H := by
    rw [continuousOn_iff_continuous_domRestrict] at hval_cont ⊢
    exact Continuous.subtype_mk hval_cont fun z ↦ (sphereProjectiveContract s y₀ z.1).val.2
  exact ((SphereSpace.toSphereHomeomorph (n + 1) 1).symm.continuous.comp_continuousOn
    hsub_cont).congr fun z _ ↦ by
      apply SphereSpace.ext; apply Subtype.ext
      simp [SphereSpace.toSphereHomeomorph_symm_apply]

theorem interior_image_sphereProjectiveContract {n : ℕ} {s : ℝ} (hs : s ≠ 0)
    (y₀ : EuclideanAmbient n) {K : Set (SphereAmbient n)}
    (hK_hemi : K ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) :
    interior (sphereProjectiveContract s y₀ '' K) =
      sphereProjectiveContract s y₀ '' interior K := by
  let H := sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)
  let f := sphereProjectiveContract s y₀
  let finv := sphereProjectiveContract s⁻¹ y₀
  have hf_cont : ContinuousOn f H := continuousOn_sphereProjectiveContract s y₀
  have hfinv_cont : ContinuousOn finv H := continuousOn_sphereProjectiveContract s⁻¹ y₀
  ext y; constructor
  · intro hy
    rcases interior_subset hy with ⟨x, hxK, rfl⟩
    refine ⟨x, interior_maximal (fun z hz ↦ ?_)
      (hf_cont.isOpen_inter_preimage (isOpen_sphereOpenHemisphere_s _) isOpen_interior)
      ⟨hK_hemi hxK, hy⟩, rfl⟩
    rcases interior_subset hz.2 with ⟨w, hwK, hweq⟩
    have hzw : z = w := by
      rw [← sphereProjectiveContract_inv hs y₀ hz.1,
        ← sphereProjectiveContract_inv hs y₀ (hK_hemi hwK)]
      exact congrArg finv hweq.symm
    rwa [hzw]
  · rintro ⟨x, hx_int, rfl⟩
    have hsub2 : H ∩ finv ⁻¹' interior K ⊆ f '' K := fun z hz ↦
      ⟨finv z, interior_subset hz.2, by
        simpa [f, finv] using sphereProjectiveContract_inv (inv_ne_zero hs) y₀ hz.1⟩
    refine interior_maximal hsub2
      (hfinv_cont.isOpen_inter_preimage (isOpen_sphereOpenHemisphere_s _) isOpen_interior)
      ⟨sphereProjectiveContract_mem_hemisphere s y₀ (hK_hemi (interior_subset hx_int)), ?_⟩
    change sphereProjectiveContract s⁻¹ y₀ (sphereProjectiveContract s y₀ x) ∈ interior K
    rwa [sphereProjectiveContract_inv hs y₀ (hK_hemi (interior_subset hx_int))]

theorem frontier_image_sphereProjectiveContract {n : ℕ} {s : ℝ} (hs : s ≠ 0)
    (y₀ : EuclideanAmbient n) {K : Set (SphereAmbient n)}
    (hK_cpt : IsCompact K)
    (hK_hemi : K ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) :
    frontier (sphereProjectiveContract s y₀ '' K) =
      sphereProjectiveContract s y₀ '' frontier K := by
  have hfK_cpt : IsCompact (sphereProjectiveContract s y₀ '' K) :=
    hK_cpt.image_of_continuousOn ((continuousOn_sphereProjectiveContract s y₀).mono hK_hemi)
  rw [hK_cpt.isClosed.frontier_eq, hfK_cpt.isClosed.frontier_eq,
    interior_image_sphereProjectiveContract hs y₀ hK_hemi]
  ext y; constructor
  · rintro ⟨⟨x, hxK, rfl⟩, hni⟩
    exact ⟨x, ⟨hxK, fun hxi ↦ hni ⟨x, hxi, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hxK, hx_ni⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rintro ⟨w, hw_int, hweq⟩
    have hxw : x = w := by
      rw [← sphereProjectiveContract_inv hs y₀ (hK_hemi hxK),
        ← sphereProjectiveContract_inv hs y₀ (hK_hemi (interior_subset hw_int))]
      exact congrArg (sphereProjectiveContract s⁻¹ y₀) hweq.symm
    exact hx_ni (hxw ▸ hw_int)

/-! ### 3. Preservation of Strict Convexity Under Projective Contraction -/

private lemma exists_tubular_threshold_of_sphere_chart {n : ℕ}
    {K₀ : Set (SphereAmbient n)} {p₀ : SphereAmbient n}
    {φ₀ ν₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc₀ : IsSphereBoundaryChart K₀ p₀ φ₀ ν₀)
    {γ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin (n + 2))}
    (hγ_cd0 : ContDiffAt ℝ ⊤ γ (0, 0))
    (hγ0 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), γ (y, 0) = φ₀ y)
    (hγ_norm : ∀ᶠ q in 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)), ‖γ q‖ = 1)
    (hγ_vel : 0 < ⟪deriv (fun t ↦ γ (0, t)) 0, ν₀ 0⟫) :
    ∃ r₁ > 0, ∃ δ₁ > 0,
      ∀ y ∈ Metric.ball 0 r₁, ∀ t ∈ Ioo (-δ₁) δ₁, ∀ x : SphereAmbient n,
        (x.val : EuclideanSpace ℝ (Fin (n + 2))) = γ (y, t) → (x ∈ K₀ ↔ t ≤ 0) := by
  let V := EuclideanSpace ℝ (Fin n)
  let E := EuclideanSpace ℝ (Fin (n + 2))
  rcases hc₀ with ⟨r₀, hr₀, δ₀, hδ₀, _, _, _, hφ₀0, hφ₀d, hν₀d, hprop₀, hIso₀, _, hmem₀⟩
  let Dom := (V × ℝ) × ℝ
  let Φ : Dom → E := fun q ↦ q.2 • (Real.cos q.1.2 • φ₀ q.1.1 + Real.sin q.1.2 • ν₀ q.1.1)
  let a₀ : Dom := ((0, 0), 1)
  have hφ_cd : ContDiffAt ℝ ⊤ φ₀ 0 := hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)
  have hν_cd : ContDiffAt ℝ ⊤ ν₀ 0 := hν₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)
  have hΦ_cd : ContDiffAt ℝ ⊤ Φ a₀ := by
    have hc1 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ q.2) a₀ := contDiffAt_snd
    have hc2 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ Real.cos q.1.2) a₀ :=
      Real.contDiff_cos.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)
    have hc3 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ φ₀ q.1.1) a₀ :=
      hφ_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst)
    have hc4 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ Real.sin q.1.2) a₀ :=
      Real.contDiff_sin.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)
    have hc5 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ ν₀ q.1.1) a₀ :=
      hν_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst)
    exact hc1.smul ((hc2.smul hc3).add (hc4.smul hc5))
  let π11 : Dom →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ V ℝ).comp (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)
  let π12 : Dom →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ V ℝ).comp (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)
  let π2 : Dom →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (V × ℝ) ℝ
  let DΦ_lin : Dom →L[ℝ] E :=
    (fderiv ℝ φ₀ 0).comp π11 + π12.smulRight (ν₀ 0) + π2.smulRight (φ₀ 0)
  have hΦ_deriv : HasFDerivAt Φ DΦ_lin a₀ := by
    have hq2 : HasFDerivAt (fun q : Dom ↦ q.2) π2 a₀ := π2.hasFDerivAt
    have hq11 : HasFDerivAt (fun q : Dom ↦ q.1.1) π11 a₀ := π11.hasFDerivAt
    have hq12 : HasFDerivAt (fun q : Dom ↦ q.1.2) π12 a₀ := π12.hasFDerivAt
    have hcos : HasFDerivAt (fun q : Dom ↦ Real.cos q.1.2) (0 : Dom →L[ℝ] ℝ) a₀ := by
      have h := (Real.hasDerivAt_cos (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.sin_zero, neg_zero, zero_smul] at h; exact h
    have hsin : HasFDerivAt (fun q : Dom ↦ Real.sin q.1.2) π12 a₀ := by
      have h := (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.cos_zero, one_smul] at h; exact h
    have hφ_d : HasFDerivAt (fun q : Dom ↦ φ₀ q.1.1) ((fderiv ℝ φ₀ 0).comp π11) a₀ :=
      HasFDerivAt.comp (g := φ₀) (f := fun q : Dom ↦ q.1.1) a₀
        ((hφ_cd.differentiableAt (by simp)).hasFDerivAt) hq11
    have hν_d : HasFDerivAt (fun q : Dom ↦ ν₀ q.1.1) ((fderiv ℝ ν₀ 0).comp π11) a₀ :=
      HasFDerivAt.comp (g := ν₀) (f := fun q : Dom ↦ q.1.1) a₀
        ((hν_cd.differentiableAt (by simp)).hasFDerivAt) hq11
    have htot := hq2.smul ((hcos.smul hφ_d).add (hsin.smul hν_d))
    refine htot.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
    simp [DΦ_lin, π11, π12, π2, a₀, Real.cos_zero, Real.sin_zero]
  have hpr0 := hprop₀ 0 (Metric.mem_ball_self hr₀)
  have hφ0_orth : ∀ v, ⟪φ₀ 0, fderiv ℝ φ₀ 0 v⟫ = 0 := fun v ↦ by
    have hconst : (fun y ↦ ‖φ₀ y‖ ^ 2) =ᶠ[𝓝 (0 : V)] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₀) fun y hy ↦ by
        dsimp only; rw [(hprop₀ y hy).1, one_pow]
    have h0 : fderiv ℝ (fun y ↦ ‖φ₀ y‖ ^ 2) 0 = 0 := by rw [hconst.fderiv_eq]; simp
    have hd := ((hφ_cd.differentiableAt (by simp)).hasFDerivAt.norm_sq).fderiv.symm.trans h0
    have hv := congrArg (fun F : V →L[ℝ] ℝ ↦ F v) hd
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
    linarith
  have hDΦ_inj : Injective DΦ_lin := by
    intro q₁ q₂ hq
    have hsub : DΦ_lin (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    set dq := q₁ - q₂
    have hdq_eq : fderiv ℝ φ₀ 0 dq.1.1 + dq.1.2 • ν₀ 0 + dq.2 • φ₀ 0 = 0 := hsub
    have h1 : dq.2 = 0 := by
      have h := congrArg (inner ℝ (φ₀ 0)) hdq_eq
      simp only [inner_add_right, inner_zero_right, real_inner_smul_right, hφ0_orth,
        hpr0.2.2.1, real_inner_self_eq_norm_sq, hpr0.1, one_pow, mul_zero, mul_one,
        zero_add] at h
      exact h
    have h2 : dq.1.2 = 0 := by
      have h := congrArg (fun w ↦ ⟪w, ν₀ 0⟫) hdq_eq
      simp only [inner_add_left, inner_smul_left, inner_zero_left, hpr0.2.2.2, hpr0.2.1,
        real_inner_self_eq_norm_sq, one_pow, hpr0.2.2.1, starRingEnd_apply, star_trivial,
        mul_zero, mul_one, zero_add, add_zero] at h
      exact h
    have h3 : dq.1.1 = 0 := by
      rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hdq_eq
      have h0 : ⟪dq.1.1, dq.1.1⟫ = 0 := by rw [← hIso₀, hdq_eq, inner_zero_left]
      exact inner_self_eq_zero.mp h0
    exact sub_eq_zero.mp (Prod.ext (Prod.ext h3 h2) h1)
  have hdim_eq : Module.finrank ℝ Dom = Module.finrank ℝ E := by
    simp only [Dom, V, E, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  let DΦ_equiv : Dom ≃L[ℝ] E :=
    (LinearEquiv.ofBijective DΦ_lin.toLinearMap
      ⟨hDΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp
        hDΦ_inj⟩).toContinuousLinearEquiv
  have hΦ_deriv' : HasFDerivAt Φ (DΦ_equiv : Dom →L[ℝ] E) a₀ := hΦ_deriv
  let Ψ : E → Dom := ContDiffAt.localInverse hΦ_cd hΦ_deriv' (by simp)
  have hΨ_cd : ContDiffAt ℝ ⊤ Ψ (Φ a₀) := ContDiffAt.to_localInverse hΦ_cd hΦ_deriv' (by simp)
  have hΦa0 : Φ a₀ = (p₀.val : E) := by simp [Φ, a₀, Real.cos_zero, Real.sin_zero, hφ₀0]
  have hΨ_left : ∀ᶠ q in 𝓝 a₀, Ψ (Φ q) = q :=
    (hΦ_cd.hasStrictFDerivAt hΦ_deriv' (by simp)).eventually_left_inverse
  have hΨ_p : Ψ (p₀.val : E) = a₀ := by rw [← hΦa0]; exact hΨ_left.self_of_nhds
  have hγ00 : γ (0, 0) = (p₀.val : E) := (hγ0.self_of_nhds).trans hφ₀0
  have hΨ_cd0 : ContDiffAt ℝ ⊤ Ψ (γ (0, 0)) := by rwa [hγ00, ← hΦa0]
  let σ₀ : V × ℝ → ℝ := fun q ↦ (Ψ (γ q)).1.2
  let y₀' : V × ℝ → V := fun q ↦ (Ψ (γ q)).1.1
  let τ₀ : V × ℝ → ℝ := fun q ↦ (Ψ (γ q)).2
  have hcomp_cd : ContDiffAt ℝ ⊤ (fun q ↦ Ψ (γ q)) (0, 0) := hΨ_cd0.comp (0, 0) hγ_cd0
  have hσ_cd : ContDiffAt ℝ ⊤ σ₀ (0, 0) :=
    contDiffAt_snd.comp (0, 0) (contDiffAt_fst.comp (0, 0) hcomp_cd)
  have hy'_cd : ContDiffAt ℝ ⊤ y₀' (0, 0) :=
    contDiffAt_fst.comp (0, 0) (contDiffAt_fst.comp (0, 0) hcomp_cd)
  have hτ_cd : ContDiffAt ℝ ⊤ τ₀ (0, 0) := contDiffAt_snd.comp (0, 0) hcomp_cd
  have hσ_zero_y : ∀ᶠ y in 𝓝 (0 : V), σ₀ (y, 0) = 0 := by
    have hlim : Tendsto (fun y : V ↦ ((y, (0 : ℝ)), (1 : ℝ))) (𝓝 0) (𝓝 a₀) :=
      ((continuous_id.prodMk continuous_const).prodMk continuous_const).tendsto' 0 a₀ rfl
    filter_upwards [hγ0, hlim.eventually hΨ_left] with y (hy : γ (y, 0) = φ₀ y) hleft
    dsimp only [σ₀]
    have hΦy : Φ ((y, 0), 1) = φ₀ y := by simp [Φ, Real.cos_zero, Real.sin_zero]
    rw [hy, ← hΦy, hleft]
  have hline_cd : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ Ψ (γ (0, t))) 0 :=
    hcomp_cd.comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have hy'0_cd : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ y₀' (0, t)) 0 :=
    contDiffAt_fst.comp 0 (contDiffAt_fst.comp 0 hline_cd)
  have hσ0_cd : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ σ₀ (0, t)) 0 :=
    contDiffAt_snd.comp 0 (contDiffAt_fst.comp 0 hline_cd)
  have hτ0_cd : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ τ₀ (0, t)) 0 := contDiffAt_snd.comp 0 hline_cd
  have hγt_cd : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ γ (0, t)) 0 :=
    hγ_cd0.comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have hright_t : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (Ψ (γ (0, t))) = γ (0, t) := by
    have hev_m : ∀ᶠ m in 𝓝 (γ (0, 0)), Φ (Ψ m) = m := by
      rw [hγ00, ← hΦa0]
      exact (hΦ_cd.hasStrictFDerivAt hΦ_deriv' (by simp)).eventually_right_inverse
    exact hγt_cd.continuousAt.eventually hev_m
  have hnorm_t : ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ (0, t)‖ = 1 :=
    (continuousAt_const.prodMk continuousAt_id).eventually hγ_norm
  have hτ0_ev : ∀ᶠ t in 𝓝 (0 : ℝ), τ₀ (0, t) = 1 := by
    have hy'0 : y₀' (0, 0) = 0 := by simp [y₀', hγ00, hΨ_p, a₀]
    have hτ00 : τ₀ (0, 0) = 1 := by simp [τ₀, hγ00, hΨ_p, a₀]
    have hy'_ev : ∀ᶠ t in 𝓝 (0 : ℝ), y₀' (0, t) ∈ Metric.ball 0 r₀ := by
      refine hy'0_cd.continuousAt.eventually ?_
      change ∀ᶠ y in 𝓝 (y₀' (0, 0)), y ∈ Metric.ball 0 r₀
      rw [hy'0]
      exact Metric.ball_mem_nhds 0 hr₀
    have hτ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < τ₀ (0, t) := by
      refine hτ0_cd.continuousAt.eventually ?_
      change ∀ᶠ y in 𝓝 (τ₀ (0, 0)), 0 < y
      rw [hτ00]
      exact lt_mem_nhds zero_lt_one
    filter_upwards [hnorm_t, hy'_ev, hτ_ev, hright_t] with t hnt hy't hτt hrt
    have hprm := hprop₀ (y₀' (0, t)) hy't
    have hnc : ‖Real.cos (σ₀ (0, t)) • φ₀ (y₀' (0, t)) +
        Real.sin (σ₀ (0, t)) • ν₀ (y₀' (0, t))‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        rw [one_pow, @norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
          hprm.2.2.1, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
          hprm.1, hprm.2.1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        exact Real.cos_sq_add_sin_sq _)
    have hn1 : ‖Φ (Ψ (γ (0, t)))‖ = 1 := by rw [hrt, hnt]
    dsimp only [Φ] at hn1
    change ‖τ₀ (0, t) • (Real.cos (σ₀ (0, t)) • φ₀ (y₀' (0, t)) +
      Real.sin (σ₀ (0, t)) • ν₀ (y₀' (0, t)))‖ = 1 at hn1
    rw [norm_smul, Real.norm_of_nonneg hτt.le, hnc, mul_one] at hn1
    exact hn1
  have hderiv_σ0 : deriv (fun t ↦ σ₀ (0, t)) 0 = ⟪deriv (fun t ↦ γ (0, t)) 0, ν₀ 0⟫ := by
    have hev_eq : (fun t : ℝ ↦ γ (0, t)) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ Real.cos (σ₀ (0, t)) • φ₀ (y₀' (0, t)) +
          Real.sin (σ₀ (0, t)) • ν₀ (y₀' (0, t)) := by
      filter_upwards [hright_t, hτ0_ev] with t hrt hτ1
      have h1 := hrt.symm
      change γ (0, t) = τ₀ (0, t) • (Real.cos (σ₀ (0, t)) • φ₀ (y₀' (0, t)) +
        Real.sin (σ₀ (0, t)) • ν₀ (y₀' (0, t))) at h1
      rw [hτ1, one_smul] at h1
      exact h1
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.cos (σ₀ (0, t)) • φ₀ (y₀' (0, t)) +
        Real.sin (σ₀ (0, t)) • ν₀ (y₀' (0, t)))
        (fderiv ℝ φ₀ 0 (deriv (fun t ↦ y₀' (0, t)) 0) +
          deriv (fun t ↦ σ₀ (0, t)) 0 • ν₀ 0) 0 := by
      have hc : HasDerivAt (fun t ↦ Real.cos (σ₀ (0, t))) 0 0 := by
        have h := HasDerivAt.comp (x := (0 : ℝ))
          (Real.hasDerivAt_cos (σ₀ (0, 0))) (hσ0_cd.differentiableAt (by simp)).hasDerivAt
        have hs0 : σ₀ (0, 0) = 0 := by simp [σ₀, hγ00, hΨ_p, a₀]
        rw [hs0, Real.sin_zero, neg_zero, zero_mul] at h; exact h
      have hs : HasDerivAt (fun t ↦ Real.sin (σ₀ (0, t))) (deriv (fun t ↦ σ₀ (0, t)) 0) 0 := by
        have h := HasDerivAt.comp (x := (0 : ℝ))
          (Real.hasDerivAt_sin (σ₀ (0, 0))) (hσ0_cd.differentiableAt (by simp)).hasDerivAt
        have hs0 : σ₀ (0, 0) = 0 := by simp [σ₀, hγ00, hΨ_p, a₀]
        rw [hs0, Real.cos_zero, one_mul] at h; exact h
      have hφt : HasDerivAt (fun t ↦ φ₀ (y₀' (0, t)))
          (fderiv ℝ φ₀ 0 (deriv (fun t ↦ y₀' (0, t)) 0)) 0 := by
        have hy0 : y₀' (0, 0) = 0 := by simp [y₀', hγ00, hΨ_p, a₀]
        have h := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
          ((hy0 ▸ hφ_cd).differentiableAt (by simp)).hasFDerivAt
          (hy'0_cd.differentiableAt (by simp)).hasDerivAt
        rwa [hy0] at h
      have hνt : HasDerivAt (fun t ↦ ν₀ (y₀' (0, t)))
          (fderiv ℝ ν₀ 0 (deriv (fun t ↦ y₀' (0, t)) 0)) 0 := by
        have hy0 : y₀' (0, 0) = 0 := by simp [y₀', hγ00, hΨ_p, a₀]
        have h := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
          ((hy0 ▸ hν_cd).differentiableAt (by simp)).hasFDerivAt
          (hy'0_cd.differentiableAt (by simp)).hasDerivAt
        rwa [hy0] at h
      have hy0 : y₀' (0, 0) = 0 := by simp [y₀', hγ00, hΨ_p, a₀]
      have hs0 : σ₀ (0, 0) = 0 := by simp [σ₀, hγ00, hΨ_p, a₀]
      refine ((hc.smul hφt).add (hs.smul hνt)).congr_deriv ?_
      simp [hy0, hs0, Real.cos_zero, Real.sin_zero]
    have hdγ : deriv (fun t ↦ γ (0, t)) 0 =
        fderiv ℝ φ₀ 0 (deriv (fun t ↦ y₀' (0, t)) 0) +
          deriv (fun t ↦ σ₀ (0, t)) 0 • ν₀ 0 :=
      (hd1.congr_of_eventuallyEq hev_eq).deriv
    rw [hdγ, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hpr0.2.1, one_pow, mul_one, hpr0.2.2.2, zero_add]
  have hderiv_pos0 : 0 < deriv (fun t ↦ σ₀ (0, t)) 0 := by
    rw [hderiv_σ0]; exact hγ_vel
  let dtσ : V × ℝ → ℝ := fun q ↦ fderiv ℝ σ₀ q (0, 1)
  have hdtσ_cont : ContinuousAt dtσ (0, 0) :=
    ((hσ_cd.fderiv_right (m := 1) (by simp)).continuousAt).clm_apply
      continuousAt_const
  have hdtσ0 : dtσ (0, 0) = deriv (fun t ↦ σ₀ (0, t)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ ((0 : V), t)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : V)).prodMk (hasDerivAt_id (0 : ℝ))
    exact ((hσ_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hline).deriv.symm
  have hdtσ_pos : ∀ᶠ q in 𝓝 ((0 : V), (0 : ℝ)), 0 < dtσ q :=
    hdtσ_cont.eventually (lt_mem_nhds (hdtσ0.symm ▸ hderiv_pos0))
  have hσ_diff_ev : ∀ᶠ q in 𝓝 ((0 : V), (0 : ℝ)), DifferentiableAt ℝ σ₀ q :=
    (hσ_cd.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have hright_ev : ∀ᶠ q in 𝓝 ((0 : V), (0 : ℝ)), Φ (Ψ (γ q)) = γ q :=
    hγ_cd0.continuousAt.eventually (by
      rw [hγ00, ← hΦa0]
      exact (hΦ_cd.hasStrictFDerivAt hΦ_deriv' (by simp)).eventually_right_inverse)
  have hy'_ball_ev : ∀ᶠ q in 𝓝 ((0 : V), (0 : ℝ)), y₀' q ∈ Metric.ball 0 r₀ := by
    have hy'0 : y₀' (0, 0) = 0 := by simp [y₀', hγ00, hΨ_p, a₀]
    exact hy'_cd.continuousAt.eventually (by rw [hy'0]; exact Metric.ball_mem_nhds 0 hr₀)
  have hσ_ball_ev : ∀ᶠ q in 𝓝 ((0 : V), (0 : ℝ)), σ₀ q ∈ Ioo (-δ₀) δ₀ := by
    have hs0 : σ₀ (0, 0) = 0 := by simp [σ₀, hγ00, hΨ_p, a₀]
    exact hσ_cd.continuousAt.eventually
      (by rw [hs0]; exact Ioo_mem_nhds (neg_lt_zero.mpr hδ₀) hδ₀)
  have hτ_pos_ev : ∀ᶠ q in 𝓝 ((0 : V), (0 : ℝ)), 0 < τ₀ q := by
    have hτ00 : τ₀ (0, 0) = 1 := by simp [τ₀, hγ00, hΨ_p, a₀]
    exact hτ_cd.continuousAt.eventually (by rw [hτ00]; exact lt_mem_nhds zero_lt_one)
  have hall_ev : ∀ᶠ q in 𝓝 ((0 : V), (0 : ℝ)),
      ‖γ q‖ = 1 ∧ 0 < dtσ q ∧ DifferentiableAt ℝ σ₀ q ∧
      Φ (Ψ (γ q)) = γ q ∧ y₀' q ∈ Metric.ball 0 r₀ ∧ σ₀ q ∈ Ioo (-δ₀) δ₀ ∧ 0 < τ₀ q := by
    filter_upwards [hγ_norm, hdtσ_pos, hσ_diff_ev, hright_ev, hy'_ball_ev, hσ_ball_ev,
      hτ_pos_ev] with q h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨S₁, hS₁_mem, S₂, hS₂_mem, hS_sub⟩ := mem_nhds_prod_iff.mp hall_ev
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Filter.inter_mem hS₁_mem hσ_zero_y)
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hS₂_mem
  refine ⟨r₁, hr₁, δ₁, hδ₁, ?_⟩
  intro y hy t ht x hx
  have hy_S₁ : y ∈ S₁ ∧ σ₀ (y, 0) = 0 := hr₁_sub hy
  have ht_sub : Ioo (-δ₁) δ₁ ⊆ S₂ := fun u hu ↦
    hδ₁_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
  have hmono : StrictMonoOn (fun u : ℝ ↦ σ₀ (y, u)) (Ioo (-δ₁) δ₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ₁) δ₁) ?_ ?_
    · intro u hu
      exact ((hS_sub (mk_mem_prod hy_S₁.1 (ht_sub hu))).2.2.1.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · intro u hu
      rw [interior_Ioo] at hu
      have hq := hS_sub (mk_mem_prod hy_S₁.1 (ht_sub hu))
      have hline : HasDerivAt (fun v : ℝ ↦ (y, v)) (0, 1) u :=
        (hasDerivAt_const u y).prodMk (hasDerivAt_id u)
      have hd : deriv (fun v : ℝ ↦ σ₀ (y, v)) u = fderiv ℝ σ₀ (y, u) (0, 1) :=
        (hq.2.2.1.hasFDerivAt.comp_hasDerivAt u hline).deriv
      rw [hd]; exact hq.2.1
  have hq := hS_sub (mk_mem_prod hy_S₁.1 (ht_sub ht))
  have hτ1 : τ₀ (y, t) = 1 := by
    have hprm := hprop₀ (y₀' (y, t)) hq.2.2.2.2.1
    have hnc : ‖Real.cos (σ₀ (y, t)) • φ₀ (y₀' (y, t)) +
        Real.sin (σ₀ (y, t)) • ν₀ (y₀' (y, t))‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        rw [one_pow, @norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
          hprm.2.2.1, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
          hprm.1, hprm.2.1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        exact Real.cos_sq_add_sin_sq _)
    have hn1 : ‖Φ (Ψ (γ (y, t)))‖ = 1 := by rw [hq.2.2.2.1, hq.1]
    dsimp only [Φ] at hn1
    rw [norm_smul, Real.norm_of_nonneg hq.2.2.2.2.2.2.le, hnc, mul_one] at hn1
    exact hn1
  have hx_eq : (x.val : E) = Real.cos (σ₀ (y, t)) • φ₀ (y₀' (y, t)) +
      Real.sin (σ₀ (y, t)) • ν₀ (y₀' (y, t)) := by
    rw [hx, ← hq.2.2.2.1]
    change τ₀ (y, t) • (Real.cos (σ₀ (y, t)) • φ₀ (y₀' (y, t)) +
        Real.sin (σ₀ (y, t)) • ν₀ (y₀' (y, t))) = _
    rw [hτ1, one_smul]
  have hx_mem : x ∈ K₀ ↔ σ₀ (y, t) ≤ 0 :=
    (hmem₀ (y₀' (y, t)) hq.2.2.2.2.1 (σ₀ (y, t)) hq.2.2.2.2.2.1 x hx_eq).2
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := mem_Ioo.mpr ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩
  have hmono_iff : σ₀ (y, t) ≤ 0 ↔ t ≤ 0 := by
    conv_lhs => rw [← hy_S₁.2]
    exact hmono.le_iff_le ht h0_mem
  exact hx_mem.trans hmono_iff

private lemma fderiv_snd_mul_of_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : V → ℝ} (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0)
    (hb0 : b 0 = 0) (hdb0 : fderiv ℝ b 0 = 0) (v w : V) :
    fderiv ℝ (fderiv ℝ (fun y ↦ a y * b y)) 0 v w = a 0 * fderiv ℝ (fderiv ℝ b) 0 v w := by
  have h1 : fderiv ℝ (fun y ↦ a y * b y) =ᶠ[𝓝 (0 : V)]
      fun y ↦ a y • fderiv ℝ b y + b y • fderiv ℝ a y := by
    filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with y hay hby
    exact ((hay.differentiableAt (by simp)).hasFDerivAt.mul
      (hby.differentiableAt (by simp)).hasFDerivAt).fderiv
  have ha1 : HasFDerivAt a (fderiv ℝ a 0) 0 := (ha.differentiableAt (by simp)).hasFDerivAt
  have hb1 : HasFDerivAt b (fderiv ℝ b 0) 0 := (hb.differentiableAt (by simp)).hasFDerivAt
  have ha2 : HasFDerivAt (fderiv ℝ a) (fderiv ℝ (fderiv ℝ a) 0) 0 :=
    ((ha.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt
  have hb2 : HasFDerivAt (fderiv ℝ b) (fderiv ℝ (fderiv ℝ b) 0) 0 :=
    ((hb.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt
  have hterm1 := ha1.smul hb2
  have hterm2 := hb1.smul ha2
  have hEq : fderiv ℝ (fderiv ℝ (fun y ↦ a y * b y)) 0 =
      a 0 • fderiv ℝ (fderiv ℝ b) 0 + (fderiv ℝ a 0).smulRight (fderiv ℝ b 0) +
        (b 0 • fderiv ℝ (fderiv ℝ a) 0 + (fderiv ℝ b 0).smulRight (fderiv ℝ a 0)) := by
    rw [h1.fderiv_eq]; exact (hterm1.add hterm2).fderiv
  have hv := congrArg (fun F : V →L[ℝ] V →L[ℝ] ℝ ↦ F v w) hEq
  simpa [hb0, hdb0] using hv

private lemma fderiv_snd_clm_comp_c {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : V → E}
    (hφ : ContDiffAt ℝ 2 φ 0) (ℓ : E →L[ℝ] ℝ) (v w : V) :
    fderiv ℝ (fderiv ℝ (ℓ ∘ φ)) 0 v w = ℓ (fderiv ℝ (fderiv ℝ φ) 0 v w) := by
  have h1 : fderiv ℝ (ℓ ∘ φ) =ᶠ[𝓝 (0 : V)] fun y ↦ ℓ.comp (fderiv ℝ φ y) :=
    (hφ.eventually (by simp)).mono fun y hy ↦
      (ℓ.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    ((hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt.differentiableAt
  have hcomp := ((ContinuousLinearMap.compL ℝ V E ℝ ℓ).hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
  have hfun : (fun y ↦ ℓ.comp (fderiv ℝ φ y)) =
      (ContinuousLinearMap.compL ℝ V E ℝ ℓ) ∘ fderiv ℝ φ := rfl
  rw [h1.fderiv_eq, hfun, hcomp, ContinuousLinearMap.comp_apply]; rfl

private lemma fderiv_comp_snd_linear_c {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (g ∘ M)) 0 v w = fderiv ℝ (fderiv ℝ g) 0 (M v) (M w) := by
  have h1 : fderiv ℝ (g ∘ M) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      fun y ↦ (fderiv ℝ g (M y)).comp M := by
    have hg_ev : ∀ᶠ z in 𝓝 (M 0), DifferentiableAt ℝ g z := by
      rw [map_zero]; exact (hg.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
    filter_upwards [M.continuous.continuousAt.eventually hg_ev] with y hgy
    exact (hgy.hasFDerivAt.comp y M.hasFDerivAt).fderiv
  have hg2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) (M 0) := by
    rw [map_zero]
    exact ((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt
  have hg2_comp : HasFDerivAt (fun y ↦ fderiv ℝ g (M y))
      ((fderiv ℝ (fderiv ℝ g) 0).comp M) 0 := hg2.comp 0 M.hasFDerivAt
  let flipM : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ).flip M
  have hfun : (fun y ↦ (fderiv ℝ g (M y)).comp M) = flipM ∘ (fun y ↦ fderiv ℝ g (M y)) := rfl
  have hEq := (flipM.hasFDerivAt.comp 0 hg2_comp).fderiv
  rw [h1.fderiv_eq, hfun, hEq]
  rfl

private lemma inner_lastS_c {n : ℕ} (u v : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪u, v⟫ = ⟪projFirstS u, projFirstS v⟫ + u (Fin.last (n + 1)) * v (Fin.last (n + 1)) := by
  have hdec : ∀ w : EuclideanSpace ℝ (Fin (n + 2)),
      w = sphereEquatorialLift (projFirstS w) +
        w (Fin.last (n + 1)) • EuclideanSpace.single (Fin.last (n + 1)) 1 := fun w ↦ by
    ext i; refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def, projFirstS_apply]
  conv_lhs => rw [hdec u, hdec v]
  have h1 : ⟪sphereEquatorialLift (projFirstS u),
      EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)⟫ = 0 := by
    simpa [SphereSpace.coe_val_northPole] using
      inner_sphereEquatorialLift_northPole (c := 1) (projFirstS u)
  have h2 : ⟪EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ),
      sphereEquatorialLift (projFirstS v)⟫ = 0 := by
    rw [real_inner_comm]; simpa [SphereSpace.coe_val_northPole] using
      inner_sphereEquatorialLift_northPole (c := 1) (projFirstS v)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sphereEquatorialLift, h1, h2, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one]
  ring

private lemma sphereProjectiveContract_mem_image_iff {n : ℕ} {s : ℝ} (hs : s ≠ 0)
    (y₀ : EuclideanAmbient n) {K₀ : Set (SphereAmbient n)}
    (hK₀_hemi : K₀ ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n))
    {x : SphereAmbient n}
    (hx_hemi : x ∈ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) :
    ∃ x₀ : SphereAmbient n,
      (x₀.val : EuclideanSpace ℝ (Fin (n + 2))) =
        sphereNormalizeVec (sphereGnomonicContractLin s⁻¹ y₀ x.val) ∧
      (x ∈ sphereProjectiveContract s y₀ '' K₀ ↔ x₀ ∈ K₀) := by
  refine ⟨sphereProjectiveContract s⁻¹ y₀ x,
    coe_sphereProjectiveContract_of_mem_hemisphere s⁻¹ y₀ hx_hemi, ?_⟩
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [sphereProjectiveContract_inv hs y₀ (hK₀_hemi hw)]
  · intro hx₀K
    refine ⟨sphereProjectiveContract s⁻¹ y₀ x, hx₀K, ?_⟩
    have hinv := sphereProjectiveContract_inv (inv_ne_zero hs) y₀ hx_hemi
    rwa [inv_inv] at hinv

private lemma hemi_pos_threshold_c {n : ℕ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    {ψ N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₁))
    (hNd : ContDiffOn ℝ ⊤ N (Metric.ball 0 r₁))
    (hps_last : 0 < (ψ 0) (Fin.last (n + 1))) :
    ∃ ρ₃ > 0, ∀ y t, dist y 0 < ρ₃ → dist t 0 < ρ₃ →
      ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
        v = Real.cos t • ψ y + Real.sin t • N y → 0 < v (Fin.last (n + 1)) := by
  let f : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun q ↦ Real.cos q.2 • ψ q.1 + Real.sin q.2 • N q.1
  have hψ0 : ContinuousAt ψ 0 := (hψd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)).continuousAt
  have hN0 : ContinuousAt N 0 := (hNd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)).continuousAt
  have hf_cont : ContinuousAt f (0, 0) :=
    ((ContinuousAt.comp (x := ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)))
          Real.continuous_cos.continuousAt continuousAt_snd).smul
        (ContinuousAt.comp (x := ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)))
          hψ0 continuousAt_fst)).add
      ((ContinuousAt.comp (x := ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)))
          Real.continuous_sin.continuousAt continuousAt_snd).smul
        (ContinuousAt.comp (x := ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)))
          hN0 continuousAt_fst))
  have hlast_cont : ContinuousAt (fun q ↦ (f q) (Fin.last (n + 1))) (0, 0) :=
    ((PiLp.continuous_apply 2 _ (Fin.last (n + 1))).continuousAt).comp hf_cont
  have hf0 : 0 < (f (0, 0)) (Fin.last (n + 1)) := by
    dsimp only [f]
    rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    exact hps_last
  obtain ⟨ρ₃, hρ₃, hsub⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (hlast_cont.eventually (isOpen_Ioi.mem_nhds hf0))
  refine ⟨ρ₃, hρ₃, fun y t hy ht v hv ↦ ?_⟩
  have hmem : (y, t) ∈ Metric.ball ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ρ₃ := by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hy ht
  have hpos : 0 < (f (y, t)) (Fin.last (n + 1)) := hsub hmem
  rwa [hv]

private lemma exists_chart_of_abstract_contraction {n : ℕ}
    {s : ℝ} (hs : 0 < s) (y₀ : EuclideanAmbient n)
    {K₀ Ks : Set (SphereAmbient n)} {p₀ ps : SphereAmbient n}
    (hp₀_last : 0 < (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)))
    (hps_val : (ps.val : EuclideanSpace ℝ (Fin (n + 2))) =
      sphereNormalizeVec (sphereGnomonicContractLin s y₀ p₀.val))
    (hps_last : 0 < (ps.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)))
    (hKs_mem_iff : ∀ x : SphereAmbient n,
      0 < (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) →
      ∃ x₀ : SphereAmbient n,
        (x₀.val : EuclideanSpace ℝ (Fin (n + 2))) =
          sphereNormalizeVec (sphereGnomonicContractLin s⁻¹ y₀ x.val) ∧
        (x ∈ Ks ↔ x₀ ∈ K₀))
    {φ₀ ν₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc₀ : IsSphereBoundaryChart K₀ p₀ φ₀ ν₀) :
    ∃ (r₁ : ℝ) (_ : 0 < r₁)
      (M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      let ψ := fun y ↦ sphereNormalizeVec (sphereGnomonicContractLin s y₀ (φ₀ y))
      let N := fun y ↦ sphereNormalizeVec (sphereGnomonicContractLinAdjInv s y₀ (ν₀ y))
      ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₁) ∧
      ContDiffOn ℝ ⊤ N (Metric.ball 0 r₁) ∧
      (∀ y ∈ Metric.ball 0 r₁, ‖ψ y‖ = 1 ∧ ‖N y‖ = 1 ∧ ⟪ψ y, N y⟫ = 0 ∧
        ∀ v, ⟪fderiv ℝ ψ y v, N y⟫ = 0) ∧
      (∀ y ∈ Metric.ball 0 r₁, sphereGnomonicContractLinAdjInv s y₀ (ν₀ y) ≠ 0) ∧
      sphereGnomonicContractLin s y₀ (φ₀ 0) ≠ 0 ∧
      (∀ v, ⟪φ₀ 0, fderiv ℝ φ₀ 0 v⟫ = 0) ∧
      (∀ v w, ⟪fderiv ℝ ψ 0 (M v), fderiv ℝ ψ 0 (M w)⟫ = ⟪v, w⟫) ∧
      IsSphereBoundaryChart Ks ps (ψ ∘ M) (N ∘ M) := by
  let V := EuclideanSpace ℝ (Fin n)
  let E := EuclideanSpace ℝ (Fin (n + 2))
  rcases hc₀ with ⟨r₀, hr₀, δ₀, hδ₀, U₀, hU₀_open, hp₀_U₀, hφ₀0, hφ₀d, hν₀d, hprop₀, hIso₀,
    huniq₀, hmem₀⟩
  have hc₀_full : IsSphereBoundaryChart K₀ p₀ φ₀ ν₀ :=
    ⟨r₀, hr₀, δ₀, hδ₀, U₀, hU₀_open, hp₀_U₀, hφ₀0, hφ₀d, hν₀d, hprop₀, hIso₀, huniq₀, hmem₀⟩
  let L := sphereGnomonicContractLin s y₀
  let Linv := sphereGnomonicContractLin s⁻¹ y₀
  let Ladj := sphereGnomonicContractLinAdjInv s y₀
  have hL_ne0 : ∀ y, (φ₀ y) (Fin.last (n + 1)) ≠ 0 → L (φ₀ y) ≠ 0 :=
    fun y hy ↦ sphereGnomonicContractLin_ne_zero_of_last_ne s y₀ hy
  have hφ₀0_last : (φ₀ 0) (Fin.last (n + 1)) = (p₀.val : E) (Fin.last (n + 1)) := by rw [hφ₀0]
  have hcont_last : ContinuousAt (fun y : V ↦ (φ₀ y) (Fin.last (n + 1))) 0 :=
    ((PiLp.continuous_apply 2 _ (Fin.last (n + 1))).continuousAt).comp
      (hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).continuousAt
  obtain ⟨r_pos, hr_pos, hr_last⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hcont_last.eventually (lt_mem_nhds (hφ₀0_last.symm ▸ hp₀_last)))
  let r₁ := min r₀ r_pos
  have hr₁ : 0 < r₁ := lt_min hr₀ hr_pos
  have hpr0 := hprop₀ 0 (Metric.mem_ball_self hr₀)
  have hLadj_ne : ∀ y ∈ Metric.ball (0 : V) r₁, Ladj (ν₀ y) ≠ 0 := fun y hy h0 ↦ by
    have hself := inner_sphereGnomonicContractLin_adjInv hs.ne' y₀ (ν₀ y) (ν₀ y)
    dsimp only [Ladj] at h0
    rw [h0, inner_zero_right, real_inner_self_eq_norm_sq,
      (hprop₀ y (Metric.ball_subset_ball (min_le_left _ _) hy)).2.1, one_pow] at hself
    exact zero_ne_one hself
  let ψ : V → E := fun y ↦ sphereNormalizeVec (L (φ₀ y))
  let N : V → E := fun y ↦ sphereNormalizeVec (Ladj (ν₀ y))
  have hψ0 : ψ 0 = (ps.val : E) := by
    dsimp only [ψ, L]; rw [hφ₀0, hps_val]
  have hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₁) := fun y hy ↦ by
    have hy0 : y ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _) hy
    have hyl : 0 < (φ₀ y) (Fin.last (n + 1)) :=
      hr_last (Metric.ball_subset_ball (min_le_right _ _) hy)
    exact ((contDiffAt_sphereNormalizeVec (hL_ne0 y hyl.ne')).comp y
      (L.contDiff.contDiffAt.comp y (hφ₀d.contDiffAt (isOpen_ball.mem_nhds hy0)))).contDiffWithinAt
  have hNd : ContDiffOn ℝ ⊤ N (Metric.ball 0 r₁) := fun y hy ↦ by
    have hy0 : y ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _) hy
    exact ((contDiffAt_sphereNormalizeVec (hLadj_ne y hy)).comp y
      (Ladj.contDiff.contDiffAt.comp y
        (hν₀d.contDiffAt (isOpen_ball.mem_nhds hy0)))).contDiffWithinAt
  have hunit : ∀ y ∈ Metric.ball (0 : V) r₁, ‖ψ y‖ = 1 ∧ ‖N y‖ = 1 ∧ ⟪ψ y, N y⟫ = 0 ∧
      ∀ v, ⟪fderiv ℝ ψ y v, N y⟫ = 0 := by
    intro y hy
    have hy0 : y ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _) hy
    have hyl : 0 < (φ₀ y) (Fin.last (n + 1)) :=
      hr_last (Metric.ball_subset_ball (min_le_right _ _) hy)
    have hpry := hprop₀ y hy0
    have hLφ_ne : L (φ₀ y) ≠ 0 := hL_ne0 y hyl.ne'
    have hLaν_ne : Ladj (ν₀ y) ≠ 0 := hLadj_ne y hy
    have horth_y : ⟪ψ y, N y⟫ = 0 := by
      dsimp only [ψ, N, L, Ladj]
      simp only [sphereNormalizeVec_def, real_inner_smul_left, real_inner_smul_right,
        inner_sphereGnomonicContractLin_adjInv hs.ne', hpry.2.2.1, mul_zero]
    refine ⟨norm_sphereNormalizeVec hLφ_ne, norm_sphereNormalizeVec hLaν_ne, horth_y, fun v ↦ ?_⟩
    have hd_φ : DifferentiableAt ℝ φ₀ y :=
      (hφ₀d.contDiffAt (isOpen_ball.mem_nhds hy0)).differentiableAt (by simp)
    have hd_Lφ : HasFDerivAt (fun z ↦ L (φ₀ z)) (L.comp (fderiv ℝ φ₀ y)) y :=
      L.hasFDerivAt.comp y hd_φ.hasFDerivAt
    have hd_ψ : fderiv ℝ ψ y =
        (fderiv ℝ (sphereNormalizeVec (n := n)) (L (φ₀ y))).comp (L.comp (fderiv ℝ φ₀ y)) :=
      (HasFDerivAt.comp (g := sphereNormalizeVec (n := n)) (f := fun z ↦ L (φ₀ z)) y
        ((contDiffAt_sphereNormalizeVec hLφ_ne).differentiableAt (by simp)).hasFDerivAt
        hd_Lφ).fderiv
    rw [hd_ψ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fderiv_sphereNormalizeVec hLφ_ne, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left]
    have h1 : ⟪L (φ₀ y), N y⟫ = 0 := by
      dsimp only [N, L, Ladj]
      simp only [sphereNormalizeVec_def, real_inner_smul_right,
        inner_sphereGnomonicContractLin_adjInv hs.ne', hpry.2.2.1, mul_zero]
    have h2 : ⟪L (fderiv ℝ φ₀ y v), N y⟫ = 0 := by
      dsimp only [N, L, Ladj]
      simp only [sphereNormalizeVec_def, real_inner_smul_right,
        inner_sphereGnomonicContractLin_adjInv hs.ne', hpry.2.2.2 v, mul_zero]
    rw [h1, h2, mul_zero, mul_zero, sub_zero]
  have hφ₀_orth0 : ∀ v, ⟪φ₀ 0, fderiv ℝ φ₀ 0 v⟫ = 0 := fun v ↦ by
    have hconst : (fun y ↦ ‖φ₀ y‖ ^ 2) =ᶠ[𝓝 (0 : V)] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₀) fun y hy ↦ by
        dsimp only; rw [(hprop₀ y hy).1, one_pow]
    have h0 : fderiv ℝ (fun y ↦ ‖φ₀ y‖ ^ 2) 0 = 0 := by rw [hconst.fderiv_eq]; simp
    have hns := ((hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).differentiableAt
      (by simp)).hasFDerivAt.norm_sq.fderiv
    have hv := congrArg (fun F : V →L[ℝ] ℝ ↦ F v) (h0.symm.trans hns)
    simp only [zero_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
    linarith
  have hinj_ψ : Injective (fderiv ℝ ψ 0) := by
    have hLφ_cd : ContDiffAt ℝ 1 (L ∘ φ₀) 0 :=
      L.contDiff.contDiffAt.comp 0
        ((hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).of_le (by simp))
    have hLφ_ne : (L ∘ φ₀) 0 ≠ 0 := hL_ne0 0 (hφ₀0_last ▸ hp₀_last.ne')
    have hfderiv_Lφ : fderiv ℝ (L ∘ φ₀) 0 = L.comp (fderiv ℝ φ₀ 0) :=
      (L.hasFDerivAt.comp 0
        ((hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).differentiableAt
          (by simp)).hasFDerivAt).fderiv
    have hinj_Lφ : Injective (fderiv ℝ (L ∘ φ₀) 0) := by
      rw [hfderiv_Lφ]
      intro u v huv
      have hLu : Linv (L (fderiv ℝ φ₀ 0 u)) = Linv (L (fderiv ℝ φ₀ 0 v)) :=
        congrArg Linv huv
      dsimp only [L, Linv] at hLu
      rw [sphereGnomonicContractLin_inv hs.ne' y₀, sphereGnomonicContractLin_inv hs.ne' y₀] at hLu
      have h0 : ⟪u - v, u - v⟫ = 0 := by
        rw [← hIso₀ (u - v) (u - v), map_sub, hLu, sub_self, inner_zero_left]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have hrad_Lφ : (L ∘ φ₀) 0 ∉ LinearMap.range (fderiv ℝ (L ∘ φ₀) 0).toLinearMap := by
      rw [hfderiv_Lφ]
      rintro ⟨u, hu⟩
      have h1 := congrArg Linv hu
      dsimp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        Function.comp_apply, L, Linv] at h1
      rw [sphereGnomonicContractLin_inv hs.ne' y₀, sphereGnomonicContractLin_inv hs.ne' y₀] at h1
      have h2 := congrArg (inner ℝ (φ₀ 0)) h1
      rw [hφ₀_orth0 u, real_inner_self_eq_norm_sq, hpr0.1, one_pow] at h2
      exact zero_ne_one h2
    exact injective_fderiv_sphereNormalizeVec_comp hLφ_cd hLφ_ne hinj_Lφ hrad_Lφ
  let γ_raw : V × ℝ → E := fun q ↦
    Linv (Real.cos q.2 • ψ q.1 + Real.sin q.2 • N q.1)
  have hγ_raw_y0 : ∀ y ∈ Metric.ball (0 : V) r₁, γ_raw (y, 0) = ‖L (φ₀ y)‖⁻¹ • φ₀ y := fun y _ ↦ by
    dsimp only [γ_raw, ψ, L, Linv]
    rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, sphereNormalizeVec_def,
      map_smul, sphereGnomonicContractLin_inv hs.ne' y₀]
  have hLφ0_ne : L (φ₀ 0) ≠ 0 := hL_ne0 0 (hφ₀0_last ▸ hp₀_last.ne')
  have hγ_raw00 : γ_raw (0, 0) = ‖L (φ₀ 0)‖⁻¹ • φ₀ 0 := hγ_raw_y0 0 (Metric.mem_ball_self hr₁)
  have hγ_raw00_ne : γ_raw (0, 0) ≠ 0 := by
    rw [hγ_raw00]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hLφ0_ne))
      (fun h0 ↦ by have h := hpr0.1; rw [h0, norm_zero] at h; exact zero_ne_one h)
  have hγ_raw_cd : ContDiffAt ℝ ⊤ γ_raw (0, 0) := by
    have hψ_at : ContDiffAt ℝ ⊤ ψ 0 := hψd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)
    have hN_at : ContDiffAt ℝ ⊤ N 0 := hNd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)
    exact Linv.contDiff.contDiffAt.comp (0, 0)
      (((Real.contDiff_cos.contDiffAt.comp (0, 0) contDiffAt_snd).smul
          (hψ_at.comp (0, 0) contDiffAt_fst)).add
        ((Real.contDiff_sin.contDiffAt.comp (0, 0) contDiffAt_snd).smul
          (hN_at.comp (0, 0) contDiffAt_fst)))
  let γ : V × ℝ → E := fun q ↦ sphereNormalizeVec (γ_raw q)
  have hγ_cd0 : ContDiffAt ℝ ⊤ γ (0, 0) :=
    (contDiffAt_sphereNormalizeVec hγ_raw00_ne).comp (0, 0) hγ_raw_cd
  have hγ0 : ∀ᶠ y in 𝓝 (0 : V), γ (y, 0) = φ₀ y := by
    filter_upwards [Metric.ball_mem_nhds 0 hr₁] with y hy
    have hy0 : y ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _) hy
    have hyl : 0 < (φ₀ y) (Fin.last (n + 1)) :=
      hr_last (Metric.ball_subset_ball (min_le_right _ _) hy)
    have hcpos : 0 < ‖L (φ₀ y)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hL_ne0 y hyl.ne'))
    dsimp only [γ]
    rw [hγ_raw_y0 y hy, sphereNormalizeVec_def, norm_smul, Real.norm_of_nonneg hcpos.le,
      (hprop₀ y hy0).1, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr
        (hL_ne0 y hyl.ne')), one_smul]
  have hγ_raw_ne_ev : ∀ᶠ q in 𝓝 ((0 : V), (0 : ℝ)), γ_raw q ≠ 0 :=
    hγ_raw_cd.continuousAt.eventually (isOpen_ne.mem_nhds hγ_raw00_ne)
  have hγ_norm : ∀ᶠ q in 𝓝 ((0 : V), (0 : ℝ)), ‖γ q‖ = 1 :=
    hγ_raw_ne_ev.mono fun _ hq ↦ norm_sphereNormalizeVec hq
  have hγ_vel : 0 < ⟪deriv (fun t ↦ γ (0, t)) 0, ν₀ 0⟫ := by
    have hd_raw : HasDerivAt (fun t : ℝ ↦ γ_raw (0, t)) (Linv (N 0)) 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ Real.cos t • ψ 0) 0 0 := by
        have h := (Real.hasDerivAt_cos (0 : ℝ)).smul_const (ψ 0)
        simpa [Real.sin_zero] using h
      have hs' : HasDerivAt (fun t : ℝ ↦ Real.sin t • N 0) (N 0) 0 := by
        have h := (Real.hasDerivAt_sin (0 : ℝ)).smul_const (N 0)
        simpa [Real.cos_zero] using h
      have hcomp := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) Linv.hasFDerivAt (hc.add hs')
      rw [zero_add] at hcomp
      exact hcomp
    have hsn_fd : HasFDerivAt (sphereNormalizeVec (n := n))
        (fderiv ℝ (sphereNormalizeVec (n := n)) (γ_raw (0, 0))) (γ_raw (0, 0)) :=
      ((contDiffAt_sphereNormalizeVec hγ_raw00_ne).differentiableAt (by simp)).hasFDerivAt
    have hd_γ : HasDerivAt (fun t : ℝ ↦ γ (0, t))
        (fderiv ℝ (sphereNormalizeVec (n := n)) (γ_raw (0, 0)) (Linv (N 0))) 0 := by
      have hc1 : HasDerivAt ((sphereNormalizeVec (n := n)) ∘ fun t : ℝ ↦ γ_raw (0, t))
          (fderiv ℝ (sphereNormalizeVec (n := n)) (γ_raw (0, 0)) (Linv (N 0))) 0 :=
        hsn_fd.comp_hasDerivAt 0 hd_raw
      exact hc1
    rw [hd_γ.deriv, fderiv_sphereNormalizeVec hγ_raw00_ne, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left]
    have hφν : ⟪γ_raw (0, 0), ν₀ 0⟫ = 0 := by
      rw [hγ_raw00, real_inner_smul_left, hpr0.2.2.1, mul_zero]
    have hLN : ⟪Linv (N 0), ν₀ 0⟫ = ‖Ladj (ν₀ 0)‖ := by
      dsimp only [N, Linv, Ladj]
      rw [sphereNormalizeVec_def, map_smul, real_inner_smul_left]
      have hLi : sphereGnomonicContractLin s y₀
          (sphereGnomonicContractLin s⁻¹ y₀
            (sphereGnomonicContractLinAdjInv s y₀ (ν₀ 0))) =
            sphereGnomonicContractLinAdjInv s y₀ (ν₀ 0) := by
        have h := sphereGnomonicContractLin_inv (inv_ne_zero hs.ne') y₀
          (sphereGnomonicContractLinAdjInv s y₀ (ν₀ 0))
        rwa [inv_inv] at h
      have h1 : ⟪sphereGnomonicContractLin s⁻¹ y₀
          (sphereGnomonicContractLinAdjInv s y₀ (ν₀ 0)), ν₀ 0⟫ =
          ⟪sphereGnomonicContractLin s y₀
            (sphereGnomonicContractLin s⁻¹ y₀
               (sphereGnomonicContractLinAdjInv s y₀ (ν₀ 0))),
            sphereGnomonicContractLinAdjInv s y₀ (ν₀ 0)⟫ :=
        (inner_sphereGnomonicContractLin_adjInv hs.ne' y₀ _ _).symm
      rw [h1, hLi, real_inner_self_eq_norm_sq]
      have hne : ‖sphereGnomonicContractLinAdjInv s y₀ (ν₀ 0)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (hLadj_ne 0 (Metric.mem_ball_self hr₁))
      field_simp [hne]
    rw [hφν, mul_zero, sub_zero, hLN]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hγ_raw00_ne))
      (norm_pos_iff.mpr (hLadj_ne 0 (Metric.mem_ball_self hr₁)))
  obtain ⟨r₂, hr₂, δ₂, hδ₂, htub⟩ :=
    exists_tubular_threshold_of_sphere_chart hc₀_full hγ_cd0 hγ0 hγ_norm hγ_vel
  obtain ⟨ρ₃, hρ₃, hρ₃_sub⟩ := hemi_pos_threshold_c hr₁ hψd hNd (hψ0.symm ▸ hps_last)
  let r' := min r₁ (min r₂ ρ₃)
  let δ' := min δ₂ ρ₃
  have hr' : 0 < r' := lt_min hr₁ (lt_min hr₂ hρ₃)
  have hδ' : 0 < δ' := lt_min hδ₂ hρ₃
  have hmem_s : ∀ y ∈ Metric.ball (0 : V) r', ∀ t ∈ Ioo (-δ') δ', ∀ x : SphereAmbient n,
      (x.val : E) = Real.cos t • ψ y + Real.sin t • N y → (x ∈ Ks ↔ t ≤ 0) := by
    intro y hy t ht x hx
    have hy2 : y ∈ Metric.ball 0 r₂ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
    have hy3 : dist y 0 < ρ₃ :=
      Metric.mem_ball.mp (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy)
    have ht2 : t ∈ Ioo (-δ₂) δ₂ :=
      ⟨(neg_le_neg (min_le_left δ₂ ρ₃)).trans_lt ht.1, ht.2.trans_le (min_le_left δ₂ ρ₃)⟩
    have ht3 : dist t 0 < ρ₃ := by
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr
        ⟨(neg_le_neg (min_le_right δ₂ ρ₃)).trans_lt ht.1, ht.2.trans_le (min_le_right δ₂ ρ₃)⟩
    obtain ⟨x₀, hx₀_val, hx_iff⟩ := hKs_mem_iff x (hρ₃_sub y t hy3 ht3 x.val hx)
    have hx₀_γ : (x₀.val : E) = γ (y, t) :=
      hx₀_val.trans (congrArg (fun v ↦ sphereNormalizeVec (Linv v)) hx)
    exact hx_iff.trans (htub y hy2 t ht2 x₀ hx₀_γ)
  obtain ⟨M, hM, hchart⟩ := isSphereBoundaryChart_of_immersion_exists_linearEquiv hr' hδ' hψ0
    (hψd.mono (Metric.ball_subset_ball (min_le_left _ _)))
    (hNd.mono (Metric.ball_subset_ball (min_le_left _ _)))
    (fun y hy ↦ hunit y (Metric.ball_subset_ball (min_le_left _ _) hy))
    hinj_ψ hmem_s
  exact ⟨r₁, hr₁, M, hψd, hNd, hunit, hLadj_ne, hLφ0_ne, hφ₀_orth0, hM, hchart⟩

private lemma norm_sphereGnomonicContractLin_any_le {n : ℕ} (c : ℝ)
    (y₀ : EuclideanAmbient n) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖sphereGnomonicContractLin c y₀ w‖ ≤ (|c| + |1 - c| * ‖y₀‖ + 1) * ‖w‖ := by
  have hlast_le : |w (Fin.last (n + 1))| ≤ ‖w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (Fin.last (n + 1))
  have hproj_le : ‖projFirstS w‖ ≤ ‖w‖ := by
    have hpyth := inner_lastS_c w w
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hpyth
    nlinarith [sq_nonneg (w (Fin.last (n + 1))), norm_nonneg (projFirstS w), norm_nonneg w]
  have hdec : sphereGnomonicContractLin c y₀ w =
      sphereEquatorialLift (c • projFirstS w + ((1 - c) * w (Fin.last (n + 1))) • y₀) +
        w (Fin.last (n + 1)) • EuclideanSpace.single (Fin.last (n + 1)) 1 := by
    ext i; refine Fin.lastCases ?_ ?_ i <;>
      simp [sphereGnomonicContractLin_apply, sphereEquatorialLift_def, projFirstS_apply,
        Fin.snoc_castSucc, Fin.snoc_last]
  calc ‖sphereGnomonicContractLin c y₀ w‖
      ≤ ‖sphereEquatorialLift (c • projFirstS w + ((1 - c) * w (Fin.last (n + 1))) • y₀)‖ +
          ‖w (Fin.last (n + 1)) • EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)‖ := by
        rw [hdec]; exact norm_add_le _ _
    _ ≤ (‖c • projFirstS w‖ + ‖((1 - c) * w (Fin.last (n + 1))) • y₀‖) +
          |w (Fin.last (n + 1))| := by
        rw [norm_sphereEquatorialLift, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_eq_abs]
        gcongr; exact norm_add_le _ _
    _ = |c| * ‖projFirstS w‖ + |1 - c| * |w (Fin.last (n + 1))| * ‖y₀‖ +
          |w (Fin.last (n + 1))| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    _ ≤ |c| * ‖w‖ + |1 - c| * ‖w‖ * ‖y₀‖ + ‖w‖ := by gcongr
    _ = (|c| + |1 - c| * ‖y₀‖ + 1) * ‖w‖ := by ring

private lemma norm_sphereGnomonicContractLin_le {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (y₀ : EuclideanAmbient n) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖sphereGnomonicContractLin s y₀ w‖ ≤ (2 + ‖y₀‖) * ‖w‖ := by
  refine (norm_sphereGnomonicContractLin_any_le s y₀ w).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg w))
  rw [abs_of_pos hs, abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg y₀]

private lemma norm_sphereGnomonicContractLin_inv_le {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (y₀ : EuclideanAmbient n) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖sphereGnomonicContractLin s⁻¹ y₀ w‖ ≤ (s⁻¹ * (2 + ‖y₀‖)) * ‖w‖ := by
  have hge1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr hs1
  refine (norm_sphereGnomonicContractLin_any_le s⁻¹ y₀ w).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg w))
  rw [abs_of_pos (inv_pos.mpr hs), abs_of_nonpos (by linarith)]
  nlinarith [norm_nonneg y₀]

private lemma norm_sphereGnomonicContractLinAdjInv_ge {n : ℕ} {s : ℝ} (hs : 0 < s)
    (y₀ : EuclideanAmbient n) {p ν : EuclideanSpace ℝ (Fin (n + 2))}
    (hp_norm : ‖p‖ = 1) (hν_norm : ‖ν‖ = 1) (horth : ⟪p, ν⟫ = 0)
    (hp_last : 0 < p (Fin.last (n + 1))) :
    s⁻¹ * p (Fin.last (n + 1)) ≤ ‖sphereGnomonicContractLinAdjInv s y₀ ν‖ := by
  have hpyth_p : ‖projFirstS p‖ ^ 2 + (p (Fin.last (n + 1))) ^ 2 = 1 := by
    have h := inner_lastS_c p p
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp_norm, one_pow, ← sq] at h
    exact h.symm
  have hpyth_ν : ‖projFirstS ν‖ ^ 2 + (ν (Fin.last (n + 1))) ^ 2 = 1 := by
    have h := inner_lastS_c ν ν
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hν_norm, one_pow, ← sq] at h
    exact h.symm
  have horth_c : ⟪projFirstS p, projFirstS ν⟫ +
      p (Fin.last (n + 1)) * ν (Fin.last (n + 1)) = 0 := by rw [← inner_lastS_c, horth]
  have hcs : (p (Fin.last (n + 1))) ^ 2 * (ν (Fin.last (n + 1))) ^ 2 ≤
      ‖projFirstS p‖ ^ 2 * ‖projFirstS ν‖ ^ 2 := by
    have h1 : |p (Fin.last (n + 1)) * ν (Fin.last (n + 1))| ≤
        ‖projFirstS p‖ * ‖projFirstS ν‖ := by
      rw [show p (Fin.last (n + 1)) * ν (Fin.last (n + 1)) = -⟪projFirstS p, projFirstS ν⟫ by
        linarith, abs_neg]
      exact abs_real_inner_le_norm _ _
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, mul_pow, mul_pow] at h2
  have hproj_ν_ge : p (Fin.last (n + 1)) ≤ ‖projFirstS ν‖ :=
    (sq_le_sq₀ hp_last.le (norm_nonneg _)).mp (by
      linarith [hpyth_p, hpyth_ν, hcs,
        show ‖projFirstS p‖ ^ 2 * ‖projFirstS ν‖ ^ 2 +
            (p (Fin.last (n + 1))) ^ 2 * ‖projFirstS ν‖ ^ 2 = ‖projFirstS ν‖ ^ 2 by
          rw [← add_mul, hpyth_p, one_mul],
        show (p (Fin.last (n + 1))) ^ 2 * ‖projFirstS ν‖ ^ 2 +
            (p (Fin.last (n + 1))) ^ 2 * (ν (Fin.last (n + 1))) ^ 2 =
            (p (Fin.last (n + 1))) ^ 2 by rw [← mul_add, hpyth_ν, mul_one]])
  have hproj_Ladj : projFirstS (sphereGnomonicContractLinAdjInv s y₀ ν) = s⁻¹ • projFirstS ν :=
    projFirstS_sphereGnomonicContractLinAdjInv s y₀ ν
  have hLadj_ge_proj : ‖projFirstS (sphereGnomonicContractLinAdjInv s y₀ ν)‖ ≤
      ‖sphereGnomonicContractLinAdjInv s y₀ ν‖ := by
    have hpyth := inner_lastS_c (sphereGnomonicContractLinAdjInv s y₀ ν)
      (sphereGnomonicContractLinAdjInv s y₀ ν)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq] at hpyth
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ((sphereGnomonicContractLinAdjInv s y₀ ν) (Fin.last (n + 1)))])
  calc s⁻¹ * p (Fin.last (n + 1))
      ≤ s⁻¹ * ‖projFirstS ν‖ := mul_le_mul_of_nonneg_left hproj_ν_ge (inv_nonneg.mpr hs.le)
    _ = ‖projFirstS (sphereGnomonicContractLinAdjInv s y₀ ν)‖ := by
        rw [hproj_Ladj, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    _ ≤ ‖sphereGnomonicContractLinAdjInv s y₀ ν‖ := hLadj_ge_proj

private lemma norm_reparam_le_of_contraction {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (y₀ : EuclideanAmbient n)
    {φ₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hφ₀_diff : DifferentiableAt ℝ φ₀ 0)
    (hIso₀ : ∀ v w, ⟪fderiv ℝ φ₀ 0 v, fderiv ℝ φ₀ 0 w⟫ = ⟪v, w⟫)
    (hφ₀_orth0 : ∀ v, ⟪φ₀ 0, fderiv ℝ φ₀ 0 v⟫ = 0)
    (hLφ0_ne : sphereGnomonicContractLin s y₀ (φ₀ 0) ≠ 0)
    (M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hM : ∀ v w,
      ⟪fderiv ℝ (fun y ↦ sphereNormalizeVec (sphereGnomonicContractLin s y₀ (φ₀ y))) 0 (M v),
        fderiv ℝ (fun y ↦ sphereNormalizeVec (sphereGnomonicContractLin s y₀ (φ₀ y))) 0 (M w)⟫ =
        ⟪v, w⟫)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖M v‖ ≤ (‖sphereGnomonicContractLin s y₀ (φ₀ 0)‖ * (s⁻¹ * (2 + ‖y₀‖))) * ‖v‖ := by
  let ψ := fun y ↦ sphereNormalizeVec (sphereGnomonicContractLin s y₀ (φ₀ y))
  have hLφ0_pos : 0 < ‖sphereGnomonicContractLin s y₀ (φ₀ 0)‖ := norm_pos_iff.mpr hLφ0_ne
  have hv_norm : ‖fderiv ℝ ψ 0 (M v)‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hM v v]
  have hderiv_ψ : fderiv ℝ ψ 0 (M v) =
      ‖sphereGnomonicContractLin s y₀ (φ₀ 0)‖⁻¹ •
          sphereGnomonicContractLin s y₀ (fderiv ℝ φ₀ 0 (M v)) -
        ((‖sphereGnomonicContractLin s y₀ (φ₀ 0)‖ ^ 3)⁻¹ *
          ⟪sphereGnomonicContractLin s y₀ (φ₀ 0),
            sphereGnomonicContractLin s y₀ (fderiv ℝ φ₀ 0 (M v))⟫) •
          sphereGnomonicContractLin s y₀ (φ₀ 0) := by
    have hLφ_d : HasFDerivAt (fun y ↦ sphereGnomonicContractLin s y₀ (φ₀ y))
        ((sphereGnomonicContractLin s y₀).comp (fderiv ℝ φ₀ 0)) 0 :=
      (sphereGnomonicContractLin s y₀).hasFDerivAt.comp 0 hφ₀_diff.hasFDerivAt
    have hsn_d : HasFDerivAt (sphereNormalizeVec (n := n))
        (fderiv ℝ (sphereNormalizeVec (n := n)) (sphereGnomonicContractLin s y₀ (φ₀ 0)))
        (sphereGnomonicContractLin s y₀ (φ₀ 0)) :=
      ((contDiffAt_sphereNormalizeVec hLφ0_ne).differentiableAt (by simp)).hasFDerivAt
    have hψ_d : fderiv ℝ ψ 0 =
        (fderiv ℝ (sphereNormalizeVec (n := n)) (sphereGnomonicContractLin s y₀ (φ₀ 0))).comp
          ((sphereGnomonicContractLin s y₀).comp (fderiv ℝ φ₀ 0)) :=
      (HasFDerivAt.comp (g := sphereNormalizeVec (n := n))
        (f := fun y ↦ sphereGnomonicContractLin s y₀ (φ₀ y)) 0 hsn_d hLφ_d).fderiv
    rw [hψ_d, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fderiv_sphereNormalizeVec hLφ0_ne]
  set u := fderiv ℝ φ₀ 0 (M v)
  set t_par : ℝ := (‖sphereGnomonicContractLin s y₀ (φ₀ 0)‖ ^ 2)⁻¹ *
    ⟪sphereGnomonicContractLin s y₀ (φ₀ 0), sphereGnomonicContractLin s y₀ u⟫
  have hlin_eq : sphereGnomonicContractLin s y₀ (u - t_par • φ₀ 0) =
      ‖sphereGnomonicContractLin s y₀ (φ₀ 0)‖ • fderiv ℝ ψ 0 (M v) := by
    rw [hderiv_ψ, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hLφ0_pos.ne', one_smul,
      map_sub, map_smul]
    congr 2
    dsimp only [t_par]
    field_simp [hLφ0_pos.ne']
  have hnorm_sub : ‖u‖ ≤ ‖u - t_par • φ₀ 0‖ := by
    have hu_orth : ⟪u, φ₀ 0⟫ = 0 := by rw [real_inner_comm]; exact hφ₀_orth0 (M v)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sub_sq_real,
      real_inner_smul_right, hu_orth, mul_zero, mul_zero, sub_zero]
    linarith [sq_nonneg ‖t_par • φ₀ 0‖]
  have hnorm_u : ‖u‖ = ‖M v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hIso₀ (M v) (M v)]
  calc ‖M v‖ = ‖u‖ := hnorm_u.symm
    _ ≤ ‖u - t_par • φ₀ 0‖ := hnorm_sub
    _ = ‖sphereGnomonicContractLin s⁻¹ y₀ (sphereGnomonicContractLin s y₀ (u - t_par • φ₀ 0))‖ := by
        rw [sphereGnomonicContractLin_inv hs.ne' y₀]
    _ = ‖sphereGnomonicContractLin s⁻¹ y₀
          (‖sphereGnomonicContractLin s y₀ (φ₀ 0)‖ • fderiv ℝ ψ 0 (M v))‖ := by rw [hlin_eq]
    _ ≤ (s⁻¹ * (2 + ‖y₀‖)) *
          ‖‖sphereGnomonicContractLin s y₀ (φ₀ 0)‖ • fderiv ℝ ψ 0 (M v)‖ :=
        norm_sphereGnomonicContractLin_inv_le hs hs1 y₀ _
    _ = (‖sphereGnomonicContractLin s y₀ (φ₀ 0)‖ * (s⁻¹ * (2 + ‖y₀‖))) * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hLφ0_pos.le, hv_norm]; ring

private lemma quad_le_sup_eigenvalues {n : ℕ}
    {S : Module.End ℝ (EuclideanSpace ℝ (Fin n))} (hS : S.IsSymmetric)
    {C : ℝ} (hC : ∀ j : Fin n, hS.eigenvalues finrank_euclideanSpace_fin j ≤ C)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪S w, w⟫ ≤ C * ‖w‖ ^ 2 := by
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let b₀ := hS.eigenvectorBasis hn
  let c : Fin n → ℝ := fun j ↦ ⟪b₀ j, w⟫
  have hw_eq : w = ∑ j : Fin n, c j • (b₀ j : EuclideanSpace ℝ (Fin n)) := by
    conv_lhs => rw [← b₀.sum_repr w]; simp [c, b₀.repr_apply_apply]
  have hSw_eq : S w =
      ∑ j : Fin n, (c j * hS.eigenvalues hn j) • (b₀ j : EuclideanSpace ℝ (Fin n)) := by
    conv_lhs => rw [hw_eq]; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hS.apply_eigenvectorBasis hn j, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
  have hsum : ⟪S w, w⟫ = ∑ j : Fin n, hS.eigenvalues hn j * c j ^ 2 := by
    conv_lhs => rw [hSw_eq, hw_eq]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, b₀.orthonormal.1 j, one_pow, mul_one]; ring
    · intro k _ hkj; rw [b₀.orthonormal.2 hkj, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hnorm_w : ‖w‖ ^ 2 = ∑ j : Fin n, c j ^ 2 := by
    have h : ‖b₀.repr w‖ ^ 2 = ‖w‖ ^ 2 := by rw [b₀.repr.norm_map w]
    rw [EuclideanSpace.norm_sq_eq] at h
    rw [← h]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [c, b₀.repr_apply_apply]
  rw [hsum, hnorm_w, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)

private lemma isSphereBoundaryChart_and_curv_of_abstract {n : ℕ}
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (y₀ : EuclideanAmbient n)
    {K₀ Ks : Set (SphereAmbient n)} {p₀ ps : SphereAmbient n}
    (hp₀_last : 0 < (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)))
    (hps_val : (ps.val : EuclideanSpace ℝ (Fin (n + 2))) =
      sphereNormalizeVec (sphereGnomonicContractLin s y₀ p₀.val))
    (hps_last : 0 < (ps.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)))
    (hKs_mem_iff : ∀ x : SphereAmbient n,
      0 < (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) →
      ∃ x₀ : SphereAmbient n,
        (x₀.val : EuclideanSpace ℝ (Fin (n + 2))) =
          sphereNormalizeVec (sphereGnomonicContractLin s⁻¹ y₀ x.val) ∧
        (x ∈ Ks ↔ x₀ ∈ K₀))
    {φ₀ ν₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc₀ : IsSphereBoundaryChart K₀ p₀ φ₀ ν₀)
    (hpos₀ : ∀ i, 0 < spherePrincipalCurvatures K₀ p₀ i) :
    (∃ φ ν, IsSphereBoundaryChart Ks ps φ ν ∧
      ν 0 = sphereNormalizeVec (sphereGnomonicContractLinAdjInv s y₀ (ν₀ 0))) ∧
    (∀ i, 0 < spherePrincipalCurvatures Ks ps i) ∧
    (∀ i, spherePrincipalCurvatures Ks ps i ≤
      ((2 + ‖y₀‖) ^ 3 /
          (s * (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)))) *
        (Finset.univ.sup'
          ⟨⟨0, Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i)⟩, Finset.mem_univ _⟩
          fun j ↦ spherePrincipalCurvatures K₀ p₀ j)) := by
  let V := EuclideanSpace ℝ (Fin n)
  let E := EuclideanSpace ℝ (Fin (n + 2))
  obtain ⟨r₁, hr₁, M, hψd, hNd, hunit, hLadj_ne, hLφ0_ne, hφ₀_orth0, hM, hchart⟩ :=
    exists_chart_of_abstract_contraction hs y₀ hp₀_last hps_val hps_last hKs_mem_iff hc₀
  rcases hc₀ with ⟨r₀, hr₀, δ₀, hδ₀, U₀, hU₀_open, hp₀_U₀, hφ₀0, hφ₀d, hν₀d, hprop₀, hIso₀,
    huniq₀, hmem₀⟩
  have hc₀_full : IsSphereBoundaryChart K₀ p₀ φ₀ ν₀ :=
    ⟨r₀, hr₀, δ₀, hδ₀, U₀, hU₀_open, hp₀_U₀, hφ₀0, hφ₀d, hν₀d, hprop₀, hIso₀, huniq₀, hmem₀⟩
  have hpr0 := hprop₀ 0 (Metric.mem_ball_self hr₀)
  have hφ₀0_last : (φ₀ 0) (Fin.last (n + 1)) = (p₀.val : E) (Fin.last (n + 1)) := by rw [hφ₀0]
  have hSymm₀ : (TauCeti.shapeOperator φ₀ 0 (-ν₀ 0)).IsSymmetric :=
    isSymmetric_shapeOperator_of_orthonormal
      ((hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).of_le (by simp)) hIso₀ (ν₀ 0)
  have heig₀ := spherePrincipalCurvatures_eq_of_isSphereBoundaryChart hc₀_full hSymm₀
  let L := sphereGnomonicContractLin s y₀
  let Ladj := sphereGnomonicContractLinAdjInv s y₀
  let ψ : V → E := fun y ↦ sphereNormalizeVec (L (φ₀ y))
  let N : V → E := fun y ↦ sphereNormalizeVec (Ladj (ν₀ y))
  let φ : V → E := ψ ∘ M
  let ν : V → E := N ∘ M
  have hν0_eq : ν 0 = sphereNormalizeVec (Ladj (ν₀ 0)) := by simp [ν, N]
  have hν0_N : ν 0 = N 0 := by simp [ν]
  have hφ_cd2 : ContDiffAt ℝ 2 φ 0 := by
    have hψM0 : ContDiffAt ℝ ⊤ ψ (M 0) := by
      rw [map_zero]; exact hψd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)
    exact (ContDiffAt.comp (g := ψ) (f := fun v : V ↦ M v) 0 hψM0 M.contDiff.contDiffAt).of_le
      (by simp)
  have hφ_Iso : ∀ v w, ⟪fderiv ℝ φ 0 v, fderiv ℝ φ 0 w⟫ = ⟪v, w⟫ := fun v w ↦ by
    have hd : DifferentiableAt ℝ ψ (M 0) := by
      rw [map_zero]; exact (hψd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)).differentiableAt (by simp)
    have hcomp : fderiv ℝ φ 0 = (fderiv ℝ ψ (M 0)).comp (M : V →L[ℝ] V) :=
      (hd.hasFDerivAt.comp 0 M.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_zero]
    exact hM v w
  have hSymm : (TauCeti.shapeOperator φ 0 (-ν 0)).IsSymmetric :=
    isSymmetric_shapeOperator_of_orthonormal hφ_cd2 hφ_Iso (ν 0)
  have heig := spherePrincipalCurvatures_eq_of_isSphereBoundaryChart hchart hSymm
  have hLφ0_pos : 0 < ‖L (φ₀ 0)‖ := norm_pos_iff.mpr hLφ0_ne
  have hLaν0_pos : 0 < ‖Ladj (ν₀ 0)‖ := norm_pos_iff.mpr (hLadj_ne 0 (Metric.mem_ball_self hr₁))
  let c₀ : ℝ := (‖L (φ₀ 0)‖ * ‖Ladj (ν₀ 0)‖)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (mul_pos hLφ0_pos hLaν0_pos)
  have hform : ∀ v : V,
      ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ =
        c₀ * ⟪TauCeti.shapeOperator φ₀ 0 (-ν₀ 0) (M v), M v⟫ := by
    intro v
    have hinj_φ : Injective (fderiv ℝ φ 0) := fun u w huw ↦ by
      have h0 : ⟪u - w, u - w⟫ = 0 := by
        rw [← hφ_Iso (u - w) (u - w), map_sub, huw, sub_self, inner_zero_left]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have hinj_φ₀ : Injective (fderiv ℝ φ₀ 0) := fun u w huw ↦ by
      have h0 : ⟪u - w, u - w⟫ = 0 := by
        rw [← hIso₀ (u - w) (u - w), map_sub, huw, sub_self, inner_zero_left]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have hν_orth : -ν 0 ∈ (fderiv ℝ φ 0).rangeᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
      rw [inner_neg_right, neg_eq_zero]
      have hd : DifferentiableAt ℝ ψ (M 0) := by
        rw [map_zero]
        exact (hψd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)).differentiableAt (by simp)
      have hcomp : (fderiv ℝ φ 0) u = (fderiv ℝ ψ (M 0)) (M u) :=
        congrArg (fun F : V →L[ℝ] E ↦ F u) ((hd.hasFDerivAt.comp 0 M.hasFDerivAt).fderiv)
      rw [ContinuousLinearMap.coe_coe, hcomp, map_zero, hν0_N]
      exact (hunit 0 (Metric.mem_ball_self hr₁)).2.2.2 (M u)
    have hν₀_orth : -ν₀ 0 ∈ (fderiv ℝ φ₀ 0).rangeᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
      rw [inner_neg_right, neg_eq_zero]; exact hpr0.2.2.2 u
    let ℓ : E →L[ℝ] ℝ := innerSL ℝ (-ν 0)
    let ℓ₀ : E →L[ℝ] ℝ := innerSL ℝ (-ν₀ 0)
    have hφ₀_cd2 : ContDiffAt ℝ 2 φ₀ 0 :=
      (hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).of_le (by simp)
    have hLhs : ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ =
        fderiv ℝ (fderiv ℝ (ℓ ∘ φ)) 0 v v := by
      rw [← hφ_Iso, TauCeti.inner_fderiv_shapeOperator_apply hinj_φ,
        TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν_orth]
      exact (fderiv_snd_clm_comp_c hφ_cd2 ℓ v v).symm
    have hRhs : ⟪TauCeti.shapeOperator φ₀ 0 (-ν₀ 0) (M v), M v⟫ =
        fderiv ℝ (fderiv ℝ (ℓ₀ ∘ φ₀)) 0 (M v) (M v) := by
      rw [← hIso₀, TauCeti.inner_fderiv_shapeOperator_apply hinj_φ₀,
        TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν₀_orth]
      exact (fderiv_snd_clm_comp_c hφ₀_cd2 ℓ₀ (M v) (M v)).symm
    have hψ_cd2 : ContDiffAt ℝ 2 ψ 0 :=
      (hψd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)).of_le (by simp)
    have hcomp_M : fderiv ℝ (fderiv ℝ (ℓ ∘ φ)) 0 v v =
        fderiv ℝ (fderiv ℝ (ℓ ∘ ψ)) 0 (M v) (M v) :=
      fderiv_comp_snd_linear_c (ℓ.contDiff.contDiffAt.comp 0 hψ_cd2) (M : V →L[ℝ] V) v v
    let a : V → ℝ := fun y ↦ (‖L (φ₀ y)‖ * ‖Ladj (ν₀ 0)‖)⁻¹
    let b : V → ℝ := ℓ₀ ∘ φ₀
    have ha_cd2 : ContDiffAt ℝ 2 a 0 := by
      have hLφ_cd : ContDiffAt ℝ 2 (fun y ↦ L (φ₀ y)) 0 := L.contDiff.contDiffAt.comp 0 hφ₀_cd2
      have hnorm_cd : ContDiffAt ℝ 2 (fun y ↦ ‖L (φ₀ y)‖) 0 := hLφ_cd.norm ℝ hLφ0_ne
      exact (hnorm_cd.mul contDiffAt_const).inv (mul_pos hLφ0_pos hLaν0_pos).ne'
    have hb_cd2 : ContDiffAt ℝ 2 b 0 := ℓ₀.contDiff.contDiffAt.comp 0 hφ₀_cd2
    have hb0 : b 0 = 0 := by
      simp only [b, comp_apply, ℓ₀, innerSL_apply_apply, inner_neg_left]
      rw [real_inner_comm, hpr0.2.2.1, neg_zero]
    have hdb0 : fderiv ℝ b 0 = 0 := by
      have hd := (ℓ₀.hasFDerivAt.comp 0
        ((hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).differentiableAt
          (by simp)).hasFDerivAt).fderiv
      rw [hd]; ext u
      simp only [ContinuousLinearMap.comp_apply, zero_apply, ℓ₀, innerSL_apply_apply,
        inner_neg_left]
      rw [real_inner_comm, hpr0.2.2.2 u, neg_zero]
    have hℓψ_eq : (ℓ ∘ ψ) = fun y ↦ a y * b y := funext fun y ↦ by
      simp only [comp_apply, ℓ, ℓ₀, ψ, a, b, hν0_eq, sphereNormalizeVec_def, innerSL_apply_apply,
        inner_neg_left, real_inner_smul_left, real_inner_smul_right, mul_inv]
      have hcomm1 : ⟪Ladj (ν₀ 0), L (φ₀ y)⟫ = ⟪φ₀ y, ν₀ 0⟫ := by
        rw [real_inner_comm]
        exact inner_sphereGnomonicContractLin_adjInv hs.ne' y₀ (φ₀ y) (ν₀ 0)
      rw [hcomm1, real_inner_comm (φ₀ y) (ν₀ 0)]
      ring
    rw [hLhs, hcomp_M, hℓψ_eq, fderiv_snd_mul_of_zero ha_cd2 hb_cd2 hb0 hdb0 (M v) (M v), hRhs]
  have hpos_s : ∀ i, 0 < spherePrincipalCurvatures Ks ps i := fun i ↦ by
    rw [heig]
    exact pos_eigenvalues_of_congruent_form hSymm hSymm₀
      (fun j ↦ heig₀ ▸ hpos₀ j) hc₀_pos M hform i
  refine ⟨⟨φ, ν, hchart, hν0_eq⟩, hpos_s, ?_⟩
  intro i
  rw [heig]
  have hL_bound : ∀ w : E, ‖L w‖ ≤ (2 + ‖y₀‖) * ‖w‖ :=
    norm_sphereGnomonicContractLin_le hs hs1 y₀
  have hLaν0_ge : s⁻¹ * (p₀.val : E) (Fin.last (n + 1)) ≤ ‖Ladj (ν₀ 0)‖ := by
    rw [← hφ₀0_last]
    exact norm_sphereGnomonicContractLinAdjInv_ge hs y₀ hpr0.1 hpr0.2.1 hpr0.2.2.1
      (hφ₀0_last.symm ▸ hp₀_last)
  have hle_M : ∀ v : V, ‖M v‖ ≤ (‖L (φ₀ 0)‖ * (s⁻¹ * (2 + ‖y₀‖))) * ‖v‖ :=
    norm_reparam_le_of_contraction hs hs1 y₀
      ((hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).differentiableAt (by simp))
      hIso₀ hφ₀_orth0 hLφ0_ne M hM
  set κmax : ℝ := Finset.univ.sup'
    ⟨⟨0, Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i)⟩, Finset.mem_univ _⟩
    fun j ↦ spherePrincipalCurvatures K₀ p₀ j
  have hκmax_pos : 0 < κmax :=
    lt_of_lt_of_le (hpos₀ i) (Finset.le_sup' (fun j ↦ spherePrincipalCurvatures K₀ p₀ j)
      (Finset.mem_univ i))
  have hS₀_le : ∀ w : V, ⟪TauCeti.shapeOperator φ₀ 0 (-ν₀ 0) w, w⟫ ≤ κmax * ‖w‖ ^ 2 :=
    quad_le_sup_eigenvalues hSymm₀
      (fun j ↦ heig₀ ▸ Finset.le_sup' (fun k ↦ spherePrincipalCurvatures K₀ p₀ k)
        (Finset.mem_univ j))
  have hLφ0_le : ‖L (φ₀ 0)‖ ≤ 2 + ‖y₀‖ := by
    have h := hL_bound (φ₀ 0); rwa [hpr0.1, mul_one] at h
  have hLa_inv : ‖Ladj (ν₀ 0)‖⁻¹ ≤ s / (p₀.val : E) (Fin.last (n + 1)) := by
    have h1 := inv_anti₀ (mul_pos (inv_pos.mpr hs) hp₀_last) hLaν0_ge
    rwa [mul_inv, inv_inv, ← div_eq_mul_inv] at h1
  refine eigenvalues_le_of_quad_le hSymm (fun v ↦ ?_) i
  have h1 : ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ ≤ c₀ * (κmax * ‖M v‖ ^ 2) := by
    rw [hform v]; exact mul_le_mul_of_nonneg_left (hS₀_le (M v)) hc₀_pos.le
  have h2 : ‖M v‖ ^ 2 ≤ ((‖L (φ₀ 0)‖ * (s⁻¹ * (2 + ‖y₀‖))) * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hle_M v) 2
  have h3 : c₀ * (‖L (φ₀ 0)‖ * (s⁻¹ * (2 + ‖y₀‖))) ^ 2 ≤
      (2 + ‖y₀‖) ^ 3 / (s * (p₀.val : E) (Fin.last (n + 1))) := by
    have hcoeff : c₀ * (‖L (φ₀ 0)‖ * (s⁻¹ * (2 + ‖y₀‖))) ^ 2 =
        ‖L (φ₀ 0)‖ * ‖Ladj (ν₀ 0)‖⁻¹ * ((2 + ‖y₀‖) ^ 2 / s ^ 2) := by
      dsimp only [c₀]; field_simp [hLφ0_pos.ne', hLaν0_pos.ne', hs.ne']
    rw [hcoeff]
    calc ‖L (φ₀ 0)‖ * ‖Ladj (ν₀ 0)‖⁻¹ * ((2 + ‖y₀‖) ^ 2 / s ^ 2)
        ≤ ((2 + ‖y₀‖) * (s / (p₀.val : E) (Fin.last (n + 1)))) * ((2 + ‖y₀‖) ^ 2 / s ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hLφ0_le hLa_inv (inv_nonneg.mpr hLaν0_pos.le) (by positivity))
            (by positivity)
      _ = (2 + ‖y₀‖) ^ 3 / (s * (p₀.val : E) (Fin.last (n + 1))) := by
          field_simp [hs.ne', hp₀_last.ne']
  calc ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ ≤ c₀ * (κmax * ‖M v‖ ^ 2) := h1
    _ ≤ c₀ * (κmax * ((‖L (φ₀ 0)‖ * (s⁻¹ * (2 + ‖y₀‖))) * ‖v‖) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hκmax_pos.le) hc₀_pos.le
    _ = (c₀ * (‖L (φ₀ 0)‖ * (s⁻¹ * (2 + ‖y₀‖))) ^ 2) * κmax * ‖v‖ ^ 2 := by ring
    _ ≤ (((2 + ‖y₀‖) ^ 3 / (s * (p₀.val : E) (Fin.last (n + 1)))) * κmax) * ‖v‖ ^ 2 := by gcongr

/-- Projective contraction `sphereProjectiveContract s y₀` (`0 < s ≤ 1`) maps any boundary chart
`IsSphereBoundaryChart K₀ p₀ φ₀ ν₀` to a smooth boundary chart at `f_s(p₀)` whose principal
curvatures are strictly positive and bounded above by `((2 + ‖y₀‖)^3 / (s * p₀_last)) * κmax`. -/
theorem isSphereBoundaryChart_and_curv_image_sphereProjectiveContract {n : ℕ}
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (y₀ : EuclideanAmbient n) {K₀ : Set (SphereAmbient n)}
    (hK₀_hemi : K₀ ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n))
    {p₀ : SphereAmbient n} (hp₀ : p₀ ∈ frontier K₀) (hK₀_closed : IsClosed K₀)
    {φ₀ ν₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc₀ : IsSphereBoundaryChart K₀ p₀ φ₀ ν₀)
    (hpos₀ : ∀ i, 0 < spherePrincipalCurvatures K₀ p₀ i) :
    (∃ φ ν, IsSphereBoundaryChart (sphereProjectiveContract s y₀ '' K₀)
        (sphereProjectiveContract s y₀ p₀) φ ν ∧
      ν 0 = sphereNormalizeVec (sphereGnomonicContractLinAdjInv s y₀ (ν₀ 0))) ∧
    (∀ i, 0 < spherePrincipalCurvatures (sphereProjectiveContract s y₀ '' K₀)
        (sphereProjectiveContract s y₀ p₀) i) ∧
    (∀ i, spherePrincipalCurvatures (sphereProjectiveContract s y₀ '' K₀)
        (sphereProjectiveContract s y₀ p₀) i ≤
      ((2 + ‖y₀‖) ^ 3 /
          (s * (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)))) *
        (Finset.univ.sup'
          ⟨⟨0, Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i)⟩, Finset.mem_univ _⟩
          fun j ↦ spherePrincipalCurvatures K₀ p₀ j)) := by
  have hp₀_hemi := hK₀_hemi (hK₀_closed.closure_eq ▸ hp₀.1)
  exact isSphereBoundaryChart_and_curv_of_abstract hs hs1 y₀
    (mem_sphereOpenHemisphere_northPole_iff.mp hp₀_hemi)
    (coe_sphereProjectiveContract_of_mem_hemisphere s y₀ hp₀_hemi)
    (mem_sphereOpenHemisphere_northPole_iff.mp
      (sphereProjectiveContract_mem_hemisphere s y₀ hp₀_hemi))
    (fun x hx ↦ sphereProjectiveContract_mem_image_iff hs.ne' y₀ hK₀_hemi
      (mem_sphereOpenHemisphere_northPole_iff.mpr hx)) hc₀ hpos₀

/-- Projective contraction `sphereProjectiveContract s y₀` (`0 < s ≤ 1`) preserves
`IsSphereStrictConvex` on compact domains in the open northern hemisphere. -/
theorem isSphereStrictConvex_image_sphereProjectiveContract {n : ℕ}
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (y₀ : EuclideanAmbient n)
    {K₀ : Set (SphereAmbient n)} (hK₀ : IsSphereStrictConvex K₀)
    (hK₀_hemi : K₀ ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) :
    IsSphereStrictConvex (sphereProjectiveContract s y₀ '' K₀) := by
  have hK₀_cpt : IsCompact K₀ := hK₀.1.1
  have hKs_cpt : IsCompact (sphereProjectiveContract s y₀ '' K₀) :=
    hK₀_cpt.image_of_continuousOn ((continuousOn_sphereProjectiveContract s y₀).mono hK₀_hemi)
  have hKs_int : (interior (sphereProjectiveContract s y₀ '' K₀)).Nonempty := by
    rw [interior_image_sphereProjectiveContract hs.ne' y₀ hK₀_hemi]; exact hK₀.1.2.1.image _
  have hfr_eq := frontier_image_sphereProjectiveContract hs.ne' y₀ hK₀_cpt hK₀_hemi
  have hall : ∀ p ∈ sphereProjectiveContract s y₀ '' frontier K₀,
      (∃ φ ν, IsSphereBoundaryChart (sphereProjectiveContract s y₀ '' K₀) p φ ν) ∧
      ∀ i, 0 < spherePrincipalCurvatures (sphereProjectiveContract s y₀ '' K₀) p i := by
    rintro _ ⟨p₀, hp₀, rfl⟩
    obtain ⟨φ₀, ν₀, hc₀⟩ := hK₀.1.2.2 p₀ hp₀
    obtain ⟨⟨φ, ν, hc, _⟩, hpos, _⟩ :=
      isSphereBoundaryChart_and_curv_image_sphereProjectiveContract hs hs1 y₀ hK₀_hemi hp₀
        hK₀_cpt.isClosed hc₀ (hK₀.2 p₀ hp₀)
    exact ⟨⟨φ, ν, hc⟩, hpos⟩
  exact ⟨⟨hKs_cpt, hKs_int, fun p hp ↦ (hall p (hfr_eq ▸ hp)).1⟩,
    fun p hp ↦ (hall p (hfr_eq ▸ hp)).2⟩

end SpaceForm
