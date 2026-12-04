module

public import PaperLib.Dynamics.Flow.PoincareSection
public import PaperLib.Dynamics.Flow.Shilnikov.Basic

/-!
# Shilnikov Cylinder Cross-Sections, Local Transit Maps, and $C^2$ Return Map Asymptotics

This module develops cylinder cross-sections, exact local spiral transit maps, polar
parametrization, $C^2$ Taylor remainder bounds, and return map asymptotics in
`PaperLib.Dynamics`:

1. **Cylinder cross-sections and transversality**: cylindrical coordinates
   `PaperLib.Dynamics.cylPoint`, side wall `PaperLib.Dynamics.cylWall`, punctured disks
   `PaperLib.Dynamics.cylTopDisk` / `PaperLib.Dynamics.cylBotDisk`, disjointness, and signed
   transversality to `Dynamics.poincareSection`.
2. **Local Poincaré transit maps**: transit time `PaperLib.Dynamics.localTransitTime`, radius
   `PaperLib.Dynamics.localMapRadius`, angle `PaperLib.Dynamics.localMapAngle`, exact flow transits
   `PaperLib.Dynamics.saddleFocusFlow_localTransit_top` / `_bot`, enclosure in $B(0, 2R)$, and
   transfer via `TauCeti.flowOfLipschitz_apply_eq_of_eqOn`.
3. **Polar identities, $C^2$ Taylor bound, and return map asymptotics**:
   `PaperLib.Dynamics.polarAmp`, `PaperLib.Dynamics.polarPhaseCos`,
   `PaperLib.Dynamics.polarPhaseSin`, linear/determinant polar identities,
   `PaperLib.Dynamics.exists_norm_sub_taylor1_le_of_contDiffAt`,
   `PaperLib.Dynamics.symGlobalReturn`, `PaperLib.Dynamics.poincareReturnPos` /
   `PaperLib.Dynamics.poincareReturnNeg`, and $O(|z_0|^{2\nu_0})$ bounds.

## Main definitions

* `PaperLib.Dynamics.cylPoint`, `PaperLib.Dynamics.cylWall`, `PaperLib.Dynamics.cylTopDisk`,
  `PaperLib.Dynamics.cylBotDisk`, `PaperLib.Dynamics.coordTwoLinear`: cylindrical coordinates,
  sidewall and punctured lid cross-sections, and the vertical coordinate functional.
* `PaperLib.Dynamics.localTransitTime`, `PaperLib.Dynamics.localMapRadius`,
  `PaperLib.Dynamics.localMapAngle`: local Poincaré transit time, contracted radius, and spiral
  exit angle.
* `PaperLib.Dynamics.polarAmp`, `PaperLib.Dynamics.polarPhaseCos`,
  `PaperLib.Dynamics.polarPhaseSin`: polar amplitude and cosine/sine phase angles.
* `PaperLib.Dynamics.diskPoint`, `PaperLib.Dynamics.cylHorizProj`,
  `PaperLib.Dynamics.symGlobalReturn`, `PaperLib.Dynamics.poincareReturnPos`,
  `PaperLib.Dynamics.poincareReturnNeg`: planar disk parametrization, horizontal projection,
  $\mathbb{Z}_2$-symmetric global return map, and composed upper/lower Poincaré return maps.

## Main results

* `PaperLib.Dynamics.cylPoint_neg`, `PaperLib.Dynamics.neg_mem_cylWall_iff`,
  `PaperLib.Dynamics.neg_mem_cylTopDisk_iff`, `PaperLib.Dynamics.pairwise_disjoint_cylSections`,
  `PaperLib.Dynamics.cylTopDisk_subset_poincareSection`,
  `PaperLib.Dynamics.cylBotDisk_subset_poincareSection`,
  `PaperLib.Dynamics.isPosTransverseTo_cylTopDisk`,
  `PaperLib.Dynamics.isNegTransverseTo_cylBotDisk`: cross-section $\mathbb{Z}_2$-symmetries,
  disjointness, and signed transversality.
* `PaperLib.Dynamics.saddleFocusFlow_cylPoint`,
  `PaperLib.Dynamics.saddleFocusFlow_localTransit_top`,
  `PaperLib.Dynamics.saddleFocusFlow_localTransit_bot`,
  `PaperLib.Dynamics.flowOfLipschitz_localTransit_top`,
  `PaperLib.Dynamics.flowOfLipschitz_localTransit_bot`: exact local spiral Poincaré transit maps
  and nonlinear localization transfer on $B(0, 2R)$.
* `PaperLib.Dynamics.linear_polarCos`, `PaperLib.Dynamics.linear_polarSin`,
  `PaperLib.Dynamics.det_eq_polarAmp_mul_cos`,
  `PaperLib.Dynamics.exists_norm_sub_taylor1_le_of_contDiffAt`: polar representation formulas,
  determinant identity, and quadratic first-order Taylor remainder bound for $C^2$ maps.
* `PaperLib.Dynamics.poincareReturnPos_eq_comp_flow`,
  `PaperLib.Dynamics.poincareReturnNeg_eq_comp_flow`,
  `PaperLib.Dynamics.poincareReturnPos_asymptotics`,
  `PaperLib.Dynamics.poincareReturnNeg_asymptotics`: flow factorization and uniform
  $O(|z_0|^{2\nu_0})$ oscillatory asymptotics of the upper and lower Shilnikov return maps.

## References

* Leonid P. Shilnikov, *A contribution to the problem of the structure of an extended neighborhood
  of a rough equilibrium state of saddle-focus type*, Mathematics of the USSR-Sbornik (1970),
  DOI `10.1070/sm1970v010n01abeh001588`.
* Bo Deng, *The Sil'nikov problem, exponential expansion, strong lambda-lemma, C1-linearization, and
  homoclinic bifurcation*, Journal of Differential Equations (1989),
  DOI `10.1016/0022-0396(89)90100-9`.
* Leonid P. Shilnikov, Andrey L. Shilnikov, Dmitry V. Turaev, and Leon O. Chua, *Methods of
  Qualitative Theory in Nonlinear Dynamics*, World Scientific, Singapore, 2001,
  DOI `10.1142/9789812798558`, ISBN `978-981-02-4073-8`.
* Yuri A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Applied Mathematical
  Sciences **112**, Springer-Verlag, New York, 2004, DOI `10.1007/978-1-4757-3978-7`,
  ISBN `978-0-387-21906-6`.
* John Guckenheimer and Philip Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations
  of Vector Fields*, Applied Mathematical Sciences **42**, Springer-Verlag, New York, 1983,
  DOI `10.1007/978-1-4612-1140-2`, ISBN `0-387-90819-6`.
-/

public section

namespace PaperLib.Dynamics

open Filter Set Topology
open scoped NNReal
open _root_.Dynamics

/-! ### Cylinder cross-sections in `EuclideanSpace ℝ (Fin 3)` -/

section CylinderCrossSections

/-- Cylindrical point $(r \cos \varphi, r \sin \varphi, z)$ in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cylPoint (r φ z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ, z]

/-- Definitional equality for `PaperLib.Dynamics.cylPoint`. -/
lemma cylPoint_def (r φ z : ℝ) :
    cylPoint r φ z = WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ, z] := by rfl

/-- First Cartesian coordinate of `PaperLib.Dynamics.cylPoint`. -/
@[simp, grind =] lemma cylPoint_apply_zero (r φ z : ℝ) : cylPoint r φ z 0 = r * Real.cos φ := by rfl

/-- Second Cartesian coordinate of `PaperLib.Dynamics.cylPoint`. -/
@[simp, grind =] lemma cylPoint_apply_one (r φ z : ℝ) : cylPoint r φ z 1 = r * Real.sin φ := by rfl

/-- Third Cartesian coordinate of `PaperLib.Dynamics.cylPoint`. -/
@[simp, grind =] lemma cylPoint_apply_two (r φ z : ℝ) : cylPoint r φ z 2 = z := by rfl

/-- Negation symmetry:
$-\mathrm{cylPoint}(r, \varphi, z) = \mathrm{cylPoint}(r, \varphi + \pi, -z)$. -/
theorem cylPoint_neg (r φ z : ℝ) : -cylPoint r φ z = cylPoint r (φ + Real.pi) (-z) := by
  ext i; fin_cases i
  · change -(cylPoint r φ z 0) = cylPoint r (φ + Real.pi) (-z) 0; simp [Real.cos_add_pi]
  · change -(cylPoint r φ z 1) = cylPoint r (φ + Real.pi) (-z) 1; simp [Real.sin_add_pi]
  · change -(cylPoint r φ z 2) = cylPoint r (φ + Real.pi) (-z) 2; simp

/-- Squared horizontal radius of `PaperLib.Dynamics.cylPoint`: $(x_0)^2 + (x_1)^2 = r^2$. -/
theorem normSq_xy_cylPoint (r φ z : ℝ) :
    cylPoint r φ z 0 ^ 2 + cylPoint r φ z 1 ^ 2 = r ^ 2 := by
  simp only [cylPoint_apply_zero, cylPoint_apply_one]
  calc
    (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
        = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Squared Euclidean norm of `PaperLib.Dynamics.cylPoint`:
$\|\mathrm{cylPoint}(r, \varphi, z)\|_2^2 = r^2 + z^2$. -/
theorem norm_sq_cylPoint (r φ z : ℝ) : ‖cylPoint r φ z‖ ^ 2 = r ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, normSq_xy_cylPoint, cylPoint_apply_two]

/-- Open cylindrical side wall $\Pi_0(R) = \{x \mid x_0^2 + x_1^2 = R^2 \wedge |x_2| < R\}$. -/
def cylWall (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 = R ^ 2 ∧ |x 2| < R}

/-- Definitional equality for `PaperLib.Dynamics.cylWall`. -/
lemma cylWall_def (R : ℝ) :
    cylWall R = {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = R ^ 2 ∧ |x 2| < R} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.cylWall`. -/
@[grind =] theorem mem_cylWall_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ cylWall R ↔ x 0 ^ 2 + x 1 ^ 2 = R ^ 2 ∧ |x 2| < R := by rfl

/-- Punctured top cylinder disk
$\Pi_1(R) = \{x \mid x_2 = R \wedge 0 < x_0^2 + x_1^2 < R^2\}$. -/
def cylTopDisk (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 = R ∧ 0 < x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 < R ^ 2}

/-- Definitional equality for `PaperLib.Dynamics.cylTopDisk`. -/
lemma cylTopDisk_def (R : ℝ) :
    cylTopDisk R = {x : EuclideanSpace ℝ (Fin 3) |
      x 2 = R ∧ 0 < x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 < R ^ 2} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.cylTopDisk`. -/
@[grind =] theorem mem_cylTopDisk_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ cylTopDisk R ↔ x 2 = R ∧ 0 < x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 < R ^ 2 := by rfl

/-- Punctured bottom cylinder disk
$\Pi_2(R) = \{x \mid x_2 = -R \wedge 0 < x_0^2 + x_1^2 < R^2\}$. -/
def cylBotDisk (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 = -R ∧ 0 < x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 < R ^ 2}

/-- Definitional equality for `PaperLib.Dynamics.cylBotDisk`. -/
lemma cylBotDisk_def (R : ℝ) :
    cylBotDisk R = {x : EuclideanSpace ℝ (Fin 3) |
      x 2 = -R ∧ 0 < x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 < R ^ 2} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.cylBotDisk`. -/
@[grind =] theorem mem_cylBotDisk_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ cylBotDisk R ↔ x 2 = -R ∧ 0 < x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 < R ^ 2 := by rfl

/-- $\mathbb{Z}_2$-invariance of `PaperLib.Dynamics.cylWall` under negation. -/
theorem neg_mem_cylWall_iff (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    -x ∈ cylWall R ↔ x ∈ cylWall R := by
  simp only [mem_cylWall_iff, PiLp.neg_apply, neg_sq, abs_neg]

/-- Negation exchanges `PaperLib.Dynamics.cylTopDisk` and `PaperLib.Dynamics.cylBotDisk`. -/
theorem neg_mem_cylTopDisk_iff (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    -x ∈ cylTopDisk R ↔ x ∈ cylBotDisk R := by
  simp only [mem_cylTopDisk_iff, mem_cylBotDisk_iff, PiLp.neg_apply, neg_sq, neg_eq_iff_eq_neg]

/-- Negation sends `PaperLib.Dynamics.cylBotDisk` to `PaperLib.Dynamics.cylTopDisk`. -/
theorem neg_mem_cylBotDisk_iff (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    -x ∈ cylBotDisk R ↔ x ∈ cylTopDisk R := by
  simpa only [neg_neg] using (neg_mem_cylTopDisk_iff R (-x)).symm

/-- Membership of `PaperLib.Dynamics.cylPoint R φ z` in `PaperLib.Dynamics.cylWall R`. -/
theorem cylPoint_mem_cylWall_iff (R φ z : ℝ) : cylPoint R φ z ∈ cylWall R ↔ |z| < R := by
  rw [mem_cylWall_iff, normSq_xy_cylPoint, cylPoint_apply_two, eq_self_iff_true, true_and]

/-- Membership of `PaperLib.Dynamics.cylPoint r φ R` in `PaperLib.Dynamics.cylTopDisk R`. -/
theorem cylPoint_mem_cylTopDisk_iff (r φ R : ℝ) :
    cylPoint r φ R ∈ cylTopDisk R ↔ 0 < r ^ 2 ∧ r ^ 2 < R ^ 2 := by
  rw [mem_cylTopDisk_iff, normSq_xy_cylPoint, cylPoint_apply_two, eq_self_iff_true, true_and]

/-- Membership of `PaperLib.Dynamics.cylPoint r φ (-R)` in `PaperLib.Dynamics.cylBotDisk R`. -/
theorem cylPoint_mem_cylBotDisk_iff (r φ R : ℝ) :
    cylPoint r φ (-R) ∈ cylBotDisk R ↔ 0 < r ^ 2 ∧ r ^ 2 < R ^ 2 := by
  rw [mem_cylBotDisk_iff, normSq_xy_cylPoint, cylPoint_apply_two, eq_self_iff_true, true_and]

/-- Every point of `PaperLib.Dynamics.cylWall R` ($R \ge 0$) admits cylindrical coordinates
`PaperLib.Dynamics.cylPoint R φ (x 2)`. -/
theorem exists_cylPoint_eq_of_mem_cylWall {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ cylWall R) :
    ∃ φ : ℝ, cylPoint R φ (x 2) = x := by
  let z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  refine ⟨Complex.arg z, ?_⟩
  have hnormSq : Complex.normSq z = R ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    linarith [(mem_cylWall_iff.mp hx).1]
  have hnorm : ‖z‖ = R := by rw [Complex.norm_def, hnormSq, Real.sqrt_sq hR]
  ext i; fin_cases i
  · simpa [z, hnorm] using Complex.norm_mul_cos_arg z
  · simpa [z, hnorm] using Complex.norm_mul_sin_arg z
  · rfl

/-- When $R > 0$, `PaperLib.Dynamics.cylWall R`, `PaperLib.Dynamics.cylTopDisk R`, and
`PaperLib.Dynamics.cylBotDisk R` are pairwise disjoint. -/
theorem pairwise_disjoint_cylSections {R : ℝ} (hR : 0 < R) :
    Disjoint (cylWall R) (cylTopDisk R) ∧ Disjoint (cylWall R) (cylBotDisk R) ∧
      Disjoint (cylTopDisk R) (cylBotDisk R) := by
  refine ⟨Set.disjoint_left.mpr fun x hw ht ↦ ?_, Set.disjoint_left.mpr fun x hw hb ↦ ?_,
    Set.disjoint_left.mpr fun x ht hb ↦ ?_⟩
  · rw [mem_cylWall_iff] at hw; rw [mem_cylTopDisk_iff] at ht
    linarith [hw.2, abs_nonneg (x 2), ht.1, le_abs_self (x 2)]
  · rw [mem_cylWall_iff] at hw; rw [mem_cylBotDisk_iff] at hb
    linarith [hw.2, hb.1, neg_le_abs (x 2)]
  · rw [mem_cylTopDisk_iff] at ht; rw [mem_cylBotDisk_iff] at hb; linarith [ht.1, hb.1]

/-- Third-coordinate linear functional $x \mapsto x_2$ on `EuclideanSpace ℝ (Fin 3)`. -/
def coordTwoLinear : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ where
  toFun x := x 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equality for `PaperLib.Dynamics.coordTwoLinear`. -/
lemma coordTwoLinear_def : (coordTwoLinear : EuclideanSpace ℝ (Fin 3) → ℝ) = fun x ↦ x 2 := by rfl

/-- Evaluation of `PaperLib.Dynamics.coordTwoLinear`. -/
@[simp, grind =] lemma coordTwoLinear_apply (x : EuclideanSpace ℝ (Fin 3)) :
    coordTwoLinear x = x 2 := by rfl

/-- The top cylinder disk lies in
`Dynamics.poincareSection PaperLib.Dynamics.coordTwoLinear R`. -/
theorem cylTopDisk_subset_poincareSection (R : ℝ) :
    cylTopDisk R ⊆ poincareSection coordTwoLinear R := fun _ hx ↦ by
  rw [mem_poincareSection_iff, coordTwoLinear_apply]; exact (mem_cylTopDisk_iff.mp hx).1

/-- The bottom cylinder disk lies in
`Dynamics.poincareSection PaperLib.Dynamics.coordTwoLinear (-R)`. -/
theorem cylBotDisk_subset_poincareSection (R : ℝ) :
    cylBotDisk R ⊆ poincareSection coordTwoLinear (-R) := fun _ hx ↦ by
  rw [mem_poincareSection_iff, coordTwoLinear_apply]; exact (mem_cylBotDisk_iff.mp hx).1

/-- Positive transversality of `PaperLib.Dynamics.saddleFocusLinear` along
`PaperLib.Dynamics.cylTopDisk R`. -/
theorem isPosTransverseTo_cylTopDisk {ρ ω lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ cylTopDisk R) :
    IsPosTransverseTo coordTwoLinear R (fun y ↦ saddleFocusLinear ρ ω lam y) x := by
  rw [isPosTransverseTo_iff, coordTwoLinear_apply, coordTwoLinear_apply,
    saddleFocusLinear_apply_two]
  have hx2 : x 2 = R := (mem_cylTopDisk_iff.mp hx).1
  exact ⟨hx2, by rw [hx2]; exact mul_pos hlam hR⟩

/-- Negative transversality of `PaperLib.Dynamics.saddleFocusLinear` along
`PaperLib.Dynamics.cylBotDisk R`. -/
theorem isNegTransverseTo_cylBotDisk {ρ ω lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ cylBotDisk R) :
    IsNegTransverseTo coordTwoLinear (-R) (fun y ↦ saddleFocusLinear ρ ω lam y) x := by
  rw [isNegTransverseTo_iff, coordTwoLinear_apply, coordTwoLinear_apply,
    saddleFocusLinear_apply_two]
  have hx2 : x 2 = -R := (mem_cylBotDisk_iff.mp hx).1
  exact ⟨hx2, by rw [hx2]; nlinarith⟩

end CylinderCrossSections

/-! ### Local Poincaré transit maps from the 3D flow -/

section LocalTransitMaps

/-- Local transit time $\tau(R, \lambda, z_0) \coloneqq \frac{1}{\lambda} \ln(R / |z_0|)$. -/
noncomputable def localTransitTime (R lam z₀ : ℝ) : ℝ := (1 / lam) * Real.log (R / |z₀|)

/-- Definitional equality for `PaperLib.Dynamics.localTransitTime`. -/
lemma localTransitTime_def (R lam z₀ : ℝ) :
    localTransitTime R lam z₀ = (1 / lam) * Real.log (R / |z₀|) := by rfl

/-- Contracted radial coordinate $r(R, \nu, z_0) \coloneqq R (|z_0| / R)^\nu$. -/
noncomputable def localMapRadius (R ν z₀ : ℝ) : ℝ := R * (|z₀| / R) ^ ν

/-- Definitional equality for `PaperLib.Dynamics.localMapRadius`. -/
lemma localMapRadius_def (R ν z₀ : ℝ) : localMapRadius R ν z₀ = R * (|z₀| / R) ^ ν := by rfl

/-- Factoring `PaperLib.Dynamics.localMapRadius` into $R^{1 - \nu} |z_0|^\nu$ when $R > 0$ and
$z_0 \neq 0$. -/
theorem localMapRadius_eq_rpow {R ν z₀ : ℝ} (hR : 0 < R) (hz₀ : z₀ ≠ 0) :
    localMapRadius R ν z₀ = R ^ (1 - ν) * |z₀| ^ ν := by
  rw [localMapRadius_def, Real.div_rpow (abs_pos.mpr hz₀).le hR.le, Real.rpow_sub hR,
    Real.rpow_one]; ring

/-- Spiral exit angle $\theta(R, \omega, \lambda, \varphi_0, z_0) \coloneqq
\varphi_0 + \frac{\omega}{\lambda} \ln(R / |z_0|)$. -/
noncomputable def localMapAngle (R ω lam φ₀ z₀ : ℝ) : ℝ :=
  φ₀ + (ω / lam) * Real.log (R / |z₀|)

/-- Definitional equality for `PaperLib.Dynamics.localMapAngle`. -/
lemma localMapAngle_def (R ω lam φ₀ z₀ : ℝ) :
    localMapAngle R ω lam φ₀ z₀ = φ₀ + (ω / lam) * Real.log (R / |z₀|) := by rfl

/-- Rewriting $\theta + \alpha$ in terms of $\ln |z_0|$ and $-\alpha - (\omega/\lambda)\ln R$. -/
theorem localMapAngle_add_phase {R ω lam φ₀ z₀ α : ℝ} (hR : 0 < R) (hz₀ : z₀ ≠ 0) :
    localMapAngle R ω lam φ₀ z₀ + α =
      -((ω / lam) * Real.log |z₀| + (-α - (ω / lam) * Real.log R) - φ₀) := by
  rw [localMapAngle_def, Real.log_div hR.ne' (abs_ne_zero.mpr hz₀)]; ring

/-- Action of `PaperLib.Dynamics.saddleFocusFlow` on cylindrical points for arbitrary time $t$:
$\varphi_t(\mathrm{cylPoint}(R, \varphi_0, z_0)) =
\mathrm{cylPoint}(R e^{-\rho t},\, \varphi_0 + \omega t,\, e^{\lambda t} z_0)$. -/
theorem saddleFocusFlow_cylPoint (ρ ω lam t R φ₀ z₀ : ℝ) :
    saddleFocusFlow ρ ω lam t (cylPoint R φ₀ z₀) =
      cylPoint (R * Real.exp (-ρ * t)) (φ₀ + ω * t) (Real.exp (lam * t) * z₀) := by
  ext i; fin_cases i
  · change saddleFocusFlow ρ ω lam t (cylPoint R φ₀ z₀) 0 =
        cylPoint (R * Real.exp (-ρ * t)) (φ₀ + ω * t) (Real.exp (lam * t) * z₀) 0
    rw [saddleFocusFlow_apply, saddleFocusTrajectory_apply_zero, cylPoint_apply_zero,
      cylPoint_apply_zero, cylPoint_apply_one, Real.cos_add]; ring
  · change saddleFocusFlow ρ ω lam t (cylPoint R φ₀ z₀) 1 =
        cylPoint (R * Real.exp (-ρ * t)) (φ₀ + ω * t) (Real.exp (lam * t) * z₀) 1
    rw [saddleFocusFlow_apply, saddleFocusTrajectory_apply_one, cylPoint_apply_one,
      cylPoint_apply_one, cylPoint_apply_zero, Real.sin_add]; ring
  · change saddleFocusFlow ρ ω lam t (cylPoint R φ₀ z₀) 2 =
        cylPoint (R * Real.exp (-ρ * t)) (φ₀ + ω * t) (Real.exp (lam * t) * z₀) 2
    rw [saddleFocusFlow_apply, saddleFocusTrajectory_apply_two, cylPoint_apply_two,
      cylPoint_apply_two]

private lemma localTransit_core {ρ ω lam R φ₀ z₀ : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    (hR : 0 < R) (hz₀_pos : 0 < |z₀|) (hz₀_lt : |z₀| < R) :
    0 < localTransitTime R lam z₀ ∧
      localMapRadius R (ρ / lam) z₀ ∈ Set.Ioo 0 R ∧
      R * Real.exp (-ρ * localTransitTime R lam z₀) = localMapRadius R (ρ / lam) z₀ ∧
      φ₀ + ω * localTransitTime R lam z₀ = localMapAngle R ω lam φ₀ z₀ ∧
      Real.exp (lam * localTransitTime R lam z₀) = R / |z₀| ∧
      (∀ t ∈ Set.Icc 0 (localTransitTime R lam z₀),
        saddleFocusFlow ρ ω lam t (cylPoint R φ₀ z₀) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * R)) := by
  have hT_pos : 0 < localTransitTime R lam z₀ := by
    rw [localTransitTime_def]
    exact mul_pos (one_div_pos.mpr hlam) (Real.log_pos ((one_lt_div hz₀_pos).mpr hz₀_lt))
  have hfrac_pos : 0 < |z₀| / R := div_pos hz₀_pos hR
  have hrpow_lt : (|z₀| / R) ^ (ρ / lam) < 1 :=
    Real.rpow_lt_one hfrac_pos.le ((div_lt_one hR).mpr hz₀_lt) (div_pos hρ hlam)
  have hr_Ioo : localMapRadius R (ρ / lam) z₀ ∈ Set.Ioo 0 R := by
    rw [localMapRadius_def]
    exact ⟨mul_pos hR (Real.rpow_pos_of_pos hfrac_pos _),
      by simpa only [mul_one] using mul_lt_mul_of_pos_left hrpow_lt hR⟩
  have hexp_rad :
      R * Real.exp (-ρ * localTransitTime R lam z₀) = localMapRadius R (ρ / lam) z₀ := by
    rw [localTransitTime_def, localMapRadius_def]
    have hlog_neg : -Real.log (R / |z₀|) = Real.log (|z₀| / R) := by rw [← Real.log_inv, inv_div]
    have harg : -ρ * ((1 / lam) * Real.log (R / |z₀|)) = Real.log (|z₀| / R) * (ρ / lam) := by
      calc -ρ * ((1 / lam) * Real.log (R / |z₀|)) = (ρ / lam) * (-Real.log (R / |z₀|)) := by ring
        _ = (ρ / lam) * Real.log (|z₀| / R) := by rw [hlog_neg]
        _ = Real.log (|z₀| / R) * (ρ / lam) := by ring
    rw [harg, ← Real.rpow_def_of_pos hfrac_pos]
  have htheta : φ₀ + ω * localTransitTime R lam z₀ = localMapAngle R ω lam φ₀ z₀ := by
    rw [localTransitTime_def, localMapAngle_def]; ring
  have hexp_z : Real.exp (lam * localTransitTime R lam z₀) = R / |z₀| := by
    rw [localTransitTime_def, show lam * ((1 / lam) * Real.log (R / |z₀|)) = Real.log (R / |z₀|)
      by field_simp [hlam.ne'], Real.exp_log (div_pos hR hz₀_pos)]
  refine ⟨hT_pos, hr_Ioo, hexp_rad, htheta, hexp_z, fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, saddleFocusFlow_cylPoint, ← sq_lt_sq₀ (norm_nonneg _)
    (by positivity), norm_sq_cylPoint]
  have hexp1 : Real.exp (-ρ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hxy_le : (R * Real.exp (-ρ * t)) ^ 2 ≤ R ^ 2 := by
    have h1 : R * Real.exp (-ρ * t) ≤ R := by nlinarith [(Real.exp_pos (-ρ * t)).le]
    have h0 : 0 ≤ R * Real.exp (-ρ * t) := mul_nonneg hR.le (Real.exp_pos _).le
    nlinarith
  have hexp2 : Real.exp (lam * t) ≤ R / |z₀| := by
    rw [← hexp_z]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam.le)
  have hz_abs_le : |Real.exp (lam * t) * z₀| ≤ R := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (lam * t) * |z₀| ≤ (R / |z₀|) * |z₀| :=
          mul_le_mul_of_nonneg_right hexp2 hz₀_pos.le
      _ = R := div_mul_cancel₀ R hz₀_pos.ne'
  have hz_le : (Real.exp (lam * t) * z₀) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs (Real.exp (lam * t) * z₀)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.exp (lam * t) * z₀)]) hz_abs_le
  nlinarith [sq_pos_of_pos hR]

/-- **Upper Local Poincaré Transit Map ($T_0$).** When $\rho, \lambda, R > 0$ and
$z_0 \in (0, R)$, `PaperLib.Dynamics.saddleFocusFlow` sends
$\mathrm{cylPoint}(R, \varphi_0, z_0) \in \Pi_0$ at time $\tau = \lambda^{-1}\ln(R / z_0) > 0$
to $\mathrm{cylPoint}(r, \theta, R) \in \Pi_1$ while keeping the orbit segment in $B(0, 2R)$. -/
theorem saddleFocusFlow_localTransit_top {ρ ω lam R φ₀ z₀ : ℝ}
    (hρ : 0 < ρ) (hlam : 0 < lam) (hR : 0 < R) (hz₀ : z₀ ∈ Set.Ioo 0 R) :
    0 < localTransitTime R lam z₀ ∧ localMapRadius R (ρ / lam) z₀ ∈ Set.Ioo 0 R ∧
      saddleFocusFlow ρ ω lam (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) =
        cylPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀) R ∧
      saddleFocusFlow ρ ω lam (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) ∈ cylTopDisk R ∧
      (∀ t ∈ Set.Icc 0 (localTransitTime R lam z₀),
        saddleFocusFlow ρ ω lam t (cylPoint R φ₀ z₀) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * R)) := by
  have hz₀_pos : 0 < z₀ := hz₀.1
  obtain ⟨hT, hr, hexp_rad, htheta, hexp_z, hball⟩ := localTransit_core (ω := ω) (φ₀ := φ₀)
    (z₀ := z₀) hρ hlam hR (by simpa [abs_of_pos hz₀_pos] using hz₀_pos)
    (by simpa [abs_of_pos hz₀_pos] using hz₀.2)
  have hflow : saddleFocusFlow ρ ω lam (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) =
      cylPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀) R := by
    rw [saddleFocusFlow_cylPoint, hexp_rad, htheta, hexp_z, abs_of_pos hz₀_pos,
      div_mul_cancel₀ R hz₀_pos.ne']
  have hdisk : saddleFocusFlow ρ ω lam (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) ∈
      cylTopDisk R := by
    rw [hflow, cylPoint_mem_cylTopDisk_iff]
    exact ⟨sq_pos_of_pos hr.1, sq_lt_sq' (by linarith [hr.1]) hr.2⟩
  exact ⟨hT, hr, hflow, hdisk, hball⟩

/-- **Lower Local Poincaré Transit Map ($T_0'$).** When $\rho, \lambda, R > 0$ and
$z_0 \in (-R, 0)$, `PaperLib.Dynamics.saddleFocusFlow` sends
$\mathrm{cylPoint}(R, \varphi_0, z_0) \in \Pi_0$ at time $\tau = \lambda^{-1}\ln(R / (-z_0)) > 0$
to $\mathrm{cylPoint}(r, \theta, -R) \in \Pi_2$ while keeping the orbit segment in $B(0, 2R)$. -/
theorem saddleFocusFlow_localTransit_bot {ρ ω lam R φ₀ z₀ : ℝ}
    (hρ : 0 < ρ) (hlam : 0 < lam) (hR : 0 < R) (hz₀ : z₀ ∈ Set.Ioo (-R) 0) :
    0 < localTransitTime R lam z₀ ∧ localMapRadius R (ρ / lam) z₀ ∈ Set.Ioo 0 R ∧
      saddleFocusFlow ρ ω lam (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) =
        cylPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀) (-R) ∧
      saddleFocusFlow ρ ω lam (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) ∈ cylBotDisk R ∧
      (∀ t ∈ Set.Icc 0 (localTransitTime R lam z₀),
        saddleFocusFlow ρ ω lam t (cylPoint R φ₀ z₀) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * R)) := by
  have hz₀_neg : z₀ < 0 := hz₀.2
  have habs_eq : |z₀| = -z₀ := abs_of_neg hz₀_neg
  obtain ⟨hT, hr, hexp_rad, htheta, hexp_z, hball⟩ :=
    localTransit_core (ω := ω) (φ₀ := φ₀) hρ hlam hR (by linarith) (by linarith [hz₀.1])
  have hz_end : Real.exp (lam * localTransitTime R lam z₀) * z₀ = -R := by
    rw [hexp_z, habs_eq]; field_simp [hz₀_neg.ne]
  have hflow : saddleFocusFlow ρ ω lam (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) =
      cylPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀) (-R) := by
    rw [saddleFocusFlow_cylPoint, hexp_rad, htheta, hz_end]
  have hdisk : saddleFocusFlow ρ ω lam (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) ∈
      cylBotDisk R := by
    rw [hflow, cylPoint_mem_cylBotDisk_iff]
    exact ⟨sq_pos_of_pos hr.1, sq_lt_sq' (by linarith [hr.1]) hr.2⟩
  exact ⟨hT, hr, hflow, hdisk, hball⟩

private lemma flowOfLipschitz_localTransit_agree {ρ ω lam R φ₀ z₀ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K : ℝ≥0}
    (hv : LipschitzWith K v)
    (heq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * R),
      v x = saddleFocusLinear ρ ω lam x)
    (hT : 0 < localTransitTime R lam z₀)
    (hball : ∀ t ∈ Set.Icc 0 (localTransitTime R lam z₀),
      saddleFocusFlow ρ ω lam t (cylPoint R φ₀ z₀) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * R)) :
    TauCeti.flowOfLipschitz v hv (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) =
      saddleFocusFlow ρ ω lam (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) := by
  have hw := lipschitzWith_saddleFocusLinear ρ ω lam
  have hflow_eq := saddleFocusFlow_eq_flowOfLipschitz ρ ω lam hw
  have heq_seg : ∀ τ ∈ Set.uIcc 0 (localTransitTime R lam z₀),
      v (TauCeti.flowOfLipschitz (fun x ↦ saddleFocusLinear ρ ω lam x) hw τ
          (cylPoint R φ₀ z₀)) =
        saddleFocusLinear ρ ω lam
          (TauCeti.flowOfLipschitz (fun x ↦ saddleFocusLinear ρ ω lam x) hw τ
            (cylPoint R φ₀ z₀)) := fun τ hτ ↦ by
    rw [Set.uIcc_of_le hT.le] at hτ; rw [← hflow_eq]; exact heq _ (hball τ hτ)
  rw [TauCeti.flowOfLipschitz_apply_eq_of_eqOn hv hw heq_seg, ← hflow_eq]

/-- Any globally Lipschitz vector field agreeing with `PaperLib.Dynamics.saddleFocusLinear` on
$B(0, 2R)$ reproduces the upper local transit map $T_0$ on `PaperLib.Dynamics.cylWall R`. -/
theorem flowOfLipschitz_localTransit_top {ρ ω lam R φ₀ z₀ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K : ℝ≥0}
    (hv : LipschitzWith K v) (heq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * R),
      v x = saddleFocusLinear ρ ω lam x)
    (hρ : 0 < ρ) (hlam : 0 < lam) (hR : 0 < R) (hz₀ : z₀ ∈ Set.Ioo 0 R) :
    TauCeti.flowOfLipschitz v hv (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) =
        cylPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀) R ∧
      TauCeti.flowOfLipschitz v hv (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) ∈
        cylTopDisk R := by
  obtain ⟨hT, -, hflow, hdisk, hball⟩ :=
    saddleFocusFlow_localTransit_top (ω := ω) (φ₀ := φ₀) hρ hlam hR hz₀
  rw [flowOfLipschitz_localTransit_agree hv heq hT hball]; exact ⟨hflow, hdisk⟩

/-- Any globally Lipschitz vector field agreeing with `PaperLib.Dynamics.saddleFocusLinear` on
$B(0, 2R)$ reproduces the lower local transit map $T_0'$ on `PaperLib.Dynamics.cylWall R`. -/
theorem flowOfLipschitz_localTransit_bot {ρ ω lam R φ₀ z₀ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K : ℝ≥0}
    (hv : LipschitzWith K v) (heq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * R),
      v x = saddleFocusLinear ρ ω lam x)
    (hρ : 0 < ρ) (hlam : 0 < lam) (hR : 0 < R) (hz₀ : z₀ ∈ Set.Ioo (-R) 0) :
    TauCeti.flowOfLipschitz v hv (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) =
        cylPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀) (-R) ∧
      TauCeti.flowOfLipschitz v hv (localTransitTime R lam z₀) (cylPoint R φ₀ z₀) ∈
        cylBotDisk R := by
  obtain ⟨hT, -, hflow, hdisk, hball⟩ :=
    saddleFocusFlow_localTransit_bot (ω := ω) (φ₀ := φ₀) hρ hlam hR hz₀
  rw [flowOfLipschitz_localTransit_agree hv heq hT hball]; exact ⟨hflow, hdisk⟩

end LocalTransitMaps

/-! ### Polar coordinates, $C^2$ Taylor bound, and global return map composition -/

section PolarAndReturnMap

/-- Polar amplitude $\sqrt{u^2 + v^2}$ of $(u, v) \in \mathbb{R}^2$. -/
noncomputable def polarAmp (u v : ℝ) : ℝ := Real.sqrt (u ^ 2 + v ^ 2)

/-- Definitional equality for `PaperLib.Dynamics.polarAmp`. -/
lemma polarAmp_def (u v : ℝ) : polarAmp u v = Real.sqrt (u ^ 2 + v ^ 2) := by rfl

/-- Nonnegativity of `PaperLib.Dynamics.polarAmp`. -/
theorem polarAmp_nonneg (u v : ℝ) : 0 ≤ polarAmp u v := Real.sqrt_nonneg _

/-- Squared value of `PaperLib.Dynamics.polarAmp`. -/
@[simp, grind =] theorem polarAmp_sq (u v : ℝ) : polarAmp u v ^ 2 = u ^ 2 + v ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg u) (sq_nonneg v))

/-- Positivity characterization for `PaperLib.Dynamics.polarAmp`. -/
theorem polarAmp_pos_iff (u v : ℝ) : 0 < polarAmp u v ↔ u ≠ 0 ∨ v ≠ 0 := by
  rw [polarAmp_def, Real.sqrt_pos]; constructor
  · intro h; by_contra h0; push Not at h0; rw [h0.1, h0.2] at h; norm_num at h
  · rintro (hu | hv)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv)

/-- Cosine-form polar phase $\alpha_1 = \arg(a - i b)$. -/
noncomputable def polarPhaseCos (a b : ℝ) : ℝ := Complex.arg ((a : ℂ) - (b : ℂ) * Complex.I)

/-- Definitional equality for `PaperLib.Dynamics.polarPhaseCos`. -/
lemma polarPhaseCos_def (a b : ℝ) :
    polarPhaseCos a b = Complex.arg ((a : ℂ) - (b : ℂ) * Complex.I) := by rfl

/-- Sine-form polar phase $\alpha_2 = \arg(d + i c)$. -/
noncomputable def polarPhaseSin (c d : ℝ) : ℝ := Complex.arg ((d : ℂ) + (c : ℂ) * Complex.I)

/-- Definitional equality for `PaperLib.Dynamics.polarPhaseSin`. -/
lemma polarPhaseSin_def (c d : ℝ) :
    polarPhaseSin c d = Complex.arg ((d : ℂ) + (c : ℂ) * Complex.I) := by rfl

private lemma norm_sub_mul_I (a b : ℝ) : ‖(a : ℂ) - (b : ℂ) * Complex.I‖ = polarAmp a b := by
  rw [Complex.norm_def, Complex.normSq_apply, polarAmp_def]; simp [sq]

private lemma norm_add_mul_I (d c : ℝ) : ‖(d : ℂ) + (c : ℂ) * Complex.I‖ = polarAmp c d := by
  rw [Complex.norm_def, Complex.normSq_apply, polarAmp_def]; simp [sq, add_comm]

private lemma polarAmp_mul_cos_polarPhaseCos (a b : ℝ) :
    polarAmp a b * Real.cos (polarPhaseCos a b) = a := by
  rw [← norm_sub_mul_I a b, polarPhaseCos_def]; simp [Complex.norm_mul_cos_arg]

private lemma polarAmp_mul_sin_polarPhaseCos (a b : ℝ) :
    polarAmp a b * Real.sin (polarPhaseCos a b) = -b := by
  rw [← norm_sub_mul_I a b, polarPhaseCos_def]; simp [Complex.norm_mul_sin_arg]

private lemma polarAmp_mul_cos_polarPhaseSin (c d : ℝ) :
    polarAmp c d * Real.cos (polarPhaseSin c d) = d := by
  rw [← norm_add_mul_I d c, polarPhaseSin_def]; simp [Complex.norm_mul_cos_arg]

private lemma polarAmp_mul_sin_polarPhaseSin (c d : ℝ) :
    polarAmp c d * Real.sin (polarPhaseSin c d) = c := by
  rw [← norm_add_mul_I d c, polarPhaseSin_def]; simp [Complex.norm_mul_sin_arg]

/-- Exact cosine-phase representation:
$a(r\cos\theta) + b(r\sin\theta) = \sqrt{a^2 + b^2}\, r \cos(\theta + \alpha_1)$. -/
theorem linear_polarCos (a b r θ : ℝ) :
    a * (r * Real.cos θ) + b * (r * Real.sin θ) =
      polarAmp a b * r * Real.cos (θ + polarPhaseCos a b) := by
  calc a * (r * Real.cos θ) + b * (r * Real.sin θ)
      = (polarAmp a b * Real.cos (polarPhaseCos a b)) * (r * Real.cos θ) -
          (polarAmp a b * Real.sin (polarPhaseCos a b)) * (r * Real.sin θ) := by
          rw [polarAmp_mul_cos_polarPhaseCos, polarAmp_mul_sin_polarPhaseCos]; ring
    _ = polarAmp a b * r * Real.cos (θ + polarPhaseCos a b) := by rw [Real.cos_add]; ring

/-- Exact sine-phase representation:
$c(r\cos\theta) + d(r\sin\theta) = \sqrt{c^2 + d^2}\, r \sin(\theta + \alpha_2)$. -/
theorem linear_polarSin (c d r θ : ℝ) :
    c * (r * Real.cos θ) + d * (r * Real.sin θ) =
      polarAmp c d * r * Real.sin (θ + polarPhaseSin c d) := by
  calc c * (r * Real.cos θ) + d * (r * Real.sin θ)
      = (polarAmp c d * Real.sin (polarPhaseSin c d)) * (r * Real.cos θ) +
          (polarAmp c d * Real.cos (polarPhaseSin c d)) * (r * Real.sin θ) := by
          rw [polarAmp_mul_cos_polarPhaseSin, polarAmp_mul_sin_polarPhaseSin]
    _ = polarAmp c d * r * Real.sin (θ + polarPhaseSin c d) := by rw [Real.sin_add]; ring

/-- Determinant identity in cosine/sine polar phases:
$ad - bc = \sqrt{a^2 + b^2}\sqrt{c^2 + d^2} \cos(\alpha_1 - \alpha_2)$. -/
theorem det_eq_polarAmp_mul_cos (a b c d : ℝ) :
    a * d - b * c =
      polarAmp a b * polarAmp c d * Real.cos (polarPhaseCos a b - polarPhaseSin c d) := by
  calc a * d - b * c
      = (polarAmp a b * Real.cos (polarPhaseCos a b)) *
            (polarAmp c d * Real.cos (polarPhaseSin c d)) +
          (polarAmp a b * Real.sin (polarPhaseCos a b)) *
            (polarAmp c d * Real.sin (polarPhaseSin c d)) := by
          rw [polarAmp_mul_cos_polarPhaseCos, polarAmp_mul_sin_polarPhaseCos,
            polarAmp_mul_cos_polarPhaseSin, polarAmp_mul_sin_polarPhaseSin]; ring
    _ = polarAmp a b * polarAmp c d * Real.cos (polarPhaseCos a b - polarPhaseSin c d) := by
        rw [Real.cos_sub]; ring

/-- **Quadratic First-Order Taylor Remainder Bound for $C^2$ Maps.** If $G \colon E \to F$ is
$C^2$ at $0$, then there exist $\delta > 0$ and $C \ge 0$ such that
$\|G(u) - G(0) - D G(0)(u)\| \le C \|u\|^2$ for all $\|u\| < \delta$. -/
theorem exists_norm_sub_taylor1_le_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (hG : ContDiffAt ℝ 2 G 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ u : E, ‖u‖ < δ →
      ‖G u - G 0 - fderiv ℝ G 0 u‖ ≤ C * ‖u‖ ^ 2 := by
  have hG1 : ContDiffAt ℝ 1 (fderiv ℝ G) 0 := hG.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht, hLip⟩ := hG1.exists_lipschitzOnWith
  have hG_ev : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 2 G y := hG.eventually (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht hG_ev)
  refine ⟨δ, hδ, (K : ℝ), K.coe_nonneg, fun u hu ↦ ?_⟩
  let g : ℝ → F := fun s ↦ G (s • u) - G 0 - s • fderiv ℝ G 0 u
  have hmem_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • u ∈ Metric.ball (0 : E) δ := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg u)
      _ < δ := by simpa only [one_mul] using hu
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (fderiv ℝ G (s • u) u - fderiv ℝ G 0 u) (Set.Icc (0 : ℝ) 1) s :=
    fun s hs ↦ by
    have hcd : ContDiffAt ℝ 2 G (s • u) := (hball (hmem_ball s hs)).2
    have hcomp := (hcd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (by simpa only [one_smul] using (hasDerivAt_id' s).smul_const u)
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ • fderiv ℝ G 0 u) (fderiv ℝ G 0 u) s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const (fderiv ℝ G 0 u)
    exact ((hcomp.sub_const (G 0)).sub hlin).hasDerivWithinAt
  have hg_bound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖fderiv ℝ G (s • u) u - fderiv ℝ G 0 u‖ ≤ (K : ℝ) * ‖u‖ ^ 2 := fun s hs ↦ by
    have hst : s • u ∈ t := (hball (hmem_ball s (Set.Ico_subset_Icc_self hs))).1
    have h0t : (0 : E) ∈ t := (hball (Metric.mem_ball_self hδ)).1
    have hdist : ‖fderiv ℝ G (s • u) - fderiv ℝ G 0‖ ≤ (K : ℝ) * (s * ‖u‖) := by
      have hlip_s := hLip.dist_le_mul (s • u) hst 0 h0t
      rwa [dist_eq_norm, dist_eq_norm, sub_zero, norm_smul, Real.norm_of_nonneg hs.1] at hlip_s
    calc ‖fderiv ℝ G (s • u) u - fderiv ℝ G 0 u‖
        = ‖(fderiv ℝ G (s • u) - fderiv ℝ G 0) u‖ := rfl
      _ ≤ ‖fderiv ℝ G (s • u) - fderiv ℝ G 0‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
      _ ≤ ((K : ℝ) * (s * ‖u‖)) * ‖u‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg u)
      _ = (K : ℝ) * s * ‖u‖ ^ 2 := by ring
      _ ≤ (K : ℝ) * 1 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs.2.le K.coe_nonneg) (sq_nonneg ‖u‖)
      _ = (K : ℝ) * ‖u‖ ^ 2 := by ring
  simpa only [g, one_smul, zero_smul, sub_self, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hg_bound

/-- Planar point $(r \cos \theta, r \sin \theta)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def diskPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

/-- Definitional equality for `PaperLib.Dynamics.diskPoint`. -/
lemma diskPoint_def (r θ : ℝ) :
    diskPoint r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by rfl

/-- First coordinate of `PaperLib.Dynamics.diskPoint`. -/
@[simp, grind =] lemma diskPoint_apply_zero (r θ : ℝ) : diskPoint r θ 0 = r * Real.cos θ := by rfl

/-- Second coordinate of `PaperLib.Dynamics.diskPoint`. -/
@[simp, grind =] lemma diskPoint_apply_one (r θ : ℝ) : diskPoint r θ 1 = r * Real.sin θ := by rfl

/-- Euclidean norm of `PaperLib.Dynamics.diskPoint r θ` for $r \ge 0$. -/
theorem norm_diskPoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖diskPoint r θ‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    diskPoint_apply_zero, diskPoint_apply_one]
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
          r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq hr]

/-- Horizontal projection $(x_0, x_1, x_2) \mapsto (x_0, x_1)$ onto `EuclideanSpace ℝ (Fin 2)`. -/
def cylHorizProj (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, x 1]

/-- Definitional equality for `PaperLib.Dynamics.cylHorizProj`. -/
lemma cylHorizProj_def (x : EuclideanSpace ℝ (Fin 3)) :
    cylHorizProj x = WithLp.toLp 2 ![x 0, x 1] := by rfl

/-- First coordinate of `PaperLib.Dynamics.cylHorizProj`. -/
@[simp, grind =] lemma cylHorizProj_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    cylHorizProj x 0 = x 0 := by rfl

/-- Second coordinate of `PaperLib.Dynamics.cylHorizProj`. -/
@[simp, grind =] lemma cylHorizProj_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    cylHorizProj x 1 = x 1 := by rfl

/-- Horizontal projection of `PaperLib.Dynamics.cylPoint r θ z` is
`PaperLib.Dynamics.diskPoint r θ`. -/
@[simp] lemma cylHorizProj_cylPoint (r θ z : ℝ) :
    cylHorizProj (cylPoint r θ z) = diskPoint r θ := by ext i; fin_cases i <;> rfl

/-- $\mathbb{Z}_2$-symmetric global return map $T_1'(u) = (\pi + (T_1(-u))_1,\, -(T_1(-u))_2)$. -/
noncomputable def symGlobalReturn (T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (Real.pi + (T₁ (-u)).1, -(T₁ (-u)).2)

/-- Definitional equality for `PaperLib.Dynamics.symGlobalReturn`. -/
lemma symGlobalReturn_def (T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    symGlobalReturn T₁ u = (Real.pi + (T₁ (-u)).1, -(T₁ (-u)).2) := by rfl

/-- First coordinate of `PaperLib.Dynamics.symGlobalReturn`. -/
@[simp, grind =] lemma symGlobalReturn_fst (T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : (symGlobalReturn T₁ u).1 = Real.pi + (T₁ (-u)).1 := by rfl

/-- Second coordinate of `PaperLib.Dynamics.symGlobalReturn`. -/
@[simp, grind =] lemma symGlobalReturn_snd (T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : (symGlobalReturn T₁ u).2 = -(T₁ (-u)).2 := by rfl

/-- Upper Poincaré return map $T = T_1 \circ T_0$ on the cylinder wall ($z_0 > 0$). -/
noncomputable def poincareReturnPos (T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (ρ ω lam R φ₀ z₀ : ℝ) : ℝ × ℝ :=
  T₁ (diskPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀))

/-- Definitional equality for `PaperLib.Dynamics.poincareReturnPos`. -/
lemma poincareReturnPos_def (T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) (ρ ω lam R φ₀ z₀ : ℝ) :
    poincareReturnPos T₁ ρ ω lam R φ₀ z₀ =
      T₁ (diskPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀)) := by rfl

/-- Lower Poincaré return map $T' = T_1' \circ T_0'$ on the cylinder wall ($z_0 < 0$). -/
noncomputable def poincareReturnNeg (T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (ρ ω lam R φ₀ z₀ : ℝ) : ℝ × ℝ :=
  symGlobalReturn T₁ (diskPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀))

/-- Definitional equality for `PaperLib.Dynamics.poincareReturnNeg`. -/
lemma poincareReturnNeg_def (T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) (ρ ω lam R φ₀ z₀ : ℝ) :
    poincareReturnNeg T₁ ρ ω lam R φ₀ z₀ = symGlobalReturn T₁
      (diskPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀)) := by rfl

/-- Factorization of `PaperLib.Dynamics.poincareReturnPos` through
`PaperLib.Dynamics.saddleFocusFlow` on $\Pi_0$. -/
theorem poincareReturnPos_eq_comp_flow (T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    {ρ ω lam R φ₀ z₀ : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) (hR : 0 < R)
    (hz₀ : z₀ ∈ Set.Ioo 0 R) :
    poincareReturnPos T₁ ρ ω lam R φ₀ z₀ = T₁ (cylHorizProj (saddleFocusFlow ρ ω lam
      (localTransitTime R lam z₀) (cylPoint R φ₀ z₀))) := by
  rw [(saddleFocusFlow_localTransit_top (ω := ω) (φ₀ := φ₀) hρ hlam hR hz₀).2.2.1,
    cylHorizProj_cylPoint, poincareReturnPos_def]

/-- Factorization of `PaperLib.Dynamics.poincareReturnNeg` through
`PaperLib.Dynamics.saddleFocusFlow` on $\Pi_0$. -/
theorem poincareReturnNeg_eq_comp_flow (T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    {ρ ω lam R φ₀ z₀ : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) (hR : 0 < R)
    (hz₀ : z₀ ∈ Set.Ioo (-R) 0) :
    poincareReturnNeg T₁ ρ ω lam R φ₀ z₀ = symGlobalReturn T₁ (cylHorizProj (saddleFocusFlow
      ρ ω lam (localTransitTime R lam z₀) (cylPoint R φ₀ z₀))) := by
  rw [(saddleFocusFlow_localTransit_bot (ω := ω) (φ₀ := φ₀) hρ hlam hR hz₀).2.2.1,
    cylHorizProj_cylPoint, poincareReturnNeg_def]

private lemma taylor_disk_bound {T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ} {ρ ω lam R : ℝ}
    (hT₁ : ContDiffAt ℝ 2 T₁ 0) (hρ : 0 < ρ) (hlam : 0 < lam) (hR : 0 < R) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ φ₀ z₀ : ℝ, 0 < |z₀| → |z₀| < δ →
      let u : EuclideanSpace ℝ (Fin 2) :=
        diskPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀)
      ‖T₁ u - T₁ 0 - fderiv ℝ T₁ 0 u‖ ≤ C * |z₀| ^ (2 * (ρ / lam)) ∧
        ‖T₁ (-u) - T₁ 0 - fderiv ℝ T₁ 0 (-u)‖ ≤ C * |z₀| ^ (2 * (ρ / lam)) := by
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hTaylor⟩ := exists_norm_sub_taylor1_le_of_contDiffAt hT₁
  have hν₀ : 0 < ρ / lam := div_pos hρ hlam
  let ε : ℝ := min (δ₁ / (2 * R)) (1 / 2)
  have hε_pos : 0 < ε := lt_min (div_pos hδ₁ (by positivity)) (by norm_num)
  refine ⟨R * ε ^ (1 / (ρ / lam)), mul_pos hR (Real.rpow_pos_of_pos hε_pos _),
    C₁ * (R ^ (1 - ρ / lam)) ^ 2, mul_nonneg hC₁ (sq_nonneg _), fun φ₀ z₀ hz₀_pos hz₀_lt ↦ ?_⟩
  have hdiv_lt : |z₀| / R < ε ^ (1 / (ρ / lam)) :=
    (div_lt_iff₀ hR).mpr (by rw [mul_comm]; exact hz₀_lt)
  have hrpow_lt : (|z₀| / R) ^ (ρ / lam) < (ε ^ (1 / (ρ / lam))) ^ (ρ / lam) :=
    Real.rpow_lt_rpow (div_nonneg hz₀_pos.le hR.le) hdiv_lt hν₀
  rw [← Real.rpow_mul hε_pos.le, one_div_mul_cancel hν₀.ne', Real.rpow_one] at hrpow_lt
  have hr_lt : localMapRadius R (ρ / lam) z₀ < δ₁ := by
    rw [localMapRadius_def]
    calc R * (|z₀| / R) ^ (ρ / lam) < R * ε := mul_lt_mul_of_pos_left hrpow_lt hR
      _ ≤ R * (δ₁ / (2 * R)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le
      _ = δ₁ / 2 := by field_simp [hR.ne']
      _ < δ₁ := half_lt_self hδ₁
  have hr_nonneg : 0 ≤ localMapRadius R (ρ / lam) z₀ :=
    mul_nonneg hR.le (Real.rpow_nonneg (div_nonneg (abs_nonneg z₀) hR.le) _)
  let u : EuclideanSpace ℝ (Fin 2) :=
    diskPoint (localMapRadius R (ρ / lam) z₀) (localMapAngle R ω lam φ₀ z₀)
  have hu_norm : ‖u‖ = localMapRadius R (ρ / lam) z₀ := norm_diskPoint hr_nonneg _
  have hpow : C₁ * localMapRadius R (ρ / lam) z₀ ^ 2 =
      C₁ * (R ^ (1 - ρ / lam)) ^ 2 * |z₀| ^ (2 * (ρ / lam)) := by
    rw [localMapRadius_eq_rpow hR (abs_pos.mp hz₀_pos), mul_pow,
      ← Real.rpow_natCast (|z₀| ^ (ρ / lam)) 2, ← Real.rpow_mul (abs_nonneg z₀),
      show ρ / lam * (2 : ℕ) = 2 * (ρ / lam) by norm_num [mul_comm]]
    ring
  refine ⟨?_, ?_⟩
  · calc ‖T₁ u - T₁ 0 - fderiv ℝ T₁ 0 u‖ ≤ C₁ * ‖u‖ ^ 2 := hTaylor u (hu_norm ▸ hr_lt)
      _ = C₁ * (R ^ (1 - ρ / lam)) ^ 2 * |z₀| ^ (2 * (ρ / lam)) := by rw [hu_norm, hpow]
  · calc ‖T₁ (-u) - T₁ 0 - fderiv ℝ T₁ 0 (-u)‖ ≤ C₁ * ‖-u‖ ^ 2 :=
          hTaylor (-u) (by rwa [norm_neg, hu_norm])
      _ = C₁ * (R ^ (1 - ρ / lam)) ^ 2 * |z₀| ^ (2 * (ρ / lam)) := by
          rw [norm_neg, hu_norm, hpow]

private lemma polar_shift_cos {a b ω lam R φ₀ z₀ : ℝ} (hR : 0 < R) (hz₀ : z₀ ≠ 0) (r : ℝ) :
    a * (r * Real.cos (localMapAngle R ω lam φ₀ z₀)) +
        b * (r * Real.sin (localMapAngle R ω lam φ₀ z₀)) =
      polarAmp a b * r *
        Real.cos ((ω / lam) * Real.log |z₀| +
          (-polarPhaseCos a b - (ω / lam) * Real.log R) - φ₀) := by
  rw [linear_polarCos, localMapAngle_add_phase hR hz₀, Real.cos_neg]

private lemma polar_shift_sin {c d ω lam R φ₀ z₀ : ℝ} (hR : 0 < R) (hz₀ : z₀ ≠ 0) (r : ℝ) :
    c * (r * Real.cos (localMapAngle R ω lam φ₀ z₀)) +
        d * (r * Real.sin (localMapAngle R ω lam φ₀ z₀)) =
      -(polarAmp c d * r *
        Real.sin ((ω / lam) * Real.log |z₀| +
          (-polarPhaseSin c d - (ω / lam) * Real.log R) - φ₀)) := by
  rw [linear_polarSin, localMapAngle_add_phase hR hz₀, Real.sin_neg]; ring

/-- **Asymptotics of the Upper Shilnikov Return Map ($T = T_1 \circ T_0$).** For any $C^2$ map
$T_1$ at $0$ with $T_1(0) = (a_1 \mu, \mu)$ and Jacobian $(a, b; c, d)$ at $0$,
`PaperLib.Dynamics.poincareReturnPos` matches its dominant spiral truncation within
$C z_0^{2\nu_0}$ uniformly in $\varphi_0$ for all sufficiently small $z_0 > 0$. -/
theorem poincareReturnPos_asymptotics
    {T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ} {ρ ω lam R a₁ μ a b c d : ℝ}
    (hT₁ : ContDiffAt ℝ 2 T₁ 0) (hT₁_zero : T₁ 0 = (a₁ * μ, μ))
    (hT₁_fderiv : ∀ u : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ T₁ 0 u = (a * u 0 + b * u 1, c * u 0 + d * u 1))
    (hρ : 0 < ρ) (hlam : 0 < lam) (hR : 0 < R) :
    let ν₀ : ℝ := ρ / lam
    let Ω₀ : ℝ := ω / lam
    let A₀ : ℝ := polarAmp a b
    let B₀ : ℝ := polarAmp c d
    let φ₁ : ℝ := -polarPhaseCos a b - Ω₀ * Real.log R
    let φ₂ : ℝ := -polarPhaseSin c d - Ω₀ * Real.log R
    ∃ δ > 0, ∃ C ≥ 0, ∀ φ₀ : ℝ, ∀ z₀ ∈ Set.Ioo 0 δ,
      ‖poincareReturnPos T₁ ρ ω lam R φ₀ z₀ -
        (a₁ * μ + A₀ * R ^ (1 - ν₀) * z₀ ^ ν₀ * Real.cos (Ω₀ * Real.log z₀ + φ₁ - φ₀),
         μ - B₀ * R ^ (1 - ν₀) * z₀ ^ ν₀ * Real.sin (Ω₀ * Real.log z₀ + φ₂ - φ₀))‖ ≤
        C * z₀ ^ (2 * ν₀) := by
  intro ν₀ Ω₀ A₀ B₀ φ₁ φ₂
  obtain ⟨δ, hδ, C, hC, hbound⟩ := taylor_disk_bound (ω := ω) hT₁ hρ hlam hR
  refine ⟨δ, hδ, C, hC, fun φ₀ z₀ hz₀ ↦ ?_⟩
  have habs_eq : |z₀| = z₀ := abs_of_pos hz₀.1
  let r : ℝ := localMapRadius R ν₀ z₀
  let u : EuclideanSpace ℝ (Fin 2) := diskPoint r (localMapAngle R ω lam φ₀ z₀)
  have hlin_eq : T₁ 0 + fderiv ℝ T₁ 0 u =
      (a₁ * μ + A₀ * R ^ (1 - ν₀) * z₀ ^ ν₀ * Real.cos (Ω₀ * Real.log z₀ + φ₁ - φ₀),
       μ - B₀ * R ^ (1 - ν₀) * z₀ ^ ν₀ * Real.sin (Ω₀ * Real.log z₀ + φ₂ - φ₀)) := by
    rw [hT₁_zero, hT₁_fderiv u]
    simp only [u, diskPoint_apply_zero, diskPoint_apply_one, Prod.mk_add_mk, Prod.mk.injEq]
    have hr_eq : r = R ^ (1 - ν₀) * z₀ ^ ν₀ := by
      simpa only [habs_eq] using localMapRadius_eq_rpow hR hz₀.1.ne' (ν := ν₀)
    constructor
    · rw [polar_shift_cos hR hz₀.1.ne', habs_eq, hr_eq]; dsimp only [A₀, Ω₀, φ₁]; ring
    · rw [polar_shift_sin hR hz₀.1.ne', habs_eq, hr_eq]; dsimp only [B₀, Ω₀, φ₂]; ring
  have hret : poincareReturnPos T₁ ρ ω lam R φ₀ z₀ = T₁ u := rfl
  rw [hret, ← hlin_eq, sub_add_eq_sub_sub]
  simpa only [habs_eq] using
    (hbound φ₀ z₀ (by rw [habs_eq]; exact hz₀.1) (by rw [habs_eq]; exact hz₀.2)).1

/-- **Asymptotics of the Lower Shilnikov Return Map ($T' = T_1' \circ T_0'$).** Under the same
$C^2$ assumptions on $T_1$ at $0$, `PaperLib.Dynamics.poincareReturnNeg` matches its
$\mathbb{Z}_2$-mirrored dominant truncation within $C (-z_0)^{2\nu_0}$ uniformly in $\varphi_0$
for small $-z_0 > 0$. -/
theorem poincareReturnNeg_asymptotics
    {T₁ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ} {ρ ω lam R a₁ μ a b c d : ℝ}
    (hT₁ : ContDiffAt ℝ 2 T₁ 0) (hT₁_zero : T₁ 0 = (a₁ * μ, μ))
    (hT₁_fderiv : ∀ u : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ T₁ 0 u = (a * u 0 + b * u 1, c * u 0 + d * u 1))
    (hρ : 0 < ρ) (hlam : 0 < lam) (hR : 0 < R) :
    let ν₀ : ℝ := ρ / lam
    let Ω₀ : ℝ := ω / lam
    let A₀ : ℝ := polarAmp a b
    let B₀ : ℝ := polarAmp c d
    let φ₁ : ℝ := -polarPhaseCos a b - Ω₀ * Real.log R
    let φ₂ : ℝ := -polarPhaseSin c d - Ω₀ * Real.log R
    ∃ δ > 0, ∃ C ≥ 0, ∀ φ₀ : ℝ, ∀ z₀ : ℝ, -z₀ ∈ Set.Ioo 0 δ →
      ‖poincareReturnNeg T₁ ρ ω lam R φ₀ z₀ -
        (Real.pi + a₁ * μ -
            A₀ * R ^ (1 - ν₀) * (-z₀) ^ ν₀ * Real.cos (Ω₀ * Real.log (-z₀) + φ₁ - φ₀),
         -μ - B₀ * R ^ (1 - ν₀) * (-z₀) ^ ν₀ * Real.sin (Ω₀ * Real.log (-z₀) + φ₂ - φ₀))‖ ≤
        C * (-z₀) ^ (2 * ν₀) := by
  intro ν₀ Ω₀ A₀ B₀ φ₁ φ₂
  obtain ⟨δ, hδ, C, hC, hbound⟩ := taylor_disk_bound (ω := ω) hT₁ hρ hlam hR
  refine ⟨δ, hδ, C, hC, fun φ₀ z₀ hz₀ ↦ ?_⟩
  have hz₀_ne : z₀ ≠ 0 := by linarith [hz₀.1]
  have habs_eq : |z₀| = -z₀ := abs_of_neg (by linarith [hz₀.1])
  let r : ℝ := localMapRadius R ν₀ z₀
  let θ : ℝ := localMapAngle R ω lam φ₀ z₀
  let u : EuclideanSpace ℝ (Fin 2) := diskPoint r θ
  have hr_eq : r = R ^ (1 - ν₀) * (-z₀) ^ ν₀ := by
    simpa only [habs_eq] using localMapRadius_eq_rpow hR hz₀_ne (ν := ν₀)
  let dom : ℝ × ℝ :=
    (Real.pi + a₁ * μ -
        A₀ * R ^ (1 - ν₀) * (-z₀) ^ ν₀ * Real.cos (Ω₀ * Real.log (-z₀) + φ₁ - φ₀),
     -μ - B₀ * R ^ (1 - ν₀) * (-z₀) ^ ν₀ * Real.sin (Ω₀ * Real.log (-z₀) + φ₂ - φ₀))
  have hdom_eq : dom =
      (Real.pi + (T₁ 0).1 + (fderiv ℝ T₁ 0 (-u)).1,
       -((T₁ 0).2 + (fderiv ℝ T₁ 0 (-u)).2)) := by
    rw [hT₁_zero, hT₁_fderiv (-u)]
    simp only [dom, u, PiLp.neg_apply, diskPoint_apply_zero, diskPoint_apply_one, Prod.mk.injEq]
    constructor
    · have hlin := polar_shift_cos (a := a) (b := b) (ω := ω) (lam := lam) (φ₀ := φ₀) hR hz₀_ne r
      rw [habs_eq] at hlin
      dsimp only [A₀, Ω₀, φ₁]
      rw [mul_assoc (polarAmp a b), ← hr_eq, ← hlin]; ring
    · have hlin := polar_shift_sin (c := c) (d := d) (ω := ω) (lam := lam) (φ₀ := φ₀) hR hz₀_ne r
      rw [habs_eq] at hlin
      dsimp only [B₀, Ω₀, φ₂]
      rw [mul_assoc (polarAmp c d), ← hr_eq, sub_eq_add_neg (-μ), ← hlin]; ring
  have hdiff_norm : ‖poincareReturnNeg T₁ ρ ω lam R φ₀ z₀ - dom‖ =
      ‖T₁ (-u) - T₁ 0 - fderiv ℝ T₁ 0 (-u)‖ := by
    rw [poincareReturnNeg_def, symGlobalReturn_def, hdom_eq]
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    have h1 : Real.pi + (T₁ (-u)).1 - (Real.pi + (T₁ 0).1 + (fderiv ℝ T₁ 0 (-u)).1) =
        (T₁ (-u)).1 - (T₁ 0).1 - (fderiv ℝ T₁ 0 (-u)).1 := by ring
    have h2 : -(T₁ (-u)).2 - -((T₁ 0).2 + (fderiv ℝ T₁ 0 (-u)).2) =
        -((T₁ (-u)).2 - (T₁ 0).2 - (fderiv ℝ T₁ 0 (-u)).2) := by ring
    rw [h1, h2, abs_neg]
  rw [hdiff_norm]
  simpa only [habs_eq] using (hbound φ₀ z₀ (by rw [habs_eq]; exact hz₀.1)
    (by rw [habs_eq]; exact hz₀.2)).2

end PolarAndReturnMap

/-! ### Non-degenerate $C^2$ witness and sharpness checks -/

section Witnesses

/-- Concrete nonlinear smooth global return map
$T_1^\mu(x, y) = (\mu + x - y + x^2,\, \mu + x + y + y^2)$ on `EuclideanSpace ℝ (Fin 2)`. -/
private def shilnikovWitnessGlobalMap (μ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (μ + u 0 - u 1 + (u 0) ^ 2, μ + u 0 + u 1 + (u 1) ^ 2)

/-- Definitional equality for `PaperLib.Dynamics.shilnikovWitnessGlobalMap`. -/
private lemma shilnikovWitnessGlobalMap_def (μ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    shilnikovWitnessGlobalMap μ u =
      (μ + u 0 - u 1 + (u 0) ^ 2, μ + u 0 + u 1 + (u 1) ^ 2) := by rfl

/-- First component of `PaperLib.Dynamics.shilnikovWitnessGlobalMap`. -/
private lemma shilnikovWitnessGlobalMap_fst (μ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (shilnikovWitnessGlobalMap μ u).1 = μ + u 0 - u 1 + (u 0) ^ 2 := by rfl

/-- Second component of `PaperLib.Dynamics.shilnikovWitnessGlobalMap`. -/
private lemma shilnikovWitnessGlobalMap_snd (μ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (shilnikovWitnessGlobalMap μ u).2 = μ + u 0 + u 1 + (u 1) ^ 2 := by rfl

private def coord2CLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ where
  toFun u := u i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

/-- Smoothness ($C^2$) of `PaperLib.Dynamics.shilnikovWitnessGlobalMap`. -/
private theorem contDiff_shilnikovWitnessGlobalMap (μ : ℝ) :
    ContDiff ℝ 2 (shilnikovWitnessGlobalMap μ) := by
  have hp0 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) := (coord2CLM 0).contDiff
  have hp1 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) := (coord2CLM 1).contDiff
  exact (((contDiff_const.add hp0).sub hp1).add (hp0.pow 2)).prodMk
    (((contDiff_const.add hp0).add hp1).add (hp1.pow 2))

/-- Exact Fréchet derivative of `PaperLib.Dynamics.shilnikovWitnessGlobalMap` at $0$:
$D T_1^\mu(0)(u) = (u_0 - u_1,\, u_0 + u_1)$. -/
private theorem fderiv_shilnikovWitnessGlobalMap_zero (μ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (shilnikovWitnessGlobalMap μ) 0 u = (1 * u 0 + (-1) * u 1, 1 * u 0 + 1 * u 1) := by
  have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (coord2CLM 0) 0 :=
    (coord2CLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (coord2CLM 1) 0 :=
    (coord2CLM 1).hasFDerivAt
  have h0sq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa [coord2CLM] using h0.pow 2
  have h1sq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 1) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa [coord2CLM] using h1.pow 2
  have hf : HasFDerivAt (shilnikovWitnessGlobalMap μ)
      ((0 + coord2CLM 0 - coord2CLM 1 + 0).prod (0 + coord2CLM 0 + coord2CLM 1 + 0)) 0 :=
    ((((hasFDerivAt_const μ 0).add h0).sub h1).add h0sq).prodMk
      ((((hasFDerivAt_const μ 0).add h0).add h1).add h1sq)
  rw [hf.fderiv]
  ext
  · change 0 + u 0 - u 1 + 0 = 1 * u 0 + (-1) * u 1; ring
  · change 0 + u 0 + u 1 + 0 = 1 * u 0 + 1 * u 1; ring

/-- **Non-Degenerate $C^2$ Shilnikov Cylinder Return-Map Witness.** At $(\rho, \omega, \lambda, R)
= (1, 1, 2, 1)$ (`PaperLib.Dynamics.IsShilnikovSaddleFocus 1 1 2`, $\nu_0 = \Omega_0 = 1/2$),
`PaperLib.Dynamics.shilnikovWitnessGlobalMap μ` has Jacobian determinant $2 \neq 0$, satisfies both
`PaperLib.Dynamics.poincareReturnPos_asymptotics` and
`PaperLib.Dynamics.poincareReturnNeg_asymptotics` with $O(|z_0|)$ remainder, and exhibits
transversal crossings from `cylWall 1` to `cylTopDisk 1` and `cylBotDisk 1`
(while `cylPoint 1 0 1 ∉ cylWall 1`). -/
private theorem shilnikov_cylinder_witness (μ : ℝ) :
    let T₁ := shilnikovWitnessGlobalMap μ
    let φ₁ : ℝ := -polarPhaseCos 1 (-1) - (1 / 2 : ℝ) * Real.log 1
    let φ₂ : ℝ := -polarPhaseSin 1 1 - (1 / 2 : ℝ) * Real.log 1
    IsShilnikovSaddleFocus 1 1 2 ∧
      polarAmp 1 (-1) * polarAmp 1 1 * Real.cos (polarPhaseCos 1 (-1) - polarPhaseSin 1 1) = 2 ∧
      (∃ δ > 0, ∃ C ≥ 0, ∀ φ₀ : ℝ, ∀ z₀ ∈ Set.Ioo 0 δ,
        ‖poincareReturnPos T₁ 1 1 2 1 φ₀ z₀ -
          (1 * μ + polarAmp 1 (-1) * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * z₀ ^ (1 / 2 : ℝ) *
              Real.cos ((1 / 2 : ℝ) * Real.log z₀ + φ₁ - φ₀),
           μ - polarAmp 1 1 * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * z₀ ^ (1 / 2 : ℝ) *
              Real.sin ((1 / 2 : ℝ) * Real.log z₀ + φ₂ - φ₀))‖ ≤
          C * z₀ ^ (2 * (1 / 2 : ℝ))) ∧
      (∃ δ > 0, ∃ C ≥ 0, ∀ φ₀ : ℝ, ∀ z₀ : ℝ, -z₀ ∈ Set.Ioo 0 δ →
        ‖poincareReturnNeg T₁ 1 1 2 1 φ₀ z₀ -
          (Real.pi + 1 * μ -
              polarAmp 1 (-1) * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (-z₀) ^ (1 / 2 : ℝ) *
                Real.cos ((1 / 2 : ℝ) * Real.log (-z₀) + φ₁ - φ₀),
           -μ - polarAmp 1 1 * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (-z₀) ^ (1 / 2 : ℝ) *
              Real.sin ((1 / 2 : ℝ) * Real.log (-z₀) + φ₂ - φ₀))‖ ≤
          C * (-z₀) ^ (2 * (1 / 2 : ℝ))) ∧
      cylPoint 1 0 (1 / 2) ∈ cylWall 1 ∧
      IsPosTransverseTo coordTwoLinear 1 (fun y ↦ saddleFocusLinear 1 1 2 y)
        (saddleFocusFlow 1 1 2 (localTransitTime 1 2 (1 / 2)) (cylPoint 1 0 (1 / 2))) ∧
      IsNegTransverseTo coordTwoLinear (-1) (fun y ↦ saddleFocusLinear 1 1 2 y)
        (saddleFocusFlow 1 1 2 (localTransitTime 1 2 (-1 / 2)) (cylPoint 1 0 (-1 / 2))) ∧
      cylPoint 1 0 1 ∉ cylWall 1 := by
  have hT₁ : ContDiffAt ℝ 2 (shilnikovWitnessGlobalMap μ) 0 :=
    (contDiff_shilnikovWitnessGlobalMap μ).contDiffAt
  have hT₁_zero : shilnikovWitnessGlobalMap μ 0 = (1 * μ, μ) := by
    ext <;> simp [shilnikovWitnessGlobalMap_fst, shilnikovWitnessGlobalMap_snd]
  have hpos := poincareReturnPos_asymptotics (ρ := 1) (ω := 1) (lam := 2) (R := 1)
    (a₁ := 1) (μ := μ) (a := 1) (b := -1) (c := 1) (d := 1)
    hT₁ hT₁_zero (fderiv_shilnikovWitnessGlobalMap_zero μ) one_pos two_pos one_pos
  have hneg := poincareReturnNeg_asymptotics (ρ := 1) (ω := 1) (lam := 2) (R := 1)
    (a₁ := 1) (μ := μ) (a := 1) (b := -1) (c := 1) (d := 1)
    hT₁ hT₁_zero (fderiv_shilnikovWitnessGlobalMap_zero μ) one_pos two_pos one_pos
  have htop := (saddleFocusFlow_localTransit_top (ω := 1) (φ₀ := 0) (z₀ := 1 / 2)
    one_pos two_pos one_pos (by norm_num)).2.2.2.1
  have hbot := (saddleFocusFlow_localTransit_bot (ω := 1) (φ₀ := 0) (z₀ := -1 / 2)
    one_pos two_pos one_pos (by norm_num)).2.2.2.1
  refine ⟨by rw [isShilnikovSaddleFocus_iff]; norm_num, ?_, hpos, hneg, ?_, ?_, ?_, ?_⟩
  · have hdet := det_eq_polarAmp_mul_cos 1 (-1) 1 1; linarith
  · rw [cylPoint_mem_cylWall_iff]; norm_num
  · exact isPosTransverseTo_cylTopDisk two_pos one_pos htop
  · exact isNegTransverseTo_cylBotDisk two_pos one_pos hbot
  · rw [cylPoint_mem_cylWall_iff]; norm_num

end Witnesses

end PaperLib.Dynamics
