module

public import PaperLib.Dynamics.Billiard.PolygonalUnfolding
public import PaperLib.Dynamics.Surface.FlatTranslationSurface

/-!
# Homogeneous Quadratic Billiard Foliations on Complex Two-Space

Valdez's homogeneous quadratic vector field `(P^bill_λ, Q^bill_λ)` on `ℂ²` associated with
polygonal billiards of angles `(λ_1 π, λ_2 π, λ_3 π)`, its polynomial first-integral logarithmic
derivative annihilator, its real `ℝ⁴` expansion and quadratic scaling, the triangle-to-polygon
angle-coupling predicate, and maximal connected generic leaves with complex homothety scaling.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.billiardHomogP`, `PaperLib.Dynamics.billiardHomogQ`: homogeneous quadratic
  components `P^bill_λ` and `Q^bill_λ` of Valdez's billiard vector field on `ℂ²`.
* `PaperLib.Dynamics.firstIntegralLogDerivNum`: polynomial numerator of `d log F(P, Q)` for the
  first integral `F(z_1, z_2) = z_1^{λ_1} z_2^{λ_2} (z_2 - z_1)^{λ_3}`.
* `PaperLib.Dynamics.IsEuclideanTrianglePolygon`: coupling predicate identifying a
  `GeneralizedPolygon` with a Euclidean triangle of interior angles `(λ_1 π, λ_2 π, λ_3 π)`.
* `PaperLib.Dynamics.HomogBilliardFoliationLeaf`: maximal connected generic leaf of the
  homogeneous foliation in `(ℂ*)² \ {z_1 = z_2}` tangent to `(P^bill_λ, Q^bill_λ)`.
* `PaperLib.Dynamics.HomogBilliardFoliationLeaf.scaleByComplex`: homothety scaling of a maximal
  generic leaf by a nonzero complex scalar `w = r e^{iθ'}`.

## Main results

* `PaperLib.Dynamics.billiardHomogP_zero_left`, `PaperLib.Dynamics.billiardHomogP_zero_right`,
  `PaperLib.Dynamics.billiardHomogP_self`, `PaperLib.Dynamics.billiardHomogQ_zero_left`,
  `PaperLib.Dynamics.billiardHomogQ_zero_right`, `PaperLib.Dynamics.billiardHomogQ_self`,
  `PaperLib.Dynamics.firstIntegralLogDerivNum_zero`,
  `PaperLib.Dynamics.firstIntegralLogDerivNum_billiardHomog`: special-point and diagonal
  simplification lemmas for the homogeneous billiard field and logarithmic-derivative numerator.
* `PaperLib.Dynamics.billiardHomog_identities`: first-integral annihilation, `ℝ⁴` coordinate
  expansion, and `w²`-homogeneity of `(billiardHomogP, billiardHomogQ)`.
* `PaperLib.Dynamics.isEuclideanTrianglePolygon_iff`: definitional characterization of
  `IsEuclideanTrianglePolygon`.
* `PaperLib.Dynamics.HomogBilliardFoliationLeaf.scaleByComplex_surface_Carrier`,
  `PaperLib.Dynamics.HomogBilliardFoliationLeaf.scaleByComplex_surface_form`,
  `PaperLib.Dynamics.HomogBilliardFoliationLeaf.scaleByComplex_imm`: field-level API for
  complex homothety of maximal generic leaves.
* `PaperLib.Dynamics.HomogBilliardFoliationLeaf.range_imm_scaleByComplex`: image formula for the
  rescaled leaf immersion under `w = r e^{iθ'}`.

## References

* F. Valdez, "Billiards in polygons and homogeneous foliations on `ℂ²`",
  *Ergodic Theory Dynam. Systems* **29** (2009), no. 1, 255–271,
  DOI `10.1017/s0143385708000151`.
-/

public section

open scoped EuclideanGeometry Manifold Topology ContDiff
open IsManifold TauCeti.RiemannSurface Set Filter

namespace PaperLib.Dynamics
open _root_.Dynamics

/-- First component `P^bill_λ = λ_2 z_1² - (λ_2 + λ_3) z_1 z_2` of Valdez's billiard field. -/
@[expose] def billiardHomogP (_lam1 lam2 lam3 : ℝ) (z1 z2 : ℂ) : ℂ :=
  (lam2 : ℂ) * z1 ^ 2 - ((lam2 : ℂ) + (lam3 : ℂ)) * z1 * z2

/-- Second component `Q^bill_λ = λ_1 z_2² - (λ_1 + λ_3) z_1 z_2` of Valdez's billiard field. -/
@[expose] def billiardHomogQ (lam1 _lam2 lam3 : ℝ) (z1 z2 : ℂ) : ℂ :=
  (lam1 : ℂ) * z2 ^ 2 - ((lam1 : ℂ) + (lam3 : ℂ)) * z1 * z2

private def corruptedHomogP (_lam1 lam2 lam3 : ℝ) (z1 z2 : ℂ) : ℂ :=
  (lam2 : ℂ) * z1 ^ 2 + ((lam3 : ℂ) - (lam2 : ℂ)) * z1 * z2

private def corruptedHomogQ (lam1 _lam2 lam3 : ℝ) (z1 z2 : ℂ) : ℂ :=
  -(lam1 : ℂ) * z2 ^ 2 + ((lam3 : ℂ) + (lam1 : ℂ)) * z1 * z2

/-- Polynomial numerator `(z_1 z_2 (z_2 - z_1)) · d log F(P, Q)` of
`z_1^{λ_1} z_2^{λ_2} (z_2 - z_1)^{λ_3}`. -/
@[expose] def firstIntegralLogDerivNum (lam1 lam2 lam3 : ℝ) (P Q : ℂ) (z1 z2 : ℂ) : ℂ :=
  (lam1 : ℂ) * z2 * (z2 - z1) * P + (lam2 : ℂ) * z1 * (z2 - z1) * Q +
    (lam3 : ℂ) * z1 * z2 * (Q - P)

/-- Evaluation of `billiardHomogP` on the coordinate axis `z_1 = 0`. -/
@[simp]
theorem billiardHomogP_zero_left (lam1 lam2 lam3 : ℝ) (z2 : ℂ) :
    billiardHomogP lam1 lam2 lam3 0 z2 = 0 := by
  dsimp [billiardHomogP]; ring

/-- Evaluation of `billiardHomogP` on the coordinate axis `z_2 = 0`. -/
@[simp]
theorem billiardHomogP_zero_right (lam1 lam2 lam3 : ℝ) (z1 : ℂ) :
    billiardHomogP lam1 lam2 lam3 z1 0 = (lam2 : ℂ) * z1 ^ 2 := by
  dsimp [billiardHomogP]; ring

/-- Diagonal evaluation `billiardHomogP lam1 lam2 lam3 z z = -λ_3 z²`. -/
@[simp]
theorem billiardHomogP_self (lam1 lam2 lam3 : ℝ) (z : ℂ) :
    billiardHomogP lam1 lam2 lam3 z z = -(lam3 : ℂ) * z ^ 2 := by
  dsimp [billiardHomogP]; ring

/-- Evaluation of `billiardHomogQ` on the coordinate axis `z_1 = 0`. -/
@[simp]
theorem billiardHomogQ_zero_left (lam1 lam2 lam3 : ℝ) (z2 : ℂ) :
    billiardHomogQ lam1 lam2 lam3 0 z2 = (lam1 : ℂ) * z2 ^ 2 := by
  dsimp [billiardHomogQ]; ring

/-- Evaluation of `billiardHomogQ` on the coordinate axis `z_2 = 0`. -/
@[simp]
theorem billiardHomogQ_zero_right (lam1 lam2 lam3 : ℝ) (z1 : ℂ) :
    billiardHomogQ lam1 lam2 lam3 z1 0 = 0 := by
  dsimp [billiardHomogQ]; ring

/-- Diagonal evaluation `billiardHomogQ lam1 lam2 lam3 z z = -λ_3 z²`. -/
@[simp]
theorem billiardHomogQ_self (lam1 lam2 lam3 : ℝ) (z : ℂ) :
    billiardHomogQ lam1 lam2 lam3 z z = -(lam3 : ℂ) * z ^ 2 := by
  dsimp [billiardHomogQ]; ring

/-- Vanishing of `firstIntegralLogDerivNum` on the zero vector `(0, 0)`. -/
@[simp]
theorem firstIntegralLogDerivNum_zero (lam1 lam2 lam3 : ℝ) (z1 z2 : ℂ) :
    firstIntegralLogDerivNum lam1 lam2 lam3 0 0 z1 z2 = 0 := by
  dsimp [firstIntegralLogDerivNum]; ring

/-- Identical annihilation of `firstIntegralLogDerivNum` along
`(billiardHomogP, billiardHomogQ)`. -/
@[simp]
theorem firstIntegralLogDerivNum_billiardHomog (lam1 lam2 lam3 : ℝ) (z1 z2 : ℂ) :
    firstIntegralLogDerivNum lam1 lam2 lam3
      (billiardHomogP lam1 lam2 lam3 z1 z2) (billiardHomogQ lam1 lam2 lam3 z1 z2) z1 z2 = 0 := by
  dsimp [firstIntegralLogDerivNum, billiardHomogP, billiardHomogQ]; ring

/-- **First-Integral Annihilation, `ℝ⁴` Expansion, and Quadratic Scaling**:
`(billiardHomogP, billiardHomogQ)` annihilates `firstIntegralLogDerivNum`, matches the real `ℝ⁴`
expansion in coordinates `z_j = x_j + i y_j`, and scales by `w²` under
`(z_1, z_2) ↦ (w z_1, w z_2)`. -/
theorem billiardHomog_identities :
    (∀ (lam1 lam2 lam3 : ℝ) (z1 z2 : ℂ),
      firstIntegralLogDerivNum lam1 lam2 lam3
        (billiardHomogP lam1 lam2 lam3 z1 z2) (billiardHomogQ lam1 lam2 lam3 z1 z2) z1 z2 = 0) ∧
    (∀ (lam1 lam2 lam3 x1 y1 x2 y2 : ℝ),
      let z1 : ℂ := (x1 : ℂ) + (y1 : ℂ) * Complex.I
      let z2 : ℂ := (x2 : ℂ) + (y2 : ℂ) * Complex.I
      (billiardHomogP lam1 lam2 lam3 z1 z2).re =
          lam2 * (x1 ^ 2 - y1 ^ 2) - (lam2 + lam3) * (x1 * x2 - y1 * y2) ∧
        (billiardHomogP lam1 lam2 lam3 z1 z2).im =
          2 * lam2 * x1 * y1 - (lam2 + lam3) * (x1 * y2 + x2 * y1) ∧
        (billiardHomogQ lam1 lam2 lam3 z1 z2).re =
          lam1 * (x2 ^ 2 - y2 ^ 2) - (lam1 + lam3) * (x1 * x2 - y1 * y2) ∧
        (billiardHomogQ lam1 lam2 lam3 z1 z2).im =
          2 * lam1 * x2 * y2 - (lam1 + lam3) * (x1 * y2 + x2 * y1)) ∧
    (∀ (lam1 lam2 lam3 : ℝ) (w z1 z2 : ℂ),
      billiardHomogP lam1 lam2 lam3 (w * z1) (w * z2) =
          w ^ 2 * billiardHomogP lam1 lam2 lam3 z1 z2 ∧
        billiardHomogQ lam1 lam2 lam3 (w * z1) (w * z2) =
          w ^ 2 * billiardHomogQ lam1 lam2 lam3 z1 z2) :=
  ⟨firstIntegralLogDerivNum_billiardHomog,
    fun _ _ _ _ _ _ _ ↦ by
      dsimp [billiardHomogP, billiardHomogQ]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp [sq]; ring),
    fun _ _ _ _ _ _ ↦ by dsimp [billiardHomogP, billiardHomogQ]; constructor <;> ring⟩

/-- Coupling predicate identifying a `GeneralizedPolygon` `P` with a Euclidean triangle `T` of
interior vertex angles `(lam1 * π, lam2 * π, lam3 * π)`. -/
@[expose] def IsEuclideanTrianglePolygon (P : GeneralizedPolygon)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam1 lam2 lam3 : ℝ) : Prop :=
  P.carrier = convexHull ℝ (Set.range T.points) ∧
    P.sides = Set.range (fun i : Fin 3 ↦ (T.points i, T.points (i + 1))) ∧
    ∠ (T.points 1) (T.points 0) (T.points 2) = lam1 * Real.pi ∧
    ∠ (T.points 2) (T.points 1) (T.points 0) = lam2 * Real.pi ∧
    ∠ (T.points 0) (T.points 2) (T.points 1) = lam3 * Real.pi

/-- Definitional characterization of `IsEuclideanTrianglePolygon`. -/
theorem isEuclideanTrianglePolygon_iff (P : GeneralizedPolygon)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (lam1 lam2 lam3 : ℝ) :
    IsEuclideanTrianglePolygon P T lam1 lam2 lam3 ↔
      P.carrier = convexHull ℝ (Set.range T.points) ∧
        P.sides = Set.range (fun i : Fin 3 ↦ (T.points i, T.points (i + 1))) ∧
        ∠ (T.points 1) (T.points 0) (T.points 2) = lam1 * Real.pi ∧
        ∠ (T.points 2) (T.points 1) (T.points 0) = lam2 * Real.pi ∧
        ∠ (T.points 0) (T.points 2) (T.points 1) = lam3 * Real.pi :=
  Iff.rfl

/-- Maximal connected generic leaf structure for the homogeneous foliation `F_λ` tangent to
`(billiardHomogP, billiardHomogQ)` in `(ℂ*)² \ {z_1 = z_2}`. -/
structure HomogBilliardFoliationLeaf (lam1 lam2 lam3 : ℝ) where
  /-- Underlying analytic translation surface `(L, η)` parametrizing the leaf. -/
  surface : AnalyticTranslationSurface
  connected_carrier : ConnectedSpace surface.Carrier
  nonempty_carrier : Nonempty surface.Carrier
  /-- The canonical leaf `1`-form `η` (`η(V_λ) = 1`) is nowhere vanishing on the generic leaf. -/
  no_zeros : oneFormZeroSet surface.form = ∅
  /-- Holomorphic injective immersion `L → ℂ²` into the generic locus `(ℂ*)² \ {z_1 = z_2}`. -/
  imm : surface.Carrier → ℂ × ℂ
  injective_imm : Function.Injective imm
  generic_locus : ∀ p : surface.Carrier,
    (imm p).1 ≠ 0 ∧ (imm p).2 ≠ 0 ∧ (imm p).1 ≠ (imm p).2
  tangent_ode : ∀ (φ : OpenPartialHomeomorph surface.Carrier ℂ),
    isFlatChart surface.form φ →
      ∀ T ∈ φ.target,
        HasDerivAt (fun w ↦ (imm (φ.symm w)).1)
          (billiardHomogP lam1 lam2 lam3 (imm (φ.symm T)).1 (imm (φ.symm T)).2) T ∧
        HasDerivAt (fun w ↦ (imm (φ.symm w)).2)
          (billiardHomogQ lam1 lam2 lam3 (imm (φ.symm T)).1 (imm (φ.symm T)).2) T
  maximal_leaf : ∀ (U : Set ℂ), IsOpen U → IsPreconnected U →
    ∀ γ : ℂ → ℂ × ℂ,
      (∀ u ∈ U, (γ u).1 ≠ 0 ∧ (γ u).2 ≠ 0 ∧ (γ u).1 ≠ (γ u).2) →
      (∀ u ∈ U,
        HasDerivAt (fun ζ ↦ (γ ζ).1) (billiardHomogP lam1 lam2 lam3 (γ u).1 (γ u).2) u ∧
        HasDerivAt (fun ζ ↦ (γ ζ).2) (billiardHomogQ lam1 lam2 lam3 (γ u).1 (γ u).2) u) →
      (γ '' U ∩ Set.range imm).Nonempty →
      γ '' U ⊆ Set.range imm

/-- Scaling a maximal generic leaf `L` by `w = r e^{iθ'} ∈ ℂ \ {0}` produces a maximal generic
leaf `w · L` on the same Riemann surface with scaled `1`-form `w⁻¹ • η`. -/
noncomputable def HomogBilliardFoliationLeaf.scaleByComplex {lam1 lam2 lam3 : ℝ}
    (L : HomogBilliardFoliationLeaf lam1 lam2 lam3) {r θ' : ℝ} (hr : 0 < r) :
    HomogBilliardFoliationLeaf lam1 lam2 lam3 :=
  let w : ℂ := (r : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)
  have hw : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  { surface :=
      { Carrier := L.surface.Carrier, form := w⁻¹ • L.surface.form
        holomorphic := fun x ↦ (L.surface.holomorphic x).const_smul w⁻¹
        form_ne_zero := smul_ne_zero (inv_ne_zero hw) L.surface.form_ne_zero }
    connected_carrier := L.connected_carrier, nonempty_carrier := L.nonempty_carrier
    no_zeros := by
      ext x; simp only [mem_oneFormZeroSet_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have h0 : L.surface.form x = 0 :=
        (smul_eq_zero.mp (show w⁻¹ • L.surface.form x = 0 from hx)).resolve_left (inv_ne_zero hw)
      have hmem : x ∈ oneFormZeroSet L.surface.form := mem_oneFormZeroSet_iff.mpr h0
      rwa [L.no_zeros] at hmem
    imm := fun p ↦ (w * (L.imm p).1, w * (L.imm p).2)
    injective_imm := fun p q hpq ↦ L.injective_imm <| Prod.ext
      (mul_left_cancel₀ hw (congrArg Prod.fst hpq)) (mul_left_cancel₀ hw (congrArg Prod.snd hpq))
    generic_locus := fun p ↦ let ⟨h1, h2, h12⟩ := L.generic_locus p;
      ⟨mul_ne_zero hw h1, mul_ne_zero hw h2, fun heq ↦ h12 (mul_left_cancel₀ hw heq)⟩
    tangent_ode := fun φ hφ T hT ↦ by
      rw [isFlatChart_iff] at hφ; let a := (Homeomorph.mulLeft₀ w hw).toOpenPartialHomeomorph
      let ψ := φ.trans a
      have hψ_flat : isFlatChart L.surface.form ψ := by
        rw [isFlatChart_iff]
        have hψ_max : ψ ∈ maximalAtlas 𝓘(ℂ) ω L.surface.Carrier :=
          ψ.mem_maximalAtlas_of_contMDiffOn
            ((contDiff_const.mul contDiff_id).contDiffOn.contMDiffOn.comp
              ((contMDiffOn_of_mem_maximalAtlas hφ.1).mono inter_subset_left) inter_subset_right)
            ((contMDiffOn_symm_of_mem_maximalAtlas hφ.1).comp ((contDiff_const.mul
              contDiff_id).contDiffOn.contMDiffOn.mono inter_subset_left) inter_subset_right)
        refine ⟨hψ_max, fun z hz ↦ ?_⟩; have hz_t : w⁻¹ * z ∈ φ.target := by simpa [ψ, a] using hz
        have hy := φ.map_target hz_t; have htr := OneForm.coeff_eq_coeff_mul_deriv L.surface.form
          (IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) hφ.1)
          (IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) hψ_max) hy ⟨hy, trivial⟩
        have hd_val : deriv (φ ∘ ψ.symm) z = w⁻¹ := by
          have hev : (φ ∘ ψ.symm) =ᶠ[𝓝 z] fun u ↦ w⁻¹ * u := by
            filter_upwards [ψ.open_target.mem_nhds hz] with u hu
            simp [ψ, a, φ.right_inv (by simpa [ψ, a] using hu)]
          rw [hev.deriv_eq]; simp
        rw [show ψ (φ.symm (w⁻¹ * z)) = z by simp [ψ, a, φ.right_inv hz_t, mul_inv_cancel_left₀ hw],
          hd_val, φ.right_inv hz_t] at htr
        exact htr.trans (by rw [mul_comm]; simpa [Pi.smul_apply, smul_eq_mul] using hφ.2 _ hz_t)
      obtain ⟨hd1, hd2⟩ := L.tangent_ode ψ hψ_flat (w * T)
        (by simpa [ψ, a, inv_mul_cancel_left₀ hw] using hT)
      have hl : HasDerivAt (fun u : ℂ ↦ w * u) w T := by simpa using (hasDerivAt_id T).const_mul w
      have hh := billiardHomog_identities.2.2 lam1 lam2 lam3 w
        (L.imm (φ.symm T)).1 (L.imm (φ.symm T)).2
      have hsub : ∀ u, ψ.symm (w * u) = φ.symm u := fun u ↦ by simp [ψ, a, inv_mul_cancel_left₀ hw]
      exact ⟨by convert (hd1.comp T hl).const_mul w using 1; · ext; simp [hsub]
                · rw [hsub, hh.1]; ring,
        by convert (hd2.comp T hl).const_mul w using 1; · ext; simp [hsub]
           · rw [hsub, hh.2]; ring⟩
    maximal_leaf := fun U hUo hUp γ hγ_loc hγ_ode hγ_inter ↦ by
      let mulW := Homeomorph.mulLeft₀ w hw; have hwi : w⁻¹ ≠ 0 := inv_ne_zero hw
      let γ0 : ℂ → ℂ × ℂ := fun τ ↦ (w⁻¹ * (γ (w⁻¹ * τ)).1, w⁻¹ * (γ (w⁻¹ * τ)).2)
      have hue : ∀ u, w⁻¹ * mulW u = u := fun u ↦ inv_mul_cancel_left₀ hw u
      have hsub := L.maximal_leaf (mulW '' U) (mulW.isOpenMap U hUo)
        (hUp.image mulW mulW.continuous.continuousOn) γ0
        (by rintro _ ⟨u, hu, rfl⟩; obtain ⟨h1, h2, h12⟩ := hγ_loc u hu; dsimp only [γ0]; rw [hue]
            exact ⟨mul_ne_zero hwi h1, mul_ne_zero hwi h2, fun h ↦ h12 (mul_left_cancel₀ hwi h)⟩)
        (by rintro _ ⟨u, hu, rfl⟩; obtain ⟨hd1, hd2⟩ := hγ_ode (w⁻¹ * mulW u) ((hue u).symm ▸ hu)
            have hh := billiardHomog_identities.2.2 lam1 lam2 lam3
              w⁻¹ (γ (w⁻¹ * mulW u)).1 (γ (w⁻¹ * mulW u)).2
            have hl := (mul_one w⁻¹) ▸ (hasDerivAt_id (mulW u)).const_mul w⁻¹
            exact ⟨((hd1.comp _ hl).const_mul w⁻¹).congr_deriv (by dsimp [γ0]; rw [hh.1]; ring),
              ((hd2.comp _ hl).const_mul w⁻¹).congr_deriv (by dsimp [γ0]; rw [hh.2]; ring)⟩)
        (by obtain ⟨_, ⟨u0, hu0, rfl⟩, ⟨p0, hp0⟩⟩ := hγ_inter
            refine ⟨L.imm p0, ⟨mulW u0, ⟨u0, hu0, rfl⟩, ?_⟩, ⟨p0, rfl⟩⟩; dsimp only [γ0]
            rw [hue, ← hp0]; exact Prod.ext (inv_mul_cancel_left₀ hw _) (inv_mul_cancel_left₀ hw _))
      rintro _ ⟨u, hu, rfl⟩; obtain ⟨p, hp⟩ := hsub ⟨mulW u, ⟨u, hu, rfl⟩, rfl⟩
      dsimp only [γ0] at hp; rw [hue] at hp
      exact ⟨p, Prod.ext (by simp [hp, mul_inv_cancel_left₀ hw])
        (by simp [hp, mul_inv_cancel_left₀ hw])⟩ }

/-- Under complex homothety `w = r e^{iθ'} ∈ ℂ \ {0}`, the rescaled leaf `L.scaleByComplex hr`
shares the underlying Riemann surface carrier `L.surface.Carrier`. -/
theorem HomogBilliardFoliationLeaf.scaleByComplex_surface_Carrier {lam1 lam2 lam3 : ℝ}
    (L : HomogBilliardFoliationLeaf lam1 lam2 lam3) {r θ' : ℝ} (hr : 0 < r) :
    (L.scaleByComplex (θ' := θ') hr).surface.Carrier = L.surface.Carrier := by
  rfl

/-- Under complex homothety `w = r e^{iθ'} ∈ ℂ \ {0}`, the rescaled leaf `L.scaleByComplex hr`
carries the scaled holomorphic `1`-form `w⁻¹ • L.surface.form`. -/
theorem HomogBilliardFoliationLeaf.scaleByComplex_surface_form {lam1 lam2 lam3 : ℝ}
    (L : HomogBilliardFoliationLeaf lam1 lam2 lam3) {r θ' : ℝ} (hr : 0 < r) :
    let w : ℂ := (r : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)
    (L.scaleByComplex (θ' := θ') hr).surface.form ≍ w⁻¹ • L.surface.form := by
  exact HEq.rfl

/-- Under complex homothety `w = r e^{iθ'} ∈ ℂ \ {0}`, the rescaled leaf `L.scaleByComplex hr`
acts on points `p` by `(w * (L.imm p).1, w * (L.imm p).2)`. -/
theorem HomogBilliardFoliationLeaf.scaleByComplex_imm {lam1 lam2 lam3 : ℝ}
    (L : HomogBilliardFoliationLeaf lam1 lam2 lam3) {r θ' : ℝ} (hr : 0 < r) :
    let w : ℂ := (r : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)
    (L.scaleByComplex (θ' := θ') hr).imm ≍ fun p ↦ (w * (L.imm p).1, w * (L.imm p).2) := by
  exact HEq.rfl

/-- Under complex homothety `w = r e^{iθ'} ∈ ℂ \ {0}`, the rescaled generic leaf `L.scaleByComplex
hr` has image `{(w z_1, w z_2) | (z_1, z_2) ∈ range L.imm}` in `ℂ²`. -/
theorem HomogBilliardFoliationLeaf.range_imm_scaleByComplex {lam1 lam2 lam3 : ℝ}
    (L : HomogBilliardFoliationLeaf lam1 lam2 lam3) {r : ℝ} (hr : 0 < r) (θ' : ℝ) :
    let w : ℂ := (r : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)
    Set.range (L.scaleByComplex (θ' := θ') hr).imm =
      (fun z : ℂ × ℂ ↦ (w * z.1, w * z.2)) '' Set.range L.imm := by
  intro w; exact Set.range_comp (fun z : ℂ × ℂ ↦ (w * z.1, w * z.2)) L.imm

private example :
    firstIntegralLogDerivNum (1 / 3) (1 / 3) (1 / 3)
      (corruptedHomogP (1 / 3) (1 / 3) (1 / 3) 1 3)
      (corruptedHomogQ (1 / 3) (1 / 3) (1 / 3) 1 3) 1 3 ≠ 0 ∧
    billiardHomogP (1 / 3) (1 / 3) (1 / 3) 1 3 ≠ 0 ∧
    billiardHomogQ (1 / 3) (1 / 3) (1 / 3) 1 3 ≠ 0 ∧
    firstIntegralLogDerivNum (1 / 3) (1 / 3) (1 / 3) 1 0 1 3 ≠ 0 ∧
    (∃ (P : GeneralizedPolygon) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      IsSimpleEuclideanPolygon P ∧ IsEuclideanTrianglePolygon P T (1 / 2) (1 / 4) (1 / 4)) ∧
    (∃ L : HomogBilliardFoliationLeaf 1 0 (-1),
      Set.range (L.scaleByComplex (θ' := 0) one_pos).imm = Set.range L.imm) := by
  have hcorr : firstIntegralLogDerivNum (1 / 3) (1 / 3) (1 / 3)
      (corruptedHomogP (1 / 3) (1 / 3) (1 / 3) 1 3)
      (corruptedHomogQ (1 / 3) (1 / 3) (1 / 3) 1 3) 1 3 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp [firstIntegralLogDerivNum, corruptedHomogP, corruptedHomogQ] at hre
    norm_num at hre
  have hP : billiardHomogP (1 / 3) (1 / 3) (1 / 3) 1 3 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp [billiardHomogP] at hre; norm_num at hre
  have hQ : billiardHomogQ (1 / 3) (1 / 3) (1 / 3) 1 3 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp [billiardHomogQ] at hre; norm_num at hre
  have hnum : firstIntegralLogDerivNum (1 / 3) (1 / 3) (1 / 3) 1 0 1 3 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp [firstIntegralLogDerivNum] at hre; norm_num at hre
  let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let v1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v0, v1, v2]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0, Fintype.linearIndependent_iff]
    intro c hc ⟨j, hj⟩
    rw [show (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} by
      decide, Finset.sum_pair (by decide)] at hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp [pts, v0, v1, v2, vsub_eq_sub] at h0 h1
    fin_cases j <;> first | exact (hj rfl).elim | simp_all
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pts, hind⟩
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}
  have hK_eq : convexHull ℝ (Set.range T.points) = K := by
    refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
    · rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [K, T, pts, v0, v1, v2]
    · intro x hx y hy a b ha hb hab
      simp only [K, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
        add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), by nlinarith⟩
    · intro p hp
      let w : Fin 3 → ℝ := ![1 - p 0 - p 1, p 0, p 1]
      have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
      have hw_nonneg : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
        fin_cases i <;> simp [w] <;> linarith [hp.1, hp.2.1, hp.2.2]
      have hcm : Finset.univ.centerMass w T.points = p := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, Fin.sum_univ_three]
        ext i; fin_cases i <;> simp [T, pts, v0, v1, v2, w]
      rw [← hcm]
      exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ hw_nonneg i) (by linarith)
        fun i _ ↦ Set.mem_range_self i
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 _ 1
  have hK_closed : IsClosed K :=
    (isClosed_Ici.preimage hc0).inter
      ((isClosed_Ici.preimage hc1).inter (isClosed_Iic.preimage (hc0.add hc1)))
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}
  have hU_open : IsOpen U :=
    (isOpen_Ioi.preimage hc0).inter
      ((isOpen_Ioi.preimage hc1).inter (isOpen_Iio.preimage (hc0.add hc1)))
  have hK_int : interior K = U := by
    refine Set.Subset.antisymm (fun p hp ↦ ?_) (interior_maximal (fun p ⟨h0, h1, h01⟩ ↦
      ⟨h0.le, h1.le, h01.le⟩) hU_open)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hv1 : ‖v1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v1, Fin.sum_univ_two]
    have hv2 : ‖v2‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v2, Fin.sum_univ_two]
    have hm1 : p - (r / 2) • v1 ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), hv1, mul_one]; linarith
    have hm2 : p - (r / 2) • v2 ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), hv2, mul_one]; linarith
    have hp1 : p + (r / 2) • v1 ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hv1, mul_one]; linarith
    simp only [K, Set.mem_ofPred_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, v1, v2, Matrix.cons_val_zero, Matrix.cons_val_one] at hm1 hm2 hp1
    exact ⟨by linarith [hm1.1], by linarith [hm2.2.1], by linarith [hp1.2.2]⟩
  let sides : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    Set.range (fun i : Fin 3 ↦ (T.points i, T.points (i + 1)))
  have hseg0 : segment ℝ v0 v1 = {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ 1} := by
    ext p; constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v0, v1,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by norm_num, by norm_num; linarith, by norm_num; linarith⟩
    · rintro ⟨hp1, hp0, hp01⟩
      refine ⟨1 - p 0, p 0, by linarith, hp0, by ring, ?_⟩
      ext i; fin_cases i <;> simp [v0, v1, hp1]
  have hseg1 : segment ℝ v1 v2 = {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 = 1} := by
    ext p; constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v1, v2,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩
    · rintro ⟨hp0, hp1, hsum⟩
      refine ⟨p 0, p 1, hp0, hp1, hsum, ?_⟩
      ext i; fin_cases i <;> simp [v1, v2]
  have hseg2 : segment ℝ v2 v0 = {p | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := by
    ext p; constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v2, v0,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by norm_num, by norm_num; linarith, by norm_num; linarith⟩
    · rintro ⟨hp0, hp1, hp11⟩
      refine ⟨p 1, 1 - p 1, hp1, by linarith, by ring, ?_⟩
      ext i; fin_cases i <;> simp [v2, v0, hp0]
  have hfr : frontier K = ⋃ s ∈ sides, segment ℝ s.1 s.2 := by
    rw [frontier, hK_closed.closure_eq, hK_int]
    ext p; simp only [Set.mem_sdiff, K, U, Set.mem_ofPred_eq, Set.mem_iUnion, sides, Set.mem_range]
    constructor
    · rintro ⟨⟨hp0, hp1, hsum⟩, hnot⟩
      by_cases hz1 : p 1 = 0
      · exact ⟨(v0, v1), ⟨0, rfl⟩, hseg0 ▸ ⟨hz1, hp0, by linarith⟩⟩
      · by_cases hz0 : p 0 = 0
        · exact ⟨(v2, v0), ⟨2, rfl⟩, hseg2 ▸ ⟨hz0, hp1, by linarith⟩⟩
        · have hs1 : p 0 + p 1 = 1 := by
            by_contra hne
            exact hnot ⟨lt_of_le_of_ne hp0 (Ne.symm hz0), lt_of_le_of_ne hp1 (Ne.symm hz1),
              lt_of_le_of_ne hsum hne⟩
          exact ⟨(v1, v2), ⟨1, rfl⟩, hseg1 ▸ ⟨hp0, hp1, hs1⟩⟩
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      fin_cases i
      · change p ∈ segment ℝ v0 v1 at hi; rw [hseg0] at hi
        exact ⟨⟨hi.2.1, hi.1.ge, by linarith [hi.1, hi.2.2]⟩, fun ⟨_, h1, _⟩ ↦ h1.ne' hi.1⟩
      · change p ∈ segment ℝ v1 v2 at hi; rw [hseg1] at hi
        exact ⟨⟨hi.1, hi.2.1, hi.2.2.le⟩, fun ⟨_, _, hsum⟩ ↦ hsum.ne hi.2.2⟩
      · change p ∈ segment ℝ v2 v0 at hi; rw [hseg2] at hi
        exact ⟨⟨hi.1.ge, hi.2.1, by linarith [hi.1, hi.2.2]⟩, fun ⟨h0, _, _⟩ ↦ h0.ne' hi.1⟩
  have hfin : Finite sides := (Set.finite_range _).to_subtype
  let P : GeneralizedPolygon :=
    { carrier := K
      sides := sides
      isClosed := hK_closed
      sides_nondegenerate := by
        rintro _ ⟨i, rfl⟩
        exact T.independent.injective.ne (show i ≠ i + 1 by fin_cases i <;> decide)
      frontier_eq_biUnion := hfr
      locallyFinite := locallyFinite_of_finite _ }
  have hpi := Real.pi_pos
  have ha0 : ∠ (T.points 1) (T.points 0) (T.points 2) = (1 / 2) * Real.pi := by
    refine Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _,
      EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by linarith⟩ ?_
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
      show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
    simp [T, pts, v0, v1, v2, PiLp.inner_apply, Fin.sum_univ_two, vsub_eq_sub]
  have ha1 : ∠ (T.points 2) (T.points 1) (T.points 0) = (1 / 4) * Real.pi := by
    refine Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _,
      EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by linarith⟩ ?_
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
      show (1 / 4 : ℝ) * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have hn1 : ‖T.points 2 -ᵥ T.points 1‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]; simp [T, pts, v1, v2, Fin.sum_univ_two, vsub_eq_sub]; norm_num
    have hn2 : ‖T.points 0 -ᵥ T.points 1‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [T, pts, v0, v1, Fin.sum_univ_two, vsub_eq_sub]
    have hin : inner ℝ (T.points 2 -ᵥ T.points 1) (T.points 0 -ᵥ T.points 1) = 1 := by
      simp [T, pts, v0, v1, v2, PiLp.inner_apply, Fin.sum_univ_two, vsub_eq_sub]
    rw [hn1, hn2, hin, mul_one]
    field_simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sq_sqrt (by norm_num)]
  have ha2 : ∠ (T.points 0) (T.points 2) (T.points 1) = (1 / 4) * Real.pi := by
    refine Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _,
      EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by linarith⟩ ?_
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
      show (1 / 4 : ℝ) * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have hn1 : ‖T.points 0 -ᵥ T.points 2‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [T, pts, v0, v2, Fin.sum_univ_two, vsub_eq_sub]
    have hn2 : ‖T.points 1 -ᵥ T.points 2‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]; simp [T, pts, v1, v2, Fin.sum_univ_two, vsub_eq_sub]; norm_num
    have hin : inner ℝ (T.points 0 -ᵥ T.points 2) (T.points 1 -ᵥ T.points 2) = 1 := by
      simp [T, pts, v0, v1, v2, PiLp.inner_apply, Fin.sum_univ_two, vsub_eq_sub]
    rw [hn1, hn2, hin, one_mul]
    field_simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sq_sqrt (by norm_num)]
  let Cstar : TopologicalSpace.Opens ℂ := ⟨{z : ℂ | z ≠ 0}, isOpen_ne⟩
  let _ : HasGroupoid Cstar translationGroupoid := ⟨fun {e₁ e₂} he₁ he₂ ↦ by
    rw [mem_translationGroupoid_iff]; intro z hz; refine ⟨0, ?_⟩
    rcases he₁ with ⟨_, ⟨x₁, rfl⟩, rfl⟩; rcases he₂ with ⟨_, ⟨x₂, rfl⟩, rfl⟩
    filter_upwards [(OpenPartialHomeomorph.open_source _).mem_nhds hz] with w hw
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      OpenPartialHomeomorph.subtypeRestr, add_zero]
    have hri := (Cstar.openPartialHomeomorphSubtypeCoe ⟨x₁⟩).right_inv
      (by simpa [OpenPartialHomeomorph.subtypeRestr] using hw.1)
    simpa using hri⟩
  let _ : ConnectedSpace Cstar := connectedSpace_iff_univ.mpr <| by
    have hr : Set.range (fun z : ℂ ↦ (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : Cstar)) =
        Set.univ :=
      Set.eq_univ_of_forall fun u ↦ ⟨Complex.log (u : ℂ), Subtype.ext (Complex.exp_log u.2)⟩
    exact hr ▸ isConnected_range (Complex.continuous_exp.subtype_mk Complex.exp_ne_zero)
  let S : AnalyticTranslationSurface :=
    { Carrier := Cstar
      form := canonicalTranslationOneForm Cstar
      holomorphic := fun x ↦ (canonicalTranslationOneForm_holomorphicAt_and_ne_zero x).1
      form_ne_zero := fun h0 ↦
        (canonicalTranslationOneForm_holomorphicAt_and_ne_zero (⟨1, one_ne_zero⟩ : Cstar)).2
          (by rw [h0]; rfl) }
  let L : HomogBilliardFoliationLeaf 1 0 (-1) :=
    { surface := S
      connected_carrier := inferInstance
      nonempty_carrier := ⟨⟨1, one_ne_zero⟩⟩
      no_zeros := by
        ext x
        simp [mem_oneFormZeroSet_iff, S,
          (canonicalTranslationOneForm_holomorphicAt_and_ne_zero x).2]
      imm := fun t ↦ (-2 / (t : ℂ), -1 / (t : ℂ))
      injective_imm := fun a b hab ↦ Subtype.ext <| by
        have h2 := congrArg Prod.snd hab
        dsimp only at h2
        exact inv_injective (neg_inj.mp (by simpa [div_eq_mul_inv] using h2))
      generic_locus := fun t ↦
        ⟨div_ne_zero (by norm_num) t.2, div_ne_zero (by norm_num) t.2, fun h ↦ by
          have hmul := congrArg (· * (t : ℂ)) (show (-2 : ℂ) / (t : ℂ) = -1 / (t : ℂ) from h)
          rw [div_mul_cancel₀ _ t.2, div_mul_cancel₀ _ t.2] at hmul; norm_num at hmul⟩
      tangent_ode := fun φ hφ t₀ ht₀ ↦ by
        rw [isFlatChart_iff] at hφ
        let x : Cstar := φ.symm t₀
        let c : OpenPartialHomeomorph Cstar ℂ := chartAt ℂ x
        have hx_φ : x ∈ φ.source := φ.map_target ht₀
        have hx_c : x ∈ c.source := mem_chart_source ℂ x
        have hφ_1 : φ ∈ maximalAtlas 𝓘(ℂ) 1 Cstar :=
          IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) hφ.1
        have hc_1 : c ∈ maximalAtlas 𝓘(ℂ) 1 Cstar := chart_mem_maximalAtlas x
        have hc_tr : c ∈ translationGroupoid.maximalAtlas Cstar :=
          StructureGroupoid.subset_maximalAtlas translationGroupoid (chart_mem_atlas ℂ x)
        have htr := OneForm.coeff_eq_coeff_mul_deriv S.form hc_1 hφ_1 hx_c hx_φ
        have hcoeff_φ : S.form.coeff φ (φ x) = 1 := hφ.2 _ (φ.map_source hx_φ)
        have hcoeff_c : S.form.coeff c (c x) = 1 :=
          canonicalTranslationOneForm_coeff hc_tr (c.map_source hx_c)
        rw [hcoeff_φ, hcoeff_c, one_mul, φ.right_inv ht₀] at htr
        have hcφ_diff : DifferentiableAt ℂ (c ∘ φ.symm) t₀ := by
          have hcm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (c ∘ φ.symm) (φ.symm ≫ₕ c).source :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).comp
              ((contMDiffOn_symm_of_mem_maximalAtlas hφ.1).mono inter_subset_left)
              (fun w hw ↦ hw.2)
          have ht₀_src : t₀ ∈ (φ.symm ≫ₕ c).source := ⟨ht₀, hx_c⟩
          exact ((contDiffWithinAt_iff_contDiffAt
            ((φ.symm ≫ₕ c).open_source.mem_nhds ht₀_src)).mp
            (contMDiffWithinAt_iff_contDiffWithinAt.mp
              (hcm t₀ ht₀_src))).differentiableAt (by simp)
        have hval_ev : (fun w ↦ (φ.symm w : ℂ)) =ᶠ[𝓝 t₀] (c ∘ φ.symm) := by
          filter_upwards [(φ.symm ≫ₕ c).open_source.mem_nhds ⟨ht₀, hx_c⟩] with w _
          simp [c, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr]
        have hd_val : HasDerivAt (fun w ↦ (φ.symm w : ℂ)) 1 t₀ :=
          (hcφ_diff.hasDerivAt.congr_deriv htr.symm).congr_of_eventuallyEq hval_ev
        have hx0 : (x : ℂ) ≠ 0 := x.2
        have hd1 : HasDerivAt (fun w ↦ -2 / (φ.symm w : ℂ)) (2 / (x : ℂ) ^ 2) t₀ := by
          convert (hasDerivAt_const t₀ (-2 : ℂ)).div hd_val hx0 using 1
          ring
        have hd2 : HasDerivAt (fun w ↦ -1 / (φ.symm w : ℂ)) (1 / (x : ℂ) ^ 2) t₀ := by
          convert (hasDerivAt_const t₀ (-1 : ℂ)).div hd_val hx0 using 1
          ring
        refine ⟨hd1.congr_deriv ?_, hd2.congr_deriv ?_⟩ <;>
          · dsimp only [billiardHomogP, billiardHomogQ, x]; push_cast; field_simp [hx0]; ring
      maximal_leaf := fun V hVo hVp γ hloc hode ⟨_, ⟨u₀, hu₀, rfl⟩, ⟨t₀, ht₀⟩⟩ ↦ by
        have hconst : ∀ (f : ℂ → ℂ), (∀ u ∈ V, HasDerivAt f 0 u) → ∀ u ∈ V, f u = f u₀ := by
          intro f hf u hu
          let A : Set ℂ := {w ∈ V | f w = f u₀}
          let B : Set ℂ := {w ∈ V | f w ≠ f u₀}
          have hloc_c : ∀ x ∈ V, ∃ r > 0, Metric.ball x r ⊆ V ∧
              ∀ y ∈ Metric.ball x r, f y = f x := by
            intro x hx; obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hVo x hx
            refine ⟨r, hr, hsub, fun y hy ↦ (convex_ball x r).is_const_of_fderivWithin_eq_zero
              (fun z hz ↦ (hf z (hsub hz)).differentiableAt.differentiableWithinAt)
              (fun z hz ↦ ?_) hy (Metric.mem_ball_self hr)⟩
            rw [(hf z (hsub hz)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
              (Metric.isOpen_ball.uniqueDiffWithinAt hz),
              ContinuousLinearMap.toSpanSingleton_zero]
          have hAo : IsOpen A := isOpen_iff_forall_mem_open.mpr fun x ⟨hx, hfx⟩ ↦
            let ⟨r, hr, hsub, hfy⟩ := hloc_c x hx
            ⟨Metric.ball x r, fun y hy ↦ ⟨hsub hy, (hfy y hy).trans hfx⟩, Metric.isOpen_ball,
              Metric.mem_ball_self hr⟩
          have hBo : IsOpen B := isOpen_iff_forall_mem_open.mpr fun x ⟨hx, hfx⟩ ↦
            let ⟨r, hr, hsub, hfy⟩ := hloc_c x hx
            ⟨Metric.ball x r, fun y hy ↦ ⟨hsub hy, (hfy y hy).symm ▸ hfx⟩, Metric.isOpen_ball,
              Metric.mem_ball_self hr⟩
          by_contra hne
          obtain ⟨_, -, ⟨-, hwA⟩, ⟨-, hwB⟩⟩ := hVp A B hAo hBo
            (fun w hw ↦ by by_cases h : f w = f u₀ <;> [exact .inl ⟨hw, h⟩; exact .inr ⟨hw, h⟩])
            ⟨u₀, hu₀, hu₀, rfl⟩ ⟨u, hu, hu, hne⟩
          exact hwB hwA
        have hf1 : ∀ u ∈ V, (γ u).1 / (γ u).2 = 2 := by
          have hd : ∀ u ∈ V, HasDerivAt (fun ζ ↦ (γ ζ).1 / (γ ζ).2) 0 u := fun u hu ↦ by
            obtain ⟨hd1, hd2⟩ := hode u hu
            obtain ⟨_, h2, _⟩ := hloc u hu
            refine (hd1.div hd2 h2).congr_deriv ?_
            dsimp only [billiardHomogP, billiardHomogQ]; push_cast; field_simp [h2]; ring
          intro u hu
          rw [hconst _ hd u hu, ← ht₀]
          have h20 : (t₀ : ℂ) ≠ 0 := t₀.2
          field_simp [h20]
        have hf2 : ∀ u ∈ V, -(γ u).2⁻¹ - u = (t₀ : ℂ) - u₀ := by
          have hd : ∀ u ∈ V, HasDerivAt (fun ζ ↦ -(γ ζ).2⁻¹ - ζ) 0 u := fun u hu ↦ by
            obtain ⟨_, hd2⟩ := hode u hu
            obtain ⟨_, h2, _⟩ := hloc u hu
            refine ((hd2.inv h2).neg.sub (hasDerivAt_id u)).congr_deriv ?_
            dsimp only [billiardHomogQ]; push_cast; field_simp [h2]; ring
          intro u hu
          rw [hconst _ hd u hu, ← ht₀]
          have h20 : (t₀ : ℂ) ≠ 0 := t₀.2
          field_simp [h20]
        rintro _ ⟨u, hu, rfl⟩
        have h12 := hf1 u hu
        have hinv := hf2 u hu
        have h2 := (hloc u hu).2.1
        let t : ℂ := u + ((t₀ : ℂ) - u₀)
        have ht_eq : -(γ u).2⁻¹ = t := by dsimp [t]; linear_combination hinv
        have ht_ne : t ≠ 0 := by
          intro ht0
          have hprod : t * (γ u).2 = -1 := by rw [← ht_eq]; field_simp [h2]
          rw [ht0, zero_mul] at hprod; norm_num at hprod
        have hprod : (γ u).2 * t = -1 := by rw [← ht_eq]; field_simp [h2]
        have hg2 : (γ u).2 = -1 / t := (eq_div_iff ht_ne).mpr hprod
        have hg1 : (γ u).1 = 2 * (γ u).2 := (div_eq_iff h2).mp h12
        refine ⟨⟨t, ht_ne⟩, Prod.ext ?_ hg2.symm⟩
        rw [hg1, hg2]; ring }
  have hsc : Set.range (L.scaleByComplex (θ' := 0) one_pos).imm = Set.range L.imm := by
    rw [L.range_imm_scaleByComplex one_pos 0]
    simp
  exact ⟨hcorr, hP, hQ, hnum, ⟨P, T, isSimpleEuclideanPolygon_of_triangle P T hK_eq.symm rfl,
    ⟨hK_eq.symm, rfl, ha0, ha1, ha2⟩⟩, ⟨L, hsc⟩⟩

end PaperLib.Dynamics
