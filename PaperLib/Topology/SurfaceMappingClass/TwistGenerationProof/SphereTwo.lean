module

public import PaperLib.Topology.SurfaceMappingClass.BaseCases

import PaperLib.AlgebraicTopology.Sphere.Degree
import PaperLib.Topology.Homeomorph.Gluing
import PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
import PaperLib.Topology.SurfaceMappingClass.AnnulusTheorem
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Topology.Homotopy.AmbientIsotopyConj
import TauCeti.Topology.Homotopy.Isotopy.Alexander

/-!
# Alexander's Theorem and Genus-0 Dehn Twist Generation for the Two-Sphere $S^2$

Pure-proof under standard Lean axioms of Alexander's theorem $\mathrm{Mod}^+(S^2) = 1$ and the
genus-$0$ base case of
the Dehn–Lickorish finite twist generation theorem on the unit two-sphere
$S^2 = \mathrm{Metric.sphere}(0 : \mathbb{R}^3, 1)$:

1. **Transitivity of $\mathrm{SO}(3)$ ambient isotopies**: two coordinate-plane rotations in
   $\mathbb{R}^3$ move any point of $S^2$ to any other point, transporting along stereographic
   compactification `onePointEquivSphereOfFinrankEq : OnePoint ℂ ≃ₜ S²` to isotopies of
   `OnePoint ℂ` moving any point to `∞`.
2. **Reduction on `OnePoint ℂ`**: translating `g 0` to `0` by an ambient isotopy fixing `∞`,
   straightening `g '' sphere 0 1` back onto `sphere 0 1` via
   `TopologicalSpace.exists_ambientIsotopy_complex_sphere_eq_of_subset_openAnnulus` extended by
   the identity near `∞`, and straightening the induced circle homeomorphism along a radial collar
   in `1/2 ≤ ‖z‖ ≤ 2` reduces any homeomorphism of `OnePoint ℂ` (up to `Complex.conj`) to one
   fixing `0`, `∞`, and `sphere 0 1` pointwise.
3. **Two-hemisphere Alexander trick**: applying `Homeomorph.alexanderIsotopyClosedBall` on both
   closed hemispheres `{z | ‖z‖ ≤ 1}` and `{z | 1 ≤ ‖z‖} ∪ {∞}` (identified with `closedBall 0 1`
   via `z ↦ z⁻¹`) and gluing across `I × sphere 0 1` proves every `g : OnePoint ℂ ≃ₜ OnePoint ℂ`
   satisfies `g ∈ isotopyIdentitySubgroup` or `onePointConj * g ∈ isotopyIdentitySubgroup`.
4. **Oriented mapping class group triviality**: since `sphereTwoAntipodalHomeomorph` has
   homological degree `-1` with respect to any orientation of $S^2$, every orientation-preserving
   mapping class on $S^2$ is trivial (`orientedMappingClassSubgroup_sphere_two_eq_bot`), yielding
   `lickorish_dehnTwist_generation_sphere_two` with `F = ∅`.

## Main declarations

- `TauCeti.HomologicalOrientation.orientedMappingClassSubgroup_sphere_two_eq_bot`
- `TauCeti.HomologicalOrientation.lickorish_dehnTwist_generation_sphere_two`
-/

public section

noncomputable section

open Filter Metric Real Set Topology
open scoped OnePoint unitInterval

namespace TauCeti.HomologicalOrientation

private abbrev SphereTwo : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def mkAmbientIsotopy {X : Type*} [TopologicalSpace X] (F G : I × X → X)
    (hF : Continuous F) (hG : Continuous G)
    (hGF : ∀ t x, G (t, F (t, x)) = x) (hFG : ∀ t x, F (t, G (t, x)) = x)
    (h0 : ∀ x, F (0, x) = x) : TauCeti.AmbientIsotopy X where
  toFun := F; continuous_toFun := hF; map_zero_left' := h0
  isHomeomorph_total' :=
    ({ toFun := fun p : I × X ↦ (p.1, F p), invFun := fun p : I × X ↦ (p.1, G p)
       left_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl (hGF t x)
       right_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl (hFG t x)
       continuous_toFun := continuous_fst.prodMk hF
       continuous_invFun := continuous_fst.prodMk hG } : (I × X) ≃ₜ (I × X)).isHomeomorph

/-! ### 1. Coordinate-Plane Rotation Isotopies on $S^2$ -/

section SphereRotations

private def rot12Vec (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v 0, cos θ * v 1 - sin θ * v 2, sin θ * v 1 + cos θ * v 2]

private def swap02Vec (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v 2, v 1, v 0]

private lemma norm_sq_euclideanFin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_rot12Vec (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ‖rot12Vec θ v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_euclideanFin3, norm_sq_euclideanFin3]; have hcs := Real.cos_sq_add_sin_sq θ
  simp only [rot12Vec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

private lemma norm_swap02Vec (v : EuclideanSpace ℝ (Fin 3)) : ‖swap02Vec v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_euclideanFin3, norm_sq_euclideanFin3]
  simp only [swap02Vec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma rot12Vec_neg_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rot12Vec (-θ) (rot12Vec θ v) = v := by
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i; fin_cases i
  · simp [rot12Vec]
  · suffices cos θ * (cos θ * v 1 - sin θ * v 2) + sin θ * (sin θ * v 1 + cos θ * v 2) = v 1 by
      simpa [rot12Vec, Real.cos_neg, Real.sin_neg] using this
    calc cos θ * (cos θ * v 1 - sin θ * v 2) + sin θ * (sin θ * v 1 + cos θ * v 2)
        = (cos θ ^ 2 + sin θ ^ 2) * v 1 := by ring
      _ = v 1 := by rw [hcs, one_mul]
  · suffices -(sin θ * (cos θ * v 1 - sin θ * v 2)) + cos θ * (sin θ * v 1 + cos θ * v 2) = v 2 by
      simpa [rot12Vec, Real.cos_neg, Real.sin_neg] using this
    calc -(sin θ * (cos θ * v 1 - sin θ * v 2)) + cos θ * (sin θ * v 1 + cos θ * v 2)
        = (cos θ ^ 2 + sin θ ^ 2) * v 2 := by ring
      _ = v 2 := by rw [hcs, one_mul]

private lemma continuous_rot12Vec :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rot12Vec p.1 p.2) := by
  have hev (j : Fin 3) : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa [rot12Vec] using hev 0
  · exact ((Real.continuous_cos.comp continuous_fst).mul (hev 1)).sub
      ((Real.continuous_sin.comp continuous_fst).mul (hev 2))
  · exact ((Real.continuous_sin.comp continuous_fst).mul (hev 1)).add
      ((Real.continuous_cos.comp continuous_fst).mul (hev 2))

private def swap02Sphere : SphereTwo ≃ₜ SphereTwo :=
  have hcont : Continuous swap02Vec :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i <;> simpa [swap02Vec] using PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _)
  { toFun := fun x ↦ ⟨swap02Vec x.1, by
      rw [mem_sphere_zero_iff_norm, norm_swap02Vec]; exact mem_sphere_zero_iff_norm.mp x.2⟩
    invFun := fun x ↦ ⟨swap02Vec x.1, by
      rw [mem_sphere_zero_iff_norm, norm_swap02Vec]; exact mem_sphere_zero_iff_norm.mp x.2⟩
    left_inv := fun x ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
    right_inv := fun x ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
    continuous_toFun := (hcont.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (hcont.comp continuous_subtype_val).subtype_mk _ }

private def rot12Sphere (θ : ℝ) (x : SphereTwo) : SphereTwo :=
  ⟨rot12Vec θ x.1, by
    rw [mem_sphere_zero_iff_norm, norm_rot12Vec]; exact mem_sphere_zero_iff_norm.mp x.2⟩

private def rot12Isotopy (θ : ℝ) : TauCeti.AmbientIsotopy SphereTwo :=
  mkAmbientIsotopy (fun p ↦ rot12Sphere ((p.1 : ℝ) * θ) p.2)
    (fun p ↦ rot12Sphere (-((p.1 : ℝ) * θ)) p.2)
    ((continuous_rot12Vec.comp (((continuous_subtype_val.comp continuous_fst).mul
      continuous_const).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
    ((continuous_rot12Vec.comp ((((continuous_subtype_val.comp continuous_fst).mul
      continuous_const).neg).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
    (fun t x ↦ Subtype.ext (rot12Vec_neg_apply ((t : ℝ) * θ) x.1))
    (fun t x ↦ Subtype.ext <| by
      change rot12Vec ((t : ℝ) * θ) (rot12Vec (-((t : ℝ) * θ)) x.1) = x.1
      simpa only [neg_neg] using rot12Vec_neg_apply (-((t : ℝ) * θ)) x.1)
    (fun x ↦ Subtype.ext (by ext i; fin_cases i <;> simp [rot12Sphere, rot12Vec]))

private lemma rot12Isotopy_final (θ : ℝ) (x : SphereTwo) :
    (rot12Isotopy θ).finalHomeomorph x = rot12Sphere θ x := by
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  apply Subtype.ext; change rot12Vec (((1 : I) : ℝ) * θ) x.1 = rot12Vec θ x.1; simp

private lemma rot_arg_cancel (a b : ℝ) :
    let z : ℂ := ⟨a, b⟩
    cos (-z.arg) * a - sin (-z.arg) * b = ‖z‖ ∧ sin (-z.arg) * a + cos (-z.arg) * b = 0 := by
  intro z
  have hz : (‖z‖ : ℂ) = z * Complex.exp (↑(-z.arg) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    calc (‖z‖ : ℂ) = (‖z‖ : ℂ) * (Complex.exp (↑z.arg * Complex.I) *
            Complex.exp (-(↑z.arg * Complex.I))) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = z * Complex.exp (↑(-z.arg) * Complex.I) := by
          rw [← mul_assoc, h1, Complex.ofReal_neg, neg_mul]
  have hre := congrArg Complex.re hz; have him := congrArg Complex.im hz
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
  exact ⟨by linarith, by linarith⟩

private def sphereE0 : SphereTwo :=
  ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_euclideanFin3]; norm_num)⟩

private lemma exists_ambientIsotopy_sphere_to_e0 (p : SphereTwo) :
    ∃ Φ : TauCeti.AmbientIsotopy SphereTwo, Φ.finalHomeomorph p = sphereE0 := by
  let θ₁ : ℝ := -(⟨p.1 1, p.1 2⟩ : ℂ).arg
  let w : SphereTwo := rot12Sphere θ₁ p
  have hw2 : w.1 2 = 0 := (rot_arg_cancel (p.1 1) (p.1 2)).2
  let θ₂ : ℝ := -(⟨w.1 0, w.1 1⟩ : ℂ).arg
  let Φ₂ : TauCeti.AmbientIsotopy SphereTwo := (rot12Isotopy (-θ₂)).transport swap02Sphere
  refine ⟨(rot12Isotopy θ₁).trans Φ₂, Subtype.ext ?_⟩
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply, rot12Isotopy_final]
  set u : SphereTwo := Φ₂.finalHomeomorph w
  have hu_eq : u.1 = swap02Vec (rot12Vec (-θ₂) (swap02Vec w.1)) := by
    have htr : Φ₂.finalHomeomorph w =
        swap02Sphere ((rot12Isotopy (-θ₂)).finalHomeomorph (swap02Sphere.symm w)) := by
      simp [Φ₂, TauCeti.AmbientIsotopy.finalHomeomorph_transport]
    rw [show u = Φ₂.finalHomeomorph w from rfl, htr, rot12Isotopy_final]; rfl
  have hu0_eq : u.1 0 = cos θ₂ * w.1 0 - sin θ₂ * w.1 1 := by
    rw [hu_eq]; simp [swap02Vec, rot12Vec, Real.cos_neg, Real.sin_neg]; ring
  have hu1_eq : u.1 1 = sin θ₂ * w.1 0 + cos θ₂ * w.1 1 := by
    rw [hu_eq]; simp [swap02Vec, rot12Vec, Real.cos_neg, Real.sin_neg]; ring
  have hu2 : u.1 2 = 0 := by rw [hu_eq]; exact hw2
  have hu0_nonneg : 0 ≤ u.1 0 := by
    rw [hu0_eq, (rot_arg_cancel (w.1 0) (w.1 1)).1]; exact norm_nonneg _
  have hu1 : u.1 1 = 0 := hu1_eq.trans (rot_arg_cancel (w.1 0) (w.1 1)).2
  have hu0 : u.1 0 = 1 := by
    have hsq : (u.1 0) ^ 2 = 1 := by
      have h := norm_sq_euclideanFin3 u.1
      rw [mem_sphere_zero_iff_norm.mp u.2, one_pow, hu1, hu2] at h; linarith
    nlinarith
  ext i; fin_cases i <;> assumption

private def onePointComplexEquivSphereTwo : OnePoint ℂ ≃ₜ SphereTwo :=
  onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp [Complex.finrank_real_complex])

private lemma exists_ambientIsotopy_onePoint_apply_eq (p q : OnePoint ℂ) :
    ∃ Φ : TauCeti.AmbientIsotopy (OnePoint ℂ), Φ.finalHomeomorph p = q := by
  obtain ⟨Φ₁, hΦ₁⟩ := exists_ambientIsotopy_sphere_to_e0 (onePointComplexEquivSphereTwo p)
  obtain ⟨Φ₂, hΦ₂⟩ := exists_ambientIsotopy_sphere_to_e0 (onePointComplexEquivSphereTwo q)
  refine ⟨(Φ₁.trans Φ₂.symm).transport onePointComplexEquivSphereTwo.symm, ?_⟩
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_transport,
    TauCeti.AmbientIsotopy.finalHomeomorph_trans, TauCeti.AmbientIsotopy.finalHomeomorph_symm]
  simp only [Homeomorph.trans_apply, Homeomorph.symm_symm, hΦ₁, ← hΦ₂,
    Homeomorph.symm_apply_apply]

end SphereRotations

/-! ### 2. Extending Translations and Compactly Supported Isotopies to `OnePoint ℂ` -/

section OnePointExtensions

private lemma continuousAt_onePoint_coe_prod {f : I × OnePoint ℂ → OnePoint ℂ}
    {g : I × ℂ → OnePoint ℂ} (hg : Continuous g)
    (hfg : ∀ (t : I) (z : ℂ), f (t, (z : OnePoint ℂ)) = g (t, z)) (t₀ : I) (z₀ : ℂ) :
    ContinuousAt f (t₀, (z₀ : OnePoint ℂ)) := by
  refine ((IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
    (x := (t₀, z₀))).mp ?_
  rw [show f ∘ Prod.map (id : I → I) ((↑) : ℂ → OnePoint ℂ) = g from funext fun ⟨t, z⟩ ↦ hfg t z]
  exact hg.continuousAt

private def onePointTranslateFun (w : ℂ) (p : I × OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.elim p.2 ∞ fun z ↦ ((z + (p.1 : ℝ) • w : ℂ) : OnePoint ℂ)

private lemma continuous_onePointTranslateFun (w : ℂ) : Continuous (onePointTranslateFun w) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  induction x₀ using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, show onePointTranslateFun w (t₀, ∞) = ∞ from rfl]
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr fun K ⟨_, hKc⟩ ↦ ?_
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let K' : Set ℂ := closedBall (0 : ℂ) (max R 0 + ‖w‖ + 1)
    have hK'_nhds : ((↑) : ℂ → OnePoint ℂ) '' K'ᶜ ∪ {∞} ∈ 𝓝 (∞ : OnePoint ℂ) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    refine Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem hK'_nhds) ?_
    rintro ⟨t, x⟩ ⟨_, hx⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      left
      have hzK' : z ∉ K' := by
        rcases hx with ⟨z', hz', heq⟩ | hinf
        · rwa [OnePoint.coe_injective heq] at hz'
        · exact absurd hinf (OnePoint.coe_ne_infty z)
      have hz_gt : max R 0 + ‖w‖ + 1 < ‖z‖ := by
        simpa [K', Metric.mem_closedBall, dist_zero_right] using hzK'
      refine ⟨z + (t : ℝ) • w, fun hmem ↦ ?_, rfl⟩
      have hle : ‖z + (t : ℝ) • w‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have htri : ‖z‖ ≤ ‖z + (t : ℝ) • w‖ + ‖(t : ℝ) • w‖ := by
        simpa using norm_sub_le (z + (t : ℝ) • w) ((t : ℝ) • w)
      have htw : ‖(t : ℝ) • w‖ ≤ ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg t.2.1]; exact mul_le_of_le_one_left (norm_nonneg w) t.2.2
      linarith [le_max_left R 0]
  | coe z₀ =>
    exact continuousAt_onePoint_coe_prod (OnePoint.continuous_coe.comp (continuous_snd.add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const))) (fun _ _ ↦ rfl) t₀ z₀

private def onePointTranslateIsotopy (w : ℂ) : TauCeti.AmbientIsotopy (OnePoint ℂ) :=
  mkAmbientIsotopy (onePointTranslateFun w) (onePointTranslateFun (-w))
    (continuous_onePointTranslateFun w) (continuous_onePointTranslateFun (-w))
    (fun t x ↦ by induction x using OnePoint.rec with
      | infty => rfl
      | coe z => change ((z + (t : ℝ) • w + (t : ℝ) • (-w) : ℂ) : OnePoint ℂ) = _; simp [smul_neg])
    (fun t x ↦ by induction x using OnePoint.rec with
      | infty => rfl
      | coe z => change ((z + (t : ℝ) • (-w) + (t : ℝ) • w : ℂ) : OnePoint ℂ) = _; simp [smul_neg])
    (fun x ↦ by induction x using OnePoint.rec with
      | infty => rfl
      | coe z => change ((z + ((0 : I) : ℝ) • w : ℂ) : OnePoint ℂ) = _; simp)

private def extendIsotopyFun (H : TauCeti.AmbientIsotopy ℂ) (p : I × OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.elim p.2 ∞ fun z ↦ (H.toContinuousMap (p.1, z) : OnePoint ℂ)

private lemma continuous_extendIsotopyFun (H : TauCeti.AmbientIsotopy ℂ) (R : ℝ)
    (hH : ∀ (t : I) (z : ℂ), R ≤ ‖z‖ → H.toContinuousMap (t, z) = z) :
    Continuous (extendIsotopyFun H) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  induction x₀ using OnePoint.rec with
  | infty =>
    refine continuous_snd.continuousAt.congr ?_
    filter_upwards [prod_mem_nhds Filter.univ_mem
      (OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall 0 R⟩)]
      with ⟨t, x⟩ ⟨_, hx⟩
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hzR : R < ‖z‖ := by
        rcases hx with ⟨z', hz', heq⟩ | hinf
        · rw [OnePoint.coe_injective heq] at hz'
          simpa [Metric.mem_closedBall, dist_zero_right] using hz'
        · exact absurd hinf (OnePoint.coe_ne_infty z)
      exact (congrArg ((↑) : ℂ → OnePoint ℂ) (hH t z hzR.le)).symm
  | coe z₀ =>
    exact continuousAt_onePoint_coe_prod (OnePoint.continuous_coe.comp H.continuous)
      (fun _ _ ↦ rfl) t₀ z₀

private def extendAmbientIsotopyToOnePoint (H : TauCeti.AmbientIsotopy ℂ) (R : ℝ)
    (hH : ∀ (t : I) (z : ℂ), R ≤ ‖z‖ → H.toContinuousMap (t, z) = z) :
    TauCeti.AmbientIsotopy (OnePoint ℂ) := by
  have hHsymm : ∀ (t : I) (z : ℂ), R ≤ ‖z‖ → H.symm.toContinuousMap (t, z) = z := fun t z hz ↦ by
    have h1 := congrArg (fun u ↦ H.symm.toContinuousMap (t, u)) (hH t z hz)
    rw [H.symm_apply_apply_slice] at h1; exact h1.symm
  exact mkAmbientIsotopy (extendIsotopyFun H) (extendIsotopyFun H.symm)
    (continuous_extendIsotopyFun H R hH) (continuous_extendIsotopyFun H.symm R hHsymm)
    (fun t x ↦ by induction x using OnePoint.rec <;>
      [rfl; exact congrArg ((↑) : ℂ → OnePoint ℂ) (H.symm_apply_apply_slice t _)])
    (fun t x ↦ by induction x using OnePoint.rec <;>
      [rfl; exact congrArg ((↑) : ℂ → OnePoint ℂ) (H.apply_symm_apply_slice t _)])
    (fun x ↦ by induction x using OnePoint.rec <;>
      [rfl; exact congrArg ((↑) : ℂ → OnePoint ℂ) (H.map_zero_left _)])

private lemma extendAmbientIsotopyToOnePoint_final_coe (H : TauCeti.AmbientIsotopy ℂ) (R : ℝ)
    (hH : ∀ (t : I) (z : ℂ), R ≤ ‖z‖ → H.toContinuousMap (t, z) = z) (z : ℂ) :
    (extendAmbientIsotopyToOnePoint H R hH).finalHomeomorph (z : OnePoint ℂ) =
      (H.finalHomeomorph z : OnePoint ℂ) := by
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
    TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]; rfl

private def collarBump (r : ℝ) : I :=
  ⟨max 0 (min (2 * r - 1) (2 - r)), le_max_left _ _,
    max_le zero_le_one (by
      rcases le_total r 1 with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith))⟩

private lemma continuous_collarBump : Continuous collarBump :=
  (continuous_const.max (((continuous_const.mul continuous_id).sub continuous_const).min
    (continuous_const.sub continuous_id))).subtype_mk _

private lemma collarBump_eq_zero_of_outside {r : ℝ} (hr : r ≤ 1 / 2 ∨ 2 ≤ r) :
    collarBump r = 0 := Subtype.ext <| by
  dsimp only [collarBump]
  rcases hr with h | h
  · exact max_eq_left ((min_le_left _ _).trans (by linarith))
  · exact max_eq_left ((min_le_right _ _).trans (by linarith))

private def unitCircleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

private def mulI (a b : I) : I :=
  ⟨(a : ℝ) * (b : ℝ), mul_nonneg a.2.1 b.2.1,
    (mul_le_mul_of_nonneg_right a.2.2 b.2.1).trans (by simpa using b.2.2)⟩

private def collarCircleFun (Φ : TauCeti.AmbientIsotopy Circle) (p : I × ℂ) : ℂ :=
  if hz : p.2 = 0 then 0
  else ‖p.2‖ • (Φ.toContinuousMap (mulI p.1 (collarBump ‖p.2‖), unitCircleOfNeZero p.2 hz) : ℂ)

private lemma norm_collarCircleFun (Φ : TauCeti.AmbientIsotopy Circle) (p : I × ℂ) :
    ‖collarCircleFun Φ p‖ = ‖p.2‖ := by
  dsimp only [collarCircleFun]; split_ifs with hz
  · simp [hz]
  · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), Circle.norm_coe, mul_one]

private lemma collarCircleFun_eq_self_of_outside (Φ : TauCeti.AmbientIsotopy Circle) (t : I)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2 ∨ 2 ≤ ‖z‖) : collarCircleFun Φ (t, z) = z := by
  dsimp only [collarCircleFun]; split_ifs with hz0
  · exact hz0.symm
  · rw [show mulI t (collarBump ‖z‖) = 0 from Subtype.ext (by
      simp [mulI, collarBump_eq_zero_of_outside hz]), Φ.map_zero_left]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz0) z

private lemma collarCircleFun_comp_apply (Φ Ψ : TauCeti.AmbientIsotopy Circle)
    (hinv : ∀ (s : I) (u : Circle), Ψ.toContinuousMap (s, Φ.toContinuousMap (s, u)) = u)
    (t : I) (z : ℂ) : collarCircleFun Ψ (t, collarCircleFun Φ (t, z)) = z := by
  by_cases hz0 : z = 0
  · subst hz0; simp [collarCircleFun]
  · have hnorm : ‖collarCircleFun Φ (t, z)‖ = ‖z‖ := norm_collarCircleFun Φ (t, z)
    have hne : collarCircleFun Φ (t, z) ≠ 0 :=
      norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr hz0)
    have hnorm_pos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    set w := collarCircleFun Φ (t, z)
    set u := unitCircleOfNeZero z hz0; set s := mulI t (collarBump ‖z‖)
    have hw : w = ‖z‖ • (Φ.toContinuousMap (s, u) : ℂ) := by simp [w, collarCircleFun, hz0, u, s]
    have hu' : unitCircleOfNeZero w hne = Φ.toContinuousMap (s, u) :=
      Subtype.ext (by change ‖w‖⁻¹ • w = _; rw [hnorm, hw, inv_smul_smul₀ hnorm_pos])
    rw [show collarCircleFun Ψ (t, w) =
        ‖w‖ • (Ψ.toContinuousMap (mulI t (collarBump ‖w‖), unitCircleOfNeZero w hne) : ℂ) by
      unfold collarCircleFun; exact dite_eq_right hne, hnorm, hu', hinv s u]
    exact smul_inv_smul₀ hnorm_pos z

private lemma continuous_collarCircleFun (Φ : TauCeti.AmbientIsotopy Circle) :
    Continuous (collarCircleFun Φ) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, z₀⟩
  by_cases hz0 : z₀ = 0
  · subst hz0; refine continuous_snd.continuousAt.congr ?_
    filter_upwards [prod_mem_nhds Filter.univ_mem (isOpen_ball.mem_nhds
      (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))] with ⟨t, z⟩ ⟨_, hz⟩
    exact (collarCircleFun_eq_self_of_outside Φ t (Or.inl (mem_ball_zero_iff.mp hz).le)).symm
  · have hne_open : IsOpen ((univ : Set I) ×ˢ ({0}ᶜ : Set ℂ)) :=
      isOpen_univ.prod isClosed_singleton.isOpen_compl
    have hs_cont : Continuous (fun p : I × ℂ ↦ mulI p.1 (collarBump ‖p.2‖)) :=
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
        (continuous_collarBump.comp (continuous_norm.comp continuous_snd)))).subtype_mk _
    have hu_at : ContinuousAt (fun p : I × ℂ ↦
        if h : p.2 = 0 then (1 : Circle) else unitCircleOfNeZero p.2 h) (t₀, z₀) := by
      let f : I × ℂ → sphere (0 : ℂ) 1 := fun p ↦ ⟨if p.2 = 0 then 1 else ‖p.2‖⁻¹ • p.2, by
        split_ifs with h <;> [simp; exact mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])]⟩
      have hSph : ContinuousAt f (t₀, z₀) := by
        rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        have hnz : ‖((fun a : ℂ ↦ a) ∘ Prod.snd) (t₀, z₀)‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        refine (((continuous_norm.comp continuous_snd).continuousAt.inv₀ hnz).smul
            continuous_snd.continuousAt).congr ?_
        filter_upwards [hne_open.mem_nhds ⟨trivial, hz0⟩] with ⟨t, z⟩ ⟨_, hz⟩
        have hz' : z ≠ 0 := hz
        change ‖z‖⁻¹ • z = (f (t, z) : ℂ)
        dsimp only [f]; rw [ite_eq_right fun h ↦ absurd h hz']
      refine (Circle.homeomorphSphere.symm.continuous.continuousAt.comp hSph).congr ?_
      filter_upwards [hne_open.mem_nhds ⟨trivial, hz0⟩] with ⟨t, z⟩ ⟨_, hz⟩
      have hz' : z ≠ 0 := hz
      apply Circle.ext; rw [Function.comp_apply, Circle.coe_homeomorphSphere_symm_apply]
      dsimp only [f]
      rw [ite_eq_right fun h ↦ absurd h hz', dite_eq_right fun h ↦ absurd h hz']; rfl
    refine ((continuous_norm.comp continuous_snd).continuousAt.smul
      (continuous_subtype_val.continuousAt.comp
        (Φ.continuous.continuousAt.comp (hs_cont.continuousAt.prodMk hu_at)))).congr ?_
    filter_upwards [hne_open.mem_nhds ⟨trivial, hz0⟩] with ⟨t, z⟩ ⟨_, hz⟩
    change ‖z‖ • (Φ.toContinuousMap (mulI t (collarBump ‖z‖),
      if h : z = 0 then (1 : Circle) else unitCircleOfNeZero z h) : ℂ) = collarCircleFun Φ (t, z)
    unfold collarCircleFun; split_ifs with h
    · exact absurd h hz
    · rfl

private def collarCircleIsotopy (Φ : TauCeti.AmbientIsotopy Circle) : TauCeti.AmbientIsotopy ℂ :=
  mkAmbientIsotopy (collarCircleFun Φ) (collarCircleFun Φ.symm)
    (continuous_collarCircleFun Φ) (continuous_collarCircleFun Φ.symm)
    (collarCircleFun_comp_apply Φ Φ.symm Φ.symm_apply_apply_slice)
    (collarCircleFun_comp_apply Φ.symm Φ Φ.apply_symm_apply_slice)
    (fun z ↦ by
      dsimp only [collarCircleFun]; split_ifs with hz
      · exact hz.symm
      · rw [show mulI 0 (collarBump ‖z‖) = 0 from Subtype.ext (by simp [mulI]), Φ.map_zero_left]
        exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z)

end OnePointExtensions

/-! ### 3. Two-Hemisphere Alexander Trick on `OnePoint ℂ` -/

section TwoHemisphereAlexander

private def onePointDiskIn : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' closedBall 0 1

private def onePointDiskOut : Set (OnePoint ℂ) :=
  insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 1 ≤ ‖z‖})

private lemma isClosed_onePointDiskIn : IsClosed onePointDiskIn :=
  ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed

private lemma onePointDiskOut_eq_compl_ball :
    onePointDiskOut = (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)ᶜ := by
  ext x; induction x using OnePoint.rec <;> simp [onePointDiskOut, not_lt]

private lemma isClosed_onePointDiskOut : IsClosed onePointDiskOut :=
  onePointDiskOut_eq_compl_ball ▸ (OnePoint.isOpen_image_coe.mpr isOpen_ball).isClosed_compl

private lemma onePointDiskIn_union_out : onePointDiskIn ∪ onePointDiskOut = univ := by
  ext x; induction x using OnePoint.rec <;>
    [simp [onePointDiskOut]; simpa [onePointDiskIn, onePointDiskOut] using le_total ‖_‖ 1]

private lemma onePointDiskIn_inter_out :
    onePointDiskIn ∩ onePointDiskOut = ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 := by
  ext x; induction x using OnePoint.rec <;>
    [simp [onePointDiskIn]; simpa [onePointDiskIn, onePointDiskOut] using
      ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩]

private def diskInHomeo : closedBall (0 : ℂ) 1 ≃ₜ onePointDiskIn :=
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := fun z ↦ ⟨(z.1 : OnePoint ℂ), mem_image_of_mem _ z.2⟩
        invFun := fun x ↦ ⟨x.2.choose, x.2.choose_spec.1⟩
        left_inv := fun z ↦
          Subtype.ext (OnePoint.coe_injective (mem_image_of_mem _ z.2).choose_spec.2)
        right_inv := fun x ↦ Subtype.ext x.2.choose_spec.2 })
    ((OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _)

private def diskOutFun (z : closedBall (0 : ℂ) 1) : onePointDiskOut :=
  if hz : z.1 = 0 then ⟨∞, mem_insert _ _⟩
  else ⟨((z.1⁻¹ : ℂ) : OnePoint ℂ), Or.inr ⟨z.1⁻¹, by
    rw [mem_ofPred_eq, norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr hz)).mpr (mem_closedBall_zero_iff.mp z.2), rfl⟩⟩

private def diskOutHomeo : closedBall (0 : ℂ) 1 ≃ₜ onePointDiskOut := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let invF : onePointDiskOut → closedBall (0 : ℂ) 1 := fun ⟨x, hx⟩ ↦
    match x, hx with
    | ∞, _ => ⟨0, mem_closedBall_self zero_le_one⟩
    | (w : ℂ), hx => ⟨w⁻¹, by
        have hw : 1 ≤ ‖w‖ := by simpa [onePointDiskOut] using hx
        rw [mem_closedBall_zero_iff, norm_inv]; exact inv_le_one_of_one_le₀ hw⟩
  let eqv : closedBall (0 : ℂ) 1 ≃ onePointDiskOut :=
    { toFun := diskOutFun, invFun := invF
      left_inv := fun z ↦ by
        dsimp only [diskOutFun]; split_ifs with hz
        · exact Subtype.ext hz.symm
        · exact Subtype.ext (inv_inv z.1)
      right_inv := fun ⟨x, hx⟩ ↦ by
        induction x using OnePoint.rec with
        | infty => simp [invF, diskOutFun]
        | coe w =>
          have hw : 1 ≤ ‖w‖ := by simpa [onePointDiskOut] using hx
          have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
          dsimp only [invF, diskOutFun]; rw [dite_eq_right (inv_ne_zero hw0)]
          exact Subtype.ext (congrArg ((↑) : ℂ → OnePoint ℂ) (inv_inv w)) }
  refine Continuous.homeoOfEquivCompactToT2 (f := eqv) ?_
  rw [continuous_iff_continuousAt]; intro z₀
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  by_cases hz0 : z₀.1 = 0
  · change Tendsto (fun z : closedBall (0 : ℂ) 1 ↦ (eqv z : OnePoint ℂ))
      (𝓝 z₀) (𝓝 (eqv z₀ : OnePoint ℂ))
    rw [show (eqv z₀ : OnePoint ℂ) = ∞ by simp [eqv, diskOutFun, hz0]]
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr fun K ⟨_, hKc⟩ ↦ ?_
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let δ : ℝ := (max R 0 + 1)⁻¹
    have hδ : 0 < δ := inv_pos.mpr (by linarith [le_max_right R 0])
    refine Filter.mem_of_superset
      (((isOpen_ball (x := (0 : ℂ)) (ε := δ)).preimage continuous_subtype_val).mem_nhds
        (by simp [hz0, hδ])) fun z hz ↦ ?_
    by_cases hzz : z.1 = 0
    · exact Or.inr (by simp [eqv, diskOutFun, hzz])
    · left; refine ⟨z.1⁻¹, fun hK ↦ ?_, by simp [eqv, diskOutFun, hzz]⟩
      have hle : ‖z.1⁻¹‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hK
      have hlt : ‖z.1‖ < (max R 0 + 1)⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hgt : max R 0 + 1 < ‖z.1‖⁻¹ := by
        rwa [lt_inv_comm₀ (by linarith [le_max_right R 0]) (norm_pos_iff.mpr hzz)]
      rw [norm_inv] at hle; linarith [le_max_left R 0]
  · refine (OnePoint.continuous_coe.continuousAt.comp
      (continuous_subtype_val.continuousAt.inv₀ hz0)).congr ?_
    filter_upwards [(isClosed_singleton.isOpen_compl.preimage
      continuous_subtype_val).mem_nhds hz0] with z hz
    change ((z.1⁻¹ : ℂ) : OnePoint ℂ) = (diskOutFun z : OnePoint ℂ)
    unfold diskOutFun; split_ifs with h
    · exact absurd h hz
    · rfl

private def univProdSubtypeHomeo {X : Type*} [TopologicalSpace X] (A : Set X) :
    ((univ : Set I) ×ˢ A : Set (I × X)) ≃ₜ (I × A) where
  toFun q := (q.1.1, ⟨q.1.2, q.2.2⟩); invFun q := ⟨(q.1, q.2.1), ⟨trivial, q.2.2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def glueClosedAmbientIsotopy {X : Type*} [TopologicalSpace X]
    {A₁ A₂ : Set X} (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hcov : A₁ ∪ A₂ = univ)
    (Φ₁ : TauCeti.AmbientIsotopy A₁) (Φ₂ : TauCeti.AmbientIsotopy A₂)
    (hfix₁ : ∀ (t : I) (x : A₁), (x : X) ∈ A₂ → Φ₁.toContinuousMap (t, x) = x)
    (hfix₂ : ∀ (t : I) (x : A₂), (x : X) ∈ A₁ → Φ₂.toContinuousMap (t, x) = x) :
    { Φ : TauCeti.AmbientIsotopy X //
      (∀ x : A₁, Φ.finalHomeomorph x = Φ₁.finalHomeomorph x) ∧
      (∀ x : A₂, Φ.finalHomeomorph x = Φ₂.finalHomeomorph x) } := by
  let F₁ : Set (I × X) := univ ×ˢ A₁; let F₂ : Set (I × X) := univ ×ˢ A₂
  have hF₁ : IsClosed F₁ := isClosed_univ.prod hA₁; have hF₂ : IsClosed F₂ := isClosed_univ.prod hA₂
  have hFcov : F₁ ∪ F₂ = univ := by rw [← prod_union, hcov, univ_prod_univ]
  let e₁ : F₁ ≃ₜ F₁ :=
    ((univProdSubtypeHomeo A₁).trans Φ₁.totalHomeomorph).trans (univProdSubtypeHomeo A₁).symm
  let e₂ : F₂ ≃ₜ F₂ :=
    ((univProdSubtypeHomeo A₂).trans Φ₂.totalHomeomorph).trans (univProdSubtypeHomeo A₂).symm
  have he₁ (q : F₁) :
      (e₁ q : I × X) = (q.1.1, (Φ₁.toContinuousMap (q.1.1, ⟨q.1.2, q.2.2⟩) : X)) := by
    simp [e₁, univProdSubtypeHomeo, TauCeti.AmbientIsotopy.totalHomeomorph_apply]
  have he₂ (q : F₂) :
      (e₂ q : I × X) = (q.1.1, (Φ₂.toContinuousMap (q.1.1, ⟨q.1.2, q.2.2⟩) : X)) := by
    simp [e₂, univProdSubtypeHomeo, TauCeti.AmbientIsotopy.totalHomeomorph_apply]
  have h_fwd : ∀ p (hp₁ : p ∈ F₁) (hp₂ : p ∈ F₂), (e₁ ⟨p, hp₁⟩ : I × X) = (e₂ ⟨p, hp₂⟩ : I × X) :=
    fun ⟨t, x⟩ hp₁ hp₂ ↦ by rw [he₁, he₂, hfix₁ t ⟨x, hp₁.2⟩ hp₂.2, hfix₂ t ⟨x, hp₂.2⟩ hp₁.2]
  have h_bwd : ∀ p (hp₁ : p ∈ F₁) (hp₂ : p ∈ F₂),
      (e₁.symm ⟨p, hp₁⟩ : I × X) = (e₂.symm ⟨p, hp₂⟩ : I × X) := fun ⟨t, x⟩ hp₁ hp₂ ↦ by
    have h1 : e₁ ⟨(t, x), hp₁⟩ = ⟨(t, x), hp₁⟩ :=
      Subtype.ext (by rw [he₁, hfix₁ t ⟨x, hp₁.2⟩ hp₂.2])
    have h2 : e₂ ⟨(t, x), hp₂⟩ = ⟨(t, x), hp₂⟩ :=
      Subtype.ext (by rw [he₂, hfix₂ t ⟨x, hp₂.2⟩ hp₁.2])
    rw [e₁.symm_apply_eq.mpr h1.symm, e₂.symm_apply_eq.mpr h2.symm]
  let tot := Homeomorph.glueClosedUnion hF₁ hF₂ hFcov hF₁ hF₂ hFcov e₁ e₂ h_fwd h_bwd
  have htot_fst (p : I × X) : (tot p).1 = p.1 := by
    rcases (mem_union _ _ _).mp (hFcov.symm ▸ mem_univ p) with hp | hp
    · rw [Homeomorph.glueClosedUnion_apply_left _ _ _ _ _ _ e₁ e₂ h_fwd h_bwd hp, he₁]
    · rw [Homeomorph.glueClosedUnion_apply_right _ _ _ _ _ _ e₁ e₂ h_fwd h_bwd hp, he₂]
  let Φ : TauCeti.AmbientIsotopy X :=
    { toFun := fun p ↦ (tot p).2, continuous_toFun := continuous_snd.comp tot.continuous
      isHomeomorph_total' := by
        rw [show (fun p : I × X ↦ (p.1, (tot p).2)) = tot from
          funext fun p ↦ Prod.ext (htot_fst p).symm rfl]
        exact tot.isHomeomorph
      map_zero_left' := fun x ↦ by
        rcases (mem_union _ _ _).mp (hFcov.symm ▸ mem_univ ((0 : I), x)) with hp | hp
        · rw [Homeomorph.glueClosedUnion_apply_left _ _ _ _ _ _ e₁ e₂ h_fwd h_bwd hp, he₁]
          exact congrArg Subtype.val (Φ₁.map_zero_left ⟨x, hp.2⟩)
        · rw [Homeomorph.glueClosedUnion_apply_right _ _ _ _ _ _ e₁ e₂ h_fwd h_bwd hp, he₂]
          exact congrArg Subtype.val (Φ₂.map_zero_left ⟨x, hp.2⟩) }
  refine ⟨Φ, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change (tot (1, x.1)).2 = _
    rw [Homeomorph.glueClosedUnion_apply_left _ _ _ _ _ _ e₁ e₂ h_fwd h_bwd
      (show ((1 : I), x.1) ∈ F₁ from ⟨trivial, x.2⟩), he₁]
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change (tot (1, x.1)).2 = _
    rw [Homeomorph.glueClosedUnion_apply_right _ _ _ _ _ _ e₁ e₂ h_fwd h_bwd
      (show ((1 : I), x.1) ∈ F₂ from ⟨trivial, x.2⟩), he₂]

private lemma mem_isotopyIdentitySubgroup_of_fix_sphere_zero_infty
    (g : OnePoint ℂ ≃ₜ OnePoint ℂ) (hzero : g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (hsphere : ∀ z ∈ sphere (0 : ℂ) 1, g (z : OnePoint ℂ) = (z : OnePoint ℂ)) :
    g ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
  have hg_ball_sub : ∀ (h : OnePoint ℂ ≃ₜ OnePoint ℂ),
      h ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) →
      (∀ z ∈ sphere (0 : ℂ) 1, h (z : OnePoint ℂ) = (z : OnePoint ℂ)) →
      h '' (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) ⊆
        ((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1 := fun h hh0 hhs ↦ by
    let B : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1
    let O : Set (OnePoint ℂ) := onePointDiskInᶜ
    have hB_conn : IsPreconnected (h '' B) :=
      (((convex_ball (0 : ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image
        _ h.continuous.continuousOn)
    have hcov : h '' B ⊆ B ∪ O := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      by_cases hin : h (z : OnePoint ℂ) ∈ onePointDiskIn
      · rcases hin with ⟨w, hw, heq⟩; rw [mem_closedBall_zero_iff] at hw
        rcases eq_or_lt_of_le hw with hw1 | hw1
        · exfalso; have hzw : z = w := OnePoint.coe_injective
            (h.injective (heq.symm.trans (hhs w (mem_sphere_zero_iff_norm.mpr hw1)).symm))
          rw [mem_ball_zero_iff, hzw, hw1] at hz; exact lt_irrefl _ hz
        · exact Or.inl ⟨w, mem_ball_zero_iff.mpr hw1, heq⟩
      · exact Or.inr hin
    have hdisj : ¬ (h '' B ∩ (B ∩ O)).Nonempty := fun ⟨_, _, ⟨z, hz, rfl⟩, hxO⟩ ↦
      hxO ⟨z, ball_subset_closedBall hz, rfl⟩
    have hmeetB : (h '' B ∩ B).Nonempty :=
      ⟨((0 : ℂ) : OnePoint ℂ), ⟨((0 : ℂ) : OnePoint ℂ), ⟨0, mem_ball_self zero_lt_one, rfl⟩, hh0⟩,
        ⟨0, mem_ball_self zero_lt_one, rfl⟩⟩
    intro y hy; rcases hcov hy with hyB | hyO
    · exact hyB
    · exact (hdisj (hB_conn B O (OnePoint.isOpen_image_coe.mpr isOpen_ball)
        isClosed_onePointDiskIn.isOpen_compl hcov hmeetB ⟨y, hy, hyO⟩)).elim
  have hball_eq : g '' (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1 :=
    Subset.antisymm (hg_ball_sub g hzero hsphere) fun y hy ↦
      ⟨g.symm y, hg_ball_sub g.symm (g.symm_apply_eq.mpr hzero.symm)
        (fun z hz ↦ g.symm_apply_eq.mpr (hsphere z hz).symm) ⟨y, hy, rfl⟩, g.apply_symm_apply y⟩
  have hout_eq : g '' onePointDiskOut = onePointDiskOut := by
    rw [onePointDiskOut_eq_compl_ball, Homeomorph.image_compl, hball_eq]
  have hin_eq : g '' onePointDiskIn = onePointDiskIn := by
    have heq : onePointDiskIn = (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) ∪
        (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) := by
      rw [← image_union, ball_union_sphere]; rfl
    have hsph_eq : g '' (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) =
        ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 := by
      ext x; refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨z, hz, h ▸ (hsphere z hz).symm⟩,
        fun ⟨z, hz, h⟩ ↦ ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩, h ▸ hsphere z hz⟩⟩
    rw [heq, image_union, hball_eq, hsph_eq]
  let gIn := (g.image onePointDiskIn).trans (Homeomorph.setCongr hin_eq)
  let gOut := (g.image onePointDiskOut).trans (Homeomorph.setCongr hout_eq)
  let fIn := (diskInHomeo.trans gIn).trans diskInHomeo.symm
  let fOut := (diskOutHomeo.trans gOut).trans diskOutHomeo.symm
  have hfIn_fix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → fIn z = z := fun z hz ↦
    diskInHomeo.injective <| Subtype.ext <|
      (congrArg Subtype.val (diskInHomeo.apply_symm_apply (gIn (diskInHomeo z)))).trans
        (hsphere z.1 (mem_sphere_zero_iff_norm.mpr hz))
  have hfOut_fix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → fOut z = z := fun z hz ↦
    diskOutHomeo.injective <| Subtype.ext <| by
      have hz0 : z.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
      dsimp only [fOut, Homeomorph.trans_apply]
      rw [congrArg Subtype.val (diskOutHomeo.apply_symm_apply (gOut (diskOutHomeo z)))]
      change g (diskOutFun z : OnePoint ℂ) = (diskOutFun z : OnePoint ℂ)
      unfold diskOutFun; rw [dite_eq_right hz0]
      exact hsphere z.1⁻¹ (by rw [mem_sphere_zero_iff_norm, norm_inv, hz, inv_one])
  let ΦIn := (fIn.alexanderIsotopyClosedBall hfIn_fix).transport diskInHomeo
  let ΦOut := (fOut.alexanderIsotopyClosedBall hfOut_fix).transport diskOutHomeo
  have hΦIn_fix : ∀ (t : I) (x : onePointDiskIn), (x : OnePoint ℂ) ∈ onePointDiskOut →
      ΦIn.toContinuousMap (t, x) = x := fun t x hxout ↦ by
    obtain ⟨z, hz, hzx⟩ : (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 :=
      onePointDiskIn_inter_out ▸ ⟨x.2, hxout⟩
    have hdx : diskInHomeo.symm x = ⟨z, sphere_subset_closedBall hz⟩ :=
      diskInHomeo.injective (by rw [diskInHomeo.apply_symm_apply]; exact Subtype.ext hzx.symm)
    rw [TauCeti.AmbientIsotopy.transport_apply, hdx,
      fIn.alexanderIsotopyClosedBall_apply_of_norm_eq_one hfIn_fix t _
        (mem_sphere_zero_iff_norm.mp hz), ← hdx, diskInHomeo.apply_symm_apply]
  have hΦOut_fix : ∀ (t : I) (x : onePointDiskOut), (x : OnePoint ℂ) ∈ onePointDiskIn →
      ΦOut.toContinuousMap (t, x) = x := fun t x hxin ↦ by
    obtain ⟨z, hz, hzx⟩ : (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 :=
      onePointDiskIn_inter_out ▸ ⟨hxin, x.2⟩
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
    have hzinv : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz1, inv_one]
    have hdx : diskOutHomeo.symm x = ⟨z⁻¹, by rw [mem_closedBall_zero_iff, hzinv]⟩ :=
      (diskOutHomeo.symm_apply_eq).mpr <| Subtype.ext <| by
        change (x : OnePoint ℂ) = (diskOutFun ⟨z⁻¹, _⟩ : OnePoint ℂ)
        unfold diskOutFun; split_ifs with h
        · exact absurd h (inv_ne_zero hz0)
        · simp [inv_inv, hzx]
    rw [TauCeti.AmbientIsotopy.transport_apply, hdx,
      fOut.alexanderIsotopyClosedBall_apply_of_norm_eq_one hfOut_fix t _ hzinv,
      ← hdx, diskOutHomeo.apply_symm_apply]
  obtain ⟨Φ, hΦ_in, hΦ_out⟩ := glueClosedAmbientIsotopy isClosed_onePointDiskIn
    isClosed_onePointDiskOut onePointDiskIn_union_out ΦIn ΦOut hΦIn_fix hΦOut_fix
  refine Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ, Homeomorph.ext fun x ↦ ?_⟩
  rcases (mem_union _ _ _).mp (onePointDiskIn_union_out.symm ▸ mem_univ x) with hx | hx
  · rw [hΦ_in ⟨x, hx⟩, show ΦIn.finalHomeomorph = gIn from
      (TauCeti.AmbientIsotopy.finalHomeomorph_transport _ _).trans
        (Homeomorph.ext fun _ ↦ by simp [fIn, TauCeti.AmbientIsotopy.finalHomeomorph_apply])]; rfl
  · rw [hΦ_out ⟨x, hx⟩, show ΦOut.finalHomeomorph = gOut from
      (TauCeti.AmbientIsotopy.finalHomeomorph_transport _ _).trans
        (Homeomorph.ext fun _ ↦ by simp [fOut, TauCeti.AmbientIsotopy.finalHomeomorph_apply])]; rfl

end TwoHemisphereAlexander

/-! ### 4. Mapping Class Group of `OnePoint ℂ` and Alexander's Theorem for $S^2$ -/

section AlexanderSphereTwo

private def onePointConj : OnePoint ℂ ≃ₜ OnePoint ℂ := Complex.conjCLE.toHomeomorph.onePointCongr

private lemma onePointConj_sq : onePointConj ^ 2 = 1 := by
  rw [sq]; ext x; induction x using OnePoint.rec <;>
    [rfl; simp [onePointConj, Homeomorph.onePointCongr]]

private def restrictToComplex (g : OnePoint ℂ ≃ₜ OnePoint ℂ) (hinf : g ∞ = ∞) : ℂ ≃ₜ ℂ := by
  have hne (z : ℂ) : g (z : OnePoint ℂ) ≠ ∞ :=
    fun h ↦ OnePoint.coe_ne_infty z (g.injective (h.trans hinf.symm))
  have hsymm_ne (z : ℂ) : g.symm (z : OnePoint ℂ) ≠ ∞ := fun h ↦
    OnePoint.coe_ne_infty z (g.symm.injective (h.trans (g.symm_apply_eq.mpr hinf.symm).symm))
  let toF (z : ℂ) : ℂ := (OnePoint.ne_infty_iff_exists.mp (hne z)).choose
  let invF (z : ℂ) : ℂ := (OnePoint.ne_infty_iff_exists.mp (hsymm_ne z)).choose
  have htoF (z : ℂ) : ((toF z : ℂ) : OnePoint ℂ) = g (z : OnePoint ℂ) :=
    (OnePoint.ne_infty_iff_exists.mp (hne z)).choose_spec
  have hinvF (z : ℂ) : ((invF z : ℂ) : OnePoint ℂ) = g.symm (z : OnePoint ℂ) :=
    (OnePoint.ne_infty_iff_exists.mp (hsymm_ne z)).choose_spec
  exact
    { toFun := toF, invFun := invF
      left_inv := fun z ↦ OnePoint.coe_injective (by rw [hinvF, htoF, g.symm_apply_apply])
      right_inv := fun z ↦ OnePoint.coe_injective (by rw [htoF, hinvF, g.apply_symm_apply])
      continuous_toFun := OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr <| by
        rw [show ((↑) : ℂ → OnePoint ℂ) ∘ toF = g ∘ ((↑) : ℂ → OnePoint ℂ) from funext htoF]
        exact g.continuous.comp OnePoint.continuous_coe
      continuous_invFun := OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr <| by
        rw [show ((↑) : ℂ → OnePoint ℂ) ∘ invF = g.symm ∘ ((↑) : ℂ → OnePoint ℂ) from funext hinvF]
        exact g.symm.continuous.comp OnePoint.continuous_coe }

private lemma coe_restrictToComplex (g : OnePoint ℂ ≃ₜ OnePoint ℂ) (hinf : g ∞ = ∞) (z : ℂ) :
    ((restrictToComplex g hinf z : ℂ) : OnePoint ℂ) = g (z : OnePoint ℂ) :=
  (OnePoint.ne_infty_iff_exists.mp
    (fun h ↦ OnePoint.coe_ne_infty z (g.injective (h.trans hinf.symm)))).choose_spec

private def restrictToCircle (g₀ : ℂ ≃ₜ ℂ)
    (hsph : g₀ '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1) : Circle ≃ₜ Circle :=
  (Circle.homeomorphSphere.trans
    ({ toFun := fun z ↦ ⟨g₀ z.1, (Set.ext_iff.mp hsph (g₀ z.1)).mp (Set.mem_image_of_mem g₀ z.2)⟩
       invFun := fun z ↦ ⟨g₀.symm z.1, by
         obtain ⟨w, hw, hwg⟩ := (Set.ext_iff.mp hsph z.1).mpr z.2
         rwa [← hwg, g₀.symm_apply_apply]⟩
       left_inv := fun z ↦ Subtype.ext (g₀.symm_apply_apply z.1)
       right_inv := fun z ↦ Subtype.ext (g₀.apply_symm_apply z.1)
       continuous_toFun := (g₀.continuous.comp continuous_subtype_val).subtype_mk _
       continuous_invFun :=
         (g₀.symm.continuous.comp continuous_subtype_val).subtype_mk _ } :
      sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1)).trans
    Circle.homeomorphSphere.symm

private lemma coe_restrictToCircle (g₀ : ℂ ≃ₜ ℂ)
    (hsph : g₀ '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1) (u : Circle) :
    (restrictToCircle g₀ hsph u : ℂ) = g₀ (u : ℂ) := by
  unfold restrictToCircle
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Circle.coe_homeomorphSphere_symm_apply]
  exact congrArg g₀ (Circle.coe_homeomorphSphere_apply u)

private lemma mem_isotopyIdentitySubgroup_of_preserve_sphere_orient_one
    (g : OnePoint ℂ ≃ₜ OnePoint ℂ) (hinf : g ∞ = ∞)
    (hzero : g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (hsph : restrictToComplex g hinf '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1)
    (horient :
      Homeomorph.circleOrientationHom (restrictToCircle (restrictToComplex g hinf) hsph) = 1) :
    g ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
  let hS := restrictToCircle (restrictToComplex g hinf) hsph
  obtain ⟨Φ_S, hΦS⟩ := Homeomorph.exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one
    hS.symm (by rw [show hS.symm = hS⁻¹ from rfl, map_inv, horient, inv_one])
  have hΦS_out : ∀ t z, 2 ≤ ‖z‖ → (collarCircleIsotopy Φ_S).toContinuousMap (t, z) = z :=
    fun t z hz ↦ collarCircleFun_eq_self_of_outside Φ_S t (Or.inr hz)
  let H := extendAmbientIsotopyToOnePoint (collarCircleIsotopy Φ_S) 2 hΦS_out
  let g' : OnePoint ℂ ≃ₜ OnePoint ℂ := H.finalHomeomorph * g
  have hH_mem : H.finalHomeomorph ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
    Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨H, rfl⟩
  have hg'_zero : g' ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    change H.finalHomeomorph (g ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ)
    rw [hzero]; dsimp only [H]
    rw [extendAmbientIsotopyToOnePoint_final_coe,
      TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    exact congrArg ((↑) : ℂ → OnePoint ℂ)
      (collarCircleFun_eq_self_of_outside Φ_S 1 (Or.inl (by norm_num)))
  have hg'_sph : ∀ z ∈ sphere (0 : ℂ) 1, g' (z : OnePoint ℂ) = (z : OnePoint ℂ) := fun z hz ↦ by
    change H.finalHomeomorph (g (z : OnePoint ℂ)) = (z : OnePoint ℂ)
    rw [← coe_restrictToComplex g hinf z]; dsimp only [H]
    rw [extendAmbientIsotopyToOnePoint_final_coe,
      TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    let u : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
    have hSu_coe : (hS u : ℂ) = restrictToComplex g hinf z :=
      coe_restrictToCircle (restrictToComplex g hinf) hsph u
    have hval : collarCircleFun Φ_S (1, (hS u : ℂ)) = (hS.symm (hS u) : ℂ) := by
      unfold collarCircleFun
      rw [dite_eq_right (Circle.coe_ne_zero (hS u)), Circle.norm_coe, one_smul,
        show mulI 1 (collarBump 1) = 1 from Subtype.ext (by norm_num [mulI, collarBump]),
        show unitCircleOfNeZero (hS u : ℂ) (Circle.coe_ne_zero (hS u)) = hS u from
          Subtype.ext (by simp [unitCircleOfNeZero]),
        ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦS]
    change ((collarCircleFun Φ_S (1, restrictToComplex g hinf z) : ℂ) : OnePoint ℂ) = _
    rw [← hSu_coe, hval, hS.symm_apply_apply]
  simpa [g', mul_assoc] using mul_mem (inv_mem hH_mem)
    (mem_isotopyIdentitySubgroup_of_fix_sphere_zero_infty g' hg'_zero hg'_sph)

private lemma mem_isotopyIdentitySubgroup_or_onePointConj_mul (g : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    g ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) ∨
      onePointConj * g ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
  obtain ⟨Φ₁, hΦ₁⟩ := exists_ambientIsotopy_onePoint_apply_eq (g ∞) ∞
  let h₁ := Φ₁.finalHomeomorph
  have hh₁_mem : h₁ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
    Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ₁, rfl⟩
  let g₁ : OnePoint ℂ ≃ₜ OnePoint ℂ := h₁ * g; have hg₁_inf : g₁ ∞ = ∞ := hΦ₁
  let g₁₀ := restrictToComplex g₁ hg₁_inf; let Φ₂ := onePointTranslateIsotopy (-g₁₀ 0)
  let h₂ := Φ₂.finalHomeomorph
  have hh₂_mem : h₂ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
    Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ₂, rfl⟩
  let g₂ : OnePoint ℂ ≃ₜ OnePoint ℂ := h₂ * g₁
  have hg₂_inf : g₂ ∞ = ∞ := by
    change h₂ (g₁ ∞) = ∞; rw [hg₁_inf]
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]; rfl
  have hg₂_zero : g₂ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    change h₂ (g₁ ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ)
    rw [← coe_restrictToComplex g₁ hg₁_inf 0, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply]
    change ((g₁₀ 0 + ((1 : I) : ℝ) • (-g₁₀ 0) : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ); simp
  let g₂₀ := restrictToComplex g₂ hg₂_inf
  have hg₂₀_zero : g₂₀ 0 = 0 := OnePoint.coe_injective <|
    (coe_restrictToComplex g₂ hg₂_inf 0).trans hg₂_zero
  let C : Set ℂ := g₂₀ '' sphere (0 : ℂ) 1
  have hC : TauCeti.IsJordanCurve C :=
    (TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one).image_homeomorph g₂₀
  obtain ⟨zMin, hzMinC, hzMin⟩ :=
    hC.isCompact.exists_isMinOn hC.nonempty continuous_norm.continuousOn
  obtain ⟨zMax, _, hzMax⟩ := hC.isCompact.exists_isMaxOn hC.nonempty continuous_norm.continuousOn
  have hzMin_pos : 0 < ‖zMin‖ := norm_pos_iff.mpr fun h0 ↦ by
    rcases hzMinC with ⟨w, hw, hw0⟩
    have hw_eq : w = 0 := g₂₀.injective (hw0.trans (h0.trans hg₂₀_zero.symm))
    rw [mem_sphere_zero_iff_norm, hw_eq, norm_zero] at hw; exact zero_ne_one hw
  let r₁ : ℝ := min (1 / 2) (‖zMin‖ / 2); let r₂ : ℝ := max 2 (‖zMax‖ + 1)
  have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (half_pos hzMin_pos)
  have hC_sub : C ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := fun z hz ↦
    ⟨lt_of_lt_of_le ((min_le_right _ _).trans_lt (half_lt_self hzMin_pos)) (hzMin hz),
     lt_of_le_of_lt (hzMax hz) (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))⟩
  have h0_in : (0 : ℂ) ∈ TauCeti.jordanInside C := by
    rw [← hg₂₀_zero, TauCeti.mem_jordanInside_image_homeomorph_iff]
    exact TauCeti.zero_mem_jordanInside_unitSphere
  obtain ⟨Hℂ, hHℂ_fix, hHℂ_img⟩ :=
    TopologicalSpace.exists_ambientIsotopy_complex_sphere_eq_of_subset_openAnnulus
      (r₀ := 1) hr₁_pos ((min_le_left _ _).trans_lt (by norm_num))
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hC hC_sub h0_in
  let Φ₃ := (extendAmbientIsotopyToOnePoint Hℂ r₂ (fun t z hz ↦ hHℂ_fix t z (Or.inr hz))).symm
  let h₃ := Φ₃.finalHomeomorph
  have hh₃_mem : h₃ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
    Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ₃, rfl⟩
  let g₃ : OnePoint ℂ ≃ₜ OnePoint ℂ := h₃ * g₂
  have hh₃_inf : h₃ ∞ = ∞ := by
    dsimp only [h₃, Φ₃]; rw [TauCeti.AmbientIsotopy.finalHomeomorph_symm]
    exact (Homeomorph.symm_apply_eq _).mpr <| by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]; rfl
  have hh₃_coe (z : ℂ) : h₃ (z : OnePoint ℂ) = (Hℂ.finalHomeomorph.symm z : OnePoint ℂ) := by
    dsimp only [h₃, Φ₃]; rw [TauCeti.AmbientIsotopy.finalHomeomorph_symm]
    exact (Homeomorph.symm_apply_eq _).mpr <| by
      rw [extendAmbientIsotopyToOnePoint_final_coe, Hℂ.finalHomeomorph.apply_symm_apply]
  have hg₃_inf : g₃ ∞ = ∞ := by change h₃ (g₂ ∞) = ∞; rw [hg₂_inf, hh₃_inf]
  have hg₃_zero : g₃ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    change h₃ (g₂ ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ); rw [hg₂_zero, hh₃_coe]
    have hH0 : Hℂ.finalHomeomorph 0 = 0 := by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      exact hHℂ_fix 1 0 (Or.inl (by simp [hr₁_pos.le]))
    rw [Hℂ.finalHomeomorph.symm_apply_eq.mpr hH0.symm]
  have hg₃₀_eq : restrictToComplex g₃ hg₃_inf = g₂₀.trans Hℂ.finalHomeomorph.symm :=
    Homeomorph.ext fun z ↦ OnePoint.coe_injective <| by
      rw [coe_restrictToComplex, Homeomorph.trans_apply]
      change h₃ (g₂ (z : OnePoint ℂ)) = (Hℂ.finalHomeomorph.symm (g₂₀ z) : OnePoint ℂ)
      rw [← coe_restrictToComplex g₂ hg₂_inf z, hh₃_coe]
  have hg₃_sph : restrictToComplex g₃ hg₃_inf '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
    rw [hg₃₀_eq, show (g₂₀.trans Hℂ.finalHomeomorph.symm '' sphere (0 : ℂ) 1) =
        Hℂ.finalHomeomorph.symm '' C by ext w; simp [C], ← hHℂ_img, ← image_comp,
      Homeomorph.symm_comp_self, image_id]
  let h_iso : OnePoint ℂ ≃ₜ OnePoint ℂ := h₃ * (h₂ * h₁)
  have hh_iso_mem : h_iso ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
    mul_mem hh₃_mem (mul_mem hh₂_mem hh₁_mem)
  have hg₃_eq : g₃ = h_iso * g := by simp [g₃, g₂, g₁, h_iso, mul_assoc]
  rcases Int.units_eq_one_or
      (Homeomorph.circleOrientationHom (restrictToCircle (restrictToComplex g₃ hg₃_inf) hg₃_sph))
      with h1 | hm1
  · left; simpa [hg₃_eq, mul_assoc] using mul_mem (inv_mem hh_iso_mem)
      (mem_isotopyIdentitySubgroup_of_preserve_sphere_orient_one g₃ hg₃_inf hg₃_zero hg₃_sph h1)
  · right; let g₄ : OnePoint ℂ ≃ₜ OnePoint ℂ := onePointConj * g₃
    have hg₄_inf : g₄ ∞ = ∞ := by change onePointConj (g₃ ∞) = ∞; rw [hg₃_inf]; rfl
    have hg₄_zero : g₄ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      change onePointConj (g₃ ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ)
      rw [hg₃_zero]; exact congrArg ((↑) : ℂ → OnePoint ℂ) (map_zero (starRingEnd ℂ))
    have hg₄₀_eq : restrictToComplex g₄ hg₄_inf =
        (restrictToComplex g₃ hg₃_inf).trans Complex.conjCLE.toHomeomorph :=
      Homeomorph.ext fun z ↦ OnePoint.coe_injective <| by
        rw [coe_restrictToComplex, Homeomorph.trans_apply]
        change onePointConj (g₃ (z : OnePoint ℂ)) = _
        rw [← coe_restrictToComplex g₃ hg₃_inf z]; rfl
    have hg₄_sph : restrictToComplex g₄ hg₄_inf '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
      rw [hg₄₀_eq, show ((restrictToComplex g₃ hg₃_inf).trans Complex.conjCLE.toHomeomorph ''
          sphere (0 : ℂ) 1) =
          Complex.conjCLE.toHomeomorph '' (restrictToComplex g₃ hg₃_inf '' sphere (0 : ℂ) 1) by
            ext w; simp, hg₃_sph]
      ext w; simp only [mem_image, mem_sphere_zero_iff_norm]
      exact ⟨fun ⟨z, hz, hzw⟩ ↦ by rw [← hzw]; simpa using hz,
        fun hw ↦ ⟨starRingEnd ℂ w, by simpa using hw, by simp⟩⟩
    have hg₄_orient : Homeomorph.circleOrientationHom
        (restrictToCircle (restrictToComplex g₄ hg₄_inf) hg₄_sph) = 1 := by
      have hcirc_eq : restrictToCircle (restrictToComplex g₄ hg₄_inf) hg₄_sph =
          Circle.conjHomeomorph * restrictToCircle (restrictToComplex g₃ hg₃_inf) hg₃_sph := by
        ext u
        have hL : (restrictToCircle (restrictToComplex g₄ hg₄_inf) hg₄_sph u : ℂ) =
            starRingEnd ℂ (restrictToComplex g₃ hg₃_inf (u : ℂ)) := by
          rw [coe_restrictToCircle, hg₄₀_eq, Homeomorph.trans_apply,
            ContinuousLinearEquiv.coe_toHomeomorph, Complex.conjCLE_apply]
        have hR : ((Circle.conjHomeomorph *
            restrictToCircle (restrictToComplex g₃ hg₃_inf) hg₃_sph) u : ℂ) =
            starRingEnd ℂ (restrictToComplex g₃ hg₃_inf (u : ℂ)) := by
          rw [Homeomorph.mul_apply, Circle.conjHomeomorph_apply, Circle.coe_inv_eq_conj,
            coe_restrictToCircle]
        exact hL.trans hR.symm
      rw [hcirc_eq, map_mul, Homeomorph.circleOrientationHom_conjHomeomorph, hm1]; decide
    have hmul : (onePointConj * h_iso⁻¹ * onePointConj⁻¹) * g₄ = onePointConj * g := by
      rw [show g₄ = onePointConj * (h_iso * g) by rw [← hg₃_eq]]; group
    rw [← hmul]; exact mul_mem
      ((Homeomorph.instNormalIsotopyIdentitySubgroup (OnePoint ℂ)).conj_mem _
        (inv_mem hh_iso_mem) onePointConj)
      (mem_isotopyIdentitySubgroup_of_preserve_sphere_orient_one
        g₄ hg₄_inf hg₄_zero hg₄_sph hg₄_orient)

private lemma degree_sphereTwoAntipodalHomeomorph
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E SphereTwo]
    (o : HomologicalOrientation SphereTwo E 2) (hE : Module.finrank ℝ E = 2) :
    o.degree o hE (Homeomorph.sphereTwoAntipodalHomeomorph : C(SphereTwo, SphereTwo)) = -1 := by
  let R₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let F := AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2
  let f : C(SphereTwo, SphereTwo) := Homeomorph.sphereTwoAntipodalHomeomorph
  have hred := f.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul (n := 2)
    finrank_euclideanSpace_fin
  have hsf : f.sphereDegree = -1 := by
    rw [show f = ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin 3)) from
      ContinuousMap.ext fun _ ↦ (Homeomorph.sphereTwoAntipodalHomeomorph_apply _).trans
        (ContinuousMap.sphereAntipodal_apply _).symm,
      ContinuousMap.sphereDegree_sphereAntipodal, finrank_euclideanSpace_fin]; norm_num
  have hs := (TauCeti.reducedSingularHomologySuccIso R₀ 1).hom.naturality (TopCat.ofHom f)
  rw [hred, hsf, CategoryTheory.Preadditive.zsmul_comp, CategoryTheory.Category.id_comp] at hs
  have hdF : (F.obj R₀).map (TopCat.ofHom f) = (-1 : ℤ) • CategoryTheory.CategoryStruct.id _ := by
    rw [← CategoryTheory.cancel_epi ((TauCeti.reducedSingularHomologySuccIso R₀ 1).app
      (TopCat.of SphereTwo)).hom]
    exact hs.symm.trans (by
      rw [CategoryTheory.Iso.app_hom, CategoryTheory.Preadditive.comp_zsmul,
        CategoryTheory.Category.comp_id])
  have hhom : ((F.obj R₀).map (TopCat.ofHom f)).hom = -LinearMap.id := by
    rw [hdF, neg_one_zsmul, ModuleCat.hom_neg, ModuleCat.hom_id]
  have hfc : o.degree o hE f • o.fundamentalClass hE = (-1 : ℤ) • o.fundamentalClass hE :=
    (o.singularHomologyMap_eq_degree_smul hE f (o.fundamentalClass hE)).symm.trans
      ((LinearMap.congr_fun hhom (o.fundamentalClass hE)).trans (neg_one_zsmul _).symm)
  exact (o.fundamentalClassEquiv hE).injective <| by
    rw [o.fundamentalClassEquiv_apply, o.fundamentalClassEquiv_apply]; exact hfc

/-- **Alexander's Theorem for $S^2$**: on the unit two-sphere
$S^2 = \mathrm{Metric.sphere}(0 : \mathbb{R}^3, 1)$ equipped with any $2$-dimensional charted
space and homological orientation, the oriented mapping class group
`o.orientedMappingClassSubgroup hE` is trivial. -/
theorem orientedMappingClassSubgroup_sphere_two_eq_bot
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)]
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) E 2)
    (hE : Module.finrank ℝ E = 2) : o.orientedMappingClassSubgroup hE = ⊥ := by
  let τ : Homeomorph.MappingClassGroup SphereTwo :=
    Homeomorph.MappingClassGroup.congr onePointComplexEquivSphereTwo
      (Homeomorph.MappingClassGroup.mk onePointConj)
  have hτ_sq : τ ^ 2 = 1 := by
    dsimp only [τ]; rw [← map_pow, ← map_pow, onePointConj_sq, map_one, map_one]
  have hall : ∀ x : Homeomorph.MappingClassGroup SphereTwo, x = 1 ∨ x = τ := fun x ↦ by
    obtain ⟨g, hg⟩ := Homeomorph.MappingClassGroup.mk_surjective (OnePoint ℂ)
      ((Homeomorph.MappingClassGroup.congr onePointComplexEquivSphereTwo).symm x)
    have hxy : x = Homeomorph.MappingClassGroup.congr onePointComplexEquivSphereTwo
        (Homeomorph.MappingClassGroup.mk g) := by
      rw [hg]; exact ((Homeomorph.MappingClassGroup.congr
        onePointComplexEquivSphereTwo).apply_symm_apply x).symm
    rcases mem_isotopyIdentitySubgroup_or_onePointConj_mul g with h1 | h2
    · left; rw [hxy, Homeomorph.MappingClassGroup.mk_eq_one_iff.mpr
        (Homeomorph.mem_isotopyIdentitySubgroup_iff.mp h1), map_one]
    · right
      have hmul1 : Homeomorph.MappingClassGroup.mk onePointConj *
          Homeomorph.MappingClassGroup.mk g = 1 := by
        rw [← map_mul]; exact Homeomorph.MappingClassGroup.mk_eq_one_iff.mpr
          (Homeomorph.mem_isotopyIdentitySubgroup_iff.mp h2)
      have h1 := congrArg (τ * ·) (show τ * x = 1 by
        rw [hxy]; dsimp only [τ]; rw [← map_mul, hmul1, map_one])
      rw [← mul_assoc, ← sq, hτ_sq, one_mul, mul_one] at h1; exact h1
  have hant_deg : o.mappingClassOrientationHom hE
      (Homeomorph.MappingClassGroup.mk Homeomorph.sphereTwoAntipodalHomeomorph) = -1 := by
    rw [mappingClassOrientationHom_mk, Units.ext_iff, coe_homeomorphOrientationHom_apply,
      Units.val_neg, Units.val_one]
    exact degree_sphereTwoAntipodalHomeomorph o hE
  have hτ_deg : o.mappingClassOrientationHom hE τ = -1 := by
    rcases hall (Homeomorph.MappingClassGroup.mk Homeomorph.sphereTwoAntipodalHomeomorph) with
      h1 | hτeq
    · exfalso; rw [h1, map_one] at hant_deg; exact absurd hant_deg (by decide)
    · rw [← hτeq, hant_deg]
  rw [eq_bot_iff]; intro x hx; rw [Subgroup.mem_bot]
  rcases hall x with rfl | rfl
  · rfl
  · exfalso; rw [mem_orientedMappingClassSubgroup_iff, hτ_deg] at hx; exact absurd hx (by decide)

/-- **Genus-$0$ Dehn–Lickorish theorem**: on the unit two-sphere
$S^2 = \mathrm{Metric.sphere}(0 : \mathbb{R}^3, 1)$ with any $2$-dimensional charted space and
homological orientation, the empty set of Dehn twists generates `o.orientedMappingClassSubgroup hE`.
-/
theorem lickorish_dehnTwist_generation_sphere_two
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)]
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) E 2)
    (hE : Module.finrank ℝ E = 2) :
    ∃ F : Finset (Homeomorph.MappingClassGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (F : Set (Homeomorph.MappingClassGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ⊆
        Homeomorph.MappingClassGroup.dehnTwistGeneratorSet
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Subgroup.closure
        (F : Set (Homeomorph.MappingClassGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) =
        o.orientedMappingClassSubgroup hE :=
  ⟨∅, by simp, by simp [o.orientedMappingClassSubgroup_sphere_two_eq_bot hE]⟩

end AlexanderSphereTwo
end TauCeti.HomologicalOrientation
