/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreModHomotopy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Exactness
import PaperLib.AlgebraicTopology.Homotopy.RelativeHurewicz.Theorem
import PaperLib.AlgebraicTopology.Sphere.Degree
import PaperLib.AlgebraicTopology.Sphere.HopfHomotopy
import TauCeti.AlgebraicTopology.Cellular.Comparison
import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Coordinates
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy
import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt

/-!
# Odd-Degree Moore Space Identity Exponent Theorem

Following J. A. Neisendorfer (*Algebraic Methods in Unstable Homotopy Theory*, Cambridge
University Press, 2010, Ch. 1–2) and W. Browder (*Algebraic K-Theory with Coefficients
$\mathbb{Z}/p$*, LNM **657**, Springer, 1978), this module proves under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, `0` megatheorems, `0` `import all`) the exact
exponent theorem for odd-degree Moore spaces `P^n(d)` (`n ≥ 3`):

1. **Hopf Reflection Law on `π₃(S²)`**: Constructs the explicit `(x₀, -x₁, x₂)` reflection
   `reflS2 : S² → S²` fixing `sphereNorthPole 2`, lifts it along `euclideanHopfMap : S³ → S²` to
   the `(x₁, x₂)`-plane `π`-rotation on `S³` (pointed-homotopic to `id_{S³}`), proves that
   `reflS2` acts as `+id` on `π₃(S², sphereNorthPole 2)`, and identifies `reflS2` up to pointed
   homotopy with suspension coinversion `sphereSuspHomeo 0 ∘ coinv ∘ (sphereSuspHomeo 0).symm`.
2. **Relative Hurewicz Surjectivity `π₃(S²) ↠ π₃(P³(d))`**: Uses the CW skeleton pair
   `(sphereMappingCone (sphereDegreeMap 1 d), S² × {0})`, cellular vanishing `H₃(P³(d); ℤ) = 0`
   (`d ≠ 0`), and `RelHomotopyGroup.injective_hurewiczIntHom_of_simplyConnected` to prove that
   `mkBase : S² → C_*(f_{1,d})` is surjective on `π₃`, whence suspension coinversion acts as `+id`
   on `π₃(C_*(f_{1,d}))`.
3. **Odd-Degree Exponent `d • id_{Pⁿ(d)} = 0` (`n ≥ 3`)**: Combines Puppe cofiber exactness with
   coinversion naturality on `[Σ C_*(f_{0,d}), C_*(f_{1,d})]_*` to prove `(mooreSuspId 0 d)^d = 1`
   for every odd `d`, suspends inductively to every `k : ℕ`, and deduces `d • x = 0` for every
   `x ∈ ModHomotopyGroup (k + 3) d X x₀`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Metric Set Topology Topology.Homotopy
  Topology.RelCWComplex TauCeti
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreModHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashComm
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
open scoped RealInnerProductSpace Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreExponent

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)
private abbrev S1 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev MC (k d : ℕ) : Type :=
  ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)
private abbrev mcBase (k d : ℕ) : MC k d :=
  ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)
private abbrev SMC (k d : ℕ) : Type := ReducedSuspension (MC k d) (mcBase k d)
private abbrev smcBase (k d : ℕ) : SMC k d := ReducedSuspension.basepoint (mcBase k d)

/-! ### 1. Hopf Reflection Law on `π₃(S²)` -/

section HopfReflection

private def reflS2Vec : E3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

private lemma reflS2Vec_ne_zero : reflS2Vec ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun v : E3 ↦ v 1) h
  simp [reflS2Vec] at h1

private def reflS2Linear : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ reflS2Vec)ᗮ.reflection

private lemma reflS2Linear_apply (x : E3) : reflS2Linear x = !₂[x 0, -x 1, x 2] := by
  let K : Submodule ℝ E3 := (ℝ ∙ reflS2Vec)ᗮ
  have hnorm : ‖reflS2Vec‖ = 1 := by simp [reflS2Vec]
  have horth : x - (x 1) • reflS2Vec ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right]
    have hinner : inner ℝ reflS2Vec x = x 1 := by
      rw [reflS2Vec, EuclideanSpace.inner_single_left]
      simp
    have hself : inner ℝ reflS2Vec reflS2Vec = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm]
      norm_num
    rw [hinner, hself]
    ring
  have hproj_v : K.starProjection reflS2Vec = 0 := by
    set w := K.starProjection reflS2Vec
    have hwK : w ∈ K := K.starProjection_apply_mem reflS2Vec
    have h1 : inner ℝ w (reflS2Vec - w) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hwK (Submodule.sub_starProjection_mem_orthogonal _)
    have h2 : inner ℝ reflS2Vec w = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right (u := reflS2Vec)).1 hwK
    have h3 : inner ℝ w reflS2Vec = 0 := (real_inner_comm reflS2Vec w).trans h2
    rw [inner_sub_right, h3, zero_sub, neg_eq_zero] at h1
    exact inner_self_eq_zero.1 h1
  have hproj_x : K.starProjection x = x - (x 1) • reflS2Vec := by
    have hdecomp : x = (x - (x 1) • reflS2Vec) + (x 1) • reflS2Vec := by abel
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.2 horth, hproj_v, smul_zero,
      add_zero]
  have href : reflS2Linear x = x - (2 * x 1) • reflS2Vec := by
    change K.reflection x = _
    rw [Submodule.reflection_apply, hproj_x, smul_sub, two_smul, two_smul, two_mul, add_smul]
    abel
  rw [href]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · simp [reflS2Vec]
  · simp [reflS2Vec]
    ring
  · simp [reflS2Vec]

/-- Explicit coordinate reflection `(x₀, x₁, x₂) ↦ (x₀, -x₁, x₂)` on `S² ⊂ ℝ³`, realized as the
unit-sphere restriction of the hyperplane reflection orthogonal to `e₁`
(`\label{def:sct-me-refl}`). -/
def reflS2 :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨reflS2Linear.toLinearIsometry.unitSphereMap,
    reflS2Linear.toLinearIsometry.continuous_unitSphereMap⟩

@[simp]
theorem reflS2_apply_coe (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (reflS2 x : EuclideanSpace ℝ (Fin 3)) = !₂[x.1 0, -x.1 1, x.1 2] :=
  (reflS2Linear.toLinearIsometry.coe_unitSphereMap_apply x).trans (reflS2Linear_apply x.1)

@[simp]
theorem reflS2_northPole : reflS2 (sphereNorthPole 2) = sphereNorthPole 2 :=
  Subtype.ext <| (reflS2_apply_coe _).trans <|
    PiLp.ext fun i ↦ by fin_cases i <;> simp

private abbrev hopfBase : S2 := euclideanHopfMap (sphereNorthPole 3)

private lemma hopfBase_coe : (hopfBase : E3) = !₂[-1, 0, 0] := by
  have hsp : (sphereNorthPole 3 : E4) = !₂[0, 0, 0, 1] :=
    PiLp.ext fun i ↦ by fin_cases i <;> simp
  set z : EuclideanSpace ℂ (Fin 2) :=
    (euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv (sphereNorthPole 3)).1
  have heq : z = !₂[0, Complex.I] := PiLp.ext fun i ↦ by
    fin_cases i
    · dsimp only [z, Fin.zero_eta, Fin.isValue]
      rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
        euclideanFin4EquivComplexFin2_apply_zero, hsp]
      simp
    · dsimp only [z, Fin.mk_one, Fin.isValue]
      rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
        euclideanFin4EquivComplexFin2_apply_one, hsp]
      simp
  change (classicalHopfMap (euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv
    (sphereNorthPole 3)) : E3) = _
  rw [classicalHopfMap_def]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [z, heq]

private lemma reflS2_hopfBase : reflS2 hopfBase = hopfBase :=
  Subtype.ext <| (reflS2_apply_coe _).trans <| by
    rw [hopfBase_coe]
    exact PiLp.ext fun i ↦ by fin_cases i <;> simp

private def rotS3Vec (t : I) (x : E4) : E4 :=
  !₂[x 0,
    Real.cos (Real.pi * (t : ℝ)) * x 1 - Real.sin (Real.pi * (t : ℝ)) * x 2,
    Real.sin (Real.pi * (t : ℝ)) * x 1 + Real.cos (Real.pi * (t : ℝ)) * x 2,
    x 3]

private lemma norm_rotS3Vec (t : I) (x : E4) (hx : ‖x‖ = 1) : ‖rotS3Vec t x‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [one_pow, EuclideanSpace.real_norm_sq_eq]
  have hsq : ∑ i : Fin 4, (x i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  simp only [Fin.sum_univ_four] at hsq ⊢
  change (x 0) ^ 2 +
      (Real.cos (Real.pi * (t : ℝ)) * x 1 - Real.sin (Real.pi * (t : ℝ)) * x 2) ^ 2 +
      (Real.sin (Real.pi * (t : ℝ)) * x 1 + Real.cos (Real.pi * (t : ℝ)) * x 2) ^ 2 +
      (x 3) ^ 2 = 1
  linear_combination hsq + ((x 1) ^ 2 + (x 2) ^ 2) * Real.cos_sq_add_sin_sq (Real.pi * (t : ℝ))

private def rotS3One : C(S3, S3) :=
  ⟨fun x ↦ ⟨rotS3Vec 1 x.1, mem_sphere_zero_iff_norm.2
    (norm_rotS3Vec 1 x.1 (norm_eq_of_mem_sphere x))⟩,
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i <;> dsimp [rotS3Vec] <;> fun_prop)) _⟩

private def rotS3Homotopy :
    (ContinuousMap.id S3).HomotopyRel rotS3One {sphereNorthPole 3} where
  toFun p := ⟨rotS3Vec p.1 p.2.1, mem_sphere_zero_iff_norm.2
    (norm_rotS3Vec p.1 p.2.1 (norm_eq_of_mem_sphere p.2))⟩
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp [rotS3Vec] <;> fun_prop)) _
  map_zero_left x := Subtype.ext <| PiLp.ext fun i ↦ by fin_cases i <;> simp [rotS3Vec]
  map_one_left _ := rfl
  prop' t x hx := by
    rcases mem_singleton_iff.1 hx with rfl
    exact Subtype.ext <| PiLp.ext fun i ↦ by fin_cases i <;> simp [rotS3Vec]

private lemma rotS3One_apply_coe (x : S3) :
    (rotS3One x : E4) = !₂[x.1 0, -x.1 1, -x.1 2, x.1 3] :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp [rotS3One, rotS3Vec]

private lemma rotS3One_northPole : rotS3One (sphereNorthPole 3) = sphereNorthPole 3 :=
  Subtype.ext <| (rotS3One_apply_coe _).trans <| PiLp.ext fun i ↦ by fin_cases i <;> simp

private lemma reflS2_comp_euclideanHopfMap :
    reflS2.comp euclideanHopfMap = euclideanHopfMap.comp rotS3One := by
  ext x i
  change (reflS2 (euclideanHopfMap x) : E3) i = (euclideanHopfMap (rotS3One x) : E3) i
  rw [reflS2_apply_coe, euclideanHopfMap_apply, euclideanHopfMap_apply,
    classicalHopfMap_def, classicalHopfMap_def]
  set z : EuclideanSpace ℂ (Fin 2) := (euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x).1
  set w : EuclideanSpace ℂ (Fin 2) :=
    (euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv (rotS3One x)).1
  have hz0 : z 0 = (x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I := by
    dsimp only [z]
    rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
      euclideanFin4EquivComplexFin2_apply_zero]
  have hz1 : z 1 = (x.1 2 : ℂ) + (x.1 3 : ℂ) * Complex.I := by
    dsimp only [z]
    rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
      euclideanFin4EquivComplexFin2_apply_one]
  have hw0 : w 0 = (x.1 0 : ℂ) + (-x.1 1 : ℂ) * Complex.I := by
    dsimp only [w]
    rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
      euclideanFin4EquivComplexFin2_apply_zero, rotS3One_apply_coe]
    simp
  have hw1 : w 1 = (-x.1 2 : ℂ) + (x.1 3 : ℂ) * Complex.I := by
    dsimp only [w]
    rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
      euclideanFin4EquivComplexFin2_apply_one, rotS3One_apply_coe]
    simp
  fin_cases i
  · change ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = ‖w 0‖ ^ 2 - ‖w 1‖ ^ 2
    rw [hz0, hz1, hw0, hw1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
  · change -(2 * (star (z 0) * z 1).re) = 2 * (star (w 0) * w 1).re
    rw [hz0, hz1, hw0, hw1]
    simp only [Complex.star_def, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_re, Complex.neg_im]
    ring
  · change 2 * (star (z 0) * z 1).im = 2 * (star (w 0) * w 1).im
    rw [hz0, hz1, hw0, hw1]
    simp only [Complex.star_def, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_re, Complex.neg_im]
    ring

private lemma map_rotS3One_eq_id (a : π_ 3 S3 (sphereNorthPole 3)) :
    HomotopyGroup.map rotS3One rotS3One_northPole a = a := by
  have heq := congrFun (HomotopyGroup.map_eq_of_homotopicRel (N := Fin 3)
    (rfl : ContinuousMap.id S3 (sphereNorthPole 3) = sphereNorthPole 3)
    (mem_singleton _) ⟨rotS3Homotopy⟩) a
  exact heq.symm.trans (HomotopyGroup.map_id_apply a)

private lemma map_reflS2_hopfBase (a : π_ 3 S2 hopfBase) :
    HomotopyGroup.map reflS2 reflS2_hopfBase a = a := by
  have hgen : HomotopyGroup.map reflS2 reflS2_hopfBase euclideanHopfClass = euclideanHopfClass := by
    rw [← map_euclideanHopfMap_sphereFundamentalClass]
    have hL : HomotopyGroup.map reflS2 reflS2_hopfBase
        (HomotopyGroup.map euclideanHopfMap rfl (sphereFundamentalClass 2)) =
        HomotopyGroup.map (reflS2.comp euclideanHopfMap) reflS2_hopfBase
          (sphereFundamentalClass 2) :=
      HomotopyGroup.map_comp_apply reflS2 reflS2_hopfBase euclideanHopfMap rfl _
    have hR : HomotopyGroup.map (euclideanHopfMap.comp rotS3One)
        (congrArg euclideanHopfMap rotS3One_northPole) (sphereFundamentalClass 2) =
        HomotopyGroup.map euclideanHopfMap rfl
          (HomotopyGroup.map rotS3One rotS3One_northPole (sphereFundamentalClass 2)) :=
      (HomotopyGroup.map_comp_apply euclideanHopfMap rfl rotS3One rotS3One_northPole _).symm
    rw [hL, HomotopyGroup.map_congr reflS2_comp_euclideanHopfMap reflS2_hopfBase
      (congrArg euclideanHopfMap rotS3One_northPole) _, hR, map_rotS3One_eq_id]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
    (eq_top_iff.1 zpowers_euclideanHopfClass (Subgroup.mem_top a))
  rw [← hm]
  change HomotopyGroup.mapHom (N := Fin 3) reflS2 reflS2_hopfBase (euclideanHopfClass ^ m) = _
  rw [map_zpow]
  change (HomotopyGroup.map reflS2 reflS2_hopfBase euclideanHopfClass) ^ m = _
  rw [hgen]

private def meridianVec (t : I) : E3 :=
  !₂[-Real.cos (Real.pi / 2 * (t : ℝ)), 0, Real.sin (Real.pi / 2 * (t : ℝ))]

private lemma norm_meridianVec (t : I) : ‖meridianVec t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hcs := Real.cos_sq_add_sin_sq (Real.pi / 2 * (t : ℝ))
  change (-Real.cos (Real.pi / 2 * (t : ℝ))) ^ 2 + (0 : ℝ) ^ 2 +
    (Real.sin (Real.pi / 2 * (t : ℝ))) ^ 2 = 1
  linarith

private def meridianPath : Path hopfBase (sphereNorthPole 2) where
  toFun t := ⟨meridianVec t, mem_sphere_zero_iff_norm.2 (norm_meridianVec t)⟩
  continuous_toFun := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop))
    (fun t ↦ mem_sphere_zero_iff_norm.2 (norm_meridianVec t))
  source' := Subtype.ext <| by
    rw [hopfBase_coe]
    exact PiLp.ext fun i ↦ by fin_cases i <;> simp [meridianVec]
  target' := Subtype.ext <| PiLp.ext fun i ↦ by fin_cases i <;> simp [meridianVec]

private lemma reflS2_meridianPath (t : I) : reflS2 (meridianPath t) = meridianPath t :=
  Subtype.ext <| (reflS2_apply_coe _).trans <|
    PiLp.ext fun i ↦ by fin_cases i <;> simp [meridianPath, meridianVec]

private lemma map_homotopyGroupEquivOfPath_of_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₁ x₂ : X} {y₁ y₂ : Y} (F : C(X, Y)) (γ : Path x₁ x₂)
    (δ : Path y₁ y₂) (h₁ : F x₁ = y₁) (h₂ : F x₂ = y₂) (hγ : ∀ t : I, F (γ t) = δ t)
    (b : π_ 3 X x₁) :
    HomotopyGroup.map F h₂ (homotopyGroupEquivOfPath γ b) =
      homotopyGroupEquivOfPath δ (HomotopyGroup.map F h₁ b) := by
  subst h₁ h₂
  have hpath : γ.map F.continuous = δ := Path.ext (funext hγ)
  rw [← hpath]
  exact map_homotopyGroupEquivOfPath F γ b

/-- **Hopf Reflection Law on `π₃(S²)`** (`\label{thm:sct-me-hopf-refl}`):
the coordinate reflection `reflS2` acts as the identity on `π₃(S², sphereNorthPole 2)`. -/
theorem map_reflS2_pi3_eq_id
    (a : π_ 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (sphereNorthPole 2)) :
    HomotopyGroup.map reflS2 reflS2_northPole a = a := by
  obtain ⟨b, rfl⟩ := (homotopyGroupEquivOfPath (N := Fin 3) meridianPath).surjective a
  rw [map_homotopyGroupEquivOfPath_of_eq reflS2 meridianPath meridianPath reflS2_hopfBase
    reflS2_northPole reflS2_meridianPath b, map_reflS2_hopfBase b]

/-- Suspension coinversion on `S²` conjugated along `sphereSuspHomeo 0 : Σ S¹ ≃ₜ S²`
(`\label{def:sct-me-refl}`). -/
def sphereTwoCoinv :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (⟨sphereSuspHomeo 0, (sphereSuspHomeo 0).continuous⟩ : C(_, _)).comp
    ((ReducedSuspension.coinv (sphereNorthPole 1)).comp
      ⟨(sphereSuspHomeo 0).symm, (sphereSuspHomeo 0).symm.continuous⟩)

@[simp]
theorem sphereTwoCoinv_northPole : sphereTwoCoinv (sphereNorthPole 2) = sphereNorthPole 2 := by
  change sphereSuspHomeo 0 (ReducedSuspension.coinv (sphereNorthPole 1)
    ((sphereSuspHomeo 0).symm (sphereNorthPole 2))) = _
  rw [(sphereSuspHomeo 0).symm_apply_eq.2 (sphereSuspHomeo_basepoint 0).symm,
    ReducedSuspension.coinv_basepoint, sphereSuspHomeo_basepoint]

/-- `reflS2` is pointed-homotopic to `sphereTwoCoinv` on `(S², sphereNorthPole 2)`
(`\label{lem:sct-me-refl-coinv}`). -/
theorem reflS2_homotopicRel_sphereTwoCoinv :
    reflS2.HomotopicRel sphereTwoCoinv {sphereNorthPole 2} := by
  have hS : ∀ k < 2, Subsingleton (HomotopyGroup (Fin k) S2 (sphereNorthPole 2)) := fun k hk ↦
    subsingleton_homotopyGroup_sphere_of_lt (n := 2) (by simp) (by simpa using hk) _
  let eHur := HomotopyGroup.hurewiczAddEquiv hS
  let g0 : π_ 2 S2 (sphereNorthPole 2) := ⟦sphereGenLoop 2⟧
  have hRefl_H : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom reflS2) = (-1 : ℤ) • 𝟙 _ := by
    have hdeg : reflS2.sphereDegree = -1 :=
      ContinuousMap.sphereDegree_reflection reflS2Vec_ne_zero
    have hmap := reflS2.singularHomologyMap_eq_sphereDegree_smul
      (hE := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    rw [hdeg] at hmap
    exact ModuleCat.hom_ext hmap
  have hRefl_pi : HomotopyGroup.map reflS2 reflS2_northPole g0 = g0⁻¹ := by
    apply Additive.ofMul.injective
    apply eHur.injective
    rw [ofMul_inv, map_neg, HomotopyGroup.hurewiczAddEquiv_apply,
      HomotopyGroup.hurewiczAddEquiv_apply, HomotopyGroup.hurewiczHom_apply,
      HomotopyGroup.hurewiczHom_apply, toMul_ofMul, toMul_ofMul,
      HomotopyGroup.hurewicz_map, hRefl_H, Preadditive.comp_zsmul, Category.comp_id,
      neg_one_zsmul]
    rfl
  have hmk : ∀ (f : C(S2, S2)) (hf : f (sphereNorthPole 2) = sphereNorthPole 2),
      HomotopyGroup.sphereEquiv 2 S2 (sphereNorthPole 2)
        (HomotopyGroup.map f hf g0) = PointedHomotopySet.mk ⟨f, hf⟩ := fun f hf ↦ by
    rw [show g0 = ⟦sphereGenLoop 2⟧ from rfl, HomotopyGroup.map_mk,
      HomotopyGroup.sphereEquiv_mk, ← PointedHomotopySet.mk_def]
    refine congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun y ↦ ?_
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective 2 y
    rw [GenLoop.coe_sphereEquiv_apply, GenLoop.toSphere_cubeToSphere, GenLoop.map_apply,
      sphereGenLoop_apply]
  have hCoinv_pi : HomotopyGroup.map sphereTwoCoinv sphereTwoCoinv_northPole g0 = g0⁻¹ := by
    let eS := sphereSuspHomeo 0
    let u0 := (sphereSuspMulEquivPi 0 S2 (sphereNorthPole 2)).symm g0
    have hu0 : u0 = PointedHomotopySet.mk ⟨⟨eS, eS.continuous⟩, sphereSuspHomeo_basepoint 0⟩ := by
      apply (sphereSuspMulEquivPi 0 S2 (sphereNorthPole 2)).injective
      rw [MulEquiv.apply_symm_apply]
      apply (HomotopyGroup.sphereEquiv 2 S2 (sphereNorthPole 2)).injective
      rw [sphereEquiv_sphereSuspMulEquivPi (k := 0) (Y := S2) (y₀ := sphereNorthPole 2),
        PointedHomotopySet.mapLeft_mk]
      have hgen : HomotopyGroup.sphereEquiv 2 S2 (sphereNorthPole 2) g0 =
          PointedHomotopySet.mk ⟨ContinuousMap.id S2, rfl⟩ := by
        rw [show g0 = ⟦sphereGenLoop 2⟧ from rfl, HomotopyGroup.sphereEquiv_mk,
          ← PointedHomotopySet.mk_def]
        refine congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun y ↦ ?_
        obtain ⟨z, rfl⟩ := cubeToSphere_surjective 2 y
        rw [GenLoop.coe_sphereEquiv_apply, GenLoop.toSphere_cubeToSphere, sphereGenLoop_apply]
        rfl
      rw [hgen]
      exact congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun y ↦
        (eS.apply_symm_apply y).symm
    apply (HomotopyGroup.sphereEquiv 2 S2 (sphereNorthPole 2)).injective
    rw [hmk sphereTwoCoinv sphereTwoCoinv_northPole]
    have h2 : g0⁻¹ = sphereSuspMulEquivPi 0 S2 (sphereNorthPole 2) u0⁻¹ := by
      rw [map_inv (sphereSuspMulEquivPi 0 S2 (sphereNorthPole 2)), MulEquiv.apply_symm_apply]
    rw [h2, sphereEquiv_sphereSuspMulEquivPi, PointedHomotopySet.inv_eq_mapLeft_coinv, hu0,
      PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mapLeft_mk]
    rfl
  have heq : HomotopyGroup.sphereEquiv 2 S2 (sphereNorthPole 2)
      (HomotopyGroup.map reflS2 reflS2_northPole g0) =
      HomotopyGroup.sphereEquiv 2 S2 (sphereNorthPole 2)
      (HomotopyGroup.map sphereTwoCoinv sphereTwoCoinv_northPole g0) := by
    rw [hRefl_pi, hCoinv_pi]
  rw [hmk reflS2 reflS2_northPole, hmk sphereTwoCoinv sphereTwoCoinv_northPole] at heq
  exact PointedHomotopySet.mk_eq_mk_iff.1 heq

/-- Suspension coinversion `sphereTwoCoinv` acts as the identity on `π₃(S², sphereNorthPole 2)`
(`\label{thm:sct-me-hopf-refl}`). -/
theorem map_sphereTwoCoinv_pi3_eq_id
    (a : π_ 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (sphereNorthPole 2)) :
    HomotopyGroup.map sphereTwoCoinv sphereTwoCoinv_northPole a = a := by
  have heq := congrFun (HomotopyGroup.map_eq_of_homotopicRel (N := Fin 3)
    reflS2_northPole (mem_singleton _) reflS2_homotopicRel_sphereTwoCoinv) a
  exact heq.symm.trans (map_reflS2_pi3_eq_id a)

end HopfReflection

/-! ### 2. Relative Hurewicz Surjectivity `π₃(S²) ↠ π₃(P³(d))` -/

section MooreThreeSurjectivity

private lemma card_fin3 : Fintype.card (Fin 3) = 1 + 1 + 1 := Fintype.card_fin 3

private lemma subsingleton_H3_coneSub3 {d : ℕ} (hd : d ≠ 0) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (sphereMappingCone (sphereDegreeMap 1 d)))) := by
  let _ := sphereMappingConeCWComplex card_fin3 (sphereDegreeMap 1 d)
  have _ := finite_sphereMappingConeCWComplex card_fin3 (sphereDegreeMap 1 d)
  let C := sphereMappingCone (sphereDegreeMap 1 d)
  let K := cellularChainComplex C (ModuleCat.of ℤ ℤ)
  have hIso := cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of ℤ ℤ) 3
  suffices hsub : Subsingleton (K.homology 3) from
    (ConcreteCategory.bijective_of_isIso hIso.inv).1.subsingleton
  let _ := sphereCWComplex card_fin3
  have _ := finite_sphereCWComplex card_fin3
  have _ := FiniteType.finite_cell (C := Metric.sphere (0 : E3) 1) (D := ∅) 2
  have hc : Nat.card (cell (Metric.sphere (0 : E3) 1) 2) = 1 := by
    simpa using nat_card_cell_sphereCWComplex card_fin3 2
  let i2 : cell (Metric.sphere (0 : E3) 1) 2 :=
    Classical.choice (Nat.card_pos_iff.1 (by omega)).1
  let eTop := sphereMappingConeTopCoord card_fin3 ℤ (sphereDegreeMap 1 d)
  let eSph := sphereMappingConeSphereCoord card_fin3 ℤ (EuclideanSpace.basisFun (Fin 3) ℝ) i2
    (sphereDegreeMap 1 d)
  have hd_form := sphereMappingConeSphereCoord_d card_fin3 ℤ (EuclideanSpace.basisFun (Fin 3) ℝ)
    i2 (sphereDegreeMap 1 d) (d : ℤ)
    (reducedSingularHomologyTopCatSphereIso_inv_comp_sphereDegreeMap ℤ 1 d)
  have hd_inj : Function.Injective (K.d 3 2).hom := fun x y hxy ↦ by
    have h1 : eSph ((K.d 3 2).hom x) = eSph ((K.d 3 2).hom y) := congrArg eSph hxy
    rw [hd_form, hd_form] at h1
    exact eTop.injective (mul_right_cancel₀ (Int.natCast_ne_zero.2 hd) h1)
  have hcyc0 : Subsingleton (K.cycles 3) := ⟨fun a b ↦ by
    apply (ModuleCat.mono_iff_injective (K.iCycles 3)).1 inferInstance
    apply hd_inj
    have hz (w : K.cycles 3) : (K.iCycles 3 ≫ K.d 3 2).hom w = 0 := by
      rw [HomologicalComplex.iCycles_d]
      rfl
    exact (hz a).trans (hz b).symm⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective K 3 u
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective K 3 v
  rw [Subsingleton.elim a b]

private def coneSub3SphereIncl (d : ℕ) :
    C(S2, sphereMappingCone (sphereDegreeMap 1 d)) :=
  ⟨fun a ↦ ⟨(a.1, 0), (mem_sphereMappingCone _).2 (Or.inl ⟨a.1, a.2, rfl⟩)⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

private abbrev coneSub3Base (d : ℕ) : sphereMappingCone (sphereDegreeMap 1 d) :=
  coneSub3SphereIncl d (sphereNorthPole 2)

private theorem surjective_homotopyGroupMap_coneSub3SphereIncl {d : ℕ} (hd : d ≠ 0) :
    Function.Surjective (HomotopyGroup.map (N := Fin 3) (coneSub3SphereIncl d)
      (rfl : coneSub3SphereIncl d (sphereNorthPole 2) = coneSub3Base d)) := by
  let _ := sphereMappingConeCWComplex card_fin3 (sphereDegreeMap 1 d)
  let Y : TopCat.{0} := TopCat.of (sphereMappingCone (sphereDegreeMap 1 d))
  let sk3 := skeletonLT (sphereMappingCone (sphereDegreeMap 1 d)) (3 : ℕ∞)
  have hSkSub : (sk3 : Set (E3 × E3)) ⊆ sphereMappingCone (sphereDegreeMap 1 d) :=
    Subcomplex.subset_complex sk3
  have hSkEq : (sk3 : Set (E3 × E3)) =
      (fun a ↦ (a, (0 : E3))) '' Metric.sphere (0 : E3) 1 :=
    coe_skeletonLT_sphereMappingCone card_fin3 (sphereDegreeMap 1 d)
  let B : Set Y := Subtype.val ⁻¹' (sk3 : Set (E3 × E3))
  have hmemB (a : S2) : coneSub3SphereIncl d a ∈ B := by
    change ((a : E3), (0 : E3)) ∈ (sk3 : Set (E3 × E3))
    rw [hSkEq]
    exact ⟨a.1, a.2, rfl⟩
  have hmemS2 (p : B) : p.1.1.1 ∈ Metric.sphere (0 : E3) 1 := by
    have hp : p.1.1 ∈ (sk3 : Set (E3 × E3)) := p.2
    rw [hSkEq] at hp
    rcases hp with ⟨a, ha, hpa⟩
    simpa [← hpa] using ha
  let hB_homeo : S2 ≃ₜ B :=
    { toFun := fun a ↦ ⟨coneSub3SphereIncl d a, hmemB a⟩
      invFun := fun p ↦ ⟨p.1.1.1, hmemS2 p⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext <| Subtype.ext <| by
        have hp : p.1.1 ∈ (sk3 : Set (E3 × E3)) := p.2
        rw [hSkEq] at hp
        rcases hp with ⟨a, -, hpa⟩
        exact Prod.ext rfl (show (0 : E3) = p.1.1.2 from congrArg Prod.snd hpa)
      continuous_toFun := (coneSub3SphereIncl d).continuous.subtype_mk hmemB
      continuous_invFun := (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hmemS2 }
  let b0 : B := hB_homeo (sphereNorthPole 2)
  have _ : PathConnectedSpace S2 := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 (by norm_num))
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hBpc : IsPathConnected (univ : Set B) := by
    have h1 := (hB_homeo.isPathConnected_image (s := univ)).2 (isPathConnected_univ (X := S2))
    rwa [Set.image_univ, Homeomorph.range_coe] at h1
  have _ : PathConnectedSpace B := pathConnectedSpace_iff_univ.2 hBpc
  have _ : Subsingleton (FundamentalGroup S2 (sphereNorthPole 2)) := by
    have _ : Subsingleton (π_ 1 S2 (sphereNorthPole 2)) :=
      subsingleton_homotopyGroup_sphere_of_lt (n := 2) (by simp) (by simp) _
    exact HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toEquiv.subsingleton
  have _ : Subsingleton (FundamentalGroup B b0) :=
    (FundamentalGroup.homeomorphMulEquiv hB_homeo (sphereNorthPole 2)).symm.toEquiv.subsingleton
  have _ : SimplyConnectedSpace B := simplyConnectedSpace_of_subsingleton_fundamentalGroup b0
  have hJoined : ∀ y : Y, ∃ a ∈ B, Joined y a := fun y ↦ by
    obtain ⟨w, hw⟩ := exists_joined_skeletonLT (C := sphereMappingCone (sphereDegreeMap 1 d))
      (n := 2) rfl hSkSub y
    exact ⟨⟨w.1, hSkSub w.2⟩, w.2, hw.symm⟩
  let P : BasedTopPair := ⟨TopPair.ofSubset B, b0⟩
  have hRelSub : ∀ k : ℕ, k < 2 →
      Subsingleton (RelHomotopyGroup (Fin k) P) := fun k hk ↦ by
    let ePair : P ≅
        BasedTopPair.mk (TopPair.ofInclusion (X := TopCat.of (E3 × E3)) hSkSub)
          ⟨b0.1.1, b0.2⟩ :=
      { hom :=
          { toTopPairHom :=
              TopPair.ofHom (𝟙 Y)
                (TopCat.ofHom ⟨fun p ↦ ⟨p.1.1, p.2⟩,
                  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩)
                (TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl)
            map_basepoint := rfl }
        inv :=
          { toTopPairHom :=
              TopPair.ofHom (𝟙 Y)
                (TopCat.ofHom ⟨fun p ↦ ⟨⟨p.1, hSkSub p.2⟩, p.2⟩,
                  (continuous_subtype_val.subtype_mk _).subtype_mk _⟩)
                (TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl)
            map_basepoint := rfl }
        hom_inv_id := BasedTopPair.hom_ext (TopPair.hom_ext_of_fst _ rfl)
        inv_hom_id := BasedTopPair.hom_ext (TopPair.hom_ext_of_fst _ rfl) }
    have hSk := subsingleton_relHomotopyGroup_skeletonLT
      (C := sphereMappingCone (sphereDegreeMap 1 d)) (N := Fin k) (n := 2)
      (by simpa using hk) rfl hSkSub ⟨b0.1.1, b0.2⟩
    have hinj : Function.Injective (RelHomotopyGroup.map (N := Fin k) ePair.hom) := fun u v huv ↦ by
      have hleft (w) : RelHomotopyGroup.map (N := Fin k) ePair.inv
          (RelHomotopyGroup.map (N := Fin k) ePair.hom w) = w := by
        rw [← Function.comp_apply (f := RelHomotopyGroup.map ePair.inv),
          ← RelHomotopyGroup.map_comp, ePair.hom_inv_id, RelHomotopyGroup.map_id, id_eq]
      rw [← hleft u, ← hleft v, huv]
    exact ⟨fun u v ↦ hinj (hSk.elim _ _)⟩
  have hInjHur := RelHomotopyGroup.injective_hurewiczIntHom_of_simplyConnected
    (Y := Y) (B := B) b0 (n := 1) hJoined hRelSub
  have hH3Sub := subsingleton_H3_coneSub3 hd
  intro α
  let αOpt : HomotopyGroup (Option (Fin 2)) P.pair.fst (P.pair.map P.basepoint) :=
    HomotopyGroup.congrEquiv (finSuccEquiv 2) α
  have hrel0 : RelHomotopyGroup.ofHomotopyGroup αOpt =
      (default : RelHomotopyGroup (Fin 2) P) := by
    have hhur : RelHomotopyGroup.hurewiczIntHom P 1
        (Additive.ofMul (RelHomotopyGroup.ofHomotopyGroup αOpt)) = 0 := by
      rw [RelHomotopyGroup.hurewiczIntHom_apply, toMul_ofMul,
        RelHomotopyGroup.hurewicz_ofHomotopyGroup]
      have hzero : (HomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) 2
          ((HomotopyGroup.congrEquiv (finSuccEquiv 2)).symm αOpt)).hom 1 = 0 := hH3Sub.elim _ 0
      exact (congrArg (P.pair.singularHomologyπ (ModuleCat.of ℤ ℤ) 3).hom hzero).trans (map_zero _)
    exact (Additive.ofMul.injective (hInjHur (hhur.trans (map_zero _).symm))).trans
      RelHomotopyGroup.one_eq_default
  obtain ⟨βOpt, hβOpt⟩ := RelHomotopyGroup.mem_range_homotopyGroupMap_iff.2 hrel0
  let βB : π_ 3 P.pair.snd P.basepoint := (HomotopyGroup.congrEquiv (finSuccEquiv 2)).symm βOpt
  let hBSnd : S2 ≃ₜ P.pair.snd := hB_homeo
  let β : π_ 3 S2 (sphereNorthPole 2) :=
    (HomotopyGroup.homeomorphMulEquiv hBSnd (sphereNorthPole 2)).symm βB
  refine ⟨β, ?_⟩
  have hfac : coneSub3SphereIncl d =
      P.pair.map.hom.comp ⟨hBSnd, hBSnd.continuous⟩ := ContinuousMap.ext fun _ ↦ rfl
  have happly : HomotopyGroup.map ⟨hBSnd, hBSnd.continuous⟩ rfl β = βB :=
    (HomotopyGroup.homeomorphMulEquiv hBSnd (sphereNorthPole 2)).apply_symm_apply βB
  have h1 : HomotopyGroup.map (coneSub3SphereIncl d) rfl β =
      HomotopyGroup.map P.pair.map.hom rfl βB :=
    (HomotopyGroup.map_congr hfac rfl rfl β).trans
      ((HomotopyGroup.map_comp_apply P.pair.map.hom rfl ⟨hBSnd, hBSnd.continuous⟩ rfl β).symm.trans
        (congrArg (HomotopyGroup.map P.pair.map.hom rfl) happly))
  rw [h1]
  apply (HomotopyGroup.congrEquiv (finSuccEquiv 2)).injective
  rw [← HomotopyGroup.map_congrEquiv]
  change HomotopyGroup.map P.pair.map.hom rfl
      (HomotopyGroup.congrEquiv (finSuccEquiv 2)
        ((HomotopyGroup.congrEquiv (finSuccEquiv 2)).symm βOpt)) = αOpt
  rw [Equiv.apply_symm_apply, hβOpt]

section DiskCollapseRightInv

private def north3 : E3 := (sphereNorthPole 2 : E3)

private def horiz3 (x : E3) : E3 := x - (x 2) • north3

private lemma norm_sq_decomp3 (x : E3) : ‖horiz3 x‖ ^ 2 + (x 2) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp [horiz3, north3]

private def vertCeil3 (x : E3) : ℝ := √(1 - ‖horiz3 x‖ ^ 2)

private def diskCollapse3 (x : E3) : E3 :=
  horiz3 x + (min (vertCeil3 x) (2 * x 2 + vertCeil3 x)) • north3

private lemma continuous_diskCollapse3 : Continuous diskCollapse3 := by
  unfold diskCollapse3 vertCeil3 horiz3
  fun_prop

private lemma norm_diskCollapse3_le_one {x : E3} (hx : ‖x‖ ≤ 1) : ‖diskCollapse3 x‖ ≤ 1 := by
  have hdecomp := norm_sq_decomp3 x
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hy2 : ‖horiz3 x‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 2)]
  have hLsq : (vertCeil3 x) ^ 2 = 1 - ‖horiz3 x‖ ^ 2 := Real.sq_sqrt (by linarith)
  have hLnn : 0 ≤ vertCeil3 x := Real.sqrt_nonneg _
  have hh_ge : -(vertCeil3 x) ≤ x 2 := by
    nlinarith [sq_abs (x 2), abs_le_of_sq_le_sq' (by nlinarith) hLnn]
  set v := min (vertCeil3 x) (2 * x 2 + vertCeil3 x)
  have hv_sq : v ^ 2 ≤ (vertCeil3 x) ^ 2 := by
    have := min_le_left (vertCeil3 x) (2 * x 2 + vertCeil3 x)
    have : -(vertCeil3 x) ≤ v := le_min (by linarith) (by linarith)
    nlinarith
  have hnorm_sq : ‖diskCollapse3 x‖ ^ 2 = ‖horiz3 x‖ ^ 2 + v ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [diskCollapse3, horiz3, north3, v]
  nlinarith [norm_nonneg (diskCollapse3 x)]

private lemma diskCollapse3_of_norm_eq_one {x : E3} (hx : ‖x‖ = 1) : diskCollapse3 x = x := by
  have hdecomp := norm_sq_decomp3 x
  have hLsq : (vertCeil3 x) ^ 2 = 1 - ‖horiz3 x‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (x 2)])
  have hLnn : 0 ≤ vertCeil3 x := Real.sqrt_nonneg _
  have hh_sq : (x 2) ^ 2 = (vertCeil3 x) ^ 2 := by
    rw [hx, one_pow] at hdecomp
    linarith
  have hmin : min (vertCeil3 x) (2 * x 2 + vertCeil3 x) = x 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hh_sq with hpos | hneg
    · rw [hpos]
      exact min_eq_left (by linarith)
    · rw [hneg, min_eq_right (by linarith)]
      ring
  simp only [diskCollapse3, hmin, horiz3, sub_add_cancel]

private lemma diskCollapse3_radial (u : I) : diskCollapse3 ((u : ℝ) • north3) = north3 := by
  have hhoriz : horiz3 ((u : ℝ) • north3) = 0 := by
    ext i
    fin_cases i <;> simp [horiz3, north3]
  have hL : vertCeil3 ((u : ℝ) • north3) = 1 := by simp [vertCeil3, hhoriz]
  simp only [diskCollapse3, hhoriz, zero_add, hL]
  have h2 : ((u : ℝ) • north3) 2 = (u : ℝ) := by simp [north3]
  rw [h2, min_eq_left (by linarith [u.2.1]), one_smul]

private def polar3 : C(I × S2, closedBall (0 : E3) 1) where
  toFun p := ⟨(p.1 : ℝ) • (p.2 : E3), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1,
      norm_eq_of_mem_sphere p.2, mul_one]
    exact p.1.2.2⟩
  continuous_toFun := by fun_prop

private lemma isQuotientMap_polar3 : IsQuotientMap polar3 := by
  refine polar3.continuous.isClosedMap.isQuotientMap polar3.continuous fun ⟨x, hx⟩ ↦ ?_
  rw [mem_closedBall_zero_iff] at hx
  by_cases hx0 : x = 0
  · exact ⟨(0, sphereNorthPole 2), Subtype.ext (by simp [polar3, hx0])⟩
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine ⟨(⟨‖x‖, hpos.le, hx⟩, ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']⟩),
      Subtype.ext (by simp [polar3, smul_smul, mul_inv_cancel₀ hpos.ne'])⟩

private def diskH3 : C(I × closedBall (0 : E3) 1, closedBall (0 : E3) 1) :=
  ⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • diskCollapse3 p.2.1,
      mem_closedBall_zero_iff.2 <| by
        have h1 := mem_closedBall_zero_iff.1 p.2.2
        have h2 := norm_diskCollapse3_le_one h1
        have ht1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.2 p.1.2.2
        calc ‖(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • diskCollapse3 p.2.1‖
            ≤ ‖(1 - (p.1 : ℝ)) • p.2.1‖ + ‖(p.1 : ℝ) • diskCollapse3 p.2.1‖ := norm_add_le _ _
          _ = (1 - (p.1 : ℝ)) * ‖p.2.1‖ + (p.1 : ℝ) * ‖diskCollapse3 p.2.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg p.1.2.1]
          _ ≤ (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * 1 := by nlinarith [p.1.2.1]
          _ = 1 := by ring⟩,
    Continuous.subtype_mk (by
      have hψ : Continuous fun p : I × closedBall (0 : E3) 1 ↦ diskCollapse3 p.2.1 :=
        continuous_diskCollapse3.comp (continuous_subtype_val.comp continuous_snd)
      fun_prop) _⟩

private lemma diskH3_sphere (τ : I) (u : S2) :
    diskH3 (τ, ⟨u.1, mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere u).le⟩) =
      ⟨u.1, mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere u).le⟩ := by
  apply Subtype.ext
  change (1 - (τ : ℝ)) • u.1 + (τ : ℝ) • diskCollapse3 u.1 = u.1
  rw [diskCollapse3_of_norm_eq_one (norm_eq_of_mem_sphere u), ← add_smul, sub_add_cancel, one_smul]

private lemma diskH3_radial (τ u : I) :
    diskH3 (τ, polar3 (u, sphereNorthPole 2)) =
      polar3 (⟨(1 - (τ : ℝ)) * (u : ℝ) + (τ : ℝ),
        by nlinarith [τ.2.1, τ.2.2, u.2.1], by nlinarith [τ.2.1, τ.2.2, u.2.2]⟩,
        sphereNorthPole 2) := by
  apply Subtype.ext
  change (1 - (τ : ℝ)) • ((u : ℝ) • north3) + (τ : ℝ) • diskCollapse3 ((u : ℝ) • north3) = _
  rw [diskCollapse3_radial u, smul_smul, ← add_smul]
  rfl

private lemma exists_coneSub3_retract (d : ℕ) :
    ∃ (toC : C(sphereMappingCone (sphereDegreeMap 1 d), MC 1 d))
      (fromC : C(MC 1 d, sphereMappingCone (sphereDegreeMap 1 d))),
      toC.comp (coneSub3SphereIncl d) =
        ReducedMappingCone.mkBase (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d) ∧
      fromC (mcBase 1 d) = coneSub3Base d ∧
      (toC.comp fromC).HomotopicRel (ContinuousMap.id (MC 1 d)) {mcBase 1 d} := by
  let f := sphereDegreeMap 1 d
  let hf := sphereDegreeMap_northPole 1 d
  let s₀ := sphereNorthPole 2
  have hfacPolar : Function.FactorsThrough (ReducedMappingCone.mkCyl f hf) polar3 := by
    rintro ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ h
    have hv : (t₁ : ℝ) • (u₁ : E3) = (t₂ : ℝ) • (u₂ : E3) := congrArg Subtype.val h
    have ht : t₁ = t₂ := by
      ext
      simpa [norm_smul, Real.norm_of_nonneg t₁.2.1, Real.norm_of_nonneg t₂.2.1,
        norm_eq_of_mem_sphere] using congrArg norm hv
    subst ht
    by_cases ht0 : t₁ = 0
    · subst ht0
      simp
    · rw [Subtype.ext (smul_right_injective _ (fun h0 ↦ ht0 (Subtype.ext h0)) hv)]
  let toDisk : C(closedBall (0 : E3) 1, MC 1 d) :=
    isQuotientMap_polar3.lift (ReducedMappingCone.mkCyl f hf) hfacPolar
  have htoDisk (t : I) (u : S2) : toDisk (polar3 (t, u)) = ReducedMappingCone.mkCyl f hf (t, u) :=
    DFunLike.congr_fun (isQuotientMap_polar3.lift_comp _ hfacPolar) (t, u)
  let cover : C(S2 ⊕ closedBall (0 : E3) 1, sphereMappingCone f) :=
    ⟨Sum.elim (coneSub3SphereIncl d)
      (fun x ↦ ⟨sphereMappingConeDiskMap f x.1,
        (mem_sphereMappingCone f).2 (Or.inr ⟨x.1, x.2, rfl⟩)⟩),
      Continuous.sumElim (coneSub3SphereIncl d).continuous
        (((continuous_sphereMappingConeDiskMap f).comp continuous_subtype_val).subtype_mk _)⟩
  have hqCover : IsQuotientMap cover :=
    cover.continuous.isClosedMap.isQuotientMap cover.continuous fun ⟨p, hp⟩ ↦ by
      rcases (mem_sphereMappingCone f).1 hp with ⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩
      · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  have hbase_disk {a : S2} {x : closedBall (0 : E3) 1}
      (hax : ((a : E3), (0 : E3)) = sphereMappingConeDiskMap f x.1) :
      ReducedMappingCone.mkBase f hf a = toDisk x := by
    have hx1 : ‖x.1‖ = 1 := by
      simpa [norm_sphereMappingConeDiskMap_fst, norm_eq_of_mem_sphere] using
        (congrArg (fun p ↦ ‖p.1‖) hax).symm
    let ux : S2 := ⟨x.1, mem_sphere_zero_iff_norm.2 hx1⟩
    have hfx : a = f ux := Subtype.ext <| by
      have h1 := congrArg Prod.fst hax
      rw [sphereMappingConeDiskMap_coe_sphere f ux] at h1
      exact h1
    rw [show x = polar3 (1, ux) from Subtype.ext (by simp [polar3, ux]),
      htoDisk, ReducedMappingCone.mkCyl_one, hfx]
  let toRaw : C(S2 ⊕ closedBall (0 : E3) 1, MC 1 d) :=
    ⟨Sum.elim (ReducedMappingCone.mkBase f hf) toDisk,
      (ReducedMappingCone.mkBase f hf).continuous.sumElim toDisk.continuous⟩
  have hfacCover : Function.FactorsThrough toRaw cover := by
    intro p q hpq
    have hval : (cover p).1 = (cover q).1 := congrArg Subtype.val hpq
    cases p with
    | inl a =>
      cases q with
      | inl b =>
        exact congrArg (ReducedMappingCone.mkBase f hf) (Subtype.ext (congrArg Prod.fst hval))
      | inr x => exact hbase_disk hval
    | inr x =>
      cases q with
      | inl b => exact (hbase_disk hval.symm).symm
      | inr y =>
        dsimp only [cover, ContinuousMap.coe_mk, Sum.elim_inr] at hval
        have hnorm : ‖x.1‖ = ‖y.1‖ := by
          simpa [norm_sphereMappingConeDiskMap_fst] using congrArg (fun p ↦ ‖p.1‖) hval
        rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hlt | hx1
        · have h2 : (1 - ‖x.1‖) • x.1 = (1 - ‖x.1‖) • y.1 := by
            simpa [sphereMappingConeDiskMap_snd, hnorm] using congrArg Prod.snd hval
          rw [Subtype.ext (smul_right_injective _ (sub_ne_zero.2 hlt.ne') h2)]
        · let ux : S2 := ⟨x.1, mem_sphere_zero_iff_norm.2 hx1⟩
          let uy : S2 := ⟨y.1, mem_sphere_zero_iff_norm.2 (hnorm.symm.trans hx1)⟩
          have hfx : f ux = f uy := Subtype.ext <| by
            have h1 := congrArg Prod.fst hval
            rw [sphereMappingConeDiskMap_coe_sphere f ux,
              sphereMappingConeDiskMap_coe_sphere f uy] at h1
            exact h1
          change toDisk x = toDisk y
          rw [show x = polar3 (1, ux) from Subtype.ext (by simp [polar3, ux]),
            show y = polar3 (1, uy) from Subtype.ext (by simp [polar3, uy]),
            htoDisk, htoDisk, ReducedMappingCone.mkCyl_one, ReducedMappingCone.mkCyl_one, hfx]
  let toC : C(sphereMappingCone f, MC 1 d) := hqCover.lift toRaw hfacCover
  have htoC_base (a) : toC (cover (Sum.inl a)) = ReducedMappingCone.mkBase f hf a :=
    DFunLike.congr_fun (hqCover.lift_comp toRaw hfacCover) (Sum.inl a)
  have htoC_disk (x) : toC (cover (Sum.inr x)) = toDisk x :=
    DFunLike.congr_fun (hqCover.lift_comp toRaw hfacCover) (Sum.inr x)
  let fromC : C(MC 1 d, sphereMappingCone f) :=
    ReducedMappingCone.lift
      ⟨fun p ↦ cover (Sum.inr (diskH3 (1, polar3 p))), by fun_prop⟩
      ⟨fun a ↦ cover (Sum.inl a), by fun_prop⟩
      (fun u ↦ Subtype.ext <| by
        have h0 : polar3 (0, u) = polar3 (0, s₀) := Subtype.ext (by simp [polar3])
        change sphereMappingConeDiskMap f (diskH3 (1, polar3 (0, u))).1 = ((s₀ : E3), 0)
        rw [h0, diskH3_radial 1 0]
        simpa [polar3, s₀, f, hf] using sphereMappingConeDiskMap_coe_sphere f s₀)
      (fun u ↦ Subtype.ext <| by
        have h1 : polar3 (1, u) = ⟨u.1, mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere u).le⟩ :=
          Subtype.ext (by simp [polar3])
        change sphereMappingConeDiskMap f (diskH3 (1, polar3 (1, u))).1 = _
        rw [h1, diskH3_sphere 1 u]
        exact sphereMappingConeDiskMap_coe_sphere f u)
      (fun t ↦ Subtype.ext <| by
        change sphereMappingConeDiskMap f (diskH3 (1, polar3 (t, s₀))).1 = ((s₀ : E3), 0)
        rw [diskH3_radial 1 t]
        simpa [polar3, s₀, f, hf] using sphereMappingConeDiskMap_coe_sphere f s₀)
  let hRight : C(I × MC 1 d, MC 1 d) :=
    ReducedMappingCone.liftProd (hf := hf)
      ⟨fun p ↦ toDisk (diskH3 (p.1, polar3 p.2)), by fun_prop⟩
      ⟨fun p ↦ ReducedMappingCone.mkBase f hf p.2, by fun_prop⟩
      (fun τ u ↦ by
        change toDisk (diskH3 (τ, polar3 (0, u))) = ReducedMappingCone.mkBase f hf s₀
        have h0 : polar3 (0, u) = polar3 (0, s₀) := Subtype.ext (by simp [polar3])
        rw [h0, diskH3_radial, htoDisk, ReducedMappingCone.mkCyl_basepoint,
          ReducedMappingCone.mkBase_basepoint])
      (fun τ u ↦ by
        change toDisk (diskH3 (τ, polar3 (1, u))) = ReducedMappingCone.mkBase f hf (f u)
        have h1 : polar3 (1, u) = ⟨u.1, mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere u).le⟩ :=
          Subtype.ext (by simp [polar3])
        rw [h1, diskH3_sphere, ← h1, htoDisk, ReducedMappingCone.mkCyl_one])
      (fun τ t ↦ by
        change toDisk (diskH3 (τ, polar3 (t, s₀))) = ReducedMappingCone.mkBase f hf s₀
        rw [diskH3_radial, htoDisk, ReducedMappingCone.mkCyl_basepoint,
          ReducedMappingCone.mkBase_basepoint])
  refine ⟨toC, fromC, ContinuousMap.ext fun a ↦ htoC_base a,
    ReducedMappingCone.lift_basepoint _ _ _ _ _, ContinuousMap.HomotopicRel.symm ⟨{
      toContinuousMap := hRight
      map_zero_left c := by
        induction c using ReducedMappingCone.ind with
        | cyl p =>
          change hRight (0, ReducedMappingCone.mkCyl f hf p) = _
          rw [ReducedMappingCone.liftProd_mkCyl]
          have h0 : diskH3 (0, polar3 p) = polar3 p := Subtype.ext <| by
            change (1 - (0 : ℝ)) • _ + (0 : ℝ) • _ = _
            simp
          change toDisk (diskH3 (0, polar3 p)) = _
          rw [h0, htoDisk]
          rfl
        | base a =>
          change hRight (0, ReducedMappingCone.mkBase f hf a) = _
          rw [ReducedMappingCone.liftProd_mkBase]
          rfl
      map_one_left c := by
        induction c using ReducedMappingCone.ind with
        | cyl p =>
          change hRight (1, ReducedMappingCone.mkCyl f hf p) = _
          rw [ReducedMappingCone.liftProd_mkCyl, ContinuousMap.comp_apply]
          change toDisk (diskH3 (1, polar3 p)) = toC (fromC (ReducedMappingCone.mkCyl f hf p))
          rw [show fromC (ReducedMappingCone.mkCyl f hf p) = cover (Sum.inr (diskH3 (1, polar3 p)))
            from ReducedMappingCone.lift_mkCyl _ _ _ _ _ p, htoC_disk]
        | base a =>
          change hRight (1, ReducedMappingCone.mkBase f hf a) = _
          rw [ReducedMappingCone.liftProd_mkBase, ContinuousMap.comp_apply]
          change ReducedMappingCone.mkBase f hf a = toC (fromC (ReducedMappingCone.mkBase f hf a))
          rw [show fromC (ReducedMappingCone.mkBase f hf a) = cover (Sum.inl a)
            from ReducedMappingCone.lift_mkBase _ _ _ _ _ a, htoC_base]
      prop' τ c hc := by
        rw [mem_singleton_iff.1 hc]
        change hRight (τ, mcBase 1 d) = _
        rw [ReducedMappingCone.liftProd_basepoint]
        exact ReducedMappingCone.mkBase_basepoint f hf }⟩⟩

end DiskCollapseRightInv

/-- **Surjectivity of `mkBase : S² → C_*(sphereDegreeMap 1 d)` on `π₃`**
(`\label{thm:sct-me-pi3-surj}`): for `d ≠ 0`, `ReducedMappingCone.mkBase (sphereDegreeMap 1 d)`
induces a surjection `π₃(S², sphereNorthPole 2) ↠ π₃(C_*(sphereDegreeMap 1 d))`. -/
theorem surjective_homotopyGroupMap_mooreCone1_mkBase {d : ℕ} (hd : d ≠ 0) :
    Function.Surjective (HomotopyGroup.map (N := Fin 3)
      (ReducedMappingCone.mkBase (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d))
      (ReducedMappingCone.mkBase_basepoint _ _)) := by
  obtain ⟨toC, fromC, hcomp, hfrom, hrel⟩ := exists_coneSub3_retract d
  have hto : toC (coneSub3Base d) = mcBase 1 d := by
    have h1 := DFunLike.congr_fun hcomp (sphereNorthPole 2)
    simpa [coneSub3Base] using h1
  intro y
  let u := HomotopyGroup.map (N := Fin 3) fromC hfrom y
  obtain ⟨x, hx⟩ := surjective_homotopyGroupMap_coneSub3SphereIncl hd u
  refine ⟨x, ?_⟩
  have h1 : HomotopyGroup.map (N := Fin 3) (toC.comp (coneSub3SphereIncl d)) hto x =
      HomotopyGroup.map (N := Fin 3) (toC.comp fromC) (by simp [hfrom, hto]) y := by
    rw [← HomotopyGroup.map_comp_apply toC hto (coneSub3SphereIncl d) rfl x, hx,
      HomotopyGroup.map_comp_apply toC hto fromC hfrom y]
  have hid := congrFun (HomotopyGroup.map_eq_of_homotopicRel (N := Fin 3)
    (by simp [hfrom, hto] : (toC.comp fromC) (mcBase 1 d) = mcBase 1 d) (mem_singleton _) hrel) y
  exact (HomotopyGroup.map_congr hcomp.symm _ _ x).trans
    (h1.trans (hid.trans (HomotopyGroup.map_id_apply y)))

/-- Suspension coinversion on `C_*(sphereDegreeMap (k + 1) d)`, obtained by conjugating
`ReducedSuspension.coinv` along `reducedSuspensionMooreConeHomeo k d`
(`\label{def:sct-me-coinv}`). -/
def mooreConeCoinv (k d : ℕ) :
    C(ReducedMappingCone (sphereDegreeMap (k + 1) d) (sphereDegreeMap_northPole (k + 1) d),
      ReducedMappingCone (sphereDegreeMap (k + 1) d) (sphereDegreeMap_northPole (k + 1) d)) :=
  (⟨reducedSuspensionMooreConeHomeo k d, (reducedSuspensionMooreConeHomeo k d).continuous⟩ :
    C(_, _)).comp
    ((ReducedSuspension.coinv (mcBase k d)).comp
      ⟨(reducedSuspensionMooreConeHomeo k d).symm,
        (reducedSuspensionMooreConeHomeo k d).symm.continuous⟩)

@[simp]
theorem mooreConeCoinv_basepoint (k d : ℕ) :
    mooreConeCoinv k d
        (ReducedMappingCone.basepoint (sphereDegreeMap (k + 1) d)
          (sphereDegreeMap_northPole (k + 1) d)) =
      ReducedMappingCone.basepoint (sphereDegreeMap (k + 1) d)
        (sphereDegreeMap_northPole (k + 1) d) := by
  change reducedSuspensionMooreConeHomeo k d (ReducedSuspension.coinv (mcBase k d)
    ((reducedSuspensionMooreConeHomeo k d).symm (mcBase (k + 1) d))) = _
  rw [(reducedSuspensionMooreConeHomeo k d).symm_apply_eq.2
      (reducedSuspensionMooreConeHomeo_basepoint k d).symm,
    ReducedSuspension.coinv_basepoint, reducedSuspensionMooreConeHomeo_basepoint]

private lemma mooreConeCoinv_comp_mkBase (d : ℕ) :
    (mooreConeCoinv 0 d).comp
        (ReducedMappingCone.mkBase (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d)) =
      (ReducedMappingCone.mkBase (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d)).comp
        sphereTwoCoinv := by
  ext s
  obtain ⟨u, rfl⟩ := (sphereSuspHomeo 0).surjective s
  induction u with | hmk p =>
  rcases p with ⟨t, x⟩
  change mooreConeCoinv 0 d (ReducedMappingCone.mkBase (sphereDegreeMap 1 d)
      (sphereDegreeMap_northPole 1 d) (sphereSuspHomeo 0 (ReducedSuspension.mk _ (t, x)))) =
    ReducedMappingCone.mkBase (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d)
      (sphereTwoCoinv (sphereSuspHomeo 0 (ReducedSuspension.mk _ (t, x))))
  rw [← reducedSuspensionMooreConeHomeo_mk_mkBase 0 d t x]
  dsimp only [mooreConeCoinv, sphereTwoCoinv, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    ReducedSuspension.coinv_mk, ReducedSuspension.coinv_mk,
    reducedSuspensionMooreConeHomeo_mk_mkBase]

/-- **Coinversion Triviality on `π₃(C_*(sphereDegreeMap 1 d))`** (`\label{lem:sct-me-coinv-pi3}`):
for every `d ≠ 0`, `mooreConeCoinv 0 d` acts as the identity on `π₃(C_*(sphereDegreeMap 1 d))`. -/
theorem map_mooreConeCoinv0_pi3_eq_id {d : ℕ} (hd : d ≠ 0)
    (a : π_ 3
      (ReducedMappingCone (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d))
      (ReducedMappingCone.basepoint (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d))) :
    HomotopyGroup.map (mooreConeCoinv 0 d) (mooreConeCoinv_basepoint 0 d) a = a := by
  obtain ⟨b, rfl⟩ := surjective_homotopyGroupMap_mooreCone1_mkBase hd a
  rw [HomotopyGroup.map_comp_apply,
    HomotopyGroup.map_congr (mooreConeCoinv_comp_mkBase d) _
      (by simp [sphereTwoCoinv_northPole, ReducedMappingCone.mkBase_basepoint]) b,
    ← HomotopyGroup.map_comp_apply _ (ReducedMappingCone.mkBase_basepoint _ _)
      sphereTwoCoinv sphereTwoCoinv_northPole b,
    map_sphereTwoCoinv_pi3_eq_id]

end MooreThreeSurjectivity

/-! ### 3. Odd-Degree Identity Exponent `d • id_{Pⁿ(d)} = 0` (`n ≥ 3`) -/

section OddExponent

private lemma mapLeft_congr_eq {V W X : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [TopologicalSpace X] {v₀ : V} {w₀ : W} {x₀ : X} {f g : C(V, W)}
    (hf : f v₀ = w₀) (hg : g v₀ = w₀) (h : f = g) (u : PointedHomotopySet W w₀ X x₀) :
    PointedHomotopySet.mapLeft f hf u = PointedHomotopySet.mapLeft g hg u := by
  subst h
  rfl

private def mooreConeToSuspAddEquiv (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    ModHomotopyGroup (k + 3) d X x₀ ≃+
      Additive (PointedHomotopySet (SMC k d) (smcBase k d) X x₀) :=
  AddEquiv.mk (mooreToSuspEquiv k d X x₀) fun _ _ ↦ by
    change mooreToSuspEquiv k d X x₀ ((mooreToSuspEquiv k d X x₀).symm _) = _
    exact (mooreToSuspEquiv k d X x₀).apply_symm_apply _

/-- Tautological identity class in `[Σ C_*(f_{k, d}), C_*(f_{k+1, d})]_*` represented by
`reducedSuspensionMooreConeHomeo k d` (`\label{thm:sct-me-exp3}`). -/
def mooreSuspId (k d : ℕ) :
    PointedHomotopySet
      (ReducedSuspension
        (ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
        (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)))
      (ReducedSuspension.basepoint
        (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)))
      (ReducedMappingCone (sphereDegreeMap (k + 1) d) (sphereDegreeMap_northPole (k + 1) d))
      (ReducedMappingCone.basepoint (sphereDegreeMap (k + 1) d)
        (sphereDegreeMap_northPole (k + 1) d)) :=
  PointedHomotopySet.mk
    ⟨⟨reducedSuspensionMooreConeHomeo k d, (reducedSuspensionMooreConeHomeo k d).continuous⟩,
      reducedSuspensionMooreConeHomeo_basepoint k d⟩

private def pinchLoopToSusp {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (p : Ω^ (Fin (k + 1 + 2)) X x₀) : BasedMap (SMC k d) X (smcBase k d) x₀ :=
  ⟨(GenLoop.toSphere p).comp
    (((⟨sphereSuspHomeo (k + 1), (sphereSuspHomeo (k + 1)).continuous⟩ : C(_, _)).comp
      (ReducedMappingCone.pinch (sphereDegreeMap (k + 1) d)
        (sphereDegreeMap_northPole (k + 1) d))).comp
      ⟨reducedSuspensionMooreConeHomeo k d, (reducedSuspensionMooreConeHomeo k d).continuous⟩), by
    change GenLoop.toSphere p (sphereSuspHomeo (k + 1)
      (ReducedMappingCone.pinch _ _ (reducedSuspensionMooreConeHomeo k d (smcBase k d)))) = x₀
    rw [reducedSuspensionMooreConeHomeo_basepoint, ReducedMappingCone.pinch_basepoint,
      sphereSuspHomeo_basepoint, GenLoop.toSphere_sphereNorthPole]⟩

private lemma pinchLoopToSusp_mkBase {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (p : Ω^ (Fin (k + 1 + 2)) X x₀) (τ : I)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :
    (pinchLoopToSusp k d p).1 (ReducedSuspension.mk (mcBase k d)
      (τ, ReducedMappingCone.mkBase (sphereDegreeMap k d) (sphereDegreeMap_northPole k d) y)) =
      x₀ := by
  change GenLoop.toSphere p (sphereSuspHomeo (k + 1)
    (ReducedMappingCone.pinch _ _ (reducedSuspensionMooreConeHomeo k d _))) = x₀
  rw [reducedSuspensionMooreConeHomeo_mk_mkBase, ReducedMappingCone.pinch_mkBase,
    sphereSuspHomeo_basepoint, GenLoop.toSphere_sphereNorthPole]

private lemma pinchLoopToSusp_mkCyl {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (p : Ω^ (Fin (k + 1 + 2)) X x₀) (τ t : I) (z : I^(Fin (k + 1))) :
    (pinchLoopToSusp k d p).1 (ReducedSuspension.mk (mcBase k d)
      (τ, ReducedMappingCone.mkCyl (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)
        (t, cubeToSphere (k + 1) z))) =
      p (Fin.snoc (α := fun _ ↦ I) (Fin.snoc (α := fun _ ↦ I) z τ) t) := by
  change GenLoop.toSphere p (sphereSuspHomeo (k + 1)
    (ReducedMappingCone.pinch _ _ (reducedSuspensionMooreConeHomeo k d _))) = _
  rw [reducedSuspensionMooreConeHomeo_mk_mkCyl, sphereSuspHomeo_mk_cubeToSphere k,
    ReducedMappingCone.pinch_mkCyl, sphereSuspHomeo_mk_cubeToSphere (k + 1),
    GenLoop.toSphere_cubeToSphere]

private lemma mapLeft_pinch_mk {X : Type*} [TopologicalSpace X] {x₀ : X} (k d : ℕ)
    (p : Ω^ (Fin (k + 1 + 2)) X x₀) :
    PointedHomotopySet.mapLeft
      ⟨reducedSuspensionMooreConeHomeo k d, (reducedSuspensionMooreConeHomeo k d).continuous⟩
      (reducedSuspensionMooreConeHomeo_basepoint k d)
      (PointedHomotopySet.mapLeft
        (ReducedMappingCone.pinch (sphereDegreeMap (k + 1) d)
          (sphereDegreeMap_northPole (k + 1) d))
        (ReducedMappingCone.pinch_basepoint _ _)
        ((sphereSuspMulEquivPi (k + 1) X x₀).symm (⟦p⟧ : HomotopyGroup (Fin (k + 1 + 2)) X x₀))) =
      PointedHomotopySet.mk (pinchLoopToSusp k d p) := by
  let α : BasedMap (ReducedSuspension
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1) (sphereNorthPole (k + 2))) X
      (ReducedSuspension.basepoint (sphereNorthPole (k + 2))) x₀ :=
    ⟨(GenLoop.toSphere p).comp ⟨sphereSuspHomeo (k + 1), (sphereSuspHomeo (k + 1)).continuous⟩, by
      change GenLoop.toSphere p (sphereSuspHomeo (k + 1) _) = x₀
      rw [sphereSuspHomeo_basepoint, GenLoop.toSphere_sphereNorthPole]⟩
  let a : HomotopyGroup (Fin (k + 1 + 2)) X x₀ := ⟦p⟧
  have hα : (sphereSuspMulEquivPi (k + 1) X x₀).symm a = PointedHomotopySet.mk α := by
    apply (sphereSuspMulEquivPi (k + 1) X x₀).injective
    rw [MulEquiv.apply_symm_apply]
    apply (HomotopyGroup.sphereEquiv (k + 1 + 2) X x₀).injective
    rw [show a = ⟦p⟧ from rfl, HomotopyGroup.sphereEquiv_mk, ← PointedHomotopySet.mk_def,
      sphereEquiv_sphereSuspMulEquivPi (k + 1) (Y := X) (y₀ := x₀), PointedHomotopySet.mapLeft_mk]
    exact congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun s ↦ by
      simp [α, GenLoop.coe_sphereEquiv_apply]
  rw [show (⟦p⟧ : HomotopyGroup (Fin (k + 1 + 2)) X x₀) = a from rfl, hα,
    PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mapLeft_mk]
  rfl

private def suspPinchHom (k d : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    HomotopyGroup (Fin (k + 1 + 2)) X x₀ →* PointedHomotopySet (SMC k d) (smcBase k d) X x₀ where
  toFun a :=
    PointedHomotopySet.mapLeft
      ⟨reducedSuspensionMooreConeHomeo k d, (reducedSuspensionMooreConeHomeo k d).continuous⟩
      (reducedSuspensionMooreConeHomeo_basepoint k d)
      (PointedHomotopySet.mapLeft
        (ReducedMappingCone.pinch (sphereDegreeMap (k + 1) d)
          (sphereDegreeMap_northPole (k + 1) d))
        (ReducedMappingCone.pinch_basepoint _ _)
        ((sphereSuspMulEquivPi (k + 1) X x₀).symm a))
  map_one' := by
    rw [map_one, PointedHomotopySet.one_reducedSuspension_def,
      PointedHomotopySet.mapLeft_const, PointedHomotopySet.mapLeft_const,
      ← PointedHomotopySet.one_reducedSuspension_def]
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h p =>
    induction b using Quotient.inductionOn with | h q =>
    let ap : HomotopyGroup (Fin (k + 1 + 2)) X x₀ := ⟦p⟧
    let bq : HomotopyGroup (Fin (k + 1 + 2)) X x₀ := ⟦q⟧
    have hsum : ap * bq =
        (⟦GenLoop.transAt (Fin.last (k + 1)).castSucc p q⟧ :
          HomotopyGroup (Fin (k + 1 + 2)) X x₀) := by
      rw [← HomotopyGroup.mul_spec]
      exact @mul_comm (HomotopyGroup (Fin (k + 1 + 2)) X x₀) _ ap bq
    change PointedHomotopySet.mapLeft _ _ (PointedHomotopySet.mapLeft _ _
        ((sphereSuspMulEquivPi (k + 1) X x₀).symm (ap * bq))) =
      PointedHomotopySet.mapLeft _ _ (PointedHomotopySet.mapLeft _ _
          ((sphereSuspMulEquivPi (k + 1) X x₀).symm ap)) *
        PointedHomotopySet.mapLeft _ _ (PointedHomotopySet.mapLeft _ _
          ((sphereSuspMulEquivPi (k + 1) X x₀).symm bq))
    rw [hsum, mapLeft_pinch_mk, mapLeft_pinch_mk, mapLeft_pinch_mk,
      PointedHomotopySet.mk_mul_mk_reducedSuspension]
    congr 1
    apply Subtype.ext
    refine ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ ?_
    induction c using ReducedMappingCone.ind with
    | base y =>
      rw [pinchLoopToSusp_mkBase, ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply]
      by_cases hτ : (τ : ℝ) ≤ 1 / 2
      · rw [ReducedSuspension.comul_mk_of_le hτ, WedgeSum.lift_incl, pinchLoopToSusp_mkBase]
      · rw [ReducedSuspension.comul_mk_of_not_le hτ, WedgeSum.lift_incl, pinchLoopToSusp_mkBase]
    | cyl r =>
      rcases r with ⟨t, s⟩
      obtain ⟨z, rfl⟩ := cubeToSphere_surjective (k + 1) s
      rw [pinchLoopToSusp_mkCyl, ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply]
      let w : I^(Fin (k + 1 + 2)) := Fin.snoc (α := fun _ ↦ I) (Fin.snoc (α := fun _ ↦ I) z τ) t
      have hw_idx : w (Fin.last (k + 1)).castSucc = τ := by simp [w]
      have hw_upd (u : I) : Function.update w (Fin.last (k + 1)).castSucc u =
          Fin.snoc (α := fun _ ↦ I) (Fin.snoc (α := fun _ ↦ I) z u) t :=
        funext <| Fin.lastCases (by simp [w, (Fin.castSucc_ne_last (Fin.last (k + 1))).symm])
          fun j ↦ Fin.lastCases (by simp [w]) (fun l ↦ by
            have hne : l.castSucc.castSucc ≠ (Fin.last (k + 1)).castSucc := fun h ↦
              Fin.castSucc_ne_last l (Fin.castSucc_injective _ h)
            simp [w, hne]) j
      by_cases hτ : (τ : ℝ) ≤ 1 / 2
      · have hτw : (w (Fin.last (k + 1)).castSucc : ℝ) ≤ 1 / 2 := by simpa [hw_idx] using hτ
        rw [ReducedSuspension.comul_mk_of_le hτ, WedgeSum.lift_incl, pinchLoopToSusp_mkCyl,
          GenLoop.transAt_apply_of_le (Fin.last (k + 1)).castSucc p q hτw
            (a := ⟨2 * (τ : ℝ), by linarith [τ.2.1], by linarith⟩)
            (by rw [hw_idx]), hw_upd]
        congr 1
        refine congrArg (fun v ↦ Fin.snoc (α := fun _ ↦ I) v t)
          (congrArg (Fin.snoc (α := fun _ ↦ I) z) (Subtype.ext ?_))
        rw [Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith [τ.2.1])]
      · have hτ' : 1 / 2 < (τ : ℝ) := not_le.1 hτ
        have hτw' : 1 / 2 < (w (Fin.last (k + 1)).castSucc : ℝ) := by simpa [hw_idx] using hτ'
        rw [ReducedSuspension.comul_mk_of_not_le hτ, WedgeSum.lift_incl, pinchLoopToSusp_mkCyl,
          GenLoop.transAt_apply_of_lt (Fin.last (k + 1)).castSucc p q hτw'
            (a := ⟨2 * (τ : ℝ) - 1, by linarith, by linarith [τ.2.2]⟩)
            (by rw [hw_idx]), hw_upd]
        congr 1
        refine congrArg (fun v ↦ Fin.snoc (α := fun _ ↦ I) v t)
          (congrArg (Fin.snoc (α := fun _ ↦ I) z) (Subtype.ext ?_))
        rw [Set.coe_projIcc, min_eq_right (by linarith [τ.2.2]), max_eq_right (by linarith)]

private lemma suspPinchHom_pow_d (k d : ℕ) {X : Type*} [TopologicalSpace X] {x₀ : X}
    (a : HomotopyGroup (Fin (k + 1 + 2)) X x₀) : (suspPinchHom k d X x₀ a) ^ d = 1 := by
  rw [← map_pow]
  change PointedHomotopySet.mapLeft _ _
    (PointedHomotopySet.mapLeft (ReducedMappingCone.pinch (sphereDegreeMap (k + 1) d) _) _
      ((sphereSuspMulEquivPi (k + 1) X x₀).symm (a ^ d))) = 1
  have hpow : (sphereSuspMulEquivPi (k + 1) X x₀).symm (a ^ d) =
      PointedHomotopySet.mapLeft
        (ReducedSuspension.map (sphereDegreeMap (k + 1) d) (sphereDegreeMap_northPole (k + 1) d))
        (ReducedSuspension.map_basepoint _ _)
        ((sphereSuspMulEquivPi (k + 1) X x₀).symm a) := by
    let eS := sphereSuspHomeo (k + 1)
    have hcomm_symm : (ReducedSuspension.map (sphereDegreeMap (k + 1) d)
        (sphereDegreeMap_northPole (k + 1) d)).comp ⟨eS.symm, eS.symm.continuous⟩ =
        (⟨eS.symm, eS.symm.continuous⟩ : C(_, _)).comp (sphereDegreeMap (k + 2) d) :=
      ContinuousMap.ext fun s ↦ eS.injective <| by
        have h1 := sphereDegreeMap_succ_comp_sphereSuspHomeo (k + 1) d (eS.symm s)
        dsimp only [eS] at h1 ⊢
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          Homeomorph.apply_symm_apply] at h1 ⊢
        exact h1.symm
    apply (sphereSuspMulEquivPi (k + 1) X x₀).injective
    rw [MulEquiv.apply_symm_apply]
    apply (HomotopyGroup.sphereEquiv (k + 1 + 2) X x₀).injective
    have ha_eq : HomotopyGroup.sphereEquiv (k + 1 + 2) X x₀ a =
        PointedHomotopySet.mapLeft ⟨eS.symm, eS.symm.continuous⟩
          (eS.symm_apply_eq.2 (sphereSuspHomeo_basepoint (k + 1)).symm)
          ((sphereSuspMulEquivPi (k + 1) X x₀).symm a) := by
      conv_lhs => rw [← (sphereSuspMulEquivPi (k + 1) X x₀).apply_symm_apply a]
      exact sphereEquiv_sphereSuspMulEquivPi (k + 1) (Y := X) (y₀ := x₀) _
    have hpow_sph : HomotopyGroup.sphereEquiv (k + 1 + 2) X x₀ (a ^ d) =
        PointedHomotopySet.mapLeft (sphereDegreeMap (k + 2) d)
          (sphereDegreeMap_northPole (k + 2) d)
          (HomotopyGroup.sphereEquiv (k + 1 + 2) X x₀ a) := by
      rw [← homotopyGroup_mapLeft_sphereDegreeMap (k + 2) d a]
      exact Equiv.apply_symm_apply (HomotopyGroup.sphereEquiv (k + 1 + 2) X x₀) _
    rw [hpow_sph, ha_eq, sphereEquiv_sphereSuspMulEquivPi (k + 1) (Y := X) (y₀ := x₀),
      PointedHomotopySet.mapLeft_comp, PointedHomotopySet.mapLeft_comp]
    exact mapLeft_congr_eq _ _ hcomm_symm.symm _
  have hconst : PointedHomotopySet.mapLeft (ReducedMappingCone.pinch (sphereDegreeMap (k + 1) d) _)
      (ReducedMappingCone.pinch_basepoint _ _) ((sphereSuspMulEquivPi (k + 1) X x₀).symm (a ^ d)) =
      PointedHomotopySet.const _ _ X x₀ :=
    (PointedHomotopySet.mapLeft_pinch_eq_const_iff_mem_range_suspensionMap
      (sphereDegreeMap (k + 1) d) (sphereDegreeMap_northPole (k + 1) d) _).2
      ⟨(sphereSuspMulEquivPi (k + 1) X x₀).symm a, hpow.symm⟩
  rw [hconst, PointedHomotopySet.mapLeft_const, PointedHomotopySet.one_reducedSuspension_def]

private lemma mapRight_mooreConeCoinv_mooreSuspId (k d : ℕ) :
    PointedHomotopySet.suspensionMapRightHom (mooreConeCoinv k d) (mooreConeCoinv_basepoint k d)
        (mooreSuspId k d) =
      (mooreSuspId k d)⁻¹ := by
  rw [PointedHomotopySet.suspensionMapRightHom_apply, PointedHomotopySet.inv_eq_mapLeft_coinv,
    mooreSuspId, PointedHomotopySet.mapRight_mk, PointedHomotopySet.mapLeft_mk]
  refine congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun u ↦ ?_
  rw [BasedMap.map_apply]
  change mooreConeCoinv k d (reducedSuspensionMooreConeHomeo k d u) =
    reducedSuspensionMooreConeHomeo k d (ReducedSuspension.coinv (mcBase k d) u)
  simp [mooreConeCoinv]

/-- **Odd-Degree Exponent `(mooreSuspId 0 d) ^ d = 1` on `P³(d)`** (`\label{thm:sct-me-exp3}`):
for every odd natural number `d`, the tautological identity class `mooreSuspId 0 d` in
`[Σ C_*(sphereDegreeMap 0 d), C_*(sphereDegreeMap 1 d)]_*` has order dividing `d`. -/
theorem pow_mooreSuspId_zero_eq_one {d : ℕ} (hd : Odd d) :
    (mooreSuspId 0 d) ^ d = 1 := by
  have hd0 : d ≠ 0 := by
    rcases hd with ⟨m, rfl⟩
    omega
  let Φ := reducedSuspensionMooreConeHomeo 0 d
  let eS := sphereSuspHomeo 0
  let v : PointedHomotopySet (MC 1 d) (mcBase 1 d) (MC 1 d) (mcBase 1 d) :=
    PointedHomotopySet.mapLeft ⟨Φ.symm, Φ.symm.continuous⟩
      (Φ.symm_apply_eq.2 (reducedSuspensionMooreConeHomeo_basepoint 0 d).symm)
      ((mooreSuspId 0 d) ^ d)
  have hΦv : PointedHomotopySet.mapLeft ⟨Φ, Φ.continuous⟩
      (reducedSuspensionMooreConeHomeo_basepoint 0 d) v = (mooreSuspId 0 d) ^ d := by
    rw [PointedHomotopySet.mapLeft_comp]
    have hid : (⟨Φ.symm, Φ.symm.continuous⟩ : C(_, _)).comp ⟨Φ, Φ.continuous⟩ =
        ContinuousMap.id _ := ContinuousMap.ext fun u ↦ Φ.symm_apply_apply u
    exact (mapLeft_congr_eq _ rfl hid _).trans (PointedHomotopySet.mapLeft_id _)
  have hsq : (⟨Φ, Φ.continuous⟩ : C(_, _)).comp
      (ReducedSuspension.map (ReducedMappingCone.mkBase (sphereDegreeMap 0 d)
        (sphereDegreeMap_northPole 0 d)) (ReducedMappingCone.mkBase_basepoint _ _)) =
      (ReducedMappingCone.mkBase (sphereDegreeMap 1 d)
        (sphereDegreeMap_northPole 1 d)).comp ⟨eS, eS.continuous⟩ :=
    ReducedSuspension.hom_ext fun ⟨t, y⟩ ↦ by simp [Φ, eS, ReducedSuspension.map_mk]
  have hsq_symm : (⟨Φ.symm, Φ.symm.continuous⟩ : C(_, _)).comp
      (ReducedMappingCone.mkBase (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d)) =
      (ReducedSuspension.map (ReducedMappingCone.mkBase (sphereDegreeMap 0 d)
        (sphereDegreeMap_northPole 0 d)) (ReducedMappingCone.mkBase_basepoint _ _)).comp
        ⟨eS.symm, eS.symm.continuous⟩ := ContinuousMap.ext fun s ↦ Φ.injective <| by
    have h1 := DFunLike.congr_fun hsq (eS.symm s)
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] at h1 ⊢
    exact h1.symm
  have hmkBase_v : PointedHomotopySet.mapLeft
      (ReducedMappingCone.mkBase (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d))
      (ReducedMappingCone.mkBase_basepoint _ _) v =
      PointedHomotopySet.const _ _ (MC 1 d) (mcBase 1 d) := by
    let α : π_ 2 (MC 1 d) (mcBase 1 d) :=
      sphereSuspMulEquivPi 0 (MC 1 d) (mcBase 1 d)
        (PointedHomotopySet.suspensionMapLeftHom
          (ReducedMappingCone.mkBase (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
          (ReducedMappingCone.mkBase_basepoint _ _) (mooreSuspId 0 d))
    have hL : PointedHomotopySet.mapLeft
        (ReducedMappingCone.mkBase (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d))
        (ReducedMappingCone.mkBase_basepoint _ _) v =
        HomotopyGroup.sphereEquiv 2 (MC 1 d) (mcBase 1 d) (α ^ d) := by
      dsimp only [α]
      rw [← map_pow (sphereSuspMulEquivPi 0 (MC 1 d) (mcBase 1 d)),
        ← map_pow (PointedHomotopySet.suspensionMapLeftHom _ _),
        sphereEquiv_sphereSuspMulEquivPi 0 (Y := MC 1 d) (y₀ := mcBase 1 d),
        PointedHomotopySet.suspensionMapLeftHom_apply,
        PointedHomotopySet.mapLeft_comp, PointedHomotopySet.mapLeft_comp]
      exact mapLeft_congr_eq _ _ hsq_symm _
    let idMC : BasedMap (MC 1 d) (MC 1 d) (mcBase 1 d) (mcBase 1 d) := ⟨ContinuousMap.id _, rfl⟩
    have hα : HomotopyGroup.sphereEquiv 2 (MC 1 d) (mcBase 1 d) α =
        PointedHomotopySet.mapLeft
          (ReducedMappingCone.mkBase (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d))
          (ReducedMappingCone.mkBase_basepoint _ _) (PointedHomotopySet.mk idMC) := by
      rw [sphereEquiv_sphereSuspMulEquivPi 0 (Y := MC 1 d) (y₀ := mcBase 1 d),
        PointedHomotopySet.suspensionMapLeftHom_apply, PointedHomotopySet.mapLeft_comp,
        mooreSuspId, PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mapLeft_mk]
      refine congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun s ↦ ?_
      have h1 := DFunLike.congr_fun hsq (eS.symm s)
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        Homeomorph.apply_symm_apply] at h1 ⊢
      exact h1
    have hpow_sph : HomotopyGroup.sphereEquiv 2 (MC 1 d) (mcBase 1 d) (α ^ d) =
        PointedHomotopySet.mapLeft (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d)
          (HomotopyGroup.sphereEquiv 2 (MC 1 d) (mcBase 1 d) α) := by
      rw [← homotopyGroup_mapLeft_sphereDegreeMap 1 d α]
      exact Equiv.apply_symm_apply (HomotopyGroup.sphereEquiv 2 (MC 1 d) (mcBase 1 d)) _
    rw [hL, hpow_sph, hα, PointedHomotopySet.mapLeft_mkBase_comp_mapLeft]
  obtain ⟨φ, hφ⟩ := (PointedHomotopySet.mapLeft_mkBase_eq_const_iff_mem_range_pinch
    (sphereDegreeMap 1 d) (sphereDegreeMap_northPole 1 d) v).1 hmkBase_v
  let a : π_ 3 (MC 1 d) (mcBase 1 d) := sphereSuspMulEquivPi 1 (MC 1 d) (mcBase 1 d) φ
  have hpinch : (mooreSuspId 0 d) ^ d = suspPinchHom 0 d (MC 1 d) (mcBase 1 d) a := by
    rw [← hΦv, ← hφ]
    change PointedHomotopySet.mapLeft ⟨Φ, Φ.continuous⟩ _ _ =
      PointedHomotopySet.mapLeft ⟨Φ, Φ.continuous⟩ _
        (PointedHomotopySet.mapLeft _ _ ((sphereSuspMulEquivPi 1 _ _).symm _))
    rw [MulEquiv.symm_apply_apply]
  have hL : PointedHomotopySet.suspensionMapRightHom (mooreConeCoinv 0 d)
      (mooreConeCoinv_basepoint 0 d) ((mooreSuspId 0 d) ^ d) = ((mooreSuspId 0 d) ^ d)⁻¹ := by
    rw [map_pow, mapRight_mooreConeCoinv_mooreSuspId, inv_pow]
  have hR : PointedHomotopySet.suspensionMapRightHom (mooreConeCoinv 0 d)
      (mooreConeCoinv_basepoint 0 d) (suspPinchHom 0 d (MC 1 d) (mcBase 1 d) a) =
      suspPinchHom 0 d (MC 1 d) (mcBase 1 d) a := by
    rw [PointedHomotopySet.suspensionMapRightHom_apply]
    change PointedHomotopySet.mapRight (mooreConeCoinv 0 d) (mooreConeCoinv_basepoint 0 d)
      (PointedHomotopySet.mapLeft ⟨Φ, Φ.continuous⟩ _ (PointedHomotopySet.mapLeft _ _ _)) = _
    rw [← PointedHomotopySet.mapLeft_mapRight, ← PointedHomotopySet.mapLeft_mapRight]
    congr 2
    apply (sphereSuspMulEquivPi 1 (MC 1 d) (mcBase 1 d)).injective
    rw [sphereSuspMulEquivPi_mapRight, MulEquiv.apply_symm_apply]
    exact map_mooreConeCoinv0_pi3_eq_id hd0 a
  have hsq1 : ((mooreSuspId 0 d) ^ d) ^ 2 = 1 := by
    have hinv : ((mooreSuspId 0 d) ^ d)⁻¹ = (mooreSuspId 0 d) ^ d := by
      rw [← hL, hpinch, hR]
    calc ((mooreSuspId 0 d) ^ d) ^ 2
        = ((mooreSuspId 0 d) ^ d) * ((mooreSuspId 0 d) ^ d) := sq _
      _ = ((mooreSuspId 0 d) ^ d)⁻¹ * ((mooreSuspId 0 d) ^ d) := congrArg (· * _) hinv.symm
      _ = 1 := inv_mul_cancel _
  have hpowd : ((mooreSuspId 0 d) ^ d) ^ d = 1 := by
    rw [hpinch]
    exact suspPinchHom_pow_d 0 d a
  rcases hd with ⟨m, rfl⟩
  have h2m : ((mooreSuspId 0 (2 * m + 1)) ^ (2 * m + 1)) ^ (2 * m) = 1 := by
    rw [pow_mul, hsq1, one_pow]
  have h1 : ((mooreSuspId 0 (2 * m + 1)) ^ (2 * m + 1)) ^ (2 * m) *
      (mooreSuspId 0 (2 * m + 1)) ^ (2 * m + 1) = 1 := by
    rw [← pow_succ, hpowd]
  rwa [h2m, one_mul] at h1

private def suspFunctorOnHomotopy {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a₀ : A} {b₀ : B} :
    PointedHomotopySet A a₀ B b₀ →
      PointedHomotopySet (ReducedSuspension A a₀) (ReducedSuspension.basepoint a₀)
        (ReducedSuspension B b₀) (ReducedSuspension.basepoint b₀) :=
  Quotient.lift
    (fun u : BasedMap A B a₀ b₀ ↦
      PointedHomotopySet.mk
        ⟨ReducedSuspension.map u.1 u.2, ReducedSuspension.map_basepoint u.1 u.2⟩)
    fun u v h ↦ PointedHomotopySet.mk_eq_mk_iff.2
      (ReducedSuspension.map_homotopicRel u.2 v.2 (pointedHomotopySetoid_iff.1 h))

private lemma suspFunctorOnHomotopy_mk {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a₀ : A} {b₀ : B} (u : BasedMap A B a₀ b₀) :
    suspFunctorOnHomotopy (PointedHomotopySet.mk u) =
      PointedHomotopySet.mk
        ⟨ReducedSuspension.map u.1 u.2, ReducedSuspension.map_basepoint u.1 u.2⟩ := by
  rw [suspFunctorOnHomotopy, PointedHomotopySet.mk_def]
  rfl

private lemma loopAdj_mul_eq_loopMul {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    {a₀ : A} {z₀ : Z}
    (u v : PointedHomotopySet (ReducedSuspension A a₀) (ReducedSuspension.basepoint a₀) Z z₀) :
    ReducedSuspension.loopAdjunctionEquiv A a₀ Z z₀ (u * v) =
      PointedHomotopySet.loopMul (ReducedSuspension.loopAdjunctionEquiv A a₀ Z z₀ u)
        (ReducedSuspension.loopAdjunctionEquiv A a₀ Z z₀ v) := by
  have h := (PointedHomotopySet.suspensionLoopMulEquiv A a₀ Z z₀).map_mul u v
  rw [PointedHomotopySet.suspensionLoopMulEquiv_apply,
    PointedHomotopySet.suspensionLoopMulEquiv_apply,
    PointedHomotopySet.suspensionLoopMulEquiv_apply] at h
  exact h

private def suspFunctorOnHomotopyHom {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {m₀ : M} {n₀ : N} :
    PointedHomotopySet (ReducedSuspension M m₀) (ReducedSuspension.basepoint m₀) N n₀ →*
      PointedHomotopySet (ReducedSuspension (ReducedSuspension M m₀)
        (ReducedSuspension.basepoint m₀)) (ReducedSuspension.basepoint _)
        (ReducedSuspension N n₀) (ReducedSuspension.basepoint n₀) where
  toFun := suspFunctorOnHomotopy
  map_one' := by
    rw [PointedHomotopySet.one_reducedSuspension_def, PointedHomotopySet.const_def,
      suspFunctorOnHomotopy_mk, PointedHomotopySet.one_reducedSuspension_def,
      PointedHomotopySet.const_def]
    congr 1
    apply Subtype.ext
    refine ReducedSuspension.hom_ext fun ⟨t, u⟩ ↦ ?_
    rw [ReducedSuspension.map_mk]
    exact ReducedSuspension.mk_basepoint n₀ t
  map_mul' x y := by
    let η : BasedMap N (Ω (ReducedSuspension N n₀) (ReducedSuspension.basepoint n₀))
        n₀ (Path.refl (ReducedSuspension.basepoint n₀)) :=
      ReducedSuspension.basedMapCurryEquiv N n₀ (ReducedSuspension N n₀)
        (ReducedSuspension.basepoint n₀) ⟨ContinuousMap.id _, rfl⟩
    have hcur : ∀ z : PointedHomotopySet (ReducedSuspension M m₀)
        (ReducedSuspension.basepoint m₀) N n₀,
        ReducedSuspension.loopAdjunctionEquiv (ReducedSuspension M m₀)
          (ReducedSuspension.basepoint m₀) (ReducedSuspension N n₀)
          (ReducedSuspension.basepoint n₀) (suspFunctorOnHomotopy z) =
        PointedHomotopySet.mapRight η.1 η.2 z := fun z ↦ by
      induction z with | hmk f =>
      rw [suspFunctorOnHomotopy_mk, ReducedSuspension.loopAdjunctionEquiv_mk,
        PointedHomotopySet.mapRight_mk]
      refine congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun u ↦
        Path.ext <| funext fun t ↦ ?_
      rw [BasedMap.map_apply]
      dsimp only [η]
      rw [ReducedSuspension.basedMapCurryEquiv_apply, ReducedSuspension.curry_apply,
        ReducedSuspension.curry_apply, ReducedSuspension.map_mk]
      rfl
    apply (ReducedSuspension.loopAdjunctionEquiv (ReducedSuspension M m₀)
      (ReducedSuspension.basepoint m₀) (ReducedSuspension N n₀)
      (ReducedSuspension.basepoint n₀)).injective
    rw [loopAdj_mul_eq_loopMul, hcur, hcur, hcur]
    have h2 := (PointedHomotopySet.suspensionMapRightHom η.1 η.2).map_mul x y
    rw [PointedHomotopySet.suspensionMapRightHom_apply,
      PointedHomotopySet.suspensionMapRightHom_apply,
      PointedHomotopySet.suspensionMapRightHom_apply] at h2
    exact h2.trans (PointedHomotopySet.mul_reducedSuspension_eq_loopMul _ _)

/-- **Odd-Degree Exponent on All Higher Moore Cones `P^{k+3}(d)`** (`\label{thm:sct-me-exp}`):
for every odd `d` and every `k : ℕ`, `(mooreSuspId k d) ^ d = 1` in
`[Σ C_*(sphereDegreeMap k d), C_*(sphereDegreeMap (k + 1) d)]_*`. -/
theorem pow_mooreSuspId_eq_one {d : ℕ} (hd : Odd d) :
    ∀ k : ℕ, (mooreSuspId k d) ^ d = 1
  | 0 => pow_mooreSuspId_zero_eq_one hd
  | k + 1 => by
    have ih := pow_mooreSuspId_eq_one hd k
    let Φk := reducedSuspensionMooreConeHomeo k d
    let Φk1 := reducedSuspensionMooreConeHomeo (k + 1) d
    let hΦk_symm : Φk.symm (mcBase (k + 1) d) = smcBase k d :=
      Φk.symm_apply_eq.2 (reducedSuspensionMooreConeHomeo_basepoint k d).symm
    let suspMap := (PointedHomotopySet.suspensionMapRightHom ⟨Φk1, Φk1.continuous⟩
        (reducedSuspensionMooreConeHomeo_basepoint (k + 1) d)).comp
      ((PointedHomotopySet.suspensionMapLeftHom ⟨Φk.symm, Φk.symm.continuous⟩ hΦk_symm).comp
        suspFunctorOnHomotopyHom)
    have hval : suspMap (mooreSuspId k d) = mooreSuspId (k + 1) d := by
      simp only [suspMap, MonoidHom.comp_apply, suspFunctorOnHomotopyHom, MonoidHom.coe_mk,
        OneHom.coe_mk, PointedHomotopySet.suspensionMapLeftHom_apply,
        PointedHomotopySet.suspensionMapRightHom_apply, mooreSuspId, suspFunctorOnHomotopy_mk,
        PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mapRight_mk]
      congr 1
      apply Subtype.ext
      refine ReducedSuspension.hom_ext fun ⟨t, c⟩ ↦ ?_
      rw [BasedMap.map_apply]
      change Φk1 (ReducedSuspension.map ⟨Φk, Φk.continuous⟩ _
        (ReducedSuspension.map ⟨Φk.symm, Φk.symm.continuous⟩ hΦk_symm
          (ReducedSuspension.mk (mcBase (k + 1) d) (t, c)))) = _
      rw [ReducedSuspension.map_mk, ReducedSuspension.map_mk]
      change Φk1 (ReducedSuspension.mk (mcBase (k + 1) d) (t, Φk (Φk.symm c))) = _
      rw [Φk.apply_symm_apply]
      rfl
    rw [← hval, ← map_pow, ih, map_one]

/-- **Universal Odd-Degree Exponent on `[Σ C_*(f_{k, d}), X]_*`** (`\label{thm:sct-me-exp}`):
for every odd `d`, every `k : ℕ`, every pointed space `(X, x₀)`, and every
`u : PointedHomotopySet (ReducedSuspension (MC k d) (mcBase k d)) _ X x₀`, `u ^ d = 1`. -/
theorem pow_pointedHomotopySet_mooreSusp_eq_one {k d : ℕ} (hd : Odd d)
    {X : Type*} [TopologicalSpace X] {x₀ : X}
    (u : PointedHomotopySet
      (ReducedSuspension
        (ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
        (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)))
      (ReducedSuspension.basepoint
        (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)))
      X x₀) :
    u ^ d = 1 := by
  let Φ := reducedSuspensionMooreConeHomeo k d
  obtain ⟨f, rfl⟩ := PointedHomotopySet.mk_surjective u
  let g : C(MC (k + 1) d, X) := f.1.comp ⟨Φ.symm, Φ.symm.continuous⟩
  have hg : g (mcBase (k + 1) d) = x₀ := by
    change f.1 (Φ.symm (mcBase (k + 1) d)) = x₀
    rw [Φ.symm_apply_eq.2 (reducedSuspensionMooreConeHomeo_basepoint k d).symm, f.2]
  have hrep : PointedHomotopySet.suspensionMapRightHom g hg (mooreSuspId k d) =
      PointedHomotopySet.mk f := by
    rw [PointedHomotopySet.suspensionMapRightHom_apply, mooreSuspId,
      PointedHomotopySet.mapRight_mk]
    refine congrArg PointedHomotopySet.mk <| Subtype.ext <| ContinuousMap.ext fun s ↦ ?_
    rw [BasedMap.map_apply]
    change f.1 (Φ.symm (Φ s)) = f.1 s
    rw [Φ.symm_apply_apply]
  rw [← hrep, ← map_pow, pow_mooreSuspId_eq_one hd k, map_one]

/-- **Universal Odd-Degree Exponent Theorem** (`\label{thm:sct-me-exp}`):
for every odd `d`, every `k : ℕ`, every pointed space `(X, x₀)`, and every
`x : ModHomotopyGroup (k + 3) d X x₀`, one has `d • x = 0`. -/
theorem nsmul_modHomotopyGroup_eq_zero_of_odd {k d : ℕ} (hd : Odd d)
    {X : Type*} [TopologicalSpace X] {x₀ : X} (x : ModHomotopyGroup (k + 3) d X x₀) :
    d • x = 0 := by
  apply (mooreConeToSuspAddEquiv k d X x₀).injective
  rw [map_nsmul, map_zero]
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_zero]
  exact pow_pointedHomotopySet_mooreSusp_eq_one hd _

/-- **Concrete Ground Witness (`d = 3`, `X = S³`)** (`\label{thm:sct-me-ground}`):
`3 • x = 0` for every `x : ModHomotopyGroup 3 3 S³ (sphereNorthPole 3)`, and the group is
nontrivial (`≃+ ZMod 3`). -/
theorem modHomotopyGroup_sphere3_mod3_exponent_and_nontrivial :
    (∀ x : ModHomotopyGroup 3 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (sphereNorthPole 3), 3 • x = 0) ∧
    Nontrivial (ModHomotopyGroup 3 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (sphereNorthPole 3)) := by
  refine ⟨fun x ↦ nsmul_modHomotopyGroup_eq_zero_of_odd (k := 0) ⟨1, rfl⟩ x, ?_⟩
  exact modHomotopyGroupSphere3Mod3Equiv.symm.injective.nontrivial

end OddExponent

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreExponent
