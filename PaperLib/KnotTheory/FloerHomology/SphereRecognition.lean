/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Orientation.Basic

import PaperLib.KnotTheory.FloerHomology.OrientableMorse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import TauCeti.Geometry.Manifold.Instances.ClosedBall.CircleLift
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Compact
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Morse.Deformation.Normalized
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence

/-!
# Smooth Recognition of `S²` from Orientability and `b₁ ≤ 1`

This module proves that every compact, connected, orientable smooth 2-manifold `S` with
`dim_ℚ H₁(S; ℚ) ≤ 1` is smoothly diffeomorphic to the unit 2-sphere `S² ⊆ ℝ³`
(`TauCeti.nonempty_diffeomorph_sphere_two`).

By `TauCeti.exists_isMorse_two_criticalPoints_of_orientable`, `S` admits a Morse function
`f : S → ℝ` with exactly two critical points (one index-`0` minimum and one index-`2` maximum).
Flowing Morse chart coordinates along a normalized adapted pseudo-gradient yields two polar disc
charts `u₀, u₂` on `{f < b_hi}` and `{a_lo < f}` glued by a smooth circle diffeomorphism `g`.
Extending `g` radially to `ℂ` via `TauCeti.circleLiftDiffeomorph` and composing with Lambert
equal-area hemisphere maps yields a smooth local diffeomorphism `S → S²`, which is a global
diffeomorphism by compactness of `S` and simple connectedness of `S²`.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff Manifold Real

namespace TauCeti

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := sphere (0 : E3) 1

private local instance : Fact (finrank ℝ E2 = 2) := ⟨finrank_euclideanSpace_fin⟩

private local instance : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

private local instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

private local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem norm_sq_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem norm_complex_eq_sqrt (z : ℂ) : ‖z‖ = √(z.re ^ 2 + z.im ^ 2) := by
  rw [← norm_sq_complex, Real.sqrt_sq (norm_nonneg z)]

private theorem lt_of_sq_lt_sq_nonneg {a b : ℝ} (h : a ^ 2 < b ^ 2) (hb : 0 ≤ b) : a < b := by
  nlinarith

/-! ### Section 1: Local diffeomorphism congruence and `AddCircle (2π) ≃ₘ Circle` -/

private theorem isLocalDiffeomorphAt_of_eventuallyEq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} {n : WithTop ℕ∞}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    {f g : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) (heq : g =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt I J n g x := by
  let Φ : PartialDiffeomorph I J M N n := hf.localInverse.symm
  have hxΦ : x ∈ Φ.source := hf.localInverse_mem_target
  have hfΦ : EqOn f Φ Φ.source := fun y hy => by
    have h1 : hf.localInverse (Φ y) = y := Φ.left_inv hy
    have h2 : f (hf.localInverse (Φ y)) = Φ y := hf.localInverse_right_inv (Φ.map_source hy)
    rwa [h1] at h2
  obtain ⟨U, hUsub, hUopen, hxU⟩ := eventually_nhds_iff.1 heq
  let Ψh := Φ.toOpenPartialHomeomorph.restr U
  have hsrc : Ψh.source = Φ.source ∩ U := Φ.toOpenPartialHomeomorph.restr_source' U hUopen
  have htgt : Ψh.target ⊆ Φ.target := fun _ hy => by
    have : _ ∈ Φ.target ∩ Φ.symm ⁻¹' interior U := hy
    exact this.1
  let Ψ : PartialDiffeomorph I J M N n :=
    { toPartialEquiv := Ψh.toPartialEquiv
      open_source := Ψh.open_source
      open_target := Ψh.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono (by rw [hsrc]; exact inter_subset_left)
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono htgt }
  refine isLocalDiffeomorphAt_of_eqOn (Φ := Ψ) ?_ fun y hy => ?_
  · change x ∈ Ψh.source
    rw [hsrc]
    exact ⟨hxΦ, hxU⟩
  · change y ∈ Ψh.source at hy
    rw [hsrc] at hy
    exact (hUsub y hy.2).trans (hfΦ hy.1)

private theorem isLocalDiffeomorph_circleExp :
    IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ Circle.exp := by
  intro t
  have hcd : ContMDiffOn 𝓘(ℝ) (𝓡 1) ∞ Circle.exp univ :=
    (contMDiff_circleExp (m := ∞)).contMDiffOn
  let one : TangentSpace 𝓘(ℝ) t := (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
  have hderiv_ne : mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp t one ≠ 0 := by
    intro h0
    let coeC : Circle → ℂ := Subtype.val
    have hcoe_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) coeC (Circle.exp t) :=
      (contMDiff_coe_sphere (m := ∞) (E := ℂ) (n := 1)).mdifferentiableAt (by simp)
    have hexp_md : MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp t :=
      (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
    have hval : coeC ∘ Circle.exp = fun s : ℝ => Complex.exp (s * Complex.I) := rfl
    have hd : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
        (Complex.exp (t * Complex.I) * Complex.I) t := by
      have hmul : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) t :=
        Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
      have h1 := ((Complex.hasDerivAt_exp (t * Complex.I)).hasFDerivAt.restrictScalars
        ℝ).comp_hasDerivAt t hmul
      simpa [Function.comp_def, one_mul, mul_comm] using h1
    have hmf : mvfderiv 𝓘(ℝ) (coeC ∘ Circle.exp) t one =
        Complex.exp (t * Complex.I) * Complex.I := by
      rw [hval, mvfderiv_eq_fderiv]
      simp [one, hd.hasFDerivAt.fderiv]
    have hzero : mvfderiv 𝓘(ℝ) (coeC ∘ Circle.exp) t one = 0 := by
      rw [mvfderiv_comp_apply t hcoe_md hexp_md, h0, map_zero]
    rw [hzero] at hmf
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero hmf.symm
  have hinj : Injective (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp t) := by
    intro v₁ v₂ hEq
    have hsub : mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp t (v₁ - v₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    let d : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) t (v₁ - v₂)
    have hsmul : d • mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp t one = 0 := by
      rw [← map_smul]
      have hd1 : d • one = v₁ - v₂ :=
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective (by simp [d, one])
      exact (congrArg (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp t) hd1).trans hsub
    rcases smul_eq_zero.1 hsmul with hv | h1
    · exact sub_eq_zero.1 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).map_eq_zero_iff.1 hv)
    · exact absurd h1 hderiv_ne
  exact isLocalDiffeomorphAt_of_injective_mfderiv hcd isOpen_univ (mem_univ t)
    BoundarylessManifold.isInteriorPoint (by simp) hinj
    (by rw [finrank_self, finrank_euclideanSpace_fin])

private def addCircleDiffeomorphCircle :
    AddCircle (2 * Real.pi) ≃ₘ⟮𝓘(ℝ), 𝓡 1⟯ Circle where
  toEquiv := AddCircle.homeomorphCircle'.toEquiv
  contMDiff_toFun := by
    have hcoe_loc :
        IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
      AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞
    have he_comp : (AddCircle.homeomorphCircle' : AddCircle (2 * Real.pi) → Circle) ∘
        ((↑) : ℝ → AddCircle (2 * Real.pi)) = Circle.exp :=
      funext AddCircle.homeomorphCircle'_apply_mk
    refine (hcoe_loc.contMDiff_comp_iff QuotientAddGroup.mk_surjective le_rfl).1 ?_
    change ContMDiff 𝓘(ℝ) (𝓡 1) ∞
      ((AddCircle.homeomorphCircle' : AddCircle (2 * Real.pi) → Circle) ∘
        ((↑) : ℝ → AddCircle (2 * Real.pi)))
    rw [he_comp]; exact contMDiff_circleExp
  contMDiff_invFun := by
    have he_comp : (AddCircle.homeomorphCircle' : AddCircle (2 * Real.pi) → Circle) ∘
        ((↑) : ℝ → AddCircle (2 * Real.pi)) = Circle.exp :=
      funext AddCircle.homeomorphCircle'_apply_mk
    have hexp_surj : Surjective Circle.exp := by
      rw [← he_comp]
      exact AddCircle.homeomorphCircle'.surjective.comp QuotientAddGroup.mk_surjective
    refine (isLocalDiffeomorph_circleExp.contMDiff_comp_iff hexp_surj le_rfl).1 ?_
    have hcomp : AddCircle.homeomorphCircle'.symm ∘ Circle.exp =
        ((↑) : ℝ → AddCircle (2 * Real.pi)) := funext fun t => by
      rw [Function.comp_apply, ← he_comp, Function.comp_apply,
        AddCircle.homeomorphCircle'.symm_apply_apply]
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (AddCircle.homeomorphCircle'.symm ∘ Circle.exp)
    rw [hcomp]; exact AddCircle.contMDiff_coe (2 * Real.pi) ∞

private theorem addCircleDiffeomorphCircle_apply_coe (t : ℝ) :
    addCircleDiffeomorphCircle (t : AddCircle (2 * Real.pi)) = Circle.exp t :=
  AddCircle.homeomorphCircle'_apply_mk t

/-! ### Section 2: Lambert equal-area maps on `ℂ → S²` -/

private def reflectZ : E3 ≃ₗᵢ[ℝ] E3 where
  toFun v := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![v 0, v 1, -v 2]
  invFun v := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![v 0, v 1, -v 2]
  map_add' u v := by
    ext i; fin_cases i <;> simp [WithLp.equiv_symm_apply]; ring
  map_smul' c v := by ext i; fin_cases i <;> simp [WithLp.equiv_symm_apply]
  left_inv v := by ext i; fin_cases i <;> simp [WithLp.equiv_symm_apply]
  right_inv v := by ext i; fin_cases i <;> simp [WithLp.equiv_symm_apply]
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    congr 1; simp [WithLp.equiv_symm_apply]

private def reflectZS2 : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 :=
  let hmem : ∀ p : S2, reflectZ p ∈ sphere (0 : E3) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, reflectZ.norm_map, mem_sphere_zero_iff_norm.1 p.2]
  let hcd : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun p : S2 => (⟨reflectZ p, hmem p⟩ : S2)) :=
    (reflectZ.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_coe_sphere).codRestrict_sphere hmem
  { toFun := fun p => ⟨reflectZ p, hmem p⟩
    invFun := fun p => ⟨reflectZ p, hmem p⟩
    left_inv := fun p => Subtype.ext (reflectZ.left_inv p.1)
    right_inv := fun p => Subtype.ext (reflectZ.right_inv p.1)
    contMDiff_toFun := hcd
    contMDiff_invFun := hcd }

private theorem reflectZS2_coe (p : S2) : (reflectZS2 p : E3) = reflectZ p := rfl

private def lambertSouthRaw (z : ℂ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![√(2 - ‖z‖ ^ 2) * z.re, √(2 - ‖z‖ ^ 2) * z.im, ‖z‖ ^ 2 - 1]

private theorem norm_lambertSouthRaw {z : ℂ} (hz : ‖z‖ ^ 2 ≤ 2) :
    ‖lambertSouthRaw z‖ = 1 := by
  have hnn : 0 ≤ 2 - ‖z‖ ^ 2 := sub_nonneg.2 hz
  have hsq : ‖lambertSouthRaw z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [lambertSouthRaw, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    have hreim : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := (norm_sq_complex z).symm
    calc
      (√(2 - ‖z‖ ^ 2) * z.re) ^ 2 + (√(2 - ‖z‖ ^ 2) * z.im) ^ 2 + (‖z‖ ^ 2 - 1) ^ 2
          = (√(2 - ‖z‖ ^ 2)) ^ 2 * (z.re ^ 2 + z.im ^ 2) + (‖z‖ ^ 2 - 1) ^ 2 := by ring
      _ = (2 - ‖z‖ ^ 2) * ‖z‖ ^ 2 + (‖z‖ ^ 2 - 1) ^ 2 := by rw [Real.sq_sqrt hnn, hreim]
      _ = 1 := by ring
  nlinarith [norm_nonneg (lambertSouthRaw z)]

private def northPole : S2 :=
  ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [WithLp.equiv_symm_apply]⟩

private def lambertSouth (z : ℂ) : S2 :=
  if h : ‖z‖ ^ 2 ≤ 2 then
    ⟨lambertSouthRaw z, mem_sphere_zero_iff_norm.2 (norm_lambertSouthRaw h)⟩
  else northPole

private def lambertNorth (z : ℂ) : S2 :=
  reflectZS2 (lambertSouth z)

private def lambertSouthInv (p : S2) : ℂ :=
  ⟨(p : E3) 0 / √(1 - (p : E3) 2), (p : E3) 1 / √(1 - (p : E3) 2)⟩

private theorem lambertSouth_val_of_lt {z : ℂ} (hz : ‖z‖ < √2) :
    (lambertSouth z : E3) = lambertSouthRaw z := by
  have hle : ‖z‖ ^ 2 ≤ 2 := by
    have h2 : ‖z‖ ^ 2 < (√2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg z, Real.sqrt_nonneg 2]) hz
    rw [Real.sq_sqrt (by norm_num)] at h2
    exact h2.le
  simp [lambertSouth, hle]

private theorem norm_sq_lambertSouthInv {p : S2} (hp : (p : E3) 2 < 1) :
    ‖lambertSouthInv p‖ ^ 2 = 1 + (p : E3) 2 := by
  have hp1 : 0 < 1 - (p : E3) 2 := sub_pos.2 hp
  have hp_sq : (p : E3) 0 ^ 2 + (p : E3) 1 ^ 2 + (p : E3) 2 ^ 2 = 1 := by
    have h1 : ‖(p : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    have h2 := congrArg (fun r : ℝ => r ^ 2) h1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  rw [norm_sq_complex]
  dsimp only [lambertSouthInv]
  rw [div_pow, div_pow, Real.sq_sqrt hp1.le, ← add_div]
  have hnum : (p : E3) 0 ^ 2 + (p : E3) 1 ^ 2 = (1 + (p : E3) 2) * (1 - (p : E3) 2) := by
    nlinarith [hp_sq]
  rw [hnum, mul_div_cancel_right₀ _ hp1.ne']

private theorem isLocalDiffeomorphAt_lambertSouth {z : ℂ} (hz : ‖z‖ < √2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ lambertSouth z := by
  let U : Set ℂ := ball (0 : ℂ) √2
  let V : Set S2 := {p : S2 | (p : E3) 2 < 1}
  have hU_open : IsOpen U := isOpen_ball
  have hV_open : IsOpen V :=
    isOpen_Iio.preimage ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val)
  have hU_sq : ∀ w ∈ U, ‖w‖ ^ 2 < 2 := fun w hw => by
    rw [mem_ball_zero_iff] at hw
    have h2 : ‖w‖ ^ 2 < (√2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg w, Real.sqrt_nonneg 2]) hw
    rwa [Real.sq_sqrt (by norm_num)] at h2
  have hmap_src : ∀ w ∈ U, lambertSouth w ∈ V := fun w hw => by
    change (lambertSouth w : E3) 2 < 1
    rw [lambertSouth_val_of_lt (mem_ball_zero_iff.1 hw)]
    change ‖w‖ ^ 2 - 1 < 1
    linarith [hU_sq w hw]
  have hmap_tgt : ∀ p ∈ V, lambertSouthInv p ∈ U := fun p hp => by
    change (p : E3) 2 < 1 at hp
    rw [mem_ball_zero_iff]
    have hlt2 : ‖lambertSouthInv p‖ ^ 2 < 2 := by
      rw [norm_sq_lambertSouthInv hp]; linarith
    have hlt : ‖lambertSouthInv p‖ ^ 2 < (√2) ^ 2 := by rwa [Real.sq_sqrt (by norm_num)]
    exact lt_of_sq_lt_sq_nonneg hlt (Real.sqrt_nonneg 2)
  have hleft : ∀ w ∈ U, lambertSouthInv (lambertSouth w) = w := fun w hw => by
    have hpos : 0 < √(2 - ‖w‖ ^ 2) := Real.sqrt_pos.2 (sub_pos.2 (hU_sq w hw))
    have hval := lambertSouth_val_of_lt (mem_ball_zero_iff.1 hw)
    apply Complex.ext <;> dsimp only [lambertSouthInv] <;> rw [hval] <;>
      simp only [lambertSouthRaw, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · rw [show 1 - (‖w‖ ^ 2 - 1) = 2 - ‖w‖ ^ 2 by ring, mul_div_cancel_left₀ _ hpos.ne']
    · rw [show 1 - (‖w‖ ^ 2 - 1) = 2 - ‖w‖ ^ 2 by ring, mul_div_cancel_left₀ _ hpos.ne']
  have hright : ∀ p ∈ V, lambertSouth (lambertSouthInv p) = p := fun p hp => by
    have hwU : lambertSouthInv p ∈ U := hmap_tgt p hp
    have hsq_pos : 0 < √(1 - (p : E3) 2) := Real.sqrt_pos.2 (sub_pos.2 hp)
    have hnorm_sq := norm_sq_lambertSouthInv hp
    apply Subtype.ext
    rw [lambertSouth_val_of_lt (mem_ball_zero_iff.1 hwU)]
    ext i; fin_cases i
    · change √(2 - ‖lambertSouthInv p‖ ^ 2) * ((p : E3) 0 / √(1 - (p : E3) 2)) = (p : E3) 0
      rw [hnorm_sq, show 2 - (1 + (p : E3) 2) = 1 - (p : E3) 2 by ring,
        mul_div_cancel₀ _ hsq_pos.ne']
    · change √(2 - ‖lambertSouthInv p‖ ^ 2) * ((p : E3) 1 / √(1 - (p : E3) 2)) = (p : E3) 1
      rw [hnorm_sq, show 2 - (1 + (p : E3) 2) = 1 - (p : E3) 2 by ring,
        mul_div_cancel₀ _ hsq_pos.ne']
    · change ‖lambertSouthInv p‖ ^ 2 - 1 = (p : E3) 2
      rw [hnorm_sq]; ring
  have hraw_cd : ContDiffOn ℝ ∞ lambertSouthRaw U := by
    have hnsq : ContDiff ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) := by
      have heq : (fun w : ℂ => ‖w‖ ^ 2) =
          fun w => Complex.reCLM w ^ 2 + Complex.imCLM w ^ 2 := funext norm_sq_complex
      rw [heq]
      exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
    have hsqrt : ContDiffOn ℝ ∞ (fun w : ℂ => √(2 - ‖w‖ ^ 2)) U :=
      (contDiff_const.sub hnsq).contDiffOn.sqrt fun w hw => (sub_pos.2 (hU_sq w hw)).ne'
    have hpi : ContDiffOn ℝ ∞ (fun w : ℂ =>
        ![√(2 - ‖w‖ ^ 2) * w.re, √(2 - ‖w‖ ^ 2) * w.im, ‖w‖ ^ 2 - 1]) U := by
      rw [contDiffOn_pi]
      intro i; fin_cases i
      · exact hsqrt.mul Complex.reCLM.contDiff.contDiffOn
      · exact hsqrt.mul Complex.imCLM.contDiff.contDiffOn
      · exact (hnsq.sub contDiff_const).contDiffOn
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 →
      ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hpi
  have hto_cd : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ lambertSouth U := by
    let Uo : Opens ℂ := ⟨U, hU_open⟩
    have hsub_raw : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) ∞
        (lambertSouthRaw ∘ (Subtype.val : Uo → ℂ)) := fun u =>
      ((hraw_cd u.1 u.2).contMDiffWithinAt.contMDiffAt (hU_open.mem_nhds u.2)).comp u
        (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞) (U := Uo) u).contMDiffAt
    have hsub_sph : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun u : Uo => lambertSouth u.1) := by
      have hcod := hsub_raw.codRestrict_sphere (n := 2) fun u =>
        mem_sphere_zero_iff_norm.2 (norm_lambertSouthRaw (hU_sq u.1 u.2).le)
      exact hcod.congr fun u => Subtype.ext (lambertSouth_val_of_lt (mem_ball_zero_iff.1 u.2))
    intro w hw
    have hloc :=
      isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞) (U := Uo) ⟨w, hw⟩
    exact ((hloc.contMDiffAt_comp_iff (g := lambertSouth) le_rfl).1
      (hsub_sph ⟨w, hw⟩)).contMDiffWithinAt
  have hinv_cd : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ lambertSouthInv V := by
    have hc : ∀ i : Fin 3, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun p : S2 => (p : E3) i) := fun i =>
      (EuclideanSpace.proj i).contDiff.contMDiff.comp contMDiff_coe_sphere
    intro p hp
    have hp1 : 0 < 1 - (p : E3) 2 := sub_pos.2 hp
    have hsq : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun q : S2 => √(1 - (q : E3) 2)) p :=
      (Real.contDiffAt_sqrt hp1.ne').contMDiffAt.comp p (contMDiffAt_const.sub (hc 2 p))
    have hsq_ne : √(1 - (p : E3) 2) ≠ 0 := (Real.sqrt_pos.2 hp1).ne'
    have hinv : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun q : S2 => (√(1 - (q : E3) 2))⁻¹) p :=
      (contDiffAt_inv ℝ hsq_ne).contMDiffAt.comp p hsq
    have hdiv : ∀ i : Fin 3, ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞
        (fun q : S2 => (q : E3) i / √(1 - (q : E3) 2)) p := fun i => by
      simp_rw [div_eq_mul_inv]; exact (hc i p).mul hinv
    exact (Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.comp p
      ((hdiv 0).prodMk_space (hdiv 1))).contMDiffWithinAt
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ S2 ∞ :=
    { toFun := lambertSouth
      invFun := lambertSouthInv
      source := U
      target := V
      map_source' := hmap_src
      map_target' := hmap_tgt
      left_inv' := hleft
      right_inv' := hright
      open_source := hU_open
      open_target := hV_open
      contMDiffOn_toFun := hto_cd
      contMDiffOn_invFun := hinv_cd }
  exact isLocalDiffeomorphAt_of_eqOn (Φ := Φ) (mem_ball_zero_iff.2 hz) (eqOn_refl _ _)

private theorem isLocalDiffeomorphAt_lambertNorth {z : ℂ} (hz : ‖z‖ < √2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ lambertNorth z :=
  (isLocalDiffeomorphAt_lambertSouth hz).comp (hg := reflectZS2.isLocalDiffeomorph _)

private theorem lambertSouth_eq_lambertNorth {z₀ z₂ : ℂ}
    (hz₀ : ‖z₀‖ < √2) (hz₂ : ‖z₂‖ < √2)
    (hsum : ‖z₀‖ ^ 2 + ‖z₂‖ ^ 2 = 2)
    (hdir : ‖z₀‖ • z₂ = ‖z₂‖ • z₀) :
    lambertSouth z₀ = lambertNorth z₂ := by
  apply Subtype.ext
  rw [lambertNorth, reflectZS2_coe, lambertSouth_val_of_lt hz₀, lambertSouth_val_of_lt hz₂]
  have hsq0 : √(2 - ‖z₀‖ ^ 2) = ‖z₂‖ := by
    rw [show 2 - ‖z₀‖ ^ 2 = ‖z₂‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg z₂)]
  have hsq2 : √(2 - ‖z₂‖ ^ 2) = ‖z₀‖ := by
    rw [show 2 - ‖z₂‖ ^ 2 = ‖z₀‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg z₀)]
  have hre : ‖z₂‖ * z₀.re = ‖z₀‖ * z₂.re := by
    simpa [Complex.smul_re] using (congrArg Complex.re hdir).symm
  have him : ‖z₂‖ * z₀.im = ‖z₀‖ * z₂.im := by
    simpa [Complex.smul_im] using (congrArg Complex.im hdir).symm
  ext i; fin_cases i
  · change √(2 - ‖z₀‖ ^ 2) * z₀.re = √(2 - ‖z₂‖ ^ 2) * z₂.re
    rw [hsq0, hsq2, hre]
  · change √(2 - ‖z₀‖ ^ 2) * z₀.im = √(2 - ‖z₂‖ ^ 2) * z₂.im
    rw [hsq0, hsq2, him]
  · change ‖z₀‖ ^ 2 - 1 = -(‖z₂‖ ^ 2 - 1)
    linarith

/-! ### Section 3: Radial-direction invariance and bidirectional normalized flow -/

private theorem unit_const_of_hasDerivAt_smul {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℂ} {c : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt w ((c t : ℝ) • w t) t)
    (hne : ∀ t ∈ Icc a b, w t ≠ 0) :
    ‖w a‖⁻¹ • w a = ‖w b‖⁻¹ • w b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  let r2 : ℝ → ℝ := fun t => (w t).re ^ 2 + (w t).im ^ 2
  let ur : ℝ → ℝ := fun t => (w t).re / √(r2 t)
  let ui : ℝ → ℝ := fun t => (w t).im / √(r2 t)
  have hstep : ∀ t ∈ Icc a b, HasDerivAt ur 0 t ∧ HasDerivAt ui 0 t := fun t ht => by
    have hre : HasDerivAt (fun s => (w s).re) (c t * (w t).re) t := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
    have him : HasDerivAt (fun s => (w s).im) (c t * (w t).im) t := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
    have hr2_pos : 0 < r2 t := by
      have hpos : 0 < ‖w t‖ := norm_pos_iff.2 (hne t ht)
      have := norm_sq_complex (w t)
      dsimp only [r2]; nlinarith
    have hr2_d : HasDerivAt r2 (2 * c t * r2 t) t := by
      have h1 := (hre.pow 2).add (him.pow 2)
      convert h1 using 1; dsimp only [r2]; ring
    have hsq_pos : 0 < √(r2 t) := Real.sqrt_pos.2 hr2_pos
    have hsq_d : HasDerivAt (fun s => √(r2 s)) (c t * √(r2 t)) t := by
      have h1 := hr2_d.sqrt hr2_pos.ne'
      convert h1 using 1
      field_simp [hsq_pos.ne']
      rw [Real.sq_sqrt hr2_pos.le]
    exact ⟨by convert hre.div hsq_d hsq_pos.ne' using 1; ring,
      by convert him.div hsq_d hsq_pos.ne' using 1; ring⟩
  have hzero : ∀ φ : ℝ → ℝ, (∀ t ∈ Icc a b, HasDerivAt φ 0 t) → φ b = φ a := by
    intro φ hφ
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) hlt
      (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)
      (fun t ht => hφ t (Ioo_subset_Icc_self ht))
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 hslope.symm).resolve_right (sub_ne_zero.2 hlt.ne'))
  apply Complex.ext
  · simp only [Complex.smul_re, smul_eq_mul, inv_mul_eq_div]
    rw [norm_complex_eq_sqrt, norm_complex_eq_sqrt]
    exact (hzero ur fun t ht => (hstep t ht).1).symm
  · simp only [Complex.smul_im, smul_eq_mul, inv_mul_eq_div]
    rw [norm_complex_eq_sqrt, norm_complex_eq_sqrt]
    exact (hzero ui fun t ht => (hstep t ht).2).symm

private theorem flow_val_eq_sub_of_mem_Icc
    {S : Type*} [TopologicalSpace S] {f : S → ℝ} (hf : Continuous f)
    {ψ : Flow ℝ S} (hanti : ∀ x, Antitone fun t => f (ψ t x))
    {a_lo' a_lo b_hi b_hi' : ℝ} (ha : a_lo' < a_lo) (hb : b_hi < b_hi')
    (hfwd : ∀ x t, 0 ≤ t → a_lo' ≤ f x - t → f x ≤ b_hi' → f (ψ t x) = f x - t)
    {x : S} {t : ℝ} (hx : f x ∈ Icc a_lo b_hi) (hxt : f x - t ∈ Icc a_lo b_hi) :
    f (ψ t x) = f x - t := by
  by_cases ht : 0 ≤ t
  · exact hfwd x t ht (by linarith [hxt.1]) (by linarith [hx.2])
  push Not at ht
  set s : ℝ := -t
  have hs_pos : 0 < s := by linarith
  let A : Set ℝ := {r ∈ Icc 0 s | ∀ u ∈ Icc 0 r, f (ψ (-u) x) = f x + u}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hs_pos.le⟩, fun u hu => by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0; simp⟩
  have hbdd : BddAbove A := ⟨s, fun _ hr => hr.1.2⟩
  set r₀ : ℝ := sSup A
  have hr0_ge : 0 ≤ r₀ := le_csSup hbdd h0A
  have hr0_le : r₀ ≤ s := csSup_le ⟨0, h0A⟩ fun _ hr => hr.1.2
  have hcont_g : Continuous fun u : ℝ => f (ψ (-u) x) :=
    hf.comp (ψ.continuous continuous_neg continuous_const)
  have hr0_mem : r₀ ∈ A := by
    refine ⟨⟨hr0_ge, hr0_le⟩, fun u hu => ?_⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · rcases eq_or_lt_of_le hr0_ge with hr0_zero | hr0_pos
      · rw [← hr0_zero]; simp
      · have hlim1 : Tendsto (fun v => f (ψ (-v) x)) (𝓝[<] r₀) (𝓝 (f (ψ (-r₀) x))) :=
          hcont_g.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun v => f x + v) (𝓝[<] r₀) (𝓝 (f x + r₀)) :=
          (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hcongr : (fun v => f (ψ (-v) x)) =ᶠ[𝓝[<] r₀] fun v => f x + v := by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Ioi_mem_nhds hr0_pos)] with v hv1 hv2
          obtain ⟨r, hrA, hvr⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hv1
          exact hrA.2 v ⟨le_of_lt hv2, hvr.le⟩
        exact tendsto_nhds_unique (hlim1.congr' hcongr) hlim2
    · obtain ⟨r, hrA, hur⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hlt
      exact hrA.2 u ⟨hu.1, hur.le⟩
  have hr0_eq : r₀ = s := by
    by_contra hne
    have hr0_lt : r₀ < s := lt_of_le_of_ne hr0_le hne
    have hfr0 : f (ψ (-r₀) x) = f x + r₀ := hr0_mem.2 r₀ ⟨hr0_ge, le_rfl⟩
    have hfr0_lt : f (ψ (-r₀) x) < b_hi' := by linarith [hfr0, hxt.2, hb, hr0_le]
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1
      (hcont_g.continuousAt.eventually (Iio_mem_nhds hfr0_lt))
    let δ : ℝ := min (min (s - r₀) (a_lo - a_lo')) (δ₁ / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.2 hr0_lt) (sub_pos.2 ha)) (half_pos hδ₁)
    have hδ_le_s : r₀ + δ ≤ s := by
      have h1 : δ ≤ s - r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hδ_le_a : δ ≤ a_lo - a_lo' := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_lt_1 : δ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁)
    have htop_lt : f (ψ (-(r₀ + δ)) x) < b_hi' := hball (by
      rw [Real.dist_eq, show r₀ + δ - r₀ = δ by ring, abs_of_pos hδ_pos]; exact hδ_lt_1)
    have hmem_new : r₀ + δ ∈ A := by
      refine ⟨⟨by linarith, hδ_le_s⟩, fun u hu => ?_⟩
      by_cases hur : u ≤ r₀
      · exact hr0_mem.2 u ⟨hu.1, hur⟩
      push Not at hur
      let z : S := ψ (-u) x
      let d : ℝ := u - r₀
      have hfz_le : f z ≤ b_hi' :=
        le_trans (hanti x (by linarith [hu.2] : -(r₀ + δ) ≤ -u)) htop_lt.le
      have hfz_ge : a_lo ≤ f z := by
        have h1 : f (ψ (-r₀) x) ≤ f z := hanti x (by linarith : -u ≤ -r₀)
        linarith [hfr0, hx.1, hr0_ge]
      have hstep := hfwd z d (by linarith) (by linarith [hu.2]) hfz_le
      have hcomp : ψ d z = ψ (-r₀) x := by
        dsimp only [z, d]
        rw [← ψ.map_add, show u - r₀ + -u = -r₀ by ring]
      rw [hcomp, hfr0] at hstep
      linarith
    linarith [le_csSup hbdd hmem_new]
  have hfinal := hr0_mem.2 s ⟨hs_pos.le, hr0_eq.symm.le⟩
  rw [sub_eq_add_neg]
  simpa [s] using hfinal

/-! ### Section 4: Polar Morse disc charts on a two-critical-point surface -/

private def fin2ToComplex : (Fin (finrank ℝ E2) → ℝ) ≃ₗ[ℝ] ℂ :=
  let hdim : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  let e0 : Fin (finrank ℝ E2) := ⟨0, by omega⟩
  let e1 : Fin (finrank ℝ E2) := ⟨1, by omega⟩
  { toFun := fun v => ⟨v e0, v e1⟩
    invFun := fun z i => if i.1 = 0 then z.re else z.im
    map_add' := fun _ _ => by apply Complex.ext <;> simp
    map_smul' := fun _ _ => by apply Complex.ext <;> simp
    left_inv := fun v => by
      funext i
      have hi : i.1 < 2 := by omega
      interval_cases h : i.1
      · dsimp only; rw [ite_eq_left h]
        exact congrArg v (Fin.ext (show e0.1 = i.1 from h.symm))
      · dsimp only; rw [ite_eq_right (by omega)]
        exact congrArg v (Fin.ext (show e1.1 = i.1 from h.symm))
    right_inv := fun z => by apply Complex.ext <;> simp [e0, e1] }

private theorem norm_sq_fin2ToComplex (v : Fin (finrank ℝ E2) → ℝ) :
    ‖fin2ToComplex v‖ ^ 2 = ∑ i, (v i) ^ 2 := by
  have hdim : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  let e0 : Fin (finrank ℝ E2) := ⟨0, by omega⟩
  let e1 : Fin (finrank ℝ E2) := ⟨1, by omega⟩
  have hpair : (Finset.univ : Finset (Fin (finrank ℝ E2))) = {e0, e1} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hi : i.1 < 2 := by omega
    interval_cases h : i.1
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  have hne : e0 ≠ e1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  rw [hpair, Finset.sum_pair hne, norm_sq_complex]
  rfl

private theorem unit_const_in_morseChart
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {p : S} (φ : MorseChart E2 f p)
    {Y X : (x : S) → TangentSpace (𝓡 2) x}
    (hφ : ∀ y ∈ φ.toChart.source,
      φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (Y y)) =
        fun i => -(φ.weight i * φ.coord (φ.toChart y) i))
    {sgn : ℝ} (hwt : ∀ i, φ.weight i = sgn)
    (hXY : ∀ y, ∃ c : ℝ, 0 ≤ c ∧ X y = c • Y y)
    {ψ : Flow ℝ S} (hψX : ∀ x, IsMIntegralCurve (fun t => ψ t x) X)
    {x : S} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hmem : ∀ t ∈ Icc t₁ t₂, ψ t x ∈ φ.toChart.source ∧ ψ t x ≠ p) :
    ‖fin2ToComplex (φ.coord (φ.toChart (ψ t₁ x)))‖⁻¹ •
        fin2ToComplex (φ.coord (φ.toChart (ψ t₁ x))) =
      ‖fin2ToComplex (φ.coord (φ.toChart (ψ t₂ x)))‖⁻¹ •
        fin2ToComplex (φ.coord (φ.toChart (ψ t₂ x))) := by
  let L : E2 →L[ℝ] ℂ :=
    (φ.coord.trans fin2ToComplex).toContinuousLinearEquiv.toContinuousLinearMap
  let c : S → ℂ := (⇑L) ∘ φ.toChart
  let coef : ℝ → ℝ := fun t => -sgn * Classical.choose (hXY (ψ t x))
  change ‖c (ψ t₁ x)‖⁻¹ • c (ψ t₁ x) = ‖c (ψ t₂ x)‖⁻¹ • c (ψ t₂ x)
  refine unit_const_of_hasDerivAt_smul ht (w := fun t => c (ψ t x)) (c := coef) ?_ ?_
  · intro t ht_mem
    have hsrc : ψ t x ∈ φ.toChart.source := (hmem t ht_mem).1
    have hchart_md : MDifferentiableAt (𝓡 2) (𝓡 2) φ.toChart (ψ t x) :=
      ((contMDiffOn_of_mem_maximalAtlas φ.mem_maximalAtlas _ hsrc).contMDiffAt
        (φ.toChart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
    have hL_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (⇑L) (φ.toChart (ψ t x)) :=
      (L.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _
    have hc_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) c (ψ t x) :=
      hL_md.comp (ψ t x) hchart_md
    have hd := Manifold.hasDerivAt_comp_curve hc_md (hψX x t)
    have hmvf : mvfderiv (𝓡 2) c (ψ t x) (X (ψ t x)) = coef t • c (ψ t x) := by
      rw [mvfderiv_comp_apply (ψ t x) hL_md hchart_md, mvfderiv_eq_fderiv,
        ContinuousLinearMap.comp_apply, L.fderiv, (Classical.choose_spec (hXY (ψ t x))).2,
        map_smul, map_smul, map_smul]
      change Classical.choose (hXY (ψ t x)) •
          fin2ToComplex (φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart (ψ t x) (Y (ψ t x)))) =
        coef t • c (ψ t x)
      rw [hφ (ψ t x) hsrc]
      have hlin : (fun i => -(φ.weight i * φ.coord (φ.toChart (ψ t x)) i)) =
          (-sgn) • φ.coord (φ.toChart (ψ t x)) := by ext i; simp [hwt i]
      rw [hlin, map_smul, smul_smul, mul_comm]; rfl
    simpa [Function.comp_def, hmvf] using hd
  · intro t ht_mem h0
    have h1 : φ.coord (φ.toChart (ψ t x)) = 0 := fin2ToComplex.map_eq_zero_iff.1 h0
    exact (hmem t ht_mem).2 ((φ.toChart_eq_zero_iff (hmem t ht_mem).1).1
      (φ.coord.map_eq_zero_iff.1 h1))

private theorem unit_const_to_time
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {p : S} (φ : MorseChart E2 f p)
    {Y X : (x : S) → TangentSpace (𝓡 2) x}
    (hφ : ∀ y ∈ φ.toChart.source,
      φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (Y y)) =
        fun i => -(φ.weight i * φ.coord (φ.toChart y) i))
    {sgn : ℝ} (hwt : ∀ i, φ.weight i = sgn)
    (hXY : ∀ y, ∃ c : ℝ, 0 ≤ c ∧ X y = c • Y y)
    {ψ : Flow ℝ S} (hψX : ∀ x, IsMIntegralCurve (fun t => ψ t x) X)
    {x : S} {t₀ : ℝ}
    (hmem : ∀ t ∈ Icc (min 0 t₀) (max 0 t₀),
      ψ t x ∈ φ.toChart.source ∧ ψ t x ≠ p) :
    ‖(φ.coord.trans fin2ToComplex) (φ.toChart (ψ t₀ x))‖⁻¹ •
        (φ.coord.trans fin2ToComplex) (φ.toChart (ψ t₀ x)) =
      ‖(φ.coord.trans fin2ToComplex) (φ.toChart x)‖⁻¹ •
        (φ.coord.trans fin2ToComplex) (φ.toChart x) := by
  by_cases ht : 0 ≤ t₀
  · have hsub : Icc 0 t₀ ⊆ Icc (min 0 t₀) (max 0 t₀) := by
      rw [min_eq_left ht, max_eq_right ht]
    simpa using (unit_const_in_morseChart φ hφ hwt hXY hψX ht fun t h => hmem t (hsub h)).symm
  · push Not at ht
    have hsub : Icc t₀ 0 ⊆ Icc (min 0 t₀) (max 0 t₀) := by
      rw [min_eq_right ht.le, max_eq_left ht.le]
    simpa using unit_const_in_morseChart φ hφ hwt hXY hψX ht.le fun t h => hmem t (hsub h)

private def polarMap {S : Type} [TopologicalSpace S] (g : S → ℝ)
    (e : OpenPartialHomeomorph S E2) (L_lin : E2 ≃ₗ[ℝ] ℂ)
    (a_g L ε_c : ℝ) (ψ : Flow ℝ S) (x : S) : ℂ :=
  if g x < a_g + 2 * ε_c then (√L)⁻¹ • L_lin (e x)
  else (√(2 * (g x - a_g) / L) / √(2 * ε_c)) • L_lin (e (ψ (g x - (a_g + ε_c)) x))

private theorem localDiffeo_polar_chart
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {g : S → ℝ} (hg : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g)
    {e : OpenPartialHomeomorph S E2} (he_atlas : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S)
    (L_lin : E2 ≃ₗ[ℝ] ℂ)
    {a_g L ε_c a_lo b_hi r : ℝ} (hL : 0 < L) (hε : 0 < ε_c)
    (ha_lt : a_g < a_lo) (hlo_lt : a_lo < a_g + ε_c) (h2_lt : a_g + 2 * ε_c < b_hi)
    (hr_sq : 2 * ε_c < r ^ 2) (hr_pos : 0 < r)
    (hquad : ∀ y ∈ e.source, g y = a_g + ‖L_lin (e y)‖ ^ 2 / 2)
    (htgt : ∀ z : ℂ, ‖z‖ < r → L_lin.symm z ∈ e.target)
    (hB_cover : ∀ y, g y < a_g + 2 * ε_c → y ∈ e.source ∧ ‖L_lin (e y)‖ < r)
    {ψ : Flow ℝ S}
    (hψ_cd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S => ψ p.1 p.2)
    (hψ_val : ∀ x t, g x ∈ Icc a_lo b_hi → g x - t ∈ Icc a_lo b_hi →
      g (ψ t x) = g x - t)
    (hunit : ∀ x, a_lo ≤ g x → g x < a_g + 2 * ε_c →
      ‖L_lin (e (ψ (g x - (a_g + ε_c)) x))‖⁻¹ • L_lin (e (ψ (g x - (a_g + ε_c)) x)) =
        ‖L_lin (e x)‖⁻¹ • L_lin (e x)) :
    let u := polarMap g e L_lin a_g L ε_c ψ
    (∀ x, g x < a_g + 2 * ε_c → u x = (√L)⁻¹ • L_lin (e x)) ∧
    (∀ x, a_lo < g x → g x < b_hi →
      u x = (√(2 * (g x - a_g) / L) / √(2 * ε_c)) •
        L_lin (e (ψ (g x - (a_g + ε_c)) x))) ∧
    (∀ x, g x < b_hi → a_g ≤ g x → ‖u x‖ ^ 2 = 2 * (g x - a_g) / L) ∧
    (∀ x, g x < b_hi → IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ u x) := by
  intro u
  let h_lo : ℝ := a_g + ε_c
  have h2ε_pos : 0 < 2 * ε_c := by positivity
  have hsq2ε_pos : 0 < √(2 * ε_c) := Real.sqrt_pos.2 h2ε_pos
  have hsqL_pos : 0 < √L := Real.sqrt_pos.2 hL
  have hbranch1 : ∀ x, g x < a_g + 2 * ε_c → u x = (√L)⁻¹ • L_lin (e x) :=
    fun x hx => by simp only [u, polarMap, hx, ↓reduceIte]
  have hlevel_norm : ∀ x, a_lo ≤ g x → g x ≤ b_hi →
      ψ (g x - h_lo) x ∈ e.source ∧ ‖L_lin (e (ψ (g x - h_lo) x))‖ = √(2 * ε_c) := by
    intro x hlo hhi
    have hval : g (ψ (g x - h_lo) x) = h_lo := by
      have := hψ_val x (g x - h_lo) ⟨hlo, hhi⟩ ⟨by linarith, by linarith⟩
      linarith
    have hB := hB_cover (ψ (g x - h_lo) x) (by linarith)
    refine ⟨hB.1, ?_⟩
    have hq := hquad _ hB.1
    rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1; linarith
  have hbranch2 : ∀ x, a_lo < g x → g x < b_hi →
      u x = (√(2 * (g x - a_g) / L) / √(2 * ε_c)) • L_lin (e (ψ (g x - h_lo) x)) := by
    intro x hlo hhi
    by_cases hlt : g x < a_g + 2 * ε_c
    · simp only [u, polarMap, hlt, ↓reduceIte]
      have hB := hB_cover x hlt
      have hq := hquad x hB.1
      have hcx_norm : ‖L_lin (e x)‖ = √(2 * (g x - a_g)) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1; linarith
      have hcx_pos : 0 < ‖L_lin (e x)‖ := by
        rw [hcx_norm]; exact Real.sqrt_pos.2 (by linarith)
      have hlev := hlevel_norm x hlo.le hhi.le
      have hu_eq : (√(2 * ε_c))⁻¹ • L_lin (e (ψ (g x - h_lo) x)) =
          ‖L_lin (e x)‖⁻¹ • L_lin (e x) := by
        have h := hunit x hlo.le hlt
        change ‖L_lin (e (ψ (g x - h_lo) x))‖⁻¹ • L_lin (e (ψ (g x - h_lo) x)) = _ at h
        rwa [hlev.2] at h
      have hρ : √(2 * (g x - a_g) / L) = ‖L_lin (e x)‖ / √L := by
        rw [Real.sqrt_div (by linarith), hcx_norm]
      rw [hρ, div_eq_mul_inv (‖L_lin (e x)‖ / √L), mul_smul, hu_eq, smul_smul]
      congr 1
      field_simp [hcx_pos.ne', hsqL_pos.ne']
    · simp only [u, polarMap, hlt, ↓reduceIte, h_lo]
  have hnorm_sq : ∀ x, g x < b_hi → a_g ≤ g x → ‖u x‖ ^ 2 = 2 * (g x - a_g) / L := by
    intro x hhi hge
    by_cases hlt : g x < a_g + 2 * ε_c
    · rw [hbranch1 x hlt, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsqL_pos),
        mul_pow, inv_pow, Real.sq_sqrt hL.le]
      have hq := hquad x (hB_cover x hlt).1
      rw [show ‖L_lin (e x)‖ ^ 2 = 2 * (g x - a_g) by linarith, inv_mul_eq_div]
    · have hlo : a_lo < g x := by linarith
      rw [hbranch2 x hlo hhi, norm_smul, (hlevel_norm x hlo.le hhi.le).2, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hsq2ε_pos.le),
        div_mul_cancel₀ _ hsq2ε_pos.ne', Real.sq_sqrt (by positivity)]
  refine ⟨hbranch1, hbranch2, hnorm_sq, fun x hx => ?_⟩
  by_cases hlt : g x < a_g + 2 * ε_c
  · let c_scale : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun z => (√L)⁻¹ • z
        invFun := fun z => (√L) • z
        map_add' := fun _ _ => smul_add _ _ _
        map_smul' := fun _ _ => smul_comm _ _ _
        left_inv := fun z => by
          dsimp only; rw [smul_smul, mul_inv_cancel₀ hsqL_pos.ne', one_smul]
        right_inv := fun z => by
          dsimp only; rw [smul_smul, inv_mul_cancel₀ hsqL_pos.ne', one_smul]
        continuous_toFun :=
          (continuous_const : Continuous fun _ : ℂ => (√L)⁻¹).smul continuous_id
        continuous_invFun :=
          (continuous_const : Continuous fun _ : ℂ => √L).smul continuous_id }
    let c_lin : E2 ≃L[ℝ] ℂ := L_lin.toContinuousLinearEquiv.trans c_scale
    have hloc_e : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x :=
      e.isLocalDiffeomorphAt_of_mem_maximalAtlas he_atlas (hB_cover x hlt).1
    have hloc_comp : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun y => c_lin (e y)) x :=
      hloc_e.comp (hg := c_lin.toDiffeomorph.isLocalDiffeomorph (e x))
    refine isLocalDiffeomorphAt_of_eventuallyEq hloc_comp ?_
    filter_upwards [hg.continuous.continuousAt.eventually (Iio_mem_nhds hlt)] with y hy
    exact hbranch1 y hy
  · have hlo : a_lo < g x := by linarith
    let W : Set S := {y | a_lo < g y ∧ g y < b_hi}
    let A : Set ℂ :=
      {z : ℂ | 2 * (a_lo - a_g) / L < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 2 * (b_hi - a_g) / L}
    have hW_open : IsOpen W :=
      (isOpen_Ioi.preimage hg.continuous).inter (isOpen_Iio.preimage hg.continuous)
    have hA_open : IsOpen A :=
      (isOpen_Ioi.preimage (continuous_norm.pow 2)).inter
        (isOpen_Iio.preimage (continuous_norm.pow 2))
    let uF : S → ℂ := fun y =>
      (√(2 * (g y - a_g) / L) / √(2 * ε_c)) • L_lin (e (ψ (g y - h_lo) y))
    let vF : ℂ → S := fun z =>
      ψ (h_lo - (a_g + (L / 2) * ‖z‖ ^ 2))
        (e.symm (L_lin.symm ((√(2 * ε_c) / ‖z‖) • z)))
    have hA_pos : ∀ z ∈ A, 0 < ‖z‖ := fun z hz => by
      have hpos : 0 < ‖z‖ ^ 2 := lt_trans (by positivity) hz.1
      exact norm_pos_iff.2 fun h0 => by simp [h0] at hpos
    have hp_prop : ∀ z ∈ A,
        let p := e.symm (L_lin.symm ((√(2 * ε_c) / ‖z‖) • z))
        p ∈ e.source ∧ L_lin (e p) = (√(2 * ε_c) / ‖z‖) • z ∧ g p = h_lo := by
      intro z hz
      have hzn : 0 < ‖z‖ := hA_pos z hz
      have hnw : ‖(√(2 * ε_c) / ‖z‖) • z‖ = √(2 * ε_c) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hsq2ε_pos hzn),
          div_mul_cancel₀ _ hzn.ne']
      have hlt_r : ‖(√(2 * ε_c) / ‖z‖) • z‖ < r := by
        rw [hnw]
        exact lt_of_sq_lt_sq_nonneg (by rwa [Real.sq_sqrt h2ε_pos.le]) hr_pos.le
      have hmem_t : L_lin.symm ((√(2 * ε_c) / ‖z‖) • z) ∈ e.target := htgt _ hlt_r
      have hmem_s : e.symm (L_lin.symm ((√(2 * ε_c) / ‖z‖) • z)) ∈ e.source :=
        e.map_target hmem_t
      have hcoord : L_lin (e (e.symm (L_lin.symm ((√(2 * ε_c) / ‖z‖) • z)))) =
          (√(2 * ε_c) / ‖z‖) • z := by
        rw [e.right_inv hmem_t, L_lin.apply_symm_apply]
      refine ⟨hmem_s, hcoord, ?_⟩
      have hq := hquad _ hmem_s
      rw [hcoord, hnw, Real.sq_sqrt h2ε_pos.le] at hq
      dsimp only [h_lo]; linarith
    have hmap_src : ∀ y ∈ W, uF y ∈ A := fun y hy => by
      change 2 * (a_lo - a_g) / L < ‖uF y‖ ^ 2 ∧ ‖uF y‖ ^ 2 < 2 * (b_hi - a_g) / L
      have hu_eq : uF y = u y := (hbranch2 y hy.1 hy.2).symm
      rw [hu_eq, hnorm_sq y hy.2 (by linarith [hy.1])]
      exact ⟨by gcongr; exact hy.1, by gcongr; exact hy.2⟩
    have hvF_val : ∀ z ∈ A, g (vF z) = a_g + (L / 2) * ‖z‖ ^ 2 ∧
        a_lo < a_g + (L / 2) * ‖z‖ ^ 2 ∧ a_g + (L / 2) * ‖z‖ ^ 2 < b_hi := fun z hz => by
      have hp := hp_prop z hz
      have h1 : 2 * (a_lo - a_g) < L * ‖z‖ ^ 2 := by
        have := (div_lt_iff₀ hL).1 hz.1; linarith
      have h2 : L * ‖z‖ ^ 2 < 2 * (b_hi - a_g) := by
        have := (lt_div_iff₀ hL).1 hz.2; linarith
      have hfv := hψ_val _ (h_lo - (a_g + (L / 2) * ‖z‖ ^ 2))
        (by rw [hp.2.2]; exact ⟨hlo_lt.le, by linarith⟩)
        (by rw [hp.2.2]; exact ⟨by linarith, by linarith⟩)
      rw [hp.2.2] at hfv
      exact ⟨by linarith, by linarith, by linarith⟩
    have hmap_tgt : ∀ z ∈ A, vF z ∈ W := fun z hz =>
      let hv := hvF_val z hz; ⟨hv.1.symm ▸ hv.2.1, hv.1.symm ▸ hv.2.2⟩
    have hleft : ∀ y ∈ W, vF (uF y) = y := fun y hy => by
      have hlev := hlevel_norm y hy.1.le hy.2.le
      have hu_eq : uF y = u y := (hbranch2 y hy.1 hy.2).symm
      have hnsq : ‖uF y‖ ^ 2 = 2 * (g y - a_g) / L :=
        hu_eq ▸ hnorm_sq y hy.2 (by linarith [hy.1])
      have hnorm_u : ‖uF y‖ = √(2 * (g y - a_g) / L) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hnsq]
      have hnorm_u_pos : 0 < ‖uF y‖ := by
        rw [hnorm_u]; exact Real.sqrt_pos.2 (div_pos (by linarith [hy.1]) hL)
      have hval_back : a_g + (L / 2) * ‖uF y‖ ^ 2 = g y := by
        rw [hnsq]; field_simp [hL.ne']; ring
      have hrescl : (√(2 * ε_c) / ‖uF y‖) • uF y = L_lin (e (ψ (g y - h_lo) y)) := by
        dsimp only [uF]
        rw [smul_smul, hnorm_u]
        have hne_ρ : √(2 * (g y - a_g) / L) ≠ 0 := hnorm_u ▸ hnorm_u_pos.ne'
        rw [show √(2 * ε_c) / √(2 * (g y - a_g) / L) *
            (√(2 * (g y - a_g) / L) / √(2 * ε_c)) = 1 by field_simp [hne_ρ, hsq2ε_pos.ne'],
          one_smul]
      dsimp only [vF]
      rw [hval_back, hrescl, L_lin.symm_apply_apply, e.left_inv hlev.1, ← ψ.map_add,
        show h_lo - g y + (g y - h_lo) = 0 by ring, ψ.map_zero_apply]
    have hright : ∀ z ∈ A, uF (vF z) = z := fun z hz => by
      have hp := hp_prop z hz
      have hzn : 0 < ‖z‖ := hA_pos z hz
      have hfv := (hvF_val z hz).1
      have hρv : √(2 * (g (vF z) - a_g) / L) = ‖z‖ := by
        rw [hfv, show 2 * (a_g + L / 2 * ‖z‖ ^ 2 - a_g) / L = ‖z‖ ^ 2 by
          field_simp [hL.ne']; ring, Real.sqrt_sq (norm_nonneg z)]
      dsimp only [uF]
      rw [hρv, hfv]
      have hback : ψ (a_g + L / 2 * ‖z‖ ^ 2 - h_lo) (vF z) =
          e.symm (L_lin.symm ((√(2 * ε_c) / ‖z‖) • z)) := by
        dsimp only [vF]
        rw [← ψ.map_add,
          show a_g + L / 2 * ‖z‖ ^ 2 - h_lo + (h_lo - (a_g + L / 2 * ‖z‖ ^ 2)) = 0 by ring,
          ψ.map_zero_apply]
      have hcancel : ‖z‖ / √(2 * ε_c) * (√(2 * ε_c) / ‖z‖) = 1 := by
        field_simp [hzn.ne', hsq2ε_pos.ne']
      rw [hback, hp.2.1, smul_smul, hcancel, one_smul]
    have huF_cd : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ uF W := by
      intro y hy
      have hpos : 0 < 2 * (g y - a_g) / L := div_pos (by linarith [hy.1]) hL
      have hρ_cd : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞
          (fun q => √(2 * (g q - a_g) / L) / √(2 * ε_c)) y :=
        ((Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp y
          ((contMDiffAt_const.mul ((hg y).sub contMDiffAt_const)).div_const L)).div_const _
      have hflow_cd : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun q => ψ (g q - h_lo) q) y := by
        let α : S → ℝ × S := fun q => (g q - h_lo, q)
        have hα : ContMDiffAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ α y :=
          ((hg y).sub contMDiffAt_const).prodMk contMDiffAt_id
        exact (hψ_cd (α y)).comp y hα
      have he_cd : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e (ψ (g y - h_lo) y) :=
        (contMDiffOn_of_mem_maximalAtlas he_atlas _ (hlevel_norm y hy.1.le hy.2.le).1).contMDiffAt
          (e.open_source.mem_nhds (hlevel_norm y hy.1.le hy.2.le).1)
      have hc_cd : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
          (fun q => L_lin (e (ψ (g q - h_lo) q))) y := by
        have hLe : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
            (⇑L_lin.toContinuousLinearEquiv ∘ e) (ψ (g y - h_lo) y) :=
          L_lin.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp _ he_cd
        exact hLe.comp (f := fun q => ψ (g q - h_lo) q) y hflow_cd
      exact (hρ_cd.smul hc_cd).contMDiffWithinAt
    have hvF_cd : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ vF A := by
      intro z hz
      have hzn : 0 < ‖z‖ := hA_pos z hz
      have hnsq_cd : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) z := by
        have heq : (fun w : ℂ => ‖w‖ ^ 2) =
            fun w => Complex.reCLM w ^ 2 + Complex.imCLM w ^ 2 := funext norm_sq_complex
        rw [heq]
        exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
      have hnorm_cd : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := by
        have heq : (fun w : ℂ => ‖w‖) = fun w => √(‖w‖ ^ 2) :=
          funext fun w => (Real.sqrt_sq (norm_nonneg w)).symm
        rw [heq]
        exact hnsq_cd.sqrt (pow_pos hzn 2).ne'
      have ht_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞
          (fun w : ℂ => h_lo - (a_g + (L / 2) * ‖w‖ ^ 2)) z :=
        (contDiffAt_const.sub (contDiffAt_const.add (contDiffAt_const.mul hnsq_cd))).contMDiffAt
      have hsc_cd : ContDiffAt ℝ ∞ (fun w : ℂ => (√(2 * ε_c) / ‖w‖) • w) z :=
        (contDiffAt_const.div hnorm_cd hzn.ne').smul contDiffAt_id
      have hlin_cd : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞
          (fun w : ℂ => L_lin.symm ((√(2 * ε_c) / ‖w‖) • w)) z :=
        (L_lin.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z hsc_cd).contMDiffAt
      have hmem_t : L_lin.symm ((√(2 * ε_c) / ‖z‖) • z) ∈ e.target := by
        have hnw : ‖(√(2 * ε_c) / ‖z‖) • z‖ = √(2 * ε_c) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hsq2ε_pos hzn),
            div_mul_cancel₀ _ hzn.ne']
        exact htgt _ (by
          rw [hnw]
          exact lt_of_sq_lt_sq_nonneg (by rwa [Real.sq_sqrt h2ε_pos.le]) hr_pos.le)
      have hes_cd : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e.symm
          (L_lin.symm ((√(2 * ε_c) / ‖z‖) • z)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he_atlas _ hmem_t).contMDiffAt
          (e.open_target.mem_nhds hmem_t)
      have hp_cd : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞
          (fun w : ℂ => e.symm (L_lin.symm ((√(2 * ε_c) / ‖w‖) • w))) z :=
        hes_cd.comp z hlin_cd
      exact ((hψ_cd _).comp z (ht_cd.prodMk hp_cd)).contMDiffWithinAt
    let Φ : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) S ℂ ∞ :=
      { toFun := uF
        invFun := vF
        source := W
        target := A
        map_source' := hmap_src
        map_target' := hmap_tgt
        left_inv' := hleft
        right_inv' := hright
        open_source := hW_open
        open_target := hA_open
        contMDiffOn_toFun := huF_cd
        contMDiffOn_invFun := hvF_cd }
    have hloc_uF : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ uF x :=
      isLocalDiffeomorphAt_of_eqOn (Φ := Φ) ⟨hlo, hx⟩ (eqOn_refl _ _)
    refine isLocalDiffeomorphAt_of_eventuallyEq hloc_uF ?_
    filter_upwards [hW_open.mem_nhds ⟨hlo, hx⟩] with y hy
    exact hbranch2 y hy.1 hy.2

/-! ### Section 5: Sphere recognition via radial circle-lift gluing -/

private theorem levelTransition_props
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {e₁ e₂ : OpenPartialHomeomorph S E2}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S)
    (L₁ L₂ : E2 ≃ₗ[ℝ] ℂ)
    {ψ : Flow ℝ S}
    (hψ_cd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S => ψ p.1 p.2)
    {s ρ : ℝ} (hρ : 0 < ρ)
    (htgt₁ : ∀ z : ℂ, ‖z‖ = ρ → L₁.symm z ∈ e₁.target)
    (hflow_src : ∀ ζ : Circle,
      let p := e₁.symm (L₁.symm (ρ • (ζ : ℂ)))
      ψ s p ∈ e₂.source ∧ ‖L₂ (e₂ (ψ s p))‖ = ρ) :
    let T : Circle → ℂ :=
      fun ζ => ρ⁻¹ • L₂ (e₂ (ψ s (e₁.symm (L₁.symm (ρ • (ζ : ℂ))))))
    (∀ ζ : Circle, ‖T ζ‖ = 1) ∧ ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ T := by
  intro T
  refine ⟨fun ζ => ?_, fun ζ => ?_⟩
  · dsimp only [T]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), (hflow_src ζ).2,
      inv_mul_cancel₀ hρ.ne']
  · have hnw : ‖ρ • (ζ : ℂ)‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, ζ.norm_coe, mul_one]
    have htgt : L₁.symm (ρ • (ζ : ℂ)) ∈ e₁.target := htgt₁ _ hnw
    let M₁ : ℂ →L[ℝ] E2 := ρ • L₁.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have h1 : ContMDiffAt (𝓡 1) (𝓡 2) ∞
        (fun w : Circle => L₁.symm (ρ • (w : ℂ))) ζ := by
      have heq : (fun w : Circle => L₁.symm (ρ • (w : ℂ))) =
          (⇑M₁) ∘ ((↑) : Circle → ℂ) :=
        funext fun w => map_smul L₁.symm ρ (w : ℂ)
      rw [heq]
      exact (M₁.contDiff.contMDiff.comp contMDiff_coe_sphere) ζ
    have h2 : ContMDiffAt (𝓡 1) (𝓡 2) ∞
        (fun w : Circle => e₁.symm (L₁.symm (ρ • (w : ℂ)))) ζ :=
      ((contMDiffOn_symm_of_mem_maximalAtlas he₁ _ htgt).contMDiffAt
        (e₁.open_target.mem_nhds htgt)).comp ζ h1
    have h3 : ContMDiffAt (𝓡 1) (𝓡 2) ∞
        (fun w : Circle => ψ s (e₁.symm (L₁.symm (ρ • (w : ℂ))))) ζ :=
      (hψ_cd _).comp ζ (contMDiffAt_const.prodMk h2)
    have h4 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e₂
        (ψ s (e₁.symm (L₁.symm (ρ • (ζ : ℂ))))) :=
      (contMDiffOn_of_mem_maximalAtlas he₂ _ (hflow_src ζ).1).contMDiffAt
        (e₂.open_source.mem_nhds (hflow_src ζ).1)
    let M₂ : E2 →L[ℝ] ℂ := ρ⁻¹ • L₂.toContinuousLinearEquiv.toContinuousLinearMap
    change ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞
      ((⇑M₂) ∘ fun w : Circle => e₂ (ψ s (e₁.symm (L₁.symm (ρ • (w : ℂ)))))) ζ
    exact M₂.contDiff.contMDiff.contMDiffAt.comp ζ (h4.comp ζ h3)

private theorem complex_polar_circleExp {z : ℂ} (hz : 0 < ‖z‖) :
    ∃ t : ℝ,
      Circle.exp t = ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hz),
          inv_mul_cancel₀ hz.ne'])⟩ ∧
      z = (‖z‖ : ℂ) * Complex.exp (t * Complex.I) := by
  let ζ : Circle := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hz), inv_mul_cancel₀ hz.ne'])⟩
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (addCircleDiffeomorphCircle.symm ζ)
  have hexp : Circle.exp t = ζ := by
    have := congrArg addCircleDiffeomorphCircle ht
    simpa [addCircleDiffeomorphCircle_apply_coe] using this
  refine ⟨t, hexp, ?_⟩
  have h1 : (ζ : ℂ) = Complex.exp (t * Complex.I) := congrArg Subtype.val hexp.symm
  calc z = (‖z‖ : ℂ) * ((‖z‖ : ℂ)⁻¹ * z) := by
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hz.ne'), one_mul]
    _ = (‖z‖ : ℂ) * (ζ : ℂ) := by simp [ζ, Complex.real_smul]
    _ = (‖z‖ : ℂ) * Complex.exp (t * Complex.I) := by rw [h1]

private theorem exists_diffeomorph_sphere_two_of_two_criticalPoints
    {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    (hc0 : criticalCount (𝓡 2) f 0 = 1)
    (hc1 : criticalCount (𝓡 2) f 1 = 0)
    (hc2 : criticalCount (𝓡 2) f 2 = 1) :
    Nonempty (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) := by
  -- Step 1: Extract the unique minimum `m₀` and maximum `m₂`.
  obtain ⟨m₀, hm₀_set⟩ := Set.encard_eq_one.1 (by rwa [criticalCount_def] at hc0)
  obtain ⟨m₂, hm₂_set⟩ := Set.encard_eq_one.1 (by rwa [criticalCount_def] at hc2)
  have hm₁_empty :
      {x ∈ criticalPoints (𝓡 2) f | manifoldMorseIndex (𝓡 2) f x = 1} = ∅ :=
    Set.encard_eq_zero.1 (by rwa [criticalCount_def] at hc1)
  have hm₀_mem : m₀ ∈ criticalPoints (𝓡 2) f ∧ manifoldMorseIndex (𝓡 2) f m₀ = 0 :=
    show m₀ ∈ {x ∈ criticalPoints (𝓡 2) f | manifoldMorseIndex (𝓡 2) f x = 0} from
      hm₀_set.symm ▸ mem_singleton m₀
  have hm₂_mem : m₂ ∈ criticalPoints (𝓡 2) f ∧ manifoldMorseIndex (𝓡 2) f m₂ = 2 :=
    show m₂ ∈ {x ∈ criticalPoints (𝓡 2) f | manifoldMorseIndex (𝓡 2) f x = 2} from
      hm₂_set.symm ▸ mem_singleton m₂
  have hcrit_all : ∀ x, mfderiv (𝓡 2) 𝓘(ℝ) f x = 0 → x = m₀ ∨ x = m₂ := by
    intro x hx
    have hx' : x ∈ criticalPoints (𝓡 2) f := mem_criticalPoints_iff_mfderiv_eq_zero.2 hx
    have hle : manifoldMorseIndex (𝓡 2) f x ≤ 2 := by
      have := manifoldMorseIndex_le_finrank (I := 𝓡 2) (f := f) (x := x)
      rwa [finrank_euclideanSpace_fin] at this
    interval_cases h : manifoldMorseIndex (𝓡 2) f x
    · left; exact show x ∈ ({m₀} : Set S) from hm₀_set ▸ ⟨hx', h⟩
    · exfalso; exact show x ∈ (∅ : Set S) from hm₁_empty ▸ ⟨hx', h⟩
    · right; exact show x ∈ ({m₂} : Set S) from hm₂_set ▸ ⟨hx', h⟩
  have hmin_eq : ∀ x, IsMinOn f univ x → x = m₀ := fun x hx =>
    show x ∈ ({m₀} : Set S) from hm₀_set ▸
      ⟨(hx.isLocalMin univ_mem).mem_criticalPoints,
       manifoldMorseIndex_eq_zero_of_isLocalMin ((hf.contMDiff x).of_le (by norm_cast))
         (hx.isLocalMin univ_mem)⟩
  have hmax_eq : ∀ x, IsMaxOn f univ x → x = m₂ := fun x hx => by
    have hx_crit : x ∈ criticalPoints (𝓡 2) f := (hx.isLocalMax univ_mem).mem_criticalPoints
    have hx_min : IsMinOn (-f) univ x := fun y hy => neg_le_neg (hx hy)
    have hx_neg0 : manifoldMorseIndex (𝓡 2) (-f) x = 0 :=
      manifoldMorseIndex_eq_zero_of_isLocalMin ((hf.neg.contMDiff x).of_le (by norm_cast))
        (hx_min.isLocalMin univ_mem)
    have hsum := (hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1
        hx_crit)).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    rw [finrank_euclideanSpace_fin] at hsum
    exact show x ∈ ({m₂} : Set S) from hm₂_set ▸ ⟨hx_crit, by omega⟩
  have hmin_isMin : IsMinOn f univ m₀ := by
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_univ.exists_isMinOn univ_nonempty hf.contMDiff.continuous.continuousOn
    exact hmin_eq x₀ hx₀ ▸ hx₀
  have hmin_strict : ∀ x, x ≠ m₀ → f m₀ < f x := fun x hx =>
    (hmin_isMin (mem_univ x)).lt_of_ne fun heq => hx (hmin_eq x fun y hy => heq ▸ hmin_isMin hy)
  have hmax_isMax : IsMaxOn f univ m₂ := by
    obtain ⟨x₁, _, hx₁⟩ :=
      isCompact_univ.exists_isMaxOn univ_nonempty hf.contMDiff.continuous.continuousOn
    exact hmax_eq x₁ hx₁ ▸ hx₁
  have hmax_strict : ∀ x, x ≠ m₂ → f x < f m₂ := fun x hx =>
    (hmax_isMax (mem_univ x)).lt_of_ne fun heq => hx (hmax_eq x fun y hy => heq ▸ hmax_isMax hy)
  let a : ℝ := f m₀
  let b : ℝ := f m₂
  let L : ℝ := b - a
  have ha_def : a = f m₀ := rfl
  have hb_def : b = f m₂ := rfl
  have hL_def : L = b - a := rfl
  have hm_ne : m₀ ≠ m₂ := fun h => by
    have := hm₀_mem.2; rw [h, hm₂_mem.2] at this; omega
  have hab : a < b := hmin_strict m₂ hm_ne.symm
  have hL : 0 < L := sub_pos.2 hab
  -- Step 2: Adapted pseudo-gradient and Morse charts at `m₀` and `m₂`.
  obtain ⟨Y, hY⟩ := hf.exists_isAdaptedPseudoGradient
  obtain ⟨φ₀, hφ₀⟩ :=
    hY.exists_morseChart m₀ (mem_criticalPoints_iff_mfderiv_eq_zero.1 hm₀_mem.1)
  obtain ⟨φ₂, hφ₂⟩ :=
    hY.exists_morseChart m₂ (mem_criticalPoints_iff_mfderiv_eq_zero.1 hm₂_mem.1)
  have hwt₀ : ∀ i, φ₀.weight i = 1 := fun i => by
    rcases φ₀.weight_eq_neg_one_or_eq_one i with h | h
    · exfalso
      have hcard : {j | φ₀.weight j < 0}.ncard = 0 := by rw [φ₀.ncard_weight_neg, hm₀_mem.2]
      exact ((Set.ncard_pos (Set.toFinite _)).2 ⟨i, by simp [h]⟩).ne' hcard
    · exact h
  have hwt₂ : ∀ i, φ₂.weight i = -1 := fun i => by
    rcases φ₂.weight_eq_neg_one_or_eq_one i with h | h
    · exact h
    · exfalso
      have hcard : {j | φ₂.weight j < 0}.ncard = Fintype.card (Fin (finrank ℝ E2)) := by
        rw [φ₂.ncard_weight_neg, hm₂_mem.2, Fintype.card_fin, finrank_euclideanSpace_fin]
      have huniv : {j | φ₂.weight j < 0} = univ :=
        Set.eq_of_subset_of_ncard_le (subset_univ _)
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard]) (Set.toFinite _)
      have hi : i ∈ {j | φ₂.weight j < 0} := huniv.symm ▸ mem_univ i
      change φ₂.weight i < 0 at hi
      linarith
  let L₀ : E2 ≃ₗ[ℝ] ℂ := φ₀.coord.trans fin2ToComplex
  let L₂ : E2 ≃ₗ[ℝ] ℂ := φ₂.coord.trans fin2ToComplex
  have hquad₀ : ∀ y ∈ φ₀.toChart.source, f y = a + ‖L₀ (φ₀.toChart y)‖ ^ 2 / 2 :=
    fun y hy => by
      have hq := φ₀.eq_quadratic y hy
      have hsum : ∑ i, φ₀.weight i * (φ₀.coord (φ₀.toChart y) i) ^ 2 =
          ‖L₀ (φ₀.toChart y)‖ ^ 2 := by
        rw [show L₀ (φ₀.toChart y) = fin2ToComplex (φ₀.coord (φ₀.toChart y)) from rfl,
          norm_sq_fin2ToComplex]
        exact Finset.sum_congr rfl fun i _ => by rw [hwt₀ i, one_mul]
      rw [hq, hsum]; linarith
  have hquad₂ : ∀ y ∈ φ₂.toChart.source,
      (-f) y = (-b) + ‖L₂ (φ₂.toChart y)‖ ^ 2 / 2 := fun y hy => by
    have hq := φ₂.eq_quadratic y hy
    have hsum : ∑ i, φ₂.weight i * (φ₂.coord (φ₂.toChart y) i) ^ 2 =
        -(‖L₂ (φ₂.toChart y)‖ ^ 2) := by
      rw [show L₂ (φ₂.toChart y) = fin2ToComplex (φ₂.coord (φ₂.toChart y)) from rfl,
        norm_sq_fin2ToComplex, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hwt₂ i]; ring
    simp only [Pi.neg_apply]; rw [hq, hsum]; linarith
  -- Step 3: Chart balls, sublevel margins, and normalized flow.
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1
    (φ₀.toChart.open_target.preimage L₀.symm.toContinuousLinearEquiv.continuous) 0
    (by simpa using φ₀.apply_self ▸ φ₀.toChart.map_source φ₀.mem_source)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1
    (φ₂.toChart.open_target.preimage L₂.symm.toContinuousLinearEquiv.continuous) 0
    (by simpa using φ₂.apply_self ▸ φ₂.toChart.map_source φ₂.mem_source)
  let B₀ : Set S := φ₀.toChart.source ∩ φ₀.toChart ⁻¹' (L₀ ⁻¹' ball 0 r₀)
  let B₂ : Set S := φ₂.toChart.source ∩ φ₂.toChart ⁻¹' (L₂ ⁻¹' ball 0 r₂)
  have hB₀_open : IsOpen B₀ := φ₀.toChart.isOpen_inter_preimage
    (isOpen_ball.preimage L₀.toContinuousLinearEquiv.continuous)
  have hB₂_open : IsOpen B₂ := φ₂.toChart.isOpen_inter_preimage
    (isOpen_ball.preimage L₂.toContinuousLinearEquiv.continuous)
  have hm₀_B₀ : m₀ ∈ B₀ := ⟨φ₀.mem_source, by simp [hr₀]⟩
  have hm₂_B₂ : m₂ ∈ B₂ := ⟨φ₂.mem_source, by simp [hr₂]⟩
  obtain ⟨m_lo, hm_lo, hB₀_sub⟩ : ∃ m_lo > a, ∀ x, f x < m_lo → x ∈ B₀ := by
    by_cases hne : B₀ᶜ.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        hB₀_open.isClosed_compl.isCompact.exists_isMinOn hne hf.contMDiff.continuous.continuousOn
      exact ⟨f x₀, hmin_strict x₀ (fun h => hx₀ (h ▸ hm₀_B₀)), fun x hx =>
        by_contra fun hxB => not_le_of_gt hx (hmin hxB)⟩
    · exact ⟨b, hab, fun x _ => by_contra fun hxB => hne ⟨x, hxB⟩⟩
  obtain ⟨m_hi, hm_hi, hB₂_sub⟩ : ∃ m_hi < b, ∀ x, m_hi < f x → x ∈ B₂ := by
    by_cases hne : B₂ᶜ.Nonempty
    · obtain ⟨x₁, hx₁, hmax⟩ :=
        hB₂_open.isClosed_compl.isCompact.exists_isMaxOn hne hf.contMDiff.continuous.continuousOn
      exact ⟨f x₁, hmax_strict x₁ (fun h => hx₁ (h ▸ hm₂_B₂)), fun x hx =>
        by_contra fun hxB => not_le_of_gt hx (hmax hxB)⟩
    · exact ⟨a, hab, fun x _ => by_contra fun hxB => hne ⟨x, hxB⟩⟩
  let ε_c : ℝ := min (min (m_lo - a) (b - m_hi)) (min (min (r₀ ^ 2) (r₂ ^ 2)) L) / 16
  have hε_pos : 0 < ε_c := div_pos
    (lt_min (lt_min (sub_pos.2 hm_lo) (sub_pos.2 hm_hi))
      (lt_min (lt_min (pow_pos hr₀ 2) (pow_pos hr₂ 2)) hL)) (by norm_num)
  have hε16 : 16 * ε_c ≤
      min (min (m_lo - a) (b - m_hi)) (min (min (r₀ ^ 2) (r₂ ^ 2)) L) := by
    dsimp only [ε_c]; linarith
  simp only [le_min_iff] at hε16
  have hε_mlo : 4 * ε_c < m_lo - a := by linarith [hε16.1.1]
  have hε_mhi : 4 * ε_c < b - m_hi := by linarith [hε16.1.2]
  have hε_r0 : 8 * ε_c < r₀ ^ 2 := by linarith [hε16.2.1.1]
  have hε_r2 : 8 * ε_c < r₂ ^ 2 := by linarith [hε16.2.1.2]
  have hε_L : 8 * ε_c < L := by linarith [hε16.2.2]
  set a_lo' : ℝ := a + ε_c / 4 with ha_lo'
  set b_hi' : ℝ := b - ε_c / 4 with hb_hi'
  set a_lo : ℝ := a + ε_c / 2 with ha_lo
  set b_hi : ℝ := b - ε_c / 2 with hb_hi
  set h_lo : ℝ := a + ε_c with hh_lo
  set h_hi : ℝ := b - ε_c with hh_hi
  have hband_cpt : IsCompact (f ⁻¹' Icc a_lo' b_hi') :=
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
  have hband_desc : ∀ x, a_lo' ≤ f x → f x ≤ b_hi' → mvfderiv (𝓡 2) f x (Y x) < 0 := by
    intro x h1 h2
    refine hY.mvfderiv_apply_lt_zero x fun hcrit => ?_
    rcases hcrit_all x hcrit with rfl | rfl <;> linarith
  obtain ⟨X, -, hXY, -, ψ, hψ_cd, hψX, hψ_anti, hψ_fwd⟩ :=
    exists_flow_apply_eq_sub_of_mvfderiv_lt_zero hf.contMDiff hY.contMDiff hband_cpt hband_desc
  have hψ_val : ∀ x t, f x ∈ Icc a_lo b_hi → f x - t ∈ Icc a_lo b_hi →
      f (ψ t x) = f x - t := fun x t hx hxt =>
    flow_val_eq_sub_of_mem_Icc hf.contMDiff.continuous hψ_anti
      (by linarith) (by linarith) hψ_fwd hx hxt
  -- Step 4: Build polar disc charts `u₀` and `u₂` using `localDiffeo_polar_chart`.
  have hunit₀ : ∀ x, a_lo ≤ f x → f x < a + 2 * ε_c →
      ‖L₀ (φ₀.toChart (ψ (f x - h_lo) x))‖⁻¹ •
          L₀ (φ₀.toChart (ψ (f x - h_lo) x)) =
        ‖L₀ (φ₀.toChart x)‖⁻¹ • L₀ (φ₀.toChart x) := fun x hlo hhi =>
    unit_const_to_time φ₀ hφ₀ hwt₀ hXY hψX fun t ht => by
      have hlo_t : a_lo ≤ f x - t :=
        (le_max_iff.1 ht.2).elim (fun _ => by linarith) (fun _ => by linarith)
      have hhi_t : f x - t < a + 2 * ε_c :=
        (min_le_iff.1 ht.1).elim (fun _ => by linarith) (fun _ => by linarith)
      have hft : f (ψ t x) = f x - t := hψ_val x t ⟨hlo, by linarith⟩ ⟨hlo_t, by linarith⟩
      exact ⟨(hB₀_sub _ (by linarith)).1, fun h => by linarith [h ▸ hft]⟩
  let ψRev : Flow ℝ S :=
    { toFun := fun t x => ψ (-t) x
      cont' := ψ.continuous continuous_neg.fst' continuous_snd
      map_add' := fun t s x => by rw [neg_add, ψ.map_add]
      map_zero' := fun x => by simp }
  have hψRev_cd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × S => ψRev p.1 p.2 :=
    hψ_cd.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
  have hψRev_val : ∀ x t, (-f) x ∈ Icc (-b_hi) (-a_lo) →
      (-f) x - t ∈ Icc (-b_hi) (-a_lo) → (-f) (ψRev t x) = (-f) x - t := by
    intro x t hx hxt
    simp only [Pi.neg_apply, mem_Icc] at hx hxt ⊢
    have h1 := hψ_val x (-t) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    change -f (ψ (-t) x) = -f x - t
    linarith
  have hunit₂ : ∀ x, -b_hi ≤ (-f) x → (-f) x < -b + 2 * ε_c →
      ‖L₂ (φ₂.toChart (ψRev ((-f) x - (-b + ε_c)) x))‖⁻¹ •
          L₂ (φ₂.toChart (ψRev ((-f) x - (-b + ε_c)) x)) =
        ‖L₂ (φ₂.toChart x)‖⁻¹ • L₂ (φ₂.toChart x) := fun x hlo hhi => by
    simp only [Pi.neg_apply] at hlo hhi
    have htime : ψRev ((-f) x - (-b + ε_c)) x = ψ (f x - h_hi) x := by
      change ψ (-(-f x - (-b + ε_c))) x = ψ (f x - h_hi) x
      congr 1; linarith
    rw [htime]
    exact unit_const_to_time φ₂ hφ₂ hwt₂ hXY hψX fun t ht => by
      have hlo_t : b - 2 * ε_c < f x - t :=
        (le_max_iff.1 ht.2).elim (fun _ => by linarith) (fun _ => by linarith)
      have hhi_t : f x - t ≤ b_hi :=
        (min_le_iff.1 ht.1).elim (fun _ => by linarith) (fun _ => by linarith)
      have hft : f (ψ t x) = f x - t :=
        hψ_val x t ⟨by linarith, by linarith⟩ ⟨by linarith, hhi_t⟩
      exact ⟨(hB₂_sub _ (by linarith)).1, fun h => by linarith [h ▸ hft]⟩
  let u₀ : S → ℂ := polarMap f φ₀.toChart L₀ a L ε_c ψ
  let u₂ : S → ℂ := polarMap (-f) φ₂.toChart L₂ (-b) L ε_c ψRev
  obtain ⟨_, hu₀_b2, hu₀_norm, hu₀_loc⟩ := localDiffeo_polar_chart hf.contMDiff
    φ₀.mem_maximalAtlas L₀ hL hε_pos (by linarith) (by linarith) (by linarith)
    (by linarith) hr₀ hquad₀ (fun z hz => hball₀ (by simpa [mem_ball_zero_iff] using hz))
    (fun y hy =>
      let hB := hB₀_sub y (by linarith)
      ⟨hB.1, by simpa [mem_ball_zero_iff] using hB.2⟩)
    hψ_cd hψ_val hunit₀
  obtain ⟨_, hu₂_b2, hu₂_norm, hu₂_loc⟩ := localDiffeo_polar_chart hf.neg.contMDiff
    φ₂.mem_maximalAtlas L₂ hL hε_pos (by linarith) (by linarith) (by linarith)
    (by linarith) hr₂ hquad₂ (fun z hz => hball₂ (by simpa [mem_ball_zero_iff] using hz))
    (fun y hy => by
      simp only [Pi.neg_apply] at hy
      have hB := hB₂_sub y (by linarith)
      exact ⟨hB.1, by simpa [mem_ball_zero_iff] using hB.2⟩)
    hψRev_cd hψRev_val hunit₂
  -- Step 5: Smooth transition circle diffeomorphism `g : Circle ≃ₘ Circle`.
  let ρc : ℝ := √(2 * ε_c)
  have hρc_pos : 0 < ρc := Real.sqrt_pos.2 (by positivity)
  have hρc_sq : ρc ^ 2 = 2 * ε_c := Real.sq_sqrt (by positivity)
  have hρc_lt_r0 : ρc < r₀ := lt_of_sq_lt_sq_nonneg (by rw [hρc_sq]; linarith) hr₀.le
  have hρc_lt_r2 : ρc < r₂ := lt_of_sq_lt_sq_nonneg (by rw [hρc_sq]; linarith) hr₂.le
  have htgt₀_ρ : ∀ z : ℂ, ‖z‖ = ρc → L₀.symm z ∈ φ₀.toChart.target :=
    fun z hz => hball₀ (by rw [mem_ball_zero_iff, hz]; exact hρc_lt_r0)
  have htgt₂_ρ : ∀ z : ℂ, ‖z‖ = ρc → L₂.symm z ∈ φ₂.toChart.target :=
    fun z hz => hball₂ (by rw [mem_ball_zero_iff, hz]; exact hρc_lt_r2)
  have hnw_ρc : ∀ ζ : Circle, ‖ρc • (ζ : ℂ)‖ = ρc := fun ζ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρc_pos, ζ.norm_coe, mul_one]
  have hfwd_src : ∀ ζ : Circle,
      let p₂ := φ₂.toChart.symm (L₂.symm (ρc • (ζ : ℂ)))
      ψ (h_hi - h_lo) p₂ ∈ φ₀.toChart.source ∧
        ‖L₀ (φ₀.toChart (ψ (h_hi - h_lo) p₂))‖ = ρc := fun ζ => by
    let p₂ := φ₂.toChart.symm (L₂.symm (ρc • (ζ : ℂ)))
    have htgt₂ := htgt₂_ρ _ (hnw_ρc ζ)
    have hL₂p : L₂ (φ₂.toChart p₂) = ρc • (ζ : ℂ) := by
      rw [φ₂.toChart.right_inv htgt₂, L₂.apply_symm_apply]
    have hfp₂ : f p₂ = h_hi := by
      have hq := hquad₂ _ (φ₂.toChart.map_target htgt₂)
      simp only [Pi.neg_apply] at hq
      rw [hL₂p, hnw_ρc ζ, hρc_sq] at hq; linarith
    have hfp₀ : f (ψ (h_hi - h_lo) p₂) = h_lo := by
      have h1 := hψ_val p₂ (h_hi - h_lo) (by rw [hfp₂]; exact ⟨by linarith, by linarith⟩)
        (by rw [hfp₂]; exact ⟨by linarith, by linarith⟩)
      linarith
    have hsrc₀ := (hB₀_sub _ (by linarith)).1
    refine ⟨hsrc₀, ?_⟩
    have hq := hquad₀ _ hsrc₀
    rw [← Real.sqrt_sq (norm_nonneg _)]; change √_ = √(2 * ε_c); congr 1; linarith
  have hrev_src : ∀ ξ : Circle,
      let p₀ := φ₀.toChart.symm (L₀.symm (ρc • (ξ : ℂ)))
      ψ (h_lo - h_hi) p₀ ∈ φ₂.toChart.source ∧
        ‖L₂ (φ₂.toChart (ψ (h_lo - h_hi) p₀))‖ = ρc := fun ξ => by
    let p₀ := φ₀.toChart.symm (L₀.symm (ρc • (ξ : ℂ)))
    have htgt₀ := htgt₀_ρ _ (hnw_ρc ξ)
    have hL₀p : L₀ (φ₀.toChart p₀) = ρc • (ξ : ℂ) := by
      rw [φ₀.toChart.right_inv htgt₀, L₀.apply_symm_apply]
    have hfp₀ : f p₀ = h_lo := by
      have hq := hquad₀ _ (φ₀.toChart.map_target htgt₀)
      rw [hL₀p, hnw_ρc ξ, hρc_sq] at hq; linarith
    have hfp₂ : f (ψ (h_lo - h_hi) p₀) = h_hi := by
      have h1 := hψ_val p₀ (h_lo - h_hi) (by rw [hfp₀]; exact ⟨by linarith, by linarith⟩)
        (by rw [hfp₀]; exact ⟨by linarith, by linarith⟩)
      linarith
    have hsrc₂ := (hB₂_sub _ (by linarith)).1
    refine ⟨hsrc₂, ?_⟩
    have hq := hquad₂ _ hsrc₂
    simp only [Pi.neg_apply] at hq
    rw [← Real.sqrt_sq (norm_nonneg _)]; change √_ = √(2 * ε_c); congr 1; linarith
  obtain ⟨hgRaw_norm, hgRaw_cd⟩ := levelTransition_props φ₂.mem_maximalAtlas
    φ₀.mem_maximalAtlas L₂ L₀ hψ_cd hρc_pos htgt₂_ρ hfwd_src
  obtain ⟨hgInv_norm, hgInv_cd⟩ := levelTransition_props φ₀.mem_maximalAtlas
    φ₂.mem_maximalAtlas L₀ L₂ hψ_cd hρc_pos htgt₀_ρ hrev_src
  let gRaw : Circle → ℂ := fun ζ =>
    ρc⁻¹ • L₀ (φ₀.toChart (ψ (h_hi - h_lo)
      (φ₂.toChart.symm (L₂.symm (ρc • (ζ : ℂ))))))
  let gInvRaw : Circle → ℂ := fun ξ =>
    ρc⁻¹ • L₂ (φ₂.toChart (ψ (h_lo - h_hi)
      (φ₀.toChart.symm (L₀.symm (ρc • (ξ : ℂ))))))
  let g : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toFun := fun ζ => ⟨gRaw ζ, mem_sphere_zero_iff_norm.2 (hgRaw_norm ζ)⟩
      invFun := fun ξ => ⟨gInvRaw ξ, mem_sphere_zero_iff_norm.2 (hgInv_norm ξ)⟩
      left_inv := fun ζ => by
        apply Subtype.ext
        change ρc⁻¹ • L₂ (φ₂.toChart (ψ (h_lo - h_hi)
          (φ₀.toChart.symm (L₀.symm (ρc • gRaw ζ))))) = (ζ : ℂ)
        rw [show ρc • gRaw ζ = L₀ (φ₀.toChart (ψ (h_hi - h_lo)
              (φ₂.toChart.symm (L₂.symm (ρc • (ζ : ℂ)))))) by
            dsimp only [gRaw]; rw [smul_smul, mul_inv_cancel₀ hρc_pos.ne', one_smul],
          L₀.symm_apply_apply, φ₀.toChart.left_inv (hfwd_src ζ).1, ← ψ.map_add,
          show h_lo - h_hi + (h_hi - h_lo) = 0 by ring, ψ.map_zero_apply,
          φ₂.toChart.right_inv (htgt₂_ρ _ (hnw_ρc ζ)), L₂.apply_symm_apply, smul_smul,
          inv_mul_cancel₀ hρc_pos.ne', one_smul]
      right_inv := fun ξ => by
        apply Subtype.ext
        change ρc⁻¹ • L₀ (φ₀.toChart (ψ (h_hi - h_lo)
          (φ₂.toChart.symm (L₂.symm (ρc • gInvRaw ξ))))) = (ξ : ℂ)
        rw [show ρc • gInvRaw ξ = L₂ (φ₂.toChart (ψ (h_lo - h_hi)
              (φ₀.toChart.symm (L₀.symm (ρc • (ξ : ℂ)))))) by
            dsimp only [gInvRaw]; rw [smul_smul, mul_inv_cancel₀ hρc_pos.ne', one_smul],
          L₂.symm_apply_apply, φ₂.toChart.left_inv (hrev_src ξ).1, ← ψ.map_add,
          show h_hi - h_lo + (h_lo - h_hi) = 0 by ring, ψ.map_zero_apply,
          φ₀.toChart.right_inv (htgt₀_ρ _ (hnw_ρc ξ)), L₀.apply_symm_apply, smul_smul,
          inv_mul_cancel₀ hρc_pos.ne', one_smul]
      contMDiff_toFun := hgRaw_cd.codRestrict_sphere _
      contMDiff_invFun := hgInv_cd.codRestrict_sphere _ }
  -- Step 6: Lift `g` radially to a norm-preserving diffeomorphism `K : ℂ ≃ₘ ℂ`.
  let eC := addCircleDiffeomorphCircle
  let φC : AddCircle (2 * Real.pi) ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle (2 * Real.pi) :=
    (eC.trans g).trans eC.symm
  obtain ⟨F, hF_cd, hF_lift, hF_cases⟩ := φC.exists_addCircle_lift (by simp)
  have hF_exp : ∀ t : ℝ, Circle.exp (F t) = g (Circle.exp t) := fun t => by
    have h1 := congrArg eC (hF_lift t)
    simpa [φC, eC, addCircleDiffeomorphCircle_apply_coe] using h1.symm
  obtain ⟨K, hK_norm, hK_outer⟩ :
      ∃ K : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
        (∀ z : ℂ, ‖K z‖ = ‖z‖) ∧
        (∀ (z : ℂ) (ζ : Circle), 2 / 3 ≤ ‖z‖ → (ζ : ℂ) = ‖z‖⁻¹ • z →
          K z = ‖z‖ • (g ζ : ℂ)) := by
    rcases hF_cases with ⟨hper, hpos⟩ | ⟨hper, hneg⟩
    · refine ⟨circleLiftDiffeomorph hper hF_cd hpos,
        norm_circleLiftDiffeomorph hper hF_cd hpos, fun z ζ hz hζ => ?_⟩
      obtain ⟨t, ht, hz_eq⟩ := complex_polar_circleExp (by linarith : 0 < ‖z‖)
      have hKeq : circleLiftDiffeomorph hper hF_cd hpos z =
          (‖z‖ : ℂ) * Complex.exp (F t * Complex.I) := by
        conv_lhs => rw [hz_eq]
        exact circleLiftDiffeomorph_mul_exp_of_le hper hF_cd hpos hz t
      have hζt : ζ = Circle.exp t :=
        Subtype.ext (hζ.trans (congrArg Subtype.val ht.symm))
      rw [hKeq, hζt, ← hF_exp t, Complex.real_smul]; rfl
    · let F' : ℝ → ℝ := fun t => F (-t)
      have hF'_cd : ContDiff ℝ ∞ F' := hF_cd.comp contDiff_neg
      have hper' : ∀ t, F' (t + 2 * Real.pi) = F' t + 2 * Real.pi := fun t => by
        have h1 := hper (-t - 2 * Real.pi)
        rw [show -t - 2 * Real.pi + 2 * Real.pi = -t by ring] at h1
        change F (-(t + 2 * Real.pi)) = F (-t) + 2 * Real.pi
        rw [show -(t + 2 * Real.pi) = -t - 2 * Real.pi by ring]; linarith
      have hpos' : ∀ t, 0 < deriv F' t := fun t => by
        have hd : HasDerivAt F' (-deriv F (-t)) t := by
          simpa [F', Function.comp_def, mul_neg_one] using
            ((hF_cd.differentiable (by simp)) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
        rw [hd.deriv]; linarith [hneg (-t)]
      let H := circleLiftDiffeomorph hper' hF'_cd hpos'
      let J : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := Complex.conjCLE.toDiffeomorph
      refine ⟨J.trans H, fun z => by simp [H, J, norm_circleLiftDiffeomorph],
        fun z ζ hz hζ => ?_⟩
      obtain ⟨t, ht, hz_eq⟩ := complex_polar_circleExp (by linarith : 0 < ‖z‖)
      have hJz : J z = (‖z‖ : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
        change starRingEnd ℂ z = _
        conv_lhs => rw [hz_eq]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2; rw [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
      change H (J z) = _
      rw [hJz, circleLiftDiffeomorph_mul_exp_of_le hper' hF'_cd hpos' hz (-t)]
      have hζt : ζ = Circle.exp t :=
        Subtype.ext (hζ.trans (congrArg Subtype.val ht.symm))
      rw [show F' (-t) = F t by simp [F'], hζt, ← hF_exp t, Complex.real_smul]; rfl
  -- Step 7: Glue `lambertSouth ∘ u₀` and `lambertNorth ∘ K ∘ u₂` into a local diffeo.
  let V₀ : Set S := {x | f x < a + 3 * L / 4}
  let V₂ : Set S := {x | a + L / 4 < f x}
  have hV₀_open : IsOpen V₀ := isOpen_Iio.preimage hf.contMDiff.continuous
  have hV₂_open : IsOpen V₂ := isOpen_Ioi.preimage hf.contMDiff.continuous
  have hu₂_norm' : ∀ x, a_lo < f x → ‖u₂ x‖ ^ 2 = 2 * (b - f x) / L := fun x hx => by
    have hfx_le : f x ≤ f m₂ := hmax_isMax (mem_univ x)
    have h := hu₂_norm x (by simp only [Pi.neg_apply]; linarith)
      (by simp only [Pi.neg_apply]; linarith)
    change ‖u₂ x‖ ^ 2 = 2 * (-f x - -b) / L at h; rw [h]; ring
  have hlt_sqrt2 : ∀ {w : ℂ}, ‖w‖ ^ 2 < 2 → ‖w‖ < √2 := fun h =>
    lt_of_sq_lt_sq_nonneg (by rwa [Real.sq_sqrt (by norm_num)]) (Real.sqrt_nonneg 2)
  have hglue : ∀ x ∈ V₀ ∩ V₂, lambertSouth (u₀ x) = lambertNorth (K (u₂ x)) := by
    intro x ⟨hx₀, hx₂⟩
    change f x < a + 3 * L / 4 at hx₀
    change a + L / 4 < f x at hx₂
    have hx_lo : a_lo < f x := by linarith
    have hx_hi : f x < b_hi := by linarith
    have hnsq0 : ‖u₀ x‖ ^ 2 = 2 * (f x - a) / L :=
      hu₀_norm x hx_hi (hmin_isMin (mem_univ x))
    have hnsq2 : ‖u₂ x‖ ^ 2 = 2 * (b - f x) / L := hu₂_norm' x hx_lo
    have hsum : ‖u₀ x‖ ^ 2 + ‖K (u₂ x)‖ ^ 2 = 2 := by
      rw [hK_norm, hnsq0, hnsq2, ← add_div]; field_simp [hL.ne']; linarith
    have hlt0 : ‖u₀ x‖ < √2 := hlt_sqrt2 (by rw [hnsq0, div_lt_iff₀ hL]; linarith)
    have hlt2 : ‖K (u₂ x)‖ < √2 :=
      hlt_sqrt2 (by rw [hK_norm, hnsq2, div_lt_iff₀ hL]; linarith)
    have hu₂_ge : 2 / 3 ≤ ‖u₂ x‖ :=
      (lt_of_sq_lt_sq_nonneg (by rw [hnsq2, lt_div_iff₀ hL]; linarith) (norm_nonneg _)).le
    have hu₀_pos : 0 < ‖u₀ x‖ := by
      have h1 : 0 < ‖u₀ x‖ ^ 2 := by rw [hnsq0]; exact div_pos (by linarith) hL
      exact norm_pos_iff.2 fun h0 => by simp [h0] at h1
    have hu₂_pos : 0 < ‖u₂ x‖ := by linarith
    let v₀ : ℂ := L₀ (φ₀.toChart (ψ (f x - h_lo) x))
    let v₂ : ℂ := L₂ (φ₂.toChart (ψ (f x - h_hi) x))
    have hu₀_eq : u₀ x = (‖u₀ x‖ / ρc) • v₀ := by
      have h := hu₀_b2 x hx_lo hx_hi
      have hρ₀ : √(2 * (f x - a) / L) = ‖u₀ x‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), hnsq0]
      change u₀ x = (√(2 * (f x - a) / L) / ρc) • v₀ at h; rwa [hρ₀] at h
    have hu₂_eq : u₂ x = (‖u₂ x‖ / ρc) • v₂ := by
      have h := hu₂_b2 x (by simp only [Pi.neg_apply]; linarith)
        (by simp only [Pi.neg_apply]; linarith)
      have htime2 : ψRev ((-f) x - (-b + ε_c)) x = ψ (f x - h_hi) x := by
        change ψ (-(-f x - (-b + ε_c))) x = ψ (f x - h_hi) x; congr 1; linarith
      have hρ₂ : √(2 * ((-f) x - (-b)) / L) = ‖u₂ x‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), hnsq2]; simp only [Pi.neg_apply]; congr 1; ring
      change u₂ x = (√(2 * ((-f) x - (-b)) / L) / ρc) •
        L₂ (φ₂.toChart (ψRev ((-f) x - (-b + ε_c)) x)) at h
      rwa [htime2, hρ₂] at h
    have hq₂_val : f (ψ (f x - h_hi) x) = h_hi := by
      have := hψ_val x (f x - h_hi) ⟨hx_lo.le, hx_hi.le⟩ ⟨by linarith, by linarith⟩
      linarith
    have hq₂_src : ψ (f x - h_hi) x ∈ φ₂.toChart.source := (hB₂_sub _ (by linarith)).1
    have hq₀_eq : ψ (h_hi - h_lo) (ψ (f x - h_hi) x) = ψ (f x - h_lo) x := by
      rw [← ψ.map_add]; congr 1; ring
    let ζ₂ : Circle := ⟨‖u₂ x‖⁻¹ • u₂ x, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu₂_pos),
        inv_mul_cancel₀ hu₂_pos.ne'])⟩
    have hζ₂_val : ρc • (ζ₂ : ℂ) = v₂ := by
      change ρc • (‖u₂ x‖⁻¹ • u₂ x) = v₂
      have hc : ρc * ‖u₂ x‖⁻¹ * (‖u₂ x‖ / ρc) = 1 := by
        field_simp [hu₂_pos.ne', hρc_pos.ne']
      calc ρc • (‖u₂ x‖⁻¹ • u₂ x)
          = (ρc * ‖u₂ x‖⁻¹) • u₂ x := smul_smul _ _ _
        _ = (ρc * ‖u₂ x‖⁻¹) • ((‖u₂ x‖ / ρc) • v₂) := congrArg _ hu₂_eq
        _ = v₂ := by rw [smul_smul, hc, one_smul]
    have hg_eq : (g ζ₂ : ℂ) = ‖u₀ x‖⁻¹ • u₀ x := by
      change gRaw ζ₂ = _
      dsimp only [gRaw]
      have hLv₂ : L₂.symm v₂ = φ₂.toChart (ψ (f x - h_hi) x) := L₂.symm_apply_apply _
      rw [hζ₂_val, hLv₂, φ₂.toChart.left_inv hq₂_src, hq₀_eq]
      calc ρc⁻¹ • v₀ = (‖u₀ x‖⁻¹ * (‖u₀ x‖ / ρc)) • v₀ := by
            congr 1; field_simp [hu₀_pos.ne', hρc_pos.ne']
        _ = ‖u₀ x‖⁻¹ • ((‖u₀ x‖ / ρc) • v₀) := (smul_smul _ _ _).symm
        _ = ‖u₀ x‖⁻¹ • u₀ x := congrArg _ hu₀_eq.symm
    have hdir : ‖u₀ x‖ • K (u₂ x) = ‖K (u₂ x)‖ • u₀ x := by
      rw [hK_norm, hK_outer (u₂ x) ζ₂ hu₂_ge rfl, hg_eq, smul_smul, smul_smul]
      congr 1; field_simp [hu₀_pos.ne']
    exact lambertSouth_eq_lambertNorth hlt0 hlt2 hsum hdir
  let Φ : S → S2 := fun x =>
    if f x < a + 3 * L / 4 then lambertSouth (u₀ x) else lambertNorth (K (u₂ x))
  have hΦ_loc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ Φ := by
    intro x
    by_cases hx₀ : f x < a + 3 * L / 4
    · have hlt0 : ‖u₀ x‖ < √2 := hlt_sqrt2 (by
        rw [hu₀_norm x (by linarith) (hmin_isMin (mem_univ x)), div_lt_iff₀ hL]; linarith)
      have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (lambertSouth ∘ u₀) x :=
        (hu₀_loc x (by linarith)).comp (hg := isLocalDiffeomorphAt_lambertSouth hlt0)
      refine isLocalDiffeomorphAt_of_eventuallyEq hloc ?_
      filter_upwards [hV₀_open.mem_nhds hx₀] with y hy
      simp only [Φ, Function.comp_apply, show f y < a + 3 * L / 4 from hy, ↓reduceIte]
    · have hx₂ : a + L / 4 < f x := by linarith
      have hlt2 : ‖K (u₂ x)‖ < √2 := hlt_sqrt2 (by
        rw [hK_norm, hu₂_norm' x (by linarith), div_lt_iff₀ hL]; linarith)
      have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (lambertNorth ∘ (K ∘ u₂)) x :=
        ((hu₂_loc x (by simp only [Pi.neg_apply]; linarith)).comp
          (hg := K.isLocalDiffeomorph (u₂ x))).comp
          (hg := isLocalDiffeomorphAt_lambertNorth hlt2)
      refine isLocalDiffeomorphAt_of_eventuallyEq hloc ?_
      filter_upwards [hV₂_open.mem_nhds hx₂] with y hy
      dsimp only [Φ, Function.comp_apply]
      by_cases hy₀ : f y < a + 3 * L / 4
      · simp only [hy₀, ↓reduceIte]; exact hglue y ⟨hy₀, hy⟩
      · simp only [hy₀, ↓reduceIte]
  have hΦ_bij : Bijective Φ := hΦ_loc.bijective_of_compactSpace_sphere (n := 2) le_rfl
  exact ⟨hΦ_loc.diffeomorphOfBijective hΦ_bij⟩

/-- Every compact, connected, orientable smooth 2-manifold with `dim_ℚ H₁(S; ℚ) ≤ 1` is
smoothly diffeomorphic to the unit 2-sphere `S² ⊆ ℝ³`. -/
public theorem nonempty_diffeomorph_sphere_two
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hO : Orientable (𝓡 2) S)
    (hb1 : finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of S)) ≤ 1) :
    Nonempty (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨f, hf, hc0, hc1, hc2⟩ := exists_isMorse_two_criticalPoints_of_orientable hO hb1
  exact exists_diffeomorph_sphere_two_of_two_criticalPoints hf hc0 hc1 hc2

end TauCeti
