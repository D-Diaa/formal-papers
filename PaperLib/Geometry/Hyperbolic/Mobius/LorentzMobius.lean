module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CayleyModel
public import PaperLib.Geometry.HyperbolicPolyhedra.Horosphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzBoundary
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Orthochronous Lorentz Group and Möbius Embeddings

Möbius geometry of `TauCeti.OrthochronousLorentz V`:
1. Basepoint stabilizer via `lorentzOfLinearIsometryEquiv`, `lorentzReflection` (Euclidean
   reflections & sphere inversions), `lorentzBoost`, `prodLorentzOrth`, transitivity on
   `hyperboloid V` and `Hyperboloid.positiveLightCone V`, Cartan–Dieudonné with `≤ d + 1` length
   bound, and bidirectional `(w, u, v, Q)` block characterization.
2. `invStereo`, `hypToSphere`, `euclidLightLift`, `hypLightLift`, horosphere-orbit rigidity, and
   conformal lifts `euclidIsomToLorentz`, `euclidSimToLorentz`, `hypIsomToLorentz`.
3. Concrete non-vacuity witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.Geometry.Mobius.fixes_basepoint_iff_exists_lorentzOfLinearIsometryEquiv`,
  `PaperLib.Geometry.Mobius.lorentzReflection`,
  `PaperLib.Geometry.Mobius.lorentzReflection_smul_sphere_of_fst_eq_zero`,
  `PaperLib.Geometry.Mobius.lorentzReflection_smul_sphere_inversion`,
  `PaperLib.Geometry.Mobius.lorentzBoost`,
  `PaperLib.Geometry.Mobius.prodLorentzOrth`, `PaperLib.Geometry.Mobius.prodLorentzOrthHom`,
  `PaperLib.Geometry.Mobius.exists_lorentzReflection_basepoint_eq`,
  `PaperLib.Geometry.Mobius.exists_smul_hyperboloid_eq`,
  `PaperLib.Geometry.Mobius.exists_smul_positiveLightCone_eq`,
  `PaperLib.Geometry.Mobius.exists_list_lorentzReflection_eq`,
  `PaperLib.Geometry.Mobius.blockCLM`,
  `PaperLib.Geometry.Mobius.blockCLM_preserves_lorentzForm_iff`,
  `PaperLib.Geometry.Mobius.OrthochronousLorentz.block_decomp`,
  `PaperLib.Geometry.Mobius.exists_orthochronous_of_blockCLM_iff`
- `PaperLib.Geometry.Mobius.invStereo`, `PaperLib.Geometry.Mobius.invStereo_range`,
  `PaperLib.Geometry.Mobius.euclidLightLift`, `PaperLib.Geometry.Mobius.hypToSphere`,
  `PaperLib.Geometry.Mobius.hypToSphere_range`, `PaperLib.Geometry.Mobius.hypLightLift`,
  `PaperLib.Geometry.Mobius.isFixed_of_orbits_subset_horosphere`,
  `PaperLib.Geometry.Mobius.southLight`,
  `PaperLib.Geometry.Mobius.euclidIsomToLorentz`,
  `PaperLib.Geometry.Mobius.fixes_southLight_iff_exists_euclidIsom`,
  `PaperLib.Geometry.Mobius.euclidSimToLorentz`,
  `PaperLib.Geometry.Mobius.scales_southLight_iff_exists_euclidSim`,
  `PaperLib.Geometry.Mobius.hypIsomToLorentz`, `PaperLib.Geometry.Mobius.hypIsomToLorentzHom`

## References

- U. Hertrich-Jeromin, *Introduction to Möbius Differential Geometry*, Cambridge University
  Press, 2003, DOI: `10.1017/cbo9780511546693`.
- J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Springer, 2006,
  DOI: `10.1007/978-0-387-47322-2`.
- T. E. Cecil, *Lie Sphere Geometry*, Springer, 1992, DOI: `10.1007/978-1-4757-4096-7`.
- C. Wang, *Moebius geometry of submanifolds in Sn*, Manuscripta Math. 96 (1998), 517–534,
  DOI: `10.1007/s002290050080`.
- P. Scott, *The Geometries of 3-Manifolds*, Bull. London Math. Soc. 15 (1983), 401–487,
  DOI: `10.1112/blms/15.5.401`.
-/

public section

noncomputable section

namespace PaperLib.Geometry.Mobius

open Metric Set TauCeti
open scoped InnerProductSpace

/-! ### 1. Orthogonal embeddings, reflections, transitivity, Cartan–Dieudonné, and blocks -/

section ReflectionsAndBlocks

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def mkOrthochronous (L L_inv : (ℝ × V) →L[ℝ] (ℝ × V))
    (hl : ∀ v, L_inv (L v) = v) (hr : ∀ v, L (L_inv v) = v)
    (hform : ∀ u v, lorentzForm (L u) (L v) = lorentzForm u v) (hpos : 0 < (L (1, 0)).1) :
    OrthochronousLorentz V where
  toEquiv :=
    { toFun := L, invFun := L_inv, map_add' := L.map_add, map_smul' := L.map_smul,
      left_inv := hl, right_inv := hr, continuous_toFun := L.continuous,
      continuous_invFun := L_inv.continuous }
  lorentzForm_map' := hform; future_pos' := hpos

/-- Characterization of the basepoint stabilizer via `TauCeti.lorentzBaseStabilizerMulEquiv`:
`g (1, 0) = (1, 0)` iff `g = lorentzOfLinearIsometryEquiv Q` for some `Q : V ≃ₗᵢ[ℝ] V`. -/
theorem fixes_basepoint_iff_exists_lorentzOfLinearIsometryEquiv
    (g : OrthochronousLorentz V) :
    g (1, 0) = (1, 0) ↔ ∃ Q : V ≃ₗᵢ[ℝ] V, g = lorentzOfLinearIsometryEquiv Q :=
  ⟨fun h10 ↦ ⟨lorentzBaseStabilizerMulEquiv ⟨g, h10⟩,
    (lorentzOfLinearIsometryEquiv_lorentzBaseStabilizerToLinearIsometryEquiv ⟨g, h10⟩).symm⟩,
   fun ⟨Q, hQ⟩ ↦ by rw [hQ, lorentzOfLinearIsometryEquiv_apply]; exact Prod.ext rfl Q.map_zero⟩

private def lorentzReflectionLM (u : ℝ × V) : (ℝ × V) →L[ℝ] (ℝ × V) :=
  ContinuousLinearMap.id ℝ (ℝ × V) - ((2 : ℝ) • lorentzForm u).smulRight u

private lemma lorentzReflectionLM_apply (u v : ℝ × V) :
    lorentzReflectionLM u v = v - (2 * lorentzForm v u) • u := by
  simp [lorentzReflectionLM, lorentzForm_comm u v]

private lemma lorentzReflectionLM_comp_self {u : ℝ × V} (hu : lorentzForm u u = 1) (v : ℝ × V) :
    lorentzReflectionLM u (lorentzReflectionLM u v) = v := by
  simp only [lorentzReflectionLM_apply, map_sub, map_smul, lorentzForm_comm _ u]
  rw [lorentzForm_comm u v]; simp [hu]; module

/-- Spacelike Lorentz reflection `v ↦ v - (2 * lorentzForm v u) • u` across `uᗮ`. -/
def lorentzReflection (u : ℝ × V) (hu : lorentzForm u u = 1) : OrthochronousLorentz V :=
  mkOrthochronous (lorentzReflectionLM u) (lorentzReflectionLM u)
    (lorentzReflectionLM_comp_self hu) (lorentzReflectionLM_comp_self hu)
    (fun x y ↦ by
      rw [lorentzReflectionLM_apply, lorentzReflectionLM_apply]
      simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, lorentzForm_comm u y, hu]
      ring)
    (by rw [lorentzReflectionLM_apply, lorentzForm_apply]; simp; nlinarith [sq_nonneg u.1])

/-- Definitional unfolding of `lorentzReflection`. -/
theorem lorentzReflection_def (u : ℝ × V) (hu : lorentzForm u u = 1) (v : ℝ × V) :
    lorentzReflection u hu v = v - (2 * lorentzForm v u) • u := lorentzReflectionLM_apply u v

/-- Evaluation of `lorentzReflection`. -/
@[simp] theorem lorentzReflection_apply (u : ℝ × V) (hu : lorentzForm u u = 1) (v : ℝ × V) :
    lorentzReflection u hu v = v - (2 * lorentzForm v u) • u := lorentzReflectionLM_apply u v

/-- Every `lorentzReflection` is its own inverse. -/
@[simp] theorem lorentzReflection_inv (u : ℝ × V) (hu : lorentzForm u u = 1) :
    (lorentzReflection u hu)⁻¹ = lorentzReflection u hu := OrthochronousLorentz.ext fun _ ↦ by rfl

/-- Squaring a `lorentzReflection` yields `1`. -/
@[simp] theorem lorentzReflection_mul_self (u : ℝ × V) (hu : lorentzForm u u = 1) :
    lorentzReflection u hu * lorentzReflection u hu = 1 :=
  OrthochronousLorentz.ext fun v ↦ lorentzReflectionLM_comp_self hu v

/-- When `u.1 = 0`, `lorentzReflection u hu` acts on `Metric.sphere 0 1` as Householder
reflection across `u.2ᗮ`. -/
theorem lorentzReflection_smul_sphere_of_fst_eq_zero {u : ℝ × V} (hu : lorentzForm u u = 1)
    (hu0 : u.1 = 0) (θ : Metric.sphere (0 : V) 1) :
    ((lorentzReflection u hu • θ : Metric.sphere (0 : V) 1) : V) =
      (θ : V) - (2 * ⟪(θ : V), u.2⟫_ℝ) • u.2 := by
  rw [OrthochronousLorentz.coe_smul_sphere, lorentzReflection_apply]; simp [lorentzForm_apply, hu0]

/-- When `u.1 ≠ 0`, `lorentzReflection u hu` acts on `Metric.sphere 0 1` as sphere inversion
centered at `a = (u.1)⁻¹ • u.2` with squared radius `rSq = (u.1 ^ 2)⁻¹`. -/
theorem lorentzReflection_smul_sphere_inversion {u : ℝ × V} (hu : lorentzForm u u = 1)
    (hu0 : u.1 ≠ 0) (θ : Metric.sphere (0 : V) 1) :
    let a : V := (u.1)⁻¹ • u.2; let rSq : ℝ := (u.1 ^ 2)⁻¹
    ‖a‖ ^ 2 - 1 = rSq ∧ 0 < rSq ∧ ((lorentzReflection u hu • θ : Metric.sphere (0 : V) 1) : V) =
      a + (rSq / ‖(θ : V) - a‖ ^ 2) • ((θ : V) - a) := by
  intro a rSq
  have hu2 : ‖u.2‖ ^ 2 - u.1 ^ 2 = 1 := by
    simpa [lorentzForm_apply, real_inner_self_eq_norm_sq, sq] using hu
  have hrSq : 0 < rSq := inv_pos.mpr (sq_pos_of_ne_zero hu0)
  have ha_sq : ‖a‖ ^ 2 - 1 = rSq := by
    dsimp only [a, rSq]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      show ‖u.2‖ ^ 2 = u.1 ^ 2 + 1 by linarith]; field_simp [hu0]; ring
  refine ⟨ha_sq, hrSq, ?_⟩; rw [OrthochronousLorentz.coe_smul_sphere]
  set t' := (lorentzReflection u hu (1, (θ : V))).1
  have ht'p : 0 < t' := (lorentzReflection u hu).lightlike_time_pos θ
  have ht' : t' = 1 + 2 * u.1 ^ 2 - 2 * u.1 * ⟪(θ : V), u.2⟫_ℝ := by
    dsimp only [t']; rw [lorentzReflection_apply, lorentzForm_apply]; simp; ring
  have hdist : ‖(θ : V) - a‖ ^ 2 = rSq * t' := by
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp θ.2, one_pow, show ‖a‖ ^ 2 = rSq + 1 by
      linarith, show ⟪(θ : V), a⟫_ℝ = u.1⁻¹ * ⟪(θ : V), u.2⟫_ℝ by
        simp [a, real_inner_smul_right], ht']; dsimp only [rSq]; field_simp [hu0]; ring
  rw [show rSq / ‖(θ : V) - a‖ ^ 2 = t'⁻¹ by
      rw [hdist, div_mul_eq_div_div, div_self hrSq.ne', one_div],
    show (lorentzReflection u hu (1, (θ : V))).2 = (θ : V) - (2 * (⟪(θ : V), u.2⟫_ℝ - u.1)) • u.2
      from by rw [lorentzReflection_apply, lorentzForm_apply]; simp]
  refine smul_right_injective V ht'p.ne' ?_; dsimp only
  have hsub : (2 * (⟪(θ : V), u.2⟫_ℝ - u.1)) • u.2 =
      (2 * u.1 * ⟪(θ : V), u.2⟫_ℝ - 2 * u.1 ^ 2) • a := by
    dsimp only [a]; rw [smul_smul]; congr 1; field_simp [hu0]
  rw [smul_inv_smul₀ ht'p.ne', smul_add, smul_inv_smul₀ ht'p.ne', hsub, ht']; module

private def lorentzBoostCLM (e : V) (s : ℝ) : (ℝ × V) →L[ℝ] (ℝ × V) :=
  ((Real.cosh s • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ V) +
    (Real.sinh s • innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ V)).prod
    (ContinuousLinearMap.snd ℝ ℝ V + (((Real.cosh s - 1) • innerSL ℝ e).comp
      (ContinuousLinearMap.snd ℝ ℝ V)).smulRight e +
      (Real.sinh s • ContinuousLinearMap.fst ℝ ℝ V).smulRight e)

private lemma lorentzBoostCLM_apply (e : V) (s : ℝ) (v : ℝ × V) :
    lorentzBoostCLM e s v = (Real.cosh s * v.1 + Real.sinh s * ⟪v.2, e⟫_ℝ,
        v.2 + ((Real.cosh s - 1) * ⟪v.2, e⟫_ℝ + Real.sinh s * v.1) • e) :=
  Prod.ext (by simp [lorentzBoostCLM, real_inner_comm])
    (by simp [lorentzBoostCLM, real_inner_comm, add_smul]; abel)

private lemma lorentzBoostCLM_add {e : V} (he : ‖e‖ = 1) (s₁ s₂ : ℝ) (v : ℝ × V) :
    lorentzBoostCLM e (s₁ + s₂) v = lorentzBoostCLM e s₁ (lorentzBoostCLM e s₂ v) := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [lorentzBoostCLM_apply, inner_add_left, real_inner_smul_left, hee, mul_one]
  exact Prod.ext (by rw [Real.cosh_add, Real.sinh_add]; ring)
    (by rw [Real.cosh_add, Real.sinh_add, add_assoc, ← add_smul]; congr 1; ring_nf)

/-- Hyperbolic boost along unit vector `e : V` with rapidity `s : ℝ`. -/
def lorentzBoost (e : V) (he : ‖e‖ = 1) (s : ℝ) : OrthochronousLorentz V :=
  mkOrthochronous (lorentzBoostCLM e s) (lorentzBoostCLM e (-s))
    (fun v ↦ by rw [← lorentzBoostCLM_add he (-s) s v, neg_add_cancel]; ext <;>
      simp [lorentzBoostCLM_apply])
    (fun v ↦ by rw [← lorentzBoostCLM_add he s (-s) v, add_neg_cancel]; ext <;>
      simp [lorentzBoostCLM_apply])
    (fun u v ↦ by
      have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
      have hev : ⟪e, v.2⟫_ℝ = ⟪v.2, e⟫_ℝ := real_inner_comm _ _
      simp only [lorentzBoostCLM_apply, lorentzForm_apply, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hee, hev]
      linear_combination (⟪u.2, e⟫_ℝ * ⟪v.2, e⟫_ℝ - u.1 * v.1) * Real.cosh_sq_sub_sinh_sq s)
    (by simp [lorentzBoostCLM_apply, Real.cosh_pos])

/-- Definitional unfolding of `lorentzBoost`. -/
theorem lorentzBoost_def (e : V) (he : ‖e‖ = 1) (s : ℝ) (v : ℝ × V) :
    lorentzBoost e he s v = (Real.cosh s * v.1 + Real.sinh s * ⟪v.2, e⟫_ℝ,
        v.2 + ((Real.cosh s - 1) * ⟪v.2, e⟫_ℝ + Real.sinh s * v.1) • e) :=
  lorentzBoostCLM_apply e s v

/-- Evaluation of `lorentzBoost`. -/
@[simp] theorem lorentzBoost_apply (e : V) (he : ‖e‖ = 1) (s : ℝ) (v : ℝ × V) :
    lorentzBoost e he s v = (Real.cosh s * v.1 + Real.sinh s * ⟪v.2, e⟫_ℝ,
        v.2 + ((Real.cosh s - 1) * ⟪v.2, e⟫_ℝ + Real.sinh s * v.1) • e) :=
  lorentzBoostCLM_apply e s v

/-- Zero-rapidity boost is the identity element. -/
@[simp] theorem lorentzBoost_zero (e : V) (he : ‖e‖ = 1) : lorentzBoost e he 0 = 1 :=
  OrthochronousLorentz.ext fun _ ↦ by simp

/-- Rapidities add under composition of boosts along the same direction. -/
theorem lorentzBoost_add (e : V) (he : ‖e‖ = 1) (s₁ s₂ : ℝ) :
    lorentzBoost e he (s₁ + s₂) = lorentzBoost e he s₁ * lorentzBoost e he s₂ :=
  OrthochronousLorentz.ext fun v ↦ lorentzBoostCLM_add he s₁ s₂ v

/-- Every point on `hyperboloid V` is `(1, 0)` or a single reflection image of `(1, 0)`. -/
theorem exists_lorentzReflection_basepoint_eq (p : hyperboloid V) :
    (p : ℝ × V) = (1, 0) ∨ ∃ (u : ℝ × V) (hu : lorentzForm u u = 1),
      lorentzReflection u hu • (⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩ :
        hyperboloid V) = p := by
  by_cases hp : (p : ℝ × V) = (1, 0); · exact Or.inl hp
  right; set v : ℝ × V := (p : ℝ × V) - (1, 0); have hp_sq := Hyperboloid.time_sq p
  have hp_gt : 1 < (p : ℝ × V).1 := lt_of_le_of_ne
    (by nlinarith [Hyperboloid.time_pos p, sq_nonneg ‖(p : ℝ × V).2‖])
    fun h1 ↦ hp (Prod.ext h1.symm (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))))
  have hvv : lorentzForm v v = 2 * ((p : ℝ × V).1 - 1) := by
    have hpp := Hyperboloid.lorentzForm_self_eq_neg_one p
    have hpe : lorentzForm (p : ℝ × V) (1, 0) = -(p : ℝ × V).1 := by simp [lorentzForm_apply]
    simp only [v, map_sub, sub_apply, hpp, hpe, lorentzForm_comm (1, (0 : V)), lorentzForm_apply,
      inner_zero_right, mul_one, zero_sub]; ring
  have hvv_pos : 0 < lorentzForm v v := by linarith
  let r := Real.sqrt (lorentzForm v v)
  have hr_sq : r ^ 2 = lorentzForm v v := Real.sq_sqrt hvv_pos.le
  let u : ℝ × V := r⁻¹ • v
  have hu : lorentzForm u u = 1 := by
    rw [show lorentzForm u u = r⁻¹ ^ 2 * lorentzForm v v by simp [u, map_smul, smul_apply]; ring,
      inv_pow, hr_sq, inv_mul_cancel₀ hvv_pos.ne']
  refine ⟨u, hu, Subtype.ext ?_⟩
  rw [OrthochronousLorentz.coe_smul_hyperboloid, lorentzReflection_apply]
  have heq : (2 * lorentzForm (1, (0 : V)) u) • u = -v := by
    dsimp only [u]; rw [map_smul, smul_eq_mul, smul_smul,
      show lorentzForm (1, (0 : V)) v = 1 - (p : ℝ × V).1 by simp [v, lorentzForm_apply],
      show 2 * (r⁻¹ * (1 - (p : ℝ × V).1)) * r⁻¹ = -1 by
        rw [show 2 * (r⁻¹ * (1 - (p : ℝ × V).1)) * r⁻¹ = 2 * (1 - (p : ℝ × V).1) / r ^ 2 by ring,
          hr_sq, hvv]
        field_simp [show (p : ℝ × V).1 - 1 ≠ 0 by linarith]; ring, neg_one_smul]
  change (1, (0 : V)) - (2 * lorentzForm (1, (0 : V)) u) • u = (p : ℝ × V)
  rw [heq, sub_neg_eq_add]; simp [v]

/-- `OrthochronousLorentz V` acts transitively on `hyperboloid V`. -/
theorem exists_smul_hyperboloid_eq (p q : hyperboloid V) :
    ∃ g : OrthochronousLorentz V, g • p = q := by
  let b : hyperboloid V := ⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩
  have fromBase : ∀ r : hyperboloid V, ∃ h : OrthochronousLorentz V, h • b = r := fun r ↦ by
    rcases exists_lorentzReflection_basepoint_eq r with hr | ⟨u, hu, hr⟩
    · exact ⟨1, by rw [one_smul]; exact Subtype.ext hr.symm⟩
    · exact ⟨lorentzReflection u hu, hr⟩
  obtain ⟨g₁, hg₁⟩ := fromBase p; obtain ⟨g₂, hg₂⟩ := fromBase q
  exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]⟩

private lemma exists_refl_sphere_vector_eq (θ₁ θ₂ : Metric.sphere (0 : V) 1) :
    ∃ g : OrthochronousLorentz V, g (1, (θ₁ : V)) = (1, (θ₂ : V)) := by
  by_cases hθ : θ₁ = θ₂; · exact ⟨1, by simp [hθ]⟩
  let w : V := (θ₁ : V) - (θ₂ : V)
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq ↦ hθ (Subtype.ext heq)))
  let u : ℝ × V := (0, ‖w‖⁻¹ • w)
  refine ⟨lorentzReflection u (by simp [u, lorentzForm_apply, norm_smul, hnw.ne']), ?_⟩
  have hdot : 2 * ⟪(θ₁ : V), w⟫_ℝ = ‖w‖ ^ 2 := by
    rw [inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp θ₁.2, mem_sphere_zero_iff_norm.mp θ₂.2]; ring
  rw [lorentzReflection_apply, show (2 * lorentzForm (1, (θ₁ : V)) u) • u = ((0 : ℝ), w) by
    simp only [u, lorentzForm_apply, sub_zero, real_inner_smul_right, Prod.smul_mk, smul_zero,
      smul_smul, mul_zero]
    exact Prod.ext rfl (by rw [show 2 * (‖w‖⁻¹ * ⟪(θ₁ : V), w⟫_ℝ) * ‖w‖⁻¹ =
      (2 * ⟪(θ₁ : V), w⟫_ℝ) / ‖w‖ ^ 2 by ring, hdot, div_self (pow_ne_zero 2 hnw.ne'), one_smul])]
  ext <;> simp [w]

/-- `OrthochronousLorentz V` acts transitively on `Hyperboloid.positiveLightCone V`. -/
theorem exists_smul_positiveLightCone_eq {z₁ z₂ : ℝ × V}
    (h₁ : z₁ ∈ Hyperboloid.positiveLightCone V) (h₂ : z₂ ∈ Hyperboloid.positiveLightCone V) :
    ∃ g : OrthochronousLorentz V, g z₁ = z₂ := by
  have ht₁ := Hyperboloid.time_pos_of_mem_positiveLightCone h₁
  have ht₂ := Hyperboloid.time_pos_of_mem_positiveLightCone h₂
  let mkS : ∀ z ∈ Hyperboloid.positiveLightCone V, Metric.sphere (0 : V) 1 := fun z hz ↦
    ⟨z.1⁻¹ • z.2, mem_sphere_zero_iff_norm.mpr (by
      have ht := Hyperboloid.time_pos_of_mem_positiveLightCone hz
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
        Hyperboloid.norm_snd_eq_fst_of_mem_positiveLightCone hz, inv_mul_cancel₀ ht.ne'])⟩
  let θ₁ := mkS z₁ h₁; let θ₂ := mkS z₂ h₂
  have hz₁ : z₁ = z₁.1 • (1, (θ₁ : V)) := by ext <;> simp [θ₁, mkS, smul_smul, ht₁.ne']
  have hz₂ : z₂ = z₂.1 • (1, (θ₂ : V)) := by ext <;> simp [θ₂, mkS, smul_smul, ht₂.ne']
  have hθ₁ : ‖(θ₁ : V)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₁.2; let s : ℝ := Real.log (z₂.1 / z₁.1)
  have hboost : lorentzBoost (θ₁ : V) hθ₁ s (1, (θ₁ : V)) = (z₂.1 / z₁.1) • (1, (θ₁ : V)) := by
    have hexp : Real.cosh s + Real.sinh s = z₂.1 / z₁.1 := by
      rw [Real.cosh_add_sinh, Real.exp_log (div_pos ht₂ ht₁)]
    rw [lorentzBoost_apply, real_inner_self_eq_norm_sq, hθ₁, one_pow]
    refine Prod.ext (by simpa [mul_one] using hexp) ?_
    simp only [mul_one, Prod.smul_snd]; conv_lhs => lhs; rw [← one_smul ℝ (θ₁ : V)]
    rw [← add_smul, show (1 : ℝ) + (Real.cosh s - 1 + Real.sinh s) = z₂.1 / z₁.1 by linarith]
  obtain ⟨g_refl, hg_refl⟩ := exists_refl_sphere_vector_eq θ₁ θ₂
  refine ⟨g_refl * lorentzBoost (θ₁ : V) hθ₁ s, ?_⟩
  rw [OrthochronousLorentz.mul_apply, hz₁, map_smul, hboost, map_smul, map_smul, hg_refl,
    smul_smul, mul_div_cancel₀ _ ht₁.ne', ← hz₂]

private lemma exists_list_lorentzReflection_of_orth_aux {d : ℕ} :
    ∀ (k : ℕ) (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
      (Finset.univ.filter fun j : Fin d ↦
        Q (EuclideanSpace.basisFun (Fin d) ℝ j) ≠ EuclideanSpace.basisFun (Fin d) ℝ j).card ≤ k →
      ∃ us : List {u : ℝ × EuclideanSpace ℝ (Fin d) // lorentzForm u u = 1},
        us.length ≤ k ∧ lorentzOfLinearIsometryEquiv Q =
          (us.map fun u ↦ lorentzReflection u.1 u.2).prod
  | 0, Q, hcard => by
      refine ⟨[], le_rfl, ?_⟩; simp only [List.map_nil, List.prod_nil]
      have hemp : (Finset.univ.filter fun j : Fin d ↦ Q (EuclideanSpace.basisFun (Fin d) ℝ j) ≠
          EuclideanSpace.basisFun (Fin d) ℝ j) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hQ : Q = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) :=
        LinearIsometryEquiv.toLinearEquiv_injective (LinearEquiv.toLinearMap_injective
          ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun j ↦ by
            by_contra hne
            exact Finset.notMem_empty j (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)))
      rw [hQ]; exact OrthochronousLorentz.ext fun ⟨_, _⟩ ↦ rfl
  | k + 1, Q, hcard => by
      let b0 := EuclideanSpace.basisFun (Fin d) ℝ
      let S := Finset.univ.filter fun j : Fin d ↦ Q (b0 j) ≠ b0 j
      by_cases hS : S = ∅
      · obtain ⟨us, hlen, hprod⟩ :=
          exists_list_lorentzReflection_of_orth_aux 0 Q (by rw [Finset.card_eq_zero.mpr hS])
        exact ⟨us, Nat.le_trans hlen (Nat.zero_le _), hprod⟩
      · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hne : Q (b0 i₀) ≠ b0 i₀ := (Finset.mem_filter.mp hi₀).2
        let w : EuclideanSpace ℝ (Fin d) := Q (b0 i₀) - b0 i₀
        have hnw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        let u0 : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
        have hu0_norm : ‖u0‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw), inv_mul_cancel₀ hnw.ne']
        have hu0_form : lorentzForm ((0 : ℝ), u0) ((0 : ℝ), u0) = 1 := by
          simp [lorentzForm_apply, hu0_norm]
        have hu0_inner : ⟪u0, u0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu0_norm, one_pow]
        let H : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
          { toFun := fun x ↦ x - (2 * ⟪x, u0⟫_ℝ) • u0
            invFun := fun x ↦ x - (2 * ⟪x, u0⟫_ℝ) • u0
            map_add' := fun x y ↦ by rw [inner_add_left, mul_add, add_smul]; abel
            map_smul' := fun r x ↦ by
              rw [inner_smul_left, conj_trivial]; simp only [RingHom.id_apply]
              rw [show 2 * (r * ⟪x, u0⟫_ℝ) = r * (2 * ⟪x, u0⟫_ℝ) by ring, mul_smul, ← smul_sub]
            left_inv := fun x ↦ by
              change (x - (2 * ⟪x, u0⟫_ℝ) • u0) -
                (2 * ⟪x - (2 * ⟪x, u0⟫_ℝ) • u0, u0⟫_ℝ) • u0 = x
              rw [inner_sub_left, inner_smul_left, conj_trivial, hu0_inner]; module
            right_inv := fun x ↦ by
              change (x - (2 * ⟪x, u0⟫_ℝ) • u0) -
                (2 * ⟪x - (2 * ⟪x, u0⟫_ℝ) • u0, u0⟫_ℝ) • u0 = x
              rw [inner_sub_left, inner_smul_left, conj_trivial, hu0_inner]; module
            norm_map' := fun x ↦ by
              change ‖x - (2 * ⟪x, u0⟫_ℝ) • u0‖ = ‖x‖
              rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
                Real.norm_eq_abs, hu0_norm, mul_one, real_inner_smul_right, sq_abs]; ring }
        have hH_lorentz : lorentzOfLinearIsometryEquiv H =
            lorentzReflection ((0 : ℝ), u0) hu0_form := OrthochronousLorentz.ext fun ⟨t, x⟩ ↦ by
          ext <;> simp [lorentzReflection_apply, lorentzForm_apply, H]
        have hHQ_i₀ : H (Q (b0 i₀)) = b0 i₀ := by
          change Q (b0 i₀) - (2 * ⟪Q (b0 i₀), u0⟫_ℝ) • u0 = b0 i₀
          have hdot : 2 * ⟪Q (b0 i₀), w⟫_ℝ = ‖w‖ ^ 2 := by
            rw [inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq, Q.norm_map]; ring
          have heq : (2 * ⟪Q (b0 i₀), u0⟫_ℝ) • u0 = w := by
            simp only [u0, inner_smul_right, smul_smul]
            rw [show 2 * (‖w‖⁻¹ * ⟪Q (b0 i₀), w⟫_ℝ) * ‖w‖⁻¹ =
              (2 * ⟪Q (b0 i₀), w⟫_ℝ) / ‖w‖ ^ 2 by ring, hdot, div_self (pow_ne_zero 2 hnw.ne'),
              one_smul]
          rw [heq]; dsimp only [w]; abel
        have hHQ_fix : ∀ j : Fin d, Q (b0 j) = b0 j → H (Q (b0 j)) = b0 j := fun j hj ↦ by
          change Q (b0 j) - (2 * ⟪Q (b0 j), u0⟫_ℝ) • u0 = b0 j
          have hwj : ⟪b0 j, w⟫_ℝ = 0 := by
            have h1 : ⟪Q (b0 j), Q (b0 i₀)⟫_ℝ = ⟪b0 j, b0 i₀⟫_ℝ := Q.inner_map_map _ _
            rw [hj] at h1; rw [inner_sub_right, h1, sub_self]
          simp [u0, inner_smul_right, hwj, hj]
        have hsub : (Finset.univ.filter fun j : Fin d ↦ (Q.trans H) (b0 j) ≠ b0 j) ⊆
            S.erase i₀ := by
          intro j hj; have hjne := (Finset.mem_filter.mp hj).2
          refine Finset.mem_erase.mpr ⟨fun hji₀ ↦ hjne (by simp [hji₀, hHQ_i₀]),
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hfix ↦ hjne (hHQ_fix j hfix)⟩⟩
        have hcard' : (Finset.univ.filter fun j : Fin d ↦ (Q.trans H) (b0 j) ≠ b0 j).card ≤ k := by
          have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hi₀] at h1
          have h2 : S.card ≤ k + 1 := hcard; omega
        obtain ⟨us, hlen, hprod⟩ := exists_list_lorentzReflection_of_orth_aux k (Q.trans H) hcard'
        refine ⟨⟨((0 : ℝ), u0), hu0_form⟩ :: us, Nat.succ_le_succ hlen, ?_⟩
        rw [List.map_cons, List.prod_cons, ← hprod, ← hH_lorentz]
        exact (OrthochronousLorentz.ext fun ⟨_, x⟩ ↦ by
          change (_, H (H (Q x))) = (_, Q x)
          exact Prod.ext rfl (by simp [H, inner_sub_left, inner_smul_left, hu0_norm]; module)).symm

/-- **Cartan–Dieudonné theorem for `O⁺(EuclideanSpace ℝ (Fin d))`**: every element is a finite
product of at most `d + 1` spacelike Lorentz reflections. -/
theorem exists_list_lorentzReflection_eq {d : ℕ}
    (g : OrthochronousLorentz (EuclideanSpace ℝ (Fin d))) :
    ∃ us : List {u : ℝ × EuclideanSpace ℝ (Fin d) // lorentzForm u u = 1},
      us.length ≤ d + 1 ∧ g = (us.map fun u ↦ lorentzReflection u.1 u.2).prod := by
  have hhouse : ∀ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      ∃ us : List {u : ℝ × EuclideanSpace ℝ (Fin d) // lorentzForm u u = 1},
        us.length ≤ d ∧ lorentzOfLinearIsometryEquiv Q =
          (us.map fun u ↦ lorentzReflection u.1 u.2).prod := fun Q ↦
    exists_list_lorentzReflection_of_orth_aux d Q (by
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin d)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = d := by simp)
  let base : hyperboloid (EuclideanSpace ℝ (Fin d)) :=
    ⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩
  rcases exists_lorentzReflection_basepoint_eq (g • base) with hfix | ⟨u, hu, hu_eq⟩
  · obtain ⟨Q, hQ⟩ := (fixes_basepoint_iff_exists_lorentzOfLinearIsometryEquiv g).mp
      (by simpa [base, OrthochronousLorentz.coe_smul_hyperboloid] using hfix)
    rw [hQ]; obtain ⟨us, hlen, hprod⟩ := hhouse Q
    exact ⟨us, Nat.le_trans hlen (Nat.le_succ d), hprod⟩
  · set R := lorentzReflection u hu
    have hRg_fix : (R * g) (1, 0) = (1, 0) := by
      have h := congrArg (fun p : hyperboloid (EuclideanSpace ℝ (Fin d)) ↦ (R • p).1) hu_eq
      rw [← mul_smul, lorentzReflection_mul_self, one_smul] at h
      simpa [base, OrthochronousLorentz.coe_smul_hyperboloid, OrthochronousLorentz.mul_apply]
        using h.symm
    obtain ⟨Q, hQ⟩ := (fixes_basepoint_iff_exists_lorentzOfLinearIsometryEquiv (R * g)).mp hRg_fix
    obtain ⟨us, hlen, hus⟩ := hhouse Q; refine ⟨⟨u, hu⟩ :: us, Nat.succ_le_succ hlen, ?_⟩
    rw [List.map_cons, List.prod_cons, ← hus, ← hQ, ← mul_assoc, lorentzReflection_mul_self,
      one_mul]

/-- Continuous linear map on `ℝ × V` in `(w, u, v, Q)` block form. -/
def blockCLM (w : ℝ) (u v : V) (Q : V →L[ℝ] V) : (ℝ × V) →L[ℝ] (ℝ × V) :=
  ((w • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ V) +
    (innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ ℝ V)).prod
    ((ContinuousLinearMap.fst ℝ ℝ V).smulRight v + Q.comp (ContinuousLinearMap.snd ℝ ℝ V))

/-- Definitional unfolding of `blockCLM`. -/
theorem blockCLM_def (w : ℝ) (u v : V) (Q : V →L[ℝ] V) (x : ℝ × V) :
    blockCLM w u v Q x = (w * x.1 + ⟪u, x.2⟫_ℝ, x.1 • v + Q x.2) := by rfl

/-- Evaluation of `blockCLM`. -/
@[simp] theorem blockCLM_apply (w : ℝ) (u v : V) (Q : V →L[ℝ] V) (x : ℝ × V) :
    blockCLM w u v Q x = (w * x.1 + ⟪u, x.2⟫_ℝ, x.1 • v + Q x.2) := by rfl

/-- Necessary and sufficient block equations for `blockCLM w u v Q` to preserve `lorentzForm`. -/
theorem blockCLM_preserves_lorentzForm_iff (w : ℝ) (u v : V) (Q : V →L[ℝ] V) :
    (∀ x y, lorentzForm (blockCLM w u v Q x) (blockCLM w u v Q y) = lorentzForm x y) ↔
      (w ^ 2 - ‖v‖ ^ 2 = 1 ∧ (∀ x, ⟪Q x, v⟫_ℝ = w * ⟪u, x⟫_ℝ) ∧
        (∀ x y, ⟪Q x, Q y⟫_ℝ - ⟪u, x⟫_ℝ * ⟪u, y⟫_ℝ = ⟪x, y⟫_ℝ)) := by
  refine ⟨fun h ↦ ⟨?_, fun x ↦ ?_, fun x y ↦ ?_⟩, fun ⟨hw, hQv, hQQ⟩ ⟨t, a⟩ ⟨s, b⟩ ↦ ?_⟩
  · have h1 := h (1, 0) (1, 0); simp [blockCLM_apply, lorentzForm_apply] at h1; linarith
  · have hx := h (0, x) (1, 0); simp [blockCLM_apply, lorentzForm_apply] at hx; linarith
  · simpa [blockCLM_apply, lorentzForm_apply] using h (0, x) (0, y)
  · simp only [blockCLM_apply, lorentzForm_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [show ⟪v, Q b⟫_ℝ = w * ⟪u, b⟫_ℝ by rw [real_inner_comm, hQv b], hQv a,
      show ⟪Q a, Q b⟫_ℝ = ⟪a, b⟫_ℝ + ⟪u, a⟫_ℝ * ⟪u, b⟫_ℝ by linarith [hQQ a b]]
    linear_combination -(t * s) * hw

/-- Block decomposition of `g : OrthochronousLorentz V` over a complete inner product space `V`
and its conformal action on `Metric.sphere (0 : V) 1`. -/
theorem OrthochronousLorentz.block_decomp [CompleteSpace V] (g : OrthochronousLorentz V) :
    ∃ (w : ℝ) (u v : V) (Q : V →L[ℝ] V),
      0 < w ∧ g.toCLM = blockCLM w u v Q ∧ w ^ 2 - ‖v‖ ^ 2 = 1 ∧
      (∀ x, ⟪Q x, v⟫_ℝ = w * ⟪u, x⟫_ℝ) ∧
      (∀ x y, ⟪Q x, Q y⟫_ℝ - ⟪u, x⟫_ℝ * ⟪u, y⟫_ℝ = ⟪x, y⟫_ℝ) ∧
      (∀ θ : Metric.sphere (0 : V) 1,
        ((g • θ : Metric.sphere (0 : V) 1) : V) = (w + ⟪u, (θ : V)⟫_ℝ)⁻¹ • (Q (θ : V) + v)) := by
  let w : ℝ := (g (1, 0)).1; let v : V := (g (1, 0)).2
  let u : V := (InnerProductSpace.toDual ℝ V).symm
    ((ContinuousLinearMap.fst ℝ ℝ V).comp (g.toCLM.comp (ContinuousLinearMap.inr ℝ ℝ V)))
  let Q : V →L[ℝ] V :=
    (ContinuousLinearMap.snd ℝ ℝ V).comp (g.toCLM.comp (ContinuousLinearMap.inr ℝ ℝ V))
  have hu : ∀ x : V, ⟪u, x⟫_ℝ = (g (0, x)).1 := fun _ ↦ InnerProductSpace.toDual_symm_apply
  have hclm : g.toCLM = blockCLM w u v Q := by
    refine ContinuousLinearMap.ext fun ⟨t, x⟩ ↦ ?_; change g (t, x) = blockCLM w u v Q (t, x)
    rw [show (t, x) = t • ((1 : ℝ), (0 : V)) + ((0 : ℝ), x) by ext <;> simp, map_add, map_smul]
    ext <;> simp [hu x, w, Q, v, mul_comm]
  obtain ⟨hw_sq, hQv, hQQ⟩ := (blockCLM_preserves_lorentzForm_iff w u v Q).mp
    (fun x y ↦ by rw [← hclm]; exact g.lorentzForm_map x y)
  refine ⟨w, u, v, Q, g.future_pos, hclm, hw_sq, hQv, hQQ, fun θ ↦ ?_⟩
  rw [OrthochronousLorentz.coe_smul_sphere,
    show g (1, (θ : V)) = (w + ⟪u, (θ : V)⟫_ℝ, Q (θ : V) + v) by
      simpa [blockCLM_apply, add_comm] using
        congrArg (fun L : (ℝ × V) →L[ℝ] (ℝ × V) ↦ L (1, (θ : V))) hclm]

/-- **Bidirectional block characterization**: over `[FiniteDimensional ℝ V]`, a
`lorentzForm`-preserving block map `blockCLM w u v Q` belongs to `OrthochronousLorentz V` iff
`0 < w`. -/
theorem exists_orthochronous_of_blockCLM_iff [FiniteDimensional ℝ V] (w : ℝ) (u v : V)
    (Q : V →L[ℝ] V)
    (hform : ∀ x y, lorentzForm (blockCLM w u v Q x) (blockCLM w u v Q y) = lorentzForm x y) :
    (∃ g : OrthochronousLorentz V, g.toCLM = blockCLM w u v Q) ↔ 0 < w := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hw ↦ ?_⟩
  · have hpos := g.future_pos
    have h1 := congrArg (fun L : (ℝ × V) →L[ℝ] (ℝ × V) ↦ (L (1, 0)).1) hg
    simp only [OrthochronousLorentz.toCLM_apply, blockCLM_apply, mul_one, inner_zero_right,
      add_zero] at h1; linarith
  · have hinj : Function.Injective (blockCLM w u v Q).toLinearMap :=
      injective_of_lorentzForm_map hform
    let leq : (ℝ × V) ≃ₗ[ℝ] (ℝ × V) :=
      LinearEquiv.ofBijective _ ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    let cleq : (ℝ × V) ≃L[ℝ] (ℝ × V) :=
      { leq with
        continuous_toFun := leq.toLinearMap.continuous_of_finiteDimensional
        continuous_invFun := leq.symm.toLinearMap.continuous_of_finiteDimensional }
    have h10 : 0 < (cleq (1, 0)).1 := by
      change 0 < (blockCLM w u v Q (1, 0)).1; simpa [blockCLM_apply] using hw
    exact ⟨⟨cleq, hform, h10⟩, ContinuousLinearMap.ext fun _ ↦ rfl⟩

section ProdLorentz

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Canonical embedding of `OrthochronousLorentz E₁ × (E₂ ≃ₗᵢ[ℝ] E₂)` into
`OrthochronousLorentz (WithLp 2 (E₁ × E₂))`. -/
@[expose] def prodLorentzOrth (g₁ : OrthochronousLorentz E₁) (g₂ : E₂ ≃ₗᵢ[ℝ] E₂) :
    OrthochronousLorentz (WithLp 2 (E₁ × E₂)) where
  toEquiv :=
    { toFun := fun v ↦ ((g₁ (v.1, (WithLp.ofLp v.2).1)).1,
        WithLp.toLp 2 ((g₁ (v.1, (WithLp.ofLp v.2).1)).2, g₂ (WithLp.ofLp v.2).2))
      invFun := fun v ↦ ((g₁⁻¹ (v.1, (WithLp.ofLp v.2).1)).1,
        WithLp.toLp 2 ((g₁⁻¹ (v.1, (WithLp.ofLp v.2).1)).2, g₂.symm (WithLp.ofLp v.2).2))
      map_add' := fun ⟨t₁, sx₁⟩ ⟨t₂, sx₂⟩ ↦ by
        have hm := g₁.toEquiv.map_add (t₁, (WithLp.ofLp sx₁).1) (t₂, (WithLp.ofLp sx₂).1)
        exact Prod.ext (by simpa using congrArg Prod.fst hm)
          (WithLp.ofLp_injective _ (Prod.ext (by simpa using congrArg Prod.snd hm)
            (g₂.map_add _ _)))
      map_smul' := fun c ⟨t, sx⟩ ↦ by
        have hm := g₁.toEquiv.map_smul c (t, (WithLp.ofLp sx).1)
        exact Prod.ext (by simpa using congrArg Prod.fst hm)
          (WithLp.ofLp_injective _ (Prod.ext (by simpa using congrArg Prod.snd hm)
            (g₂.map_smul _ _)))
      left_inv := fun ⟨t, sx⟩ ↦
        Prod.ext (by simp) (WithLp.ofLp_injective _ (Prod.ext (by simp) (g₂.symm_apply_apply _)))
      right_inv := fun ⟨t, sx⟩ ↦
        Prod.ext (by simp) (WithLp.ofLp_injective _ (Prod.ext (by simp) (g₂.apply_symm_apply _)))
      continuous_toFun := by
        let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
        have h1 := g₁.toCLM.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp (e.continuous.comp continuous_snd)))
        exact (continuous_fst.comp h1).prodMk (e.symm.continuous.comp
          ((continuous_snd.comp h1).prodMk
            (g₂.continuous.comp (continuous_snd.comp (e.continuous.comp continuous_snd)))))
      continuous_invFun := by
        let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
        have h1 := g₁⁻¹.toCLM.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp (e.continuous.comp continuous_snd)))
        exact (continuous_fst.comp h1).prodMk (e.symm.continuous.comp
          ((continuous_snd.comp h1).prodMk
            (g₂.symm.continuous.comp (continuous_snd.comp (e.continuous.comp continuous_snd))))) }
  lorentzForm_map' := fun ⟨t₁, sx₁⟩ ⟨t₂, sx₂⟩ ↦ by
    have hl := g₁.lorentzForm_map (t₁, (WithLp.ofLp sx₁).1) (t₂, (WithLp.ofLp sx₂).1)
    simp only [lorentzForm_apply, WithLp.prod_inner_apply] at hl ⊢
    change ⟪(g₁ (t₁, (WithLp.ofLp sx₁).1)).2, (g₁ (t₂, (WithLp.ofLp sx₂).1)).2⟫_ℝ +
        ⟪g₂ (WithLp.ofLp sx₁).2, g₂ (WithLp.ofLp sx₂).2⟫_ℝ -
        (g₁ (t₁, (WithLp.ofLp sx₁).1)).1 * (g₁ (t₂, (WithLp.ofLp sx₂).1)).1 =
      ⟪(WithLp.ofLp sx₁).1, (WithLp.ofLp sx₂).1⟫_ℝ + ⟪(WithLp.ofLp sx₁).2, (WithLp.ofLp sx₂).2⟫_ℝ -
        t₁ * t₂
    rw [g₂.inner_map_map]; linarith
  future_pos' := by simpa using g₁.future_pos

/-- Definitional unfolding of `prodLorentzOrth`. -/
theorem prodLorentzOrth_def (g₁ : OrthochronousLorentz E₁) (g₂ : E₂ ≃ₗᵢ[ℝ] E₂)
    (v : ℝ × WithLp 2 (E₁ × E₂)) : prodLorentzOrth g₁ g₂ v =
      ((g₁ (v.1, (WithLp.ofLp v.2).1)).1,
        WithLp.toLp 2 ((g₁ (v.1, (WithLp.ofLp v.2).1)).2, g₂ (WithLp.ofLp v.2).2)) := rfl

/-- Evaluation of `prodLorentzOrth`. -/
@[simp] theorem prodLorentzOrth_apply (g₁ : OrthochronousLorentz E₁) (g₂ : E₂ ≃ₗᵢ[ℝ] E₂)
    (v : ℝ × WithLp 2 (E₁ × E₂)) : prodLorentzOrth g₁ g₂ v =
      ((g₁ (v.1, (WithLp.ofLp v.2).1)).1,
        WithLp.toLp 2 ((g₁ (v.1, (WithLp.ofLp v.2).1)).2, g₂ (WithLp.ofLp v.2).2)) := rfl

/-- Identity law for `prodLorentzOrth`. -/
@[simp] theorem prodLorentzOrth_one :
    prodLorentzOrth (1 : OrthochronousLorentz E₁) (LinearIsometryEquiv.refl ℝ E₂) = 1 :=
  OrthochronousLorentz.ext fun ⟨_, sx⟩ ↦ by
    rcases hsx : WithLp.ofLp sx with ⟨a, b⟩
    exact Prod.ext (by simp [hsx]) (WithLp.ofLp_injective _ (by simp [hsx]))

/-- Composition law for `prodLorentzOrth`. -/
@[simp] theorem prodLorentzOrth_mul (g₁ h₁ : OrthochronousLorentz E₁) (g₂ h₂ : E₂ ≃ₗᵢ[ℝ] E₂) :
    prodLorentzOrth g₁ g₂ * prodLorentzOrth h₁ h₂ = prodLorentzOrth (g₁ * h₁) (h₂.trans g₂) :=
  OrthochronousLorentz.ext fun ⟨_, sx⟩ ↦ by
    rcases hsx : WithLp.ofLp sx with ⟨a, b⟩; simp [prodLorentzOrth_apply, hsx]

/-- Inverse law for `prodLorentzOrth`. -/
@[simp] theorem prodLorentzOrth_inv (g₁ : OrthochronousLorentz E₁) (g₂ : E₂ ≃ₗᵢ[ℝ] E₂) :
    (prodLorentzOrth g₁ g₂)⁻¹ = prodLorentzOrth g₁⁻¹ g₂.symm :=
  inv_eq_of_mul_eq_one_left (by simp)

end ProdLorentz

/-- Group homomorphism embedding `OrthochronousLorentz E₁ × (E₂ ≃ₗᵢ[ℝ] E₂)` into
`OrthochronousLorentz (WithLp 2 (E₁ × E₂))`. -/
@[expose] def prodLorentzOrthHom (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] :
    (OrthochronousLorentz E₁ × (E₂ ≃ₗᵢ[ℝ] E₂)) →*
      OrthochronousLorentz (WithLp 2 (E₁ × E₂)) where
  toFun p := prodLorentzOrth p.1 p.2
  map_one' := prodLorentzOrth_one
  map_mul' p₁ p₂ := prodLorentzOrth_mul p₁.1 p₂.1 p₁.2 p₂.2

/-- Evaluation of `prodLorentzOrthHom`. -/
@[simp] theorem prodLorentzOrthHom_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (p : OrthochronousLorentz E₁ × (E₂ ≃ₗᵢ[ℝ] E₂)) :
    prodLorentzOrthHom E₁ E₂ p = prodLorentzOrth p.1 p.2 := rfl

end ReflectionsAndBlocks

/-! ### 2. Conformal embeddings `invStereo` and `hypToSphere` and group embeddings -/

section ConformalModels

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
private lemma withLp_norm_eq_one {s : ℝ} {y : F} (h : s ^ 2 + ‖y‖ ^ 2 = 1) :
    ‖WithLp.toLp 2 (s, y)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simpa using h

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
private lemma withLp_prod_ext {a b : ℝ × WithLp 2 (ℝ × F)} (h₁ : a.1 = b.1)
    (h₂ : (WithLp.ofLp a.2).1 = (WithLp.ofLp b.2).1)
    (h₃ : (WithLp.ofLp a.2).2 = (WithLp.ofLp b.2).2) : a = b :=
  Prod.ext h₁ (WithLp.ofLp_injective _ (Prod.ext h₂ h₃))

omit [InnerProductSpace ℝ F] in
private lemma withLp_sphere_sq (θ : Metric.sphere (0 : WithLp 2 (ℝ × F)) 1) {s : ℝ} {y : F}
    (hp : WithLp.ofLp (θ : WithLp 2 (ℝ × F)) = (s, y)) : s ^ 2 + ‖y‖ ^ 2 = 1 := by
  have h1 := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp θ.2)
  rw [WithLp.prod_norm_sq_eq_of_L2] at h1
  simpa [show (θ : WithLp 2 (ℝ × F)).fst = s from congrArg Prod.fst hp,
    show (θ : WithLp 2 (ℝ × F)).snd = y from congrArg Prod.snd hp] using h1

private def prodLpCLM (f₁ f₂ : (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] ℝ)
    (f₃ : (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] F) :
    (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] (ℝ × WithLp 2 (ℝ × F)) :=
  f₁.prod ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ F).symm.toContinuousLinearMap.comp (f₂.prod f₃))

private lemma sphere_smul_lightLift_aux (g : OrthochronousLorentz (WithLp 2 (ℝ × F)))
    (θ : Metric.sphere (0 : WithLp 2 (ℝ × F)) 1) (z w : ℝ × WithLp 2 (ℝ × F))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hw_pos : 0 < w.1)
    (hθ : ((1 : ℝ), (θ : WithLp 2 (ℝ × F))) = c₁ • z) (hgz : g z = c₂ • w) :
    ((g • θ : Metric.sphere (0 : WithLp 2 (ℝ × F)) 1) : WithLp 2 (ℝ × F)) = (w.1)⁻¹ • w.2 := by
  rw [OrthochronousLorentz.coe_smul_sphere, hθ, map_smul, hgz, smul_smul]
  have hfst : ((c₁ * c₂) • w).1 = c₁ * c₂ * w.1 := rfl
  rw [hfst, Prod.smul_snd, smul_smul, show (c₁ * c₂ * w.1)⁻¹ * (c₁ * c₂) = w.1⁻¹ by
    field_simp [hc₁.ne', hc₂.ne', hw_pos.ne']]

/-- Inverse stereographic projection `F → Metric.sphere (0 : WithLp 2 (ℝ × F)) 1`. -/
def invStereo (x : F) : Metric.sphere (0 : WithLp 2 (ℝ × F)) 1 :=
  ⟨WithLp.toLp 2 ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2), (2 / (1 + ‖x‖ ^ 2)) • x),
    mem_sphere_zero_iff_norm.mpr (withLp_norm_eq_one (by
      have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hpos.ne']; ring))⟩

/-- Definitional characterization of `invStereo`. -/
theorem invStereo_def (x : F) :
    (invStereo x : WithLp 2 (ℝ × F)) =
      WithLp.toLp 2 ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2), (2 / (1 + ‖x‖ ^ 2)) • x) := by rfl

/-- Coordinate tuple of `invStereo x` inside `ℝ × F`. -/
@[simp] theorem coe_invStereo (x : F) :
    WithLp.ofLp (invStereo x : WithLp 2 (ℝ × F)) =
      ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2), (2 / (1 + ‖x‖ ^ 2)) • x) := by rfl

/-- Inverse stereographic projection is injective. -/
theorem invStereo_injective : Function.Injective (invStereo (F := F)) := by
  intro x y hxy
  have hp := congrArg (fun θ : Metric.sphere (0 : WithLp 2 (ℝ × F)) 1 ↦
    WithLp.ofLp (θ : WithLp 2 (ℝ × F))) hxy
  have hfst := congrArg Prod.fst hp; have hsnd := congrArg Prod.snd hp
  simp only [coe_invStereo] at hfst hsnd
  have hx0 : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hy0 : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  have hcoef : 2 / (1 + ‖x‖ ^ 2) = 2 / (1 + ‖y‖ ^ 2) := by
    have h1 : 1 + (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) = 2 / (1 + ‖x‖ ^ 2) := by field_simp; ring
    have h2 : 1 + (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) = 2 / (1 + ‖y‖ ^ 2) := by field_simp; ring
    linarith [hfst]
  rw [hcoef] at hsnd; exact smul_right_injective F (div_ne_zero two_ne_zero hy0) hsnd

variable (F) in
/-- The south pole `(-1, 0)` on `Metric.sphere (0 : WithLp 2 (ℝ × F)) 1`, omitted by `invStereo`. -/
def southPole : Metric.sphere (0 : WithLp 2 (ℝ × F)) 1 :=
  ⟨WithLp.toLp 2 (-1, 0), mem_sphere_zero_iff_norm.mpr (withLp_norm_eq_one (by simp))⟩

omit [InnerProductSpace ℝ F] in
/-- Definitional characterization of `southPole`. -/
theorem southPole_def : (southPole F : WithLp 2 (ℝ × F)) = WithLp.toLp 2 (-1, (0 : F)) := by rfl

/-- The exact range of `invStereo` is the punctured sphere `{θ | θ ≠ southPole F}`. -/
theorem invStereo_range : Set.range (invStereo (F := F)) = {θ | θ ≠ southPole F} := by
  ext θ; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, rfl⟩ heq
    have hfst := congrArg (fun p : Metric.sphere (0 : WithLp 2 (ℝ × F)) 1 ↦
      (WithLp.ofLp (p : WithLp 2 (ℝ × F))).1) heq
    simp only [coe_invStereo, southPole_def, WithLp.ofLp_toLp] at hfst
    have hx0 : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [div_eq_iff hx0.ne'] at hfst; linarith
  · intro hne; rcases hp : WithLp.ofLp (θ : WithLp 2 (ℝ × F)) with ⟨s, y⟩
    have hnorm := withLp_sphere_sq θ hp
    have hs_ne : s ≠ -1 := fun hs ↦ hne (Subtype.ext (WithLp.ofLp_injective _ (by
      have hy0 : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
      rw [hp, hs, hy0, southPole_def])))
    have hs_pos : 0 < 1 + s := lt_of_le_of_ne (by nlinarith [sq_nonneg ‖y‖])
      (fun h ↦ hs_ne (by linarith))
    refine ⟨(1 + s)⁻¹ • y, Subtype.ext (WithLp.ofLp_injective _ ?_)⟩
    have hnx : ‖(1 + s)⁻¹ • y‖ ^ 2 = (1 - s) / (1 + s) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, show ‖y‖ ^ 2 = 1 - s ^ 2 by
        linarith]; field_simp [hs_pos.ne']; ring
    rw [coe_invStereo, hp, hnx]; refine Prod.ext (by field_simp [hs_pos.ne']; ring) ?_
    rw [smul_smul]; convert one_smul ℝ y; field_simp [hs_pos.ne']; ring

/-- Positive light-cone lift of `x : F`: `((1 + ‖x‖^2)/2, ((1 - ‖x‖^2)/2, x))`. -/
def euclidLightLift (x : F) : ℝ × WithLp 2 (ℝ × F) :=
  ((1 + ‖x‖ ^ 2) / 2, WithLp.toLp 2 ((1 - ‖x‖ ^ 2) / 2, x))

omit [InnerProductSpace ℝ F] in
/-- Definitional characterization of `euclidLightLift`. -/
theorem euclidLightLift_def (x : F) :
    euclidLightLift x = ((1 + ‖x‖ ^ 2) / 2, WithLp.toLp 2 ((1 - ‖x‖ ^ 2) / 2, x)) := by rfl

omit [InnerProductSpace ℝ F] in
/-- `euclidLightLift x` lies in `Hyperboloid.positiveLightCone (WithLp 2 (ℝ × F))`. -/
theorem euclidLightLift_mem_positiveLightCone (x : F) :
    euclidLightLift x ∈ Hyperboloid.positiveLightCone (WithLp 2 (ℝ × F)) := by
  rw [Hyperboloid.mem_positiveLightCone, minkowskiNormSq_def, euclidLightLift_def,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.fst, WithLp.snd, Real.norm_eq_abs, sq_abs]; exact ⟨by positivity, by ring⟩

/-- Lorentz pairing of two Euclidean light lifts equals `-‖x - y‖^2 / 2`. -/
theorem lorentzForm_euclidLightLift (x y : F) :
    lorentzForm (euclidLightLift x) (euclidLightLift y) = -‖x - y‖ ^ 2 / 2 := by
  rw [euclidLightLift_def, euclidLightLift_def, lorentzForm_apply, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]; rw [norm_sub_sq_real]; ring

/-- Lightlike ray proportionality relating `invStereo x` and `euclidLightLift x`. -/
theorem lightlike_invStereo_eq (x : F) :
    ((1 : ℝ), (invStereo x : WithLp 2 (ℝ × F))) =
      (2 / (1 + ‖x‖ ^ 2)) • euclidLightLift x := by
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  refine withLp_prod_ext ?_ ?_ (by simp [euclidLightLift_def])
  · simp only [euclidLightLift_def, Prod.smul_fst, smul_eq_mul]; field_simp [hpos.ne']
  · simp only [coe_invStereo, euclidLightLift_def, WithLp.ofLp_smul, Prod.smul_mk, smul_eq_mul]
    field_simp [hpos.ne']

/-- Embedding of `hyperboloid F` into the upper hemisphere of `Metric.sphere 0 1`. -/
def hypToSphere (p : hyperboloid F) : Metric.sphere (0 : WithLp 2 (ℝ × F)) 1 :=
  ⟨WithLp.toLp 2 (((p : ℝ × F).1)⁻¹, ((p : ℝ × F).1)⁻¹ • (p : ℝ × F).2),
    mem_sphere_zero_iff_norm.mpr (withLp_norm_eq_one (by
      have hp_pos := Hyperboloid.time_pos p; have hp_sq := Hyperboloid.time_sq p
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hp_pos.ne']; linarith))⟩

/-- Definitional characterization of `hypToSphere`. -/
theorem hypToSphere_def (p : hyperboloid F) :
    (hypToSphere p : WithLp 2 (ℝ × F)) =
      WithLp.toLp 2 (((p : ℝ × F).1)⁻¹, ((p : ℝ × F).1)⁻¹ • (p : ℝ × F).2) := by rfl

/-- Coordinate extraction of `hypToSphere`. -/
@[simp] theorem coe_hypToSphere (p : hyperboloid F) :
    WithLp.ofLp (hypToSphere p : WithLp 2 (ℝ × F)) =
      (((p : ℝ × F).1)⁻¹, ((p : ℝ × F).1)⁻¹ • (p : ℝ × F).2) := by rfl

/-- `hypToSphere` is injective. -/
theorem hypToSphere_injective : Function.Injective (hypToSphere (F := F)) := by
  intro p q hpq
  have hp := congrArg (fun θ : Metric.sphere (0 : WithLp 2 (ℝ × F)) 1 ↦
    WithLp.ofLp (θ : WithLp 2 (ℝ × F))) hpq
  have ht : (p : ℝ × F).1 = (q : ℝ × F).1 := inv_inj.mp (congrArg Prod.fst hp)
  have hsnd := congrArg Prod.snd hp; simp only [coe_hypToSphere] at hsnd; rw [← ht] at hsnd
  exact Subtype.ext (Prod.ext ht
    (smul_right_injective F (inv_ne_zero (Hyperboloid.time_pos p).ne') hsnd))

/-- The exact range of `hypToSphere` is the open upper hemisphere `{θ | 0 < (ofLp θ).1}`. -/
theorem hypToSphere_range :
    Set.range (hypToSphere (F := F)) =
      {θ : Metric.sphere (0 : WithLp 2 (ℝ × F)) 1 |
        0 < (WithLp.ofLp (θ : WithLp 2 (ℝ × F))).1} := by
  ext θ; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
  · rintro ⟨p, rfl⟩; exact inv_pos.mpr (Hyperboloid.time_pos p)
  · intro hs_pos; rcases hp : WithLp.ofLp (θ : WithLp 2 (ℝ × F)) with ⟨s, y⟩
    rw [hp] at hs_pos; change 0 < s at hs_pos; have hnorm := withLp_sphere_sq θ hp
    have hmem : (s⁻¹, s⁻¹ • y) ∈ hyperboloid F := by
      rw [mem_hyperboloid, minkowskiNormSq_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      refine ⟨inv_pos.mpr hs_pos, ?_⟩
      rw [show ‖y‖ ^ 2 = 1 - s ^ 2 by linarith]; field_simp [hs_pos.ne']; ring
    refine ⟨⟨(s⁻¹, s⁻¹ • y), hmem⟩, Subtype.ext (WithLp.ofLp_injective _ ?_)⟩
    rw [coe_hypToSphere, hp]; ext <;> simp [hs_pos.ne']

/-- Positive light-cone lift `(p.1, (1, p.2))` of `p : hyperboloid F`. -/
def hypLightLift (p : hyperboloid F) : ℝ × WithLp 2 (ℝ × F) :=
  ((p : ℝ × F).1, WithLp.toLp 2 (1, (p : ℝ × F).2))

omit [InnerProductSpace ℝ F] in
/-- Definitional characterization of `hypLightLift`. -/
theorem hypLightLift_def (p : hyperboloid F) :
    hypLightLift p = ((p : ℝ × F).1, WithLp.toLp 2 (1, (p : ℝ × F).2)) := by rfl

omit [InnerProductSpace ℝ F] in
/-- `hypLightLift p` lies in `Hyperboloid.positiveLightCone (WithLp 2 (ℝ × F))`. -/
theorem hypLightLift_mem_positiveLightCone (p : hyperboloid F) :
    hypLightLift p ∈ Hyperboloid.positiveLightCone (WithLp 2 (ℝ × F)) := by
  have hp_pos := Hyperboloid.time_pos p; have hp_sq := Hyperboloid.time_sq p
  rw [Hyperboloid.mem_positiveLightCone, minkowskiNormSq_def, hypLightLift_def,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.fst, WithLp.snd, norm_one, one_pow]; exact ⟨hp_pos, by linarith⟩

/-- Lightlike ray proportionality relating `hypToSphere p` and `hypLightLift p`. -/
theorem lightlike_hypToSphere_eq (p : hyperboloid F) :
    ((1 : ℝ), (hypToSphere p : WithLp 2 (ℝ × F))) = ((p : ℝ × F).1)⁻¹ • hypLightLift p :=
  withLp_prod_ext (by simp [hypLightLift_def, (Hyperboloid.time_pos p).ne'])
    (by simp [coe_hypToSphere, hypLightLift_def]) (by simp [coe_hypToSphere, hypLightLift_def])

/-- If a subgroup `G` preserves every horosphere centered at `z`, then `G` fixes `z`. -/
theorem isFixed_of_orbits_subset_horosphere {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (G : Subgroup (OrthochronousLorentz V)) {z : ℝ × V}
    (hz : z ∈ Hyperboloid.positiveLightCone V)
    (horb : ∀ g ∈ G, ∀ p : hyperboloid V,
      lorentzForm (g (p : ℝ × V)) z = lorentzForm (p : ℝ × V) z) :
    ∀ g ∈ G, g z = z := by
  intro g hg; have hz_pos := Hyperboloid.time_pos_of_mem_positiveLightCone hz
  have hdiff : ∀ p : hyperboloid V, lorentzForm (p : ℝ × V) (g⁻¹ z - z) = 0 := fun p ↦ by
    rw [map_sub, sub_eq_zero]
    have h1 := g.lorentzForm_map (p : ℝ × V) (g⁻¹ z)
    rw [OrthochronousLorentz.apply_inv_apply] at h1; exact h1.symm.trans (horb g hg p)
  have hfst : (g⁻¹ z - z).1 = 0 := by
    have h10 : -(g⁻¹ z - z).1 = 0 := by
      simpa [lorentzForm_apply] using
        hdiff ⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩
    linarith
  have hsnd : (g⁻¹ z - z).2 = 0 := by
    have hpx := hdiff (Hyperboloid.parametrization (g⁻¹ z - z).2)
    simp only [Hyperboloid.coe_parametrization, lorentzForm_apply, hfst, mul_zero, sub_zero] at hpx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rwa [real_inner_self_eq_norm_sq] at hpx))
  simpa [OrthochronousLorentz.apply_inv_apply, hz_pos.ne'] using
    (congrArg g (sub_eq_zero.mp (Prod.ext hfst hsnd))).symm

variable (F) in
/-- The lightlike vector `(1, (-1, 0))` lifting `southPole F` to `positiveLightCone`. -/
def southLight : ℝ × WithLp 2 (ℝ × F) := (1, WithLp.toLp 2 (-1, 0))

omit [InnerProductSpace ℝ F] in
/-- Definitional characterization of `southLight`. -/
theorem southLight_def : southLight F = (1, WithLp.toLp 2 (-1, (0 : F))) := by rfl

omit [InnerProductSpace ℝ F] in
/-- `southLight F` lies in `Hyperboloid.positiveLightCone (WithLp 2 (ℝ × F))`. -/
theorem southLight_mem_positiveLightCone :
    southLight F ∈ Hyperboloid.positiveLightCone (WithLp 2 (ℝ × F)) := by
  rw [Hyperboloid.mem_positiveLightCone, minkowskiNormSq_def, southLight_def,
    WithLp.prod_norm_sq_eq_of_L2]; simp

private def euclidIsomCLM (Q : F ≃ₗᵢ[ℝ] F) (a : F) :
    (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] (ℝ × WithLp 2 (ℝ × F)) :=
  let fstL : (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let sndL : (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] WithLp 2 (ℝ × F) := ContinuousLinearMap.snd ℝ ℝ _
  let sL := (WithLp.fstL 2 ℝ ℝ F).comp sndL; let xL := (WithLp.sndL 2 ℝ ℝ F).comp sndL
  let uPlus := fstL + sL; let qxL := Q.toContinuousLinearEquiv.toContinuousLinearMap.comp xL
  let qaL := (innerSL ℝ a).comp qxL
  prodLpCLM (fstL + qaL + (‖a‖ ^ 2 / 2) • uPlus) (sL - qaL - (‖a‖ ^ 2 / 2) • uPlus)
    (qxL + uPlus.smulRight a)

private lemma euclidIsomCLM_apply (Q : F ≃ₗᵢ[ℝ] F) (a : F) (v : ℝ × WithLp 2 (ℝ × F)) :
    euclidIsomCLM Q a v =
      (v.1 + ⟪Q (WithLp.ofLp v.2).2, a⟫_ℝ + (‖a‖ ^ 2 / 2) * (v.1 + (WithLp.ofLp v.2).1),
        WithLp.toLp 2 ((WithLp.ofLp v.2).1 - ⟪Q (WithLp.ofLp v.2).2, a⟫_ℝ -
            (‖a‖ ^ 2 / 2) * (v.1 + (WithLp.ofLp v.2).1),
          Q (WithLp.ofLp v.2).2 + (v.1 + (WithLp.ofLp v.2).1) • a)) :=
  withLp_prod_ext (by simp [euclidIsomCLM, prodLpCLM, real_inner_comm]; ring)
    (by simp [euclidIsomCLM, prodLpCLM, real_inner_comm]; ring) (by simp [euclidIsomCLM, prodLpCLM])

private lemma euclidIsomCLM_comp (Q₁ : F ≃ₗᵢ[ℝ] F) (a₁ : F) (Q₂ : F ≃ₗᵢ[ℝ] F) (a₂ : F)
    (v : ℝ × WithLp 2 (ℝ × F)) :
    euclidIsomCLM Q₁ a₁ (euclidIsomCLM Q₂ a₂ v) =
      euclidIsomCLM (Q₂.trans Q₁) (Q₁ a₂ + a₁) v := by
  rcases v with ⟨t, sx⟩; rcases h : WithLp.ofLp sx with ⟨s, x⟩
  have hQ1 : ⟪Q₁ (Q₂ x), Q₁ a₂⟫_ℝ = ⟪Q₂ x, a₂⟫_ℝ := Q₁.inner_map_map (Q₂ x) a₂
  have hnorm : ‖Q₁ a₂ + a₁‖ ^ 2 = ‖a₂‖ ^ 2 + 2 * ⟪Q₁ a₂, a₁⟫_ℝ + ‖a₁‖ ^ 2 := by
    rw [norm_add_sq_real, Q₁.norm_map]
  simp only [euclidIsomCLM_apply, h, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, hQ1, hnorm, LinearIsometryEquiv.trans_apply]
  exact withLp_prod_ext (by ring) (by ring) (by module)

private lemma euclidIsomCLM_one (v : ℝ × WithLp 2 (ℝ × F)) :
    euclidIsomCLM (LinearIsometryEquiv.refl ℝ F) 0 v = v := by
  rcases v with ⟨t, sx⟩; rcases h : WithLp.ofLp sx with ⟨s, x⟩
  exact withLp_prod_ext (by simp [euclidIsomCLM_apply, h]) (by simp [euclidIsomCLM_apply, h])
    (by simp [euclidIsomCLM_apply, h])

/-- Conformal Lorentz lift of the Euclidean isometry `x ↦ Q x + a` fixing `southLight F`. -/
def euclidIsomToLorentz (Q : F ≃ₗᵢ[ℝ] F) (a : F) : OrthochronousLorentz (WithLp 2 (ℝ × F)) :=
  mkOrthochronous (euclidIsomCLM Q a) (euclidIsomCLM Q.symm (-Q.symm a))
    (fun v ↦ by rw [euclidIsomCLM_comp, show Q.trans Q.symm = LinearIsometryEquiv.refl ℝ F by
      ext; simp, add_neg_cancel, euclidIsomCLM_one])
    (fun v ↦ by rw [euclidIsomCLM_comp, show Q.symm.trans Q = LinearIsometryEquiv.refl ℝ F by
      ext; simp, map_neg, LinearIsometryEquiv.apply_symm_apply, neg_add_cancel, euclidIsomCLM_one])
    (fun u v ↦ by
      rcases u with ⟨t₁, sx₁⟩; rcases v with ⟨t₂, sx₂⟩
      rcases h₁ : WithLp.ofLp sx₁ with ⟨s₁, x₁⟩; rcases h₂ : WithLp.ofLp sx₂ with ⟨s₂, x₂⟩
      have hsx : ⟪sx₁, sx₂⟫_ℝ = s₁ * s₂ + ⟪x₁, x₂⟫_ℝ := by
        rw [WithLp.prod_inner_apply, h₁, h₂]; simp [mul_comm]
      simp only [euclidIsomCLM_apply, h₁, h₂, lorentzForm_apply, WithLp.prod_inner_apply,
        RCLike.inner_apply, conj_trivial, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, Q.inner_map_map, real_inner_self_eq_norm_sq, hsx,
        real_inner_comm a (Q x₁), real_inner_comm a (Q x₂)]; ring)
    (by simp only [euclidIsomCLM_apply, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, map_zero,
      inner_zero_left, add_zero, mul_one]; positivity)

/-- Definitional characterization of `euclidIsomToLorentz`. -/
theorem euclidIsomToLorentz_def (Q : F ≃ₗᵢ[ℝ] F) (a : F) (v : ℝ × WithLp 2 (ℝ × F)) :
    euclidIsomToLorentz Q a v =
      (v.1 + ⟪Q (WithLp.ofLp v.2).2, a⟫_ℝ + (‖a‖ ^ 2 / 2) * (v.1 + (WithLp.ofLp v.2).1),
        WithLp.toLp 2 ((WithLp.ofLp v.2).1 - ⟪Q (WithLp.ofLp v.2).2, a⟫_ℝ -
            (‖a‖ ^ 2 / 2) * (v.1 + (WithLp.ofLp v.2).1),
          Q (WithLp.ofLp v.2).2 + (v.1 + (WithLp.ofLp v.2).1) • a)) :=
  euclidIsomCLM_apply Q a v

/-- `euclidIsomToLorentz Q a` fixes `southLight F`. -/
@[simp] theorem euclidIsomToLorentz_apply_southLight (Q : F ≃ₗᵢ[ℝ] F) (a : F) :
    euclidIsomToLorentz Q a (southLight F) = southLight F := by
  rw [euclidIsomToLorentz_def, southLight_def]; exact withLp_prod_ext (by simp) (by simp) (by simp)

/-- `euclidIsomToLorentz Q a` lifts Euclidean isometries on `euclidLightLift`. -/
@[simp] theorem euclidIsomToLorentz_apply_euclidLightLift (Q : F ≃ₗᵢ[ℝ] F) (a x : F) :
    euclidIsomToLorentz Q a (euclidLightLift x) = euclidLightLift (Q x + a) := by
  rw [euclidIsomToLorentz_def, euclidLightLift_def, euclidLightLift_def]
  have hnorm : ‖Q x + a‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪Q x, a⟫_ℝ + ‖a‖ ^ 2 := by
    rw [norm_add_sq_real, Q.norm_map]
  have hu : (1 + ‖x‖ ^ 2) / 2 + (1 - ‖x‖ ^ 2) / 2 = 1 := by ring
  refine withLp_prod_ext (by simp only [hu, mul_one, hnorm]; ring)
    (by simp only [hu, mul_one, hnorm]; ring) (by simp [hu])

/-- `euclidIsomToLorentz Q a` intertwines `invStereo` with `x ↦ Q x + a`. -/
@[simp] theorem euclidIsomToLorentz_smul_invStereo (Q : F ≃ₗᵢ[ℝ] F) (a x : F) :
    euclidIsomToLorentz Q a • invStereo x = invStereo (Q x + a) := by
  apply Subtype.ext
  have h2 := congrArg Prod.snd (lightlike_invStereo_eq (Q x + a)); simp only [Prod.smul_snd] at h2
  rw [sphere_smul_lightLift_aux (euclidIsomToLorentz Q a) (invStereo x) (euclidLightLift x)
    (euclidLightLift (Q x + a)) (by positivity) one_pos (by dsimp [euclidLightLift]; positivity)
    (lightlike_invStereo_eq x) (by simp), h2]
  have ht : (euclidLightLift (Q x + a)).1 = (1 + ‖Q x + a‖ ^ 2) / 2 := rfl
  rw [ht, show ((1 + ‖Q x + a‖ ^ 2) / 2)⁻¹ = 2 / (1 + ‖Q x + a‖ ^ 2) by field_simp]

/-- Composition law for `euclidIsomToLorentz`. -/
theorem euclidIsomToLorentz_mul (Q₁ : F ≃ₗᵢ[ℝ] F) (a₁ : F) (Q₂ : F ≃ₗᵢ[ℝ] F) (a₂ : F) :
    euclidIsomToLorentz Q₁ a₁ * euclidIsomToLorentz Q₂ a₂ =
      euclidIsomToLorentz (Q₂.trans Q₁) (Q₁ a₂ + a₁) :=
  OrthochronousLorentz.ext fun v ↦ euclidIsomCLM_comp Q₁ a₁ Q₂ a₂ v

/-- Identity law for `euclidIsomToLorentz`. -/
@[simp] theorem euclidIsomToLorentz_one :
    euclidIsomToLorentz (LinearIsometryEquiv.refl ℝ F) 0 = 1 :=
  OrthochronousLorentz.ext fun v ↦ euclidIsomCLM_one v

private lemma fixes_southLight_spatial (k : OrthochronousLorentz (WithLp 2 (ℝ × F)))
    (hkS : k (southLight F) = southLight F) (hkN : k (euclidLightLift 0) = euclidLightLift 0)
    (x : F) : ∃ y : F, k (0, WithLp.toLp 2 (0, x)) = (0, WithLp.toLp 2 (0, y)) := by
  have h1 : lorentzForm (k (0, WithLp.toLp 2 (0, x))) (southLight F) = 0 := by
    rw [← hkS, k.lorentzForm_map, southLight_def, lorentzForm_apply, WithLp.prod_inner_apply]; simp
  have h2 : lorentzForm (k (0, WithLp.toLp 2 (0, x))) (euclidLightLift 0) = 0 := by
    rw [← hkN, k.lorentzForm_map, euclidLightLift_def, lorentzForm_apply,
      WithLp.prod_inner_apply]; simp
  rcases hkx : k (0, WithLp.toLp 2 (0, x)) with ⟨t', sx'⟩
  rcases hsx' : WithLp.ofLp sx' with ⟨s', y⟩
  rw [hkx, southLight_def, lorentzForm_apply, WithLp.prod_inner_apply, hsx'] at h1
  rw [hkx, euclidLightLift_def, lorentzForm_apply, WithLp.prod_inner_apply, hsx'] at h2
  simp only [RCLike.inner_apply, conj_trivial, mul_one, inner_zero_right, add_zero, norm_zero,
    zero_pow two_ne_zero] at h1 h2
  exact ⟨y, withLp_prod_ext (by linarith) (by simp [hsx']; linarith) (by simp [hsx'])⟩

/-- Exact stabilizer theorem: `g ∈ O⁺(WithLp 2 (ℝ × F))` fixes `southLight F` iff
`g = euclidIsomToLorentz Q a` for some Euclidean isometry `(Q, a)`. -/
theorem fixes_southLight_iff_exists_euclidIsom (g : OrthochronousLorentz (WithLp 2 (ℝ × F))) :
    g (southLight F) = southLight F ↔
      ∃ (Q : F ≃ₗᵢ[ℝ] F) (a : F), g = euclidIsomToLorentz Q a := by
  constructor
  · intro hfix
    have hl_pair : lorentzForm (g (euclidLightLift 0)) (southLight F) = -1 := by
      rw [← hfix, g.lorentzForm_map, euclidLightLift_def, southLight_def, lorentzForm_apply,
        WithLp.prod_inner_apply]; norm_num
    have he0 := euclidLightLift_mem_positiveLightCone (0 : F)
    have hl_light : g (euclidLightLift 0) ∈ Hyperboloid.positiveLightCone (WithLp 2 (ℝ × F)) := by
      have he0' := Hyperboloid.mem_positiveLightCone.mp he0
      exact Hyperboloid.mem_positiveLightCone.mpr ⟨g.map_time_pos_of_norm_le he0'.1
        (Hyperboloid.norm_snd_eq_fst_of_mem_positiveLightCone he0).le,
        by rw [g.minkowskiNormSq_map, he0'.2]⟩
    rcases hge0 : g (euclidLightLift 0) with ⟨t₀, sx₀⟩
    rcases hsx₀ : WithLp.ofLp sx₀ with ⟨s₀, a⟩
    have hts : t₀ + s₀ = 1 := by
      rw [hge0, southLight_def, lorentzForm_apply, WithLp.prod_inner_apply, hsx₀] at hl_pair
      simp only [RCLike.inner_apply, conj_trivial, mul_one, inner_zero_right, add_zero] at hl_pair
      linarith
    have hnull : t₀ ^ 2 - (s₀ ^ 2 + ‖a‖ ^ 2) = 0 := by
      have h0 := (Hyperboloid.mem_positiveLightCone.mp hl_light).2
      rw [hge0, minkowskiNormSq_def, WithLp.prod_norm_sq_eq_of_L2] at h0
      simpa [show sx₀.fst = s₀ from congrArg Prod.fst hsx₀,
        show sx₀.snd = a from congrArg Prod.snd hsx₀] using h0
    have hts_sub : t₀ - s₀ = ‖a‖ ^ 2 := by
      have hmul : (t₀ + s₀) * (t₀ - s₀) = ‖a‖ ^ 2 := by linarith
      rwa [hts, one_mul] at hmul
    have hge0_eq : g (euclidLightLift 0) = euclidLightLift a := by
      rw [hge0, euclidLightLift_def]
      exact withLp_prod_ext (by linarith) (by simp [hsx₀]; linarith) (by simp [hsx₀])
    set T := euclidIsomToLorentz (LinearIsometryEquiv.refl ℝ F) a
    set h : OrthochronousLorentz (WithLp 2 (ℝ × F)) := T⁻¹ * g
    have hh_south : h (southLight F) = southLight F := by
      calc h (southLight F) = T⁻¹ (g (southLight F)) := rfl
        _ = T⁻¹ (T (southLight F)) := by rw [hfix, euclidIsomToLorentz_apply_southLight]
        _ = southLight F := OrthochronousLorentz.inv_apply_apply T _
    have hh_north : h (euclidLightLift (0 : F)) = euclidLightLift 0 := by
      have hT : T (euclidLightLift (0 : F)) = euclidLightLift a := by simp [T]
      calc h (euclidLightLift 0) = T⁻¹ (g (euclidLightLift 0)) := rfl
        _ = T⁻¹ (T (euclidLightLift 0)) := by rw [hge0_eq, hT]
        _ = euclidLightLift 0 := OrthochronousLorentz.inv_apply_apply T _
    have hbasis1 : h (1, WithLp.toLp 2 (0, 0)) = (1, WithLp.toLp 2 (0, 0)) := by
      rw [show ((1 : ℝ), WithLp.toLp 2 ((0 : ℝ), (0 : F))) =
        euclidLightLift 0 + (1 / 2 : ℝ) • southLight F from
        withLp_prod_ext (by simp [euclidLightLift_def, southLight_def]; norm_num)
          (by simp [euclidLightLift_def, southLight_def])
          (by simp [euclidLightLift_def, southLight_def]),
        map_add, map_smul, hh_north, hh_south]
    have hbasis2 : h (0, WithLp.toLp 2 (1, 0)) = (0, WithLp.toLp 2 (1, 0)) := by
      rw [show ((0 : ℝ), WithLp.toLp 2 ((1 : ℝ), (0 : F))) =
        euclidLightLift 0 - (1 / 2 : ℝ) • southLight F from
        withLp_prod_ext (by simp [euclidLightLift_def, southLight_def])
          (by simp [euclidLightLift_def, southLight_def]; norm_num)
          (by simp [euclidLightLift_def, southLight_def]),
        map_sub, map_smul, hh_north, hh_south]
    have hh_invS : (h⁻¹ : OrthochronousLorentz (WithLp 2 (ℝ × F))) (southLight F) =
        southLight F := by
      have h1 := OrthochronousLorentz.inv_apply_apply h (southLight F); rwa [hh_south] at h1
    have hh_invN : (h⁻¹ : OrthochronousLorentz (WithLp 2 (ℝ × F))) (euclidLightLift 0) =
        euclidLightLift 0 := by
      have h1 := OrthochronousLorentz.inv_apply_apply h (euclidLightLift 0); rwa [hh_north] at h1
    let qFun : OrthochronousLorentz (WithLp 2 (ℝ × F)) → F → F := fun k x ↦
      (WithLp.ofLp (k (0, WithLp.toLp 2 (0, x))).2).2
    have hq_sp : ∀ (k : OrthochronousLorentz (WithLp 2 (ℝ × F))),
        k (southLight F) = southLight F → k (euclidLightLift 0) = euclidLightLift 0 →
        ∀ x : F, k (0, WithLp.toLp 2 (0, x)) = (0, WithLp.toLp 2 (0, qFun k x)) :=
      fun k hkS hkN x ↦ by
        obtain ⟨y, hy⟩ := fixes_southLight_spatial k hkS hkN x
        simp [qFun, hy]
    have hq_eq := hq_sp h hh_south hh_north
    have hqInv_eq := hq_sp h⁻¹ hh_invS hh_invN
    let Q : F ≃ₗᵢ[ℝ] F :=
      { toFun := qFun h, invFun := qFun h⁻¹,
        map_add' := fun x y ↦ by
          have hxy : ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ), x + y)) =
              (0, WithLp.toLp 2 (0, x)) + (0, WithLp.toLp 2 (0, y)) :=
            withLp_prod_ext (by simp) (by simp) (by simp)
          change (WithLp.ofLp (h ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ), x + y))).2).2 = _
          rw [hxy, map_add]; rfl
        map_smul' := fun c x ↦ by
          have hcx : ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ), c • x)) =
              c • (0, WithLp.toLp 2 (0, x)) := withLp_prod_ext (by simp) (by simp) (by simp)
          change (WithLp.ofLp (h ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ), c • x))).2).2 = _
          rw [hcx, map_smul]; rfl
        left_inv := fun x ↦ by
          have h1 := OrthochronousLorentz.inv_apply_apply h (0, WithLp.toLp 2 (0, x))
          rw [hq_eq x, hqInv_eq (qFun h x)] at h1
          exact congrArg (fun v : ℝ × WithLp 2 (ℝ × F) ↦ (WithLp.ofLp v.2).2) h1
        right_inv := fun x ↦ by
          have h1 := OrthochronousLorentz.apply_inv_apply h (0, WithLp.toLp 2 (0, x))
          rw [hqInv_eq x, hq_eq (qFun h⁻¹ x)] at h1
          exact congrArg (fun v : ℝ × WithLp 2 (ℝ × F) ↦ (WithLp.ofLp v.2).2) h1
        norm_map' := fun x ↦ by
          have hn := h.minkowskiNormSq_map (0, WithLp.toLp 2 (0, x))
          rw [hq_eq, minkowskiNormSq_def, minkowskiNormSq_def, WithLp.prod_norm_sq_eq_of_L2,
            WithLp.prod_norm_sq_eq_of_L2] at hn
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, WithLp.fst,
            WithLp.snd, norm_zero, zero_add, zero_sub, neg_inj] at hn
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn }
    have hh_eq : h = euclidIsomToLorentz Q 0 := by
      refine OrthochronousLorentz.ext fun ⟨t, sx⟩ ↦ ?_; rcases hsx : WithLp.ofLp sx with ⟨s, x⟩
      rw [show (t, sx) = t • (1, WithLp.toLp 2 ((0 : ℝ), (0 : F))) +
          s • (0, WithLp.toLp 2 ((1 : ℝ), (0 : F))) + (0, WithLp.toLp 2 ((0 : ℝ), x)) from
        withLp_prod_ext (by simp) (by simp [hsx]) (by simp [hsx]),
        map_add, map_add, map_smul, map_smul, hbasis1, hbasis2, hq_eq x, euclidIsomToLorentz_def]
      exact withLp_prod_ext (by simp) (by simp) (by simp [Q])
    refine ⟨Q, a, ?_⟩
    rw [show g = T * h by simp [h, ← mul_assoc], hh_eq, euclidIsomToLorentz_mul,
      LinearIsometryEquiv.trans_refl, map_zero, zero_add]
  · rintro ⟨Q, a, rfl⟩; exact euclidIsomToLorentz_apply_southLight Q a

private def dilationCLM (c : ℝ) : (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] (ℝ × WithLp 2 (ℝ × F)) :=
  let fstL : (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let sndL : (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] WithLp 2 (ℝ × F) := ContinuousLinearMap.snd ℝ ℝ _
  let sL := (WithLp.fstL 2 ℝ ℝ F).comp sndL; let xL := (WithLp.sndL 2 ℝ ℝ F).comp sndL
  prodLpCLM (((c⁻¹ + c) / 2) • fstL + ((c⁻¹ - c) / 2) • sL)
    (((c⁻¹ - c) / 2) • fstL + ((c⁻¹ + c) / 2) • sL) xL

private lemma dilationCLM_apply (c : ℝ) (v : ℝ × WithLp 2 (ℝ × F)) :
    dilationCLM c v = (((c⁻¹ + c) / 2) * v.1 + ((c⁻¹ - c) / 2) * (WithLp.ofLp v.2).1,
        WithLp.toLp 2 (((c⁻¹ - c) / 2) * v.1 + ((c⁻¹ + c) / 2) * (WithLp.ofLp v.2).1,
          (WithLp.ofLp v.2).2)) := by rw [dilationCLM, prodLpCLM]; ext <;> simp

private lemma dilationCLM_inv {c : ℝ} (hc : 0 < c) (v : ℝ × WithLp 2 (ℝ × F)) :
    dilationCLM c⁻¹ (dilationCLM c v) = v := by
  rcases v with ⟨t, sx⟩; rcases h : WithLp.ofLp sx with ⟨s, x⟩
  simp only [dilationCLM_apply, h, inv_inv]
  exact withLp_prod_ext (by field_simp [hc.ne']; ring)
    (by simp only [h]; field_simp [hc.ne']; ring) (by simp [h])

private def lorentzDilation (c : ℝ) (hc : 0 < c) : OrthochronousLorentz (WithLp 2 (ℝ × F)) :=
  mkOrthochronous (dilationCLM c) (dilationCLM c⁻¹) (dilationCLM_inv hc)
    (fun v ↦ by simpa [inv_inv] using dilationCLM_inv (inv_pos.mpr hc) v)
    (fun u v ↦ by
      rcases u with ⟨t₁, sx₁⟩; rcases v with ⟨t₂, sx₂⟩
      rcases h₁ : WithLp.ofLp sx₁ with ⟨s₁, x₁⟩; rcases h₂ : WithLp.ofLp sx₂ with ⟨s₂, x₂⟩
      have hsx : ⟪sx₁, sx₂⟫_ℝ = s₁ * s₂ + ⟪x₁, x₂⟫_ℝ := by
        rw [WithLp.prod_inner_apply, h₁, h₂]; simp [mul_comm]
      simp only [dilationCLM_apply, h₁, h₂, lorentzForm_apply, WithLp.prod_inner_apply,
        RCLike.inner_apply, conj_trivial, hsx]; field_simp [hc.ne']; ring)
    (by simp only [dilationCLM_apply, mul_one, WithLp.ofLp_zero, Prod.fst_zero, mul_zero,
      add_zero]; positivity)

/-- Conformal Lorentz lift of the Euclidean similarity `x ↦ c • Q x + a` (`0 < c`). -/
def euclidSimToLorentz (c : ℝ) (hc : 0 < c) (Q : F ≃ₗᵢ[ℝ] F) (a : F) :
    OrthochronousLorentz (WithLp 2 (ℝ × F)) := euclidIsomToLorentz Q a * lorentzDilation c hc

/-- Definitional characterization of `euclidSimToLorentz`. -/
theorem euclidSimToLorentz_def (c : ℝ) (hc : 0 < c) (Q : F ≃ₗᵢ[ℝ] F) (a : F)
    (v : ℝ × WithLp 2 (ℝ × F)) :
    euclidSimToLorentz c hc Q a v = euclidIsomToLorentz Q a
        (((c⁻¹ + c) / 2) * v.1 + ((c⁻¹ - c) / 2) * (WithLp.ofLp v.2).1,
          WithLp.toLp 2 (((c⁻¹ - c) / 2) * v.1 + ((c⁻¹ + c) / 2) * (WithLp.ofLp v.2).1,
            (WithLp.ofLp v.2).2)) :=
  congrArg (euclidIsomToLorentz Q a) (dilationCLM_apply c v)

/-- Scaling action of `euclidSimToLorentz c hc Q a` on the base lightlike vector
`southLight F`. -/
@[simp] theorem euclidSimToLorentz_apply_southLight (c : ℝ) (hc : 0 < c) (Q : F ≃ₗᵢ[ℝ] F)
    (a : F) : euclidSimToLorentz c hc Q a (southLight F) = c • southLight F := by
  have hd : dilationCLM c (southLight F) = c • southLight F := by
    rw [dilationCLM_apply, southLight_def]
    exact withLp_prod_ext (by simp; field_simp [hc.ne']; ring)
      (by simp; field_simp [hc.ne']; ring) (by simp)
  change euclidIsomToLorentz Q a (dilationCLM c (southLight F)) = c • southLight F
  rw [hd, map_smul, euclidIsomToLorentz_apply_southLight]

/-- Action of `euclidSimToLorentz c hc Q a` on the Euclidean light-cone lift
`euclidLightLift x`. -/
@[simp] theorem euclidSimToLorentz_apply_euclidLightLift (c : ℝ) (hc : 0 < c) (Q : F ≃ₗᵢ[ℝ] F)
    (a x : F) :
    euclidSimToLorentz c hc Q a (euclidLightLift x) = c⁻¹ • euclidLightLift (c • Q x + a) := by
  have hnorm : ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow]
  have hd : dilationCLM c (euclidLightLift x) = c⁻¹ • euclidLightLift (c • x) := by
    rw [dilationCLM_apply, euclidLightLift_def, euclidLightLift_def]
    exact withLp_prod_ext (by simp [hnorm]; field_simp [hc.ne']; ring)
      (by simp [hnorm]; field_simp [hc.ne']; ring) (by simp [smul_smul, hc.ne'])
  change euclidIsomToLorentz Q a (dilationCLM c (euclidLightLift x)) =
    c⁻¹ • euclidLightLift (c • Q x + a)
  rw [hd, map_smul, euclidIsomToLorentz_apply_euclidLightLift, map_smul]

/-- Equivariance of `euclidSimToLorentz c hc Q a` with Euclidean similarity `x ↦ c • Q x + a`
under `invStereo`. -/
@[simp] theorem euclidSimToLorentz_smul_invStereo (c : ℝ) (hc : 0 < c) (Q : F ≃ₗᵢ[ℝ] F)
    (a x : F) : euclidSimToLorentz c hc Q a • invStereo x = invStereo (c • Q x + a) := by
  apply Subtype.ext
  have h2 := congrArg Prod.snd (lightlike_invStereo_eq (c • Q x + a))
  simp only [Prod.smul_snd] at h2
  rw [sphere_smul_lightLift_aux (euclidSimToLorentz c hc Q a) (invStereo x) (euclidLightLift x)
    (euclidLightLift (c • Q x + a)) (by positivity) (inv_pos.mpr hc)
    (by dsimp [euclidLightLift]; positivity) (lightlike_invStereo_eq x) (by simp), h2]
  rw [show (euclidLightLift (c • Q x + a)).1⁻¹ = 2 / (1 + ‖c • Q x + a‖ ^ 2) by
    rw [euclidLightLift_def]; field_simp]

/-- Specialization of `euclidSimToLorentz` at scale `1` recovers `euclidIsomToLorentz`. -/
@[simp] theorem euclidSimToLorentz_one (Q : F ≃ₗᵢ[ℝ] F) (a : F) :
    euclidSimToLorentz 1 zero_lt_one Q a = euclidIsomToLorentz Q a := by
  refine OrthochronousLorentz.ext fun ⟨t, sx⟩ ↦ ?_; rw [euclidSimToLorentz_def]; congr 1
  rcases h : WithLp.ofLp sx with ⟨s, x⟩; simp only [inv_one]
  exact withLp_prod_ext (by ring) (by simp only [h]; ring) (by simp [h])

/-- Composition law for `euclidSimToLorentz`. -/
theorem euclidSimToLorentz_mul {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (Q₁ : F ≃ₗᵢ[ℝ] F) (a₁ : F) (Q₂ : F ≃ₗᵢ[ℝ] F) (a₂ : F) :
    euclidSimToLorentz c₁ hc₁ Q₁ a₁ * euclidSimToLorentz c₂ hc₂ Q₂ a₂ =
      euclidSimToLorentz (c₁ * c₂) (mul_pos hc₁ hc₂) (Q₂.trans Q₁) (c₁ • Q₁ a₂ + a₁) := by
  refine OrthochronousLorentz.ext fun v ↦ ?_
  have hS : (euclidSimToLorentz c₁ hc₁ Q₁ a₁ * euclidSimToLorentz c₂ hc₂ Q₂ a₂) (southLight F) =
      euclidSimToLorentz (c₁ * c₂) (mul_pos hc₁ hc₂) (Q₂.trans Q₁) (c₁ • Q₁ a₂ + a₁)
        (southLight F) := by simp [smul_smul, mul_comm c₂ c₁]
  have hL : ∀ y : F,
      (euclidSimToLorentz c₁ hc₁ Q₁ a₁ * euclidSimToLorentz c₂ hc₂ Q₂ a₂) (euclidLightLift y) =
        euclidSimToLorentz (c₁ * c₂) (mul_pos hc₁ hc₂) (Q₂.trans Q₁) (c₁ • Q₁ a₂ + a₁)
          (euclidLightLift y) := fun y ↦ by simp [map_smul, smul_smul, smul_add, add_assoc]
  rcases v with ⟨t, sx⟩; rcases h : WithLp.ofLp sx with ⟨s, x⟩
  rw [show (t, sx) = (t + s - 1) • euclidLightLift 0 + euclidLightLift x +
      ((t - s - ‖x‖ ^ 2) / 2) • southLight F from
    withLp_prod_ext (by simp [euclidLightLift_def, southLight_def]; ring)
      (by simp [euclidLightLift_def, southLight_def, h]; ring)
      (by simp [euclidLightLift_def, southLight_def, h])]
  simp only [map_add, map_smul, hS, hL]

/-- Exact ray-stabilizer theorem: `g ∈ O⁺(WithLp 2 (ℝ × F))` scales `southLight F` by a
positive scalar iff `g = euclidSimToLorentz c hc Q a` for some Euclidean similarity. -/
theorem scales_southLight_iff_exists_euclidSim (g : OrthochronousLorentz (WithLp 2 (ℝ × F))) :
    (∃ c : ℝ, 0 < c ∧ g (southLight F) = c • southLight F) ↔
      ∃ (c : ℝ) (hc : 0 < c) (Q : F ≃ₗᵢ[ℝ] F) (a : F), g = euclidSimToLorentz c hc Q a := by
  constructor
  · rintro ⟨c, hc, hscale⟩
    set D := euclidSimToLorentz c hc (LinearIsometryEquiv.refl ℝ F) 0
    have hD_inv : D⁻¹ (southLight F) = c⁻¹ • southLight F := by
      have hD_sub : D (c⁻¹ • southLight F) = southLight F := by
        rw [map_smul, euclidSimToLorentz_apply_southLight, smul_smul, inv_mul_cancel₀ hc.ne',
          one_smul]
      simpa [hD_sub] using (OrthochronousLorentz.inv_apply_apply D (c⁻¹ • southLight F))
    have hfix : (g * D⁻¹) (southLight F) = southLight F := by
      rw [OrthochronousLorentz.mul_apply, hD_inv, map_smul, hscale, smul_smul,
        inv_mul_cancel₀ hc.ne', one_smul]
    obtain ⟨Q, a, hQ⟩ := (fixes_southLight_iff_exists_euclidIsom (g * D⁻¹)).mp hfix
    refine ⟨c, hc, Q, a, ?_⟩
    calc g = (g * D⁻¹) * D := by simp
      _ = euclidSimToLorentz 1 zero_lt_one Q a * D := by rw [hQ, euclidSimToLorentz_one]
      _ = euclidSimToLorentz c hc Q a := by
        simpa [D, LinearIsometryEquiv.refl_trans] using
          euclidSimToLorentz_mul zero_lt_one hc Q a (LinearIsometryEquiv.refl ℝ F) 0
  · rintro ⟨c, hc, Q, a, rfl⟩; exact ⟨c, hc, euclidSimToLorentz_apply_southLight c hc Q a⟩

private def hypIsomCLM (h : OrthochronousLorentz F) :
    (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] (ℝ × WithLp 2 (ℝ × F)) :=
  let fstL : (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let sndL : (ℝ × WithLp 2 (ℝ × F)) →L[ℝ] WithLp 2 (ℝ × F) := ContinuousLinearMap.snd ℝ ℝ _
  let hx := h.toCLM.comp (fstL.prod ((WithLp.sndL 2 ℝ ℝ F).comp sndL))
  prodLpCLM ((ContinuousLinearMap.fst ℝ ℝ F).comp hx) ((WithLp.fstL 2 ℝ ℝ F).comp sndL)
    ((ContinuousLinearMap.snd ℝ ℝ F).comp hx)

private lemma hypIsomCLM_apply (h : OrthochronousLorentz F) (v : ℝ × WithLp 2 (ℝ × F)) :
    hypIsomCLM h v = ((h (v.1, (WithLp.ofLp v.2).2)).1,
        WithLp.toLp 2 ((WithLp.ofLp v.2).1, (h (v.1, (WithLp.ofLp v.2).2)).2)) := by
  rw [hypIsomCLM, prodLpCLM]; simp

private lemma hypIsomCLM_inv (h : OrthochronousLorentz F) (v : ℝ × WithLp 2 (ℝ × F)) :
    hypIsomCLM h⁻¹ (hypIsomCLM h v) = v := by
  rcases v with ⟨t, sx⟩; rcases hsx : WithLp.ofLp sx with ⟨s, x⟩
  exact withLp_prod_ext (by simp [hypIsomCLM_apply, hsx]) (by simp [hypIsomCLM_apply, hsx])
    (by simp [hypIsomCLM_apply, hsx])

/-- Embeds `h : OrthochronousLorentz F` into `OrthochronousLorentz (WithLp 2 (ℝ × F))`. -/
def hypIsomToLorentz (h : OrthochronousLorentz F) : OrthochronousLorentz (WithLp 2 (ℝ × F)) :=
  mkOrthochronous (hypIsomCLM h) (hypIsomCLM h⁻¹)
    (hypIsomCLM_inv h) (fun v ↦ by simpa using hypIsomCLM_inv h⁻¹ v)
    (fun u v ↦ by
      rcases u with ⟨t₁, sx₁⟩; rcases v with ⟨t₂, sx₂⟩
      rcases h₁ : WithLp.ofLp sx₁ with ⟨s₁, x₁⟩; rcases h₂ : WithLp.ofLp sx₂ with ⟨s₂, x₂⟩
      have hl := h.lorentzForm_map (t₁, x₁) (t₂, x₂); simp only [lorentzForm_apply] at hl
      have hsx : ⟪sx₁, sx₂⟫_ℝ = s₁ * s₂ + ⟪x₁, x₂⟫_ℝ := by
        rw [WithLp.prod_inner_apply, h₁, h₂]; simp [mul_comm]
      simp only [hypIsomCLM_apply, h₁, h₂, lorentzForm_apply, WithLp.prod_inner_apply,
        RCLike.inner_apply, conj_trivial, hsx]; linarith)
    (by simpa [hypIsomCLM_apply] using h.future_pos)

/-- Definitional characterization of `hypIsomToLorentz`. -/
theorem hypIsomToLorentz_def (h : OrthochronousLorentz F) (v : ℝ × WithLp 2 (ℝ × F)) :
    hypIsomToLorentz h v = ((h (v.1, (WithLp.ofLp v.2).2)).1,
        WithLp.toLp 2 ((WithLp.ofLp v.2).1, (h (v.1, (WithLp.ofLp v.2).2)).2)) :=
  hypIsomCLM_apply h v

/-- Evaluation of `hypIsomToLorentz`. -/
@[simp] theorem hypIsomToLorentz_apply (h : OrthochronousLorentz F) (v : ℝ × WithLp 2 (ℝ × F)) :
    hypIsomToLorentz h v = ((h (v.1, (WithLp.ofLp v.2).2)).1,
        WithLp.toLp 2 ((WithLp.ofLp v.2).1, (h (v.1, (WithLp.ofLp v.2).2)).2)) :=
  hypIsomCLM_apply h v

/-- Group homomorphism `OrthochronousLorentz F →* OrthochronousLorentz (WithLp 2 (ℝ × F))`. -/
def hypIsomToLorentzHom : OrthochronousLorentz F →* OrthochronousLorentz (WithLp 2 (ℝ × F)) where
  toFun := hypIsomToLorentz
  map_one' := OrthochronousLorentz.ext fun ⟨t, sx⟩ ↦ by
    rcases h : WithLp.ofLp sx with ⟨s, x⟩
    exact withLp_prod_ext (by simp [h]) (by simp [h]) (by simp [h])
  map_mul' h₁ h₂ := OrthochronousLorentz.ext fun ⟨t, sx⟩ ↦ by
    rcases h : WithLp.ofLp sx with ⟨s, x⟩; simp [hypIsomToLorentz_apply, h]

/-- Evaluation of `hypIsomToLorentzHom`. -/
@[simp] theorem hypIsomToLorentzHom_apply (h : OrthochronousLorentz F) :
    hypIsomToLorentzHom h = hypIsomToLorentz h := by rfl

/-- `hypIsomToLorentzHom` is injective. -/
theorem hypIsomToLorentzHom_injective : Function.Injective (hypIsomToLorentzHom (F := F)) := by
  intro h₁ h₂ h; refine OrthochronousLorentz.ext fun ⟨t, x⟩ ↦ ?_
  have hv := congrArg (fun g : OrthochronousLorentz (WithLp 2 (ℝ × F)) ↦
    g (t, WithLp.toLp 2 (0, x))) h
  simp only [hypIsomToLorentzHom_apply, hypIsomToLorentz_apply] at hv
  exact Prod.ext (by simpa using congrArg Prod.fst hv)
    (by simpa using congrArg (fun p ↦ (WithLp.ofLp p.2).2) hv)

/-- `hypIsomToLorentz h` intertwines `hypToSphere` with the action of `h` on `hyperboloid F`. -/
@[simp] theorem hypIsomToLorentz_smul_hypToSphere (h : OrthochronousLorentz F) (p : hyperboloid F) :
    hypIsomToLorentz h • hypToSphere p = hypToSphere (h • p) := by
  apply Subtype.ext
  have h1 := congrArg Prod.snd (lightlike_hypToSphere_eq (h • p)); simp only [Prod.smul_snd] at h1
  rw [sphere_smul_lightLift_aux (hypIsomToLorentz h) (hypToSphere p) (hypLightLift p)
    (hypLightLift (h • p)) (inv_pos.mpr (Hyperboloid.time_pos p)) one_pos
    (Hyperboloid.time_pos (h • p)) (lightlike_hypToSphere_eq p)
    (by simp [hypLightLift_def]), h1]; rfl

end ConformalModels

/-! ### 3. Concrete non-vacuity witnesses -/

section Witnesses

private def negEquiv (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : V ≃ₗᵢ[ℝ] V :=
  { LinearEquiv.neg ℝ with norm_map' := norm_neg }

/-- Concrete witness of a nontrivial orthogonal embedding in `O⁺(EuclideanSpace ℝ (Fin 2))`. -/
private theorem exists_lorentzOfLinearIsometryEquiv_nontrivial_fin2 :
    ∃ (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
      lorentzOfLinearIsometryEquiv Q ≠ 1 ∧ lorentzOfLinearIsometryEquiv Q • (⟨(1, 0),
        by simp [mem_hyperboloid, minkowskiNormSq_def]⟩ : hyperboloid (EuclideanSpace ℝ (Fin 2))) =
        ⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩ := by
  refine ⟨negEquiv _, fun h ↦ ?_, Subtype.ext (Prod.ext rfl (negEquiv _).map_zero)⟩
  have hv := congrArg (fun g : OrthochronousLorentz (EuclideanSpace ℝ (Fin 2)) ↦
    (g (0, WithLp.toLp 2 ![1, 0])).2 0) h
  change -(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 = _ at hv; norm_num at hv

/-- Concrete witnesses for `lorentzReflection` (`u.1 = 0` and `u.1 ≠ 0`) on
`EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_lorentzReflection_witnesses_fin2 :
    (∃ (u : ℝ × EuclideanSpace ℝ (Fin 2)) (hu : lorentzForm u u = 1),
      u.1 = 0 ∧ lorentzReflection u hu ≠ 1) ∧
    (∃ (u : ℝ × EuclideanSpace ℝ (Fin 2)) (hu : lorentzForm u u = 1),
      u.1 ≠ 0 ∧ lorentzReflection u hu ≠ 1) := by
  refine ⟨⟨(0, WithLp.toLp 2 ![1, 0]), by
    rw [lorentzForm_apply, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two], rfl, fun h ↦ ?_⟩,
    ⟨(3 / 4, WithLp.toLp 2 ![5 / 4, 0]), by
      rw [lorentzForm_apply, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]; norm_num, by norm_num, fun h ↦ ?_⟩⟩
  · have hv := congrArg (fun g : OrthochronousLorentz (EuclideanSpace ℝ (Fin 2)) ↦
      (g (0, WithLp.toLp 2 ![1, 0])).2 0) h
    simp only [lorentzReflection_apply, lorentzForm_apply, real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq, OrthochronousLorentz.one_apply] at hv
    simp [Fin.sum_univ_two] at hv
  · have hv := congrArg (fun g : OrthochronousLorentz (EuclideanSpace ℝ (Fin 2)) ↦ (g (1, 0)).1) h
    simp [lorentzReflection_apply, lorentzForm_apply] at hv

/-- Concrete non-vacuity witness for `invStereo` and `hypToSphere` over `ℝ`. -/
private theorem exists_invStereo_hypToSphere_witness_real :
    invStereo (1 : ℝ) ≠ invStereo (0 : ℝ) ∧
      invStereo (0 : ℝ) = hypToSphere ⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩ ∧
      southPole ℝ ∉ Set.range (hypToSphere (F := ℝ)) :=
  ⟨fun h ↦ one_ne_zero (invStereo_injective h), Subtype.ext (WithLp.ofLp_injective _ (by simp)),
    by rw [hypToSphere_range]; simp [southPole_def]⟩

/-- Concrete witness separating `euclidIsomToLorentz` and strict `euclidSimToLorentz` over `ℝ`. -/
private theorem exists_euclidIsom_and_strictSim_witness_real :
    euclidIsomToLorentz (LinearIsometryEquiv.refl ℝ ℝ) (1 : ℝ) (southLight ℝ) = southLight ℝ ∧
      euclidIsomToLorentz (LinearIsometryEquiv.refl ℝ ℝ) (1 : ℝ) • invStereo (0 : ℝ) =
        invStereo (1 : ℝ) ∧
      euclidSimToLorentz (2 : ℝ) (by norm_num) (LinearIsometryEquiv.refl ℝ ℝ) 0 (southLight ℝ) ≠
        southLight ℝ ∧
      euclidSimToLorentz (2 : ℝ) (by norm_num) (LinearIsometryEquiv.refl ℝ ℝ) 0 •
        invStereo (1 : ℝ) = invStereo (2 : ℝ) := by
  refine ⟨euclidIsomToLorentz_apply_southLight _ _, by simp, fun h ↦ ?_, by simp⟩
  rw [euclidSimToLorentz_apply_southLight] at h
  have hfst := congrArg Prod.fst h; simp [southLight_def] at hfst

end Witnesses

end PaperLib.Geometry.Mobius
end
