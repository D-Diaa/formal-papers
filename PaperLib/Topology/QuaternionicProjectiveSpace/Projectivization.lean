module

public import PaperLib.AlgebraicTopology.Sphere.ProjectiveLine
public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.Topology.Algebra.Projectivization

import PaperLib.AlgebraicTopology.Sphere.HopfHomotopy
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Right-Line Projectivization, Flag Embeddings, and Hopf Essentiality on $\mathbb{HP}^n$

This module bridges the unit-sphere quotient model of quaternionic projective space
`TauCeti.QuaternionicProjectiveSpace n` ($S^{4n+3} / S^3$) with the division-ring projectivizations
of both the Euclidean coordinate space `PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ)` and the product
coordinate space `Fin (n + 1) → ℍ` over the opposite division ring `ℍᵐᵒᵖ`, deduces compactness,
Hausdorff separation, second-countability, Urysohn metrizability, and the sharp cardinality
dichotomy between $n = 0$ and $n \ge 1$, develops the nested coordinate flag embeddings
$\mathbb{HP}^m \hookrightarrow \mathbb{HP}^n$ ($m \le n$) and the affine-complement hyperplane
decomposition $\mathbb{HP}^{n+1} = \iota_n(\mathbb{HP}^n) \sqcup U_{n+1}$, and establishes the
section obstruction and essentiality yet homological invisibility of the quaternionic Hopf
projections $p_n : S^{4n+3} \to \mathbb{HP}^n$.

## Main declarations

- `TauCeti.QuaternionicProjectiveSpace.mk_normalize_op_smul` and
  `TauCeti.QuaternionicProjectiveSpace.continuous_mk_normalize`:
  right-$\mathbb{H}^\times$-invariance and continuity of radial projection to the unit sphere
  followed by `mk n` on punctured $\ell^2(\{0,\dots,n\}, \mathbb{H})$.
- `TauCeti.QuaternionicProjectiveSpace.homeomorphProjectivizationPiLp`,
  `TauCeti.QuaternionicProjectiveSpace.projectivizationPiLpHomeomorphPi`, and
  `TauCeti.QuaternionicProjectiveSpace.homeomorphProjectivizationPi`: explicit homeomorphisms
  identifying $\mathbb{HP}^n$ with $\mathbb{P}_{\mathbb{H}^{\mathrm{op}}}(\ell^2(\{0,\dots,n\},
  \mathbb{H}))$ and $\mathbb{P}_{\mathbb{H}^{\mathrm{op}}}(\mathbb{H}^{n+1})$.
- `TauCeti.QuaternionicProjectiveSpace.instSecondCountableTopology`,
  `TauCeti.QuaternionicProjectiveSpace.instMetrizableSpace`,
  `TauCeti.instCompactSpaceProjectivizationPiLpQuaternion`,
  `TauCeti.instT2SpaceProjectivizationPiLpQuaternion`,
  `TauCeti.instMetrizableSpaceProjectivizationPiLpQuaternion`,
  `TauCeti.instCompactSpaceProjectivizationPiQuaternion`,
  `TauCeti.instT2SpaceProjectivizationPiQuaternion`, and
  `TauCeti.instMetrizableSpaceProjectivizationPiQuaternion`: compactness, Hausdorff separation,
  second-countability, and metrizability across the sphere-quotient and projectivization models.
- `TauCeti.QuaternionicProjectiveSpace.instUniqueZero`,
  `TauCeti.QuaternionicProjectiveSpace.subsingleton_iff`,
  `TauCeti.QuaternionicProjectiveSpace.nontrivial_iff`,
  `TauCeti.QuaternionicProjectiveSpace.instNontrivial`,
  `TauCeti.QuaternionicProjectiveSpace.infinite_iff`,
  `TauCeti.QuaternionicProjectiveSpace.finite_iff`, and
  `TauCeti.QuaternionicProjectiveSpace.instInfinite`: sharp cardinality dichotomy for
  $\mathbb{HP}^n$.
- `TauCeti.QuaternionicProjectiveSpace.flagLinearIsometry`,
  `TauCeti.QuaternionicProjectiveSpace.flagMap`, and
  `TauCeti.QuaternionicProjectiveSpace.hyperplaneInclusion`: zero-extension
  $\mathbb{H}^{\mathrm{op}}$-linear isometries $E_{m, n}$ ($m \le n$), coordinate flag closed
  embeddings $\iota_{m, n} :
  \mathbb{HP}^m \hookrightarrow \mathbb{HP}^n$, and the hyperplane decomposition
  `range_hyperplaneInclusion`.
- `TauCeti.QuaternionicProjectiveSpace.exists_section_mk_tfae`,
  `TauCeti.QuaternionicProjectiveSpace.exists_section_mk_iff`,
  `TauCeti.QuaternionicProjectiveSpace.exists_homotopic_mk_comp_id_iff`,
  `TauCeti.QuaternionicProjectiveSpace.nullhomotopic_mk_iff`,
  `TauCeti.QuaternionicProjectiveSpace.not_nullhomotopic_mk`,
  `TauCeti.not_nullhomotopic_quaternionicHopfMap`,
  `TauCeti.reducedSingularHomologyFunctor_map_quaternionicHopfMap`,
  `TauCeti.singularHomologyMap_quaternionicHopfMap`, and
  `TauCeti.quaternionicHopfMap_not_nullhomotopic_and_singularHomologyMap_eq_zero`: section
  obstruction, essentiality of all positive-dimensional quaternionic Hopf projections, and
  homological invisibility of $\eta_{\mathbb{H}} : S^7 \to S^4$.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module MulOpposite Set Topology
open scoped LinearAlgebra.Projectivization Quaternion RightActions Topology.Homotopy

namespace TauCeti

/-! ### 1. Right-line projectivization homeomorphisms, metrizability, and cardinality -/

namespace QuaternionicProjectiveSpace

section ProjectivizationHomeomorph

variable (n : ℕ)

/-- Radial projection to the unit sphere followed by `mk n` is invariant under nonzero right
quaternionic scalar multiplication: `[normalize (w <• c)] = [normalize w]`. -/
theorem mk_normalize_op_smul {w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ} (hw : w ≠ 0) {c : ℍ}
    (hc : c ≠ 0) :
    mk n ⟨NormedSpace.normalize (w <• c),
        mem_sphere_zero_iff_norm.2
          (NormedSpace.norm_normalize (smul_ne_zero ((op_ne_zero_iff c).2 hc) hw))⟩ =
      mk n ⟨NormedSpace.normalize w,
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩ := by
  let q : sphere (0 : ℍ) 1 :=
    ⟨NormedSpace.normalize c, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hc)⟩
  refine (mk_eq_mk_iff n _ _).2 ⟨q, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
  have hnorm : ‖w <• c‖ = ‖c‖ * ‖w‖ := by rw [norm_smul, norm_op]
  simp only [Sphere.coe_op_sphere_smul, NormedSpace.normalize, PiLp.smul_apply, op_smul_eq_mul,
    unop_op, q, hnorm, mul_inv_rev]
  rw [smul_mul_smul_comm, mul_comm (‖w‖⁻¹)]

/-- Continuity of radial projection to the unit sphere followed by `mk n` on punctured
`PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ)`. -/
@[fun_prop]
theorem continuous_mk_normalize :
    Continuous fun w : {w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ // w ≠ 0} ↦
      mk n ⟨NormedSpace.normalize w.1,
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize w.2)⟩ :=
  ((continuous_mk n).comp
    (normalizeToSphere (fun w : {w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ // w ≠ 0} ↦ w.1)
      continuous_subtype_val fun w ↦ w.2).continuous).congr fun w ↦
    congrArg (mk n) (Subtype.ext (coe_normalizeToSphere_apply _ _ _ w))

/-- Explicit homeomorphism identifying `QuaternionicProjectiveSpace n` ($S^{4n+3} / S^3$) with the
right-line projectivization `ℙ ℍᵐᵒᵖ (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)`, sending `[v]` to the
punctured right quaternionic line `v · ℍˣ` and sending `w · ℍˣ` ($w \neq 0$) back to
`[‖w‖⁻¹ • w]`. -/
def homeomorphProjectivizationPiLp :
    QuaternionicProjectiveSpace n ≃ₜ ℙ ℍᵐᵒᵖ (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) where
  toFun := QuaternionicProjectiveSpace.lift n
    (fun v ↦ Projectivization.mk ℍᵐᵒᵖ (v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)
      (ne_zero_of_mem_unit_sphere v))
    fun q _ ↦ (Projectivization.mk_eq_mk_iff' ℍᵐᵒᵖ _ _ _ _).2 ⟨op (q : ℍ), rfl⟩
  invFun := Projectivization.lift
    (fun w ↦ mk n ⟨NormedSpace.normalize w.1,
      mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize w.2)⟩)
    fun a b t hab ↦ by
      have ht : unop t ≠ 0 := fun h0 ↦ by
        have ht0 : t = 0 := unop_injective h0
        exact a.2 (by rw [hab, ht0, zero_smul])
      simpa only [hab, op_unop] using mk_normalize_op_smul n b.2 ht
  left_inv p := by
    induction p using QuaternionicProjectiveSpace.inductionOn with
    | h v =>
      rw [QuaternionicProjectiveSpace.lift_mk]
      exact congrArg (mk n) (Subtype.ext
        (NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 v.2)))
  right_inv x := by
    induction x using Projectivization.ind with
    | h w hw =>
      change QuaternionicProjectiveSpace.lift n _ _ (mk n _) = _
      rw [QuaternionicProjectiveSpace.lift_mk, Projectivization.mk_eq_mk_iff']
      refine ⟨op ((‖w‖⁻¹ : ℝ) : ℍ), PiLp.ext fun i ↦ ?_⟩
      simp only [NormedSpace.normalize, PiLp.smul_apply, op_smul_eq_mul]
      rw [← Quaternion.coe_mul_eq_smul, Quaternion.coe_commutes]
  continuous_toFun := by
    refine (isOpenQuotientMap_mk n).isQuotientMap.continuous_iff.2 ?_
    simpa only [Function.comp_def, QuaternionicProjectiveSpace.lift_mk] using
      Projectivization.continuous_mk continuous_subtype_val ne_zero_of_mem_unit_sphere
  continuous_invFun := Projectivization.continuous_iff.2 (continuous_mk_normalize n)

/-- Pointwise formula for `homeomorphProjectivizationPiLp` via
`QuaternionicProjectiveSpace.lift`. -/
theorem homeomorphProjectivizationPiLp_def (p : QuaternionicProjectiveSpace n) :
    homeomorphProjectivizationPiLp n p =
      QuaternionicProjectiveSpace.lift n
        (fun v ↦ Projectivization.mk ℍᵐᵒᵖ (v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)
          (ne_zero_of_mem_unit_sphere v))
        (fun q _ ↦ (Projectivization.mk_eq_mk_iff' ℍᵐᵒᵖ _ _ _ _).2 ⟨op (q : ℍ), rfl⟩) p := by rfl

/-- Evaluating `homeomorphProjectivizationPiLp n` on `[v]` yields the right-line class of `v`. -/
@[simp, grind =]
theorem homeomorphProjectivizationPiLp_mk (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    homeomorphProjectivizationPiLp n (mk n v) =
      Projectivization.mk ℍᵐᵒᵖ (v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)
        (ne_zero_of_mem_unit_sphere v) :=
  QuaternionicProjectiveSpace.lift_mk n _ _ v

/-- Evaluating `(homeomorphProjectivizationPiLp n).symm` on the right-line class of `w ≠ 0`
normalizes `w` onto the unit sphere and projects via `mk n`. -/
@[simp, grind =]
theorem homeomorphProjectivizationPiLp_symm_mk
    (w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) (hw : w ≠ 0) :
    (homeomorphProjectivizationPiLp n).symm (Projectivization.mk ℍᵐᵒᵖ w hw) =
      mk n ⟨NormedSpace.normalize w,
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩ := by
  rfl

private def piLpEquivPi :
    (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) ≃L[ℍᵐᵒᵖ] (Fin (n + 1) → ℍ) where
  toLinearEquiv := WithLp.linearEquiv 2 ℍᵐᵒᵖ (Fin (n + 1) → ℍ)
  continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) ↦ ℍ)
  continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℍ)

/-- Canonical homeomorphism between the right-line projectivizations of the Euclidean coordinate
space `PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ)` and the product coordinate space `Fin (n + 1) → ℍ`,
induced by `WithLp.linearEquiv 2 ℍᵐᵒᵖ (Fin (n + 1) → ℍ)`. -/
def projectivizationPiLpHomeomorphPi :
    ℙ ℍᵐᵒᵖ (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) ≃ₜ ℙ ℍᵐᵒᵖ (Fin (n + 1) → ℍ) where
  toFun := Projectivization.map (piLpEquivPi n).toLinearMap (piLpEquivPi n).injective
  invFun := Projectivization.map (piLpEquivPi n).symm.toLinearMap (piLpEquivPi n).symm.injective
  left_inv x := by
    change (Projectivization.map (piLpEquivPi n).symm.toLinearMap (piLpEquivPi n).symm.injective ∘
      Projectivization.map (piLpEquivPi n).toLinearMap (piLpEquivPi n).injective) x = x
    rw [← Projectivization.map_comp]
    have hcomp : (piLpEquivPi n).symm.toLinearMap.comp (piLpEquivPi n).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ (piLpEquivPi n).symm_apply_apply v
    simp only [hcomp, Projectivization.map_id, id_eq]
  right_inv x := by
    change (Projectivization.map (piLpEquivPi n).toLinearMap (piLpEquivPi n).injective ∘
      Projectivization.map (piLpEquivPi n).symm.toLinearMap (piLpEquivPi n).symm.injective) x = x
    rw [← Projectivization.map_comp]
    have hcomp : (piLpEquivPi n).toLinearMap.comp (piLpEquivPi n).symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ (piLpEquivPi n).apply_symm_apply v
    simp only [hcomp, Projectivization.map_id, id_eq]
  continuous_toFun := Projectivization.continuous_map _ (piLpEquivPi n).continuous
  continuous_invFun := Projectivization.continuous_map _ (piLpEquivPi n).symm.continuous

/-- Pointwise formula for `projectivizationPiLpHomeomorphPi` via `Projectivization.map`. -/
theorem projectivizationPiLpHomeomorphPi_def
    (x : ℙ ℍᵐᵒᵖ (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) :
    projectivizationPiLpHomeomorphPi n x =
      Projectivization.map (WithLp.linearEquiv 2 ℍᵐᵒᵖ (Fin (n + 1) → ℍ)).toLinearMap
        (WithLp.linearEquiv 2 ℍᵐᵒᵖ (Fin (n + 1) → ℍ)).injective x := by rfl

/-- Evaluating `projectivizationPiLpHomeomorphPi n` on the right-line class of `w` applies
`WithLp.ofLp`. -/
@[simp, grind =]
theorem projectivizationPiLpHomeomorphPi_mk
    (w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) (hw : w ≠ 0) :
    projectivizationPiLpHomeomorphPi n (Projectivization.mk ℍᵐᵒᵖ w hw) =
      Projectivization.mk ℍᵐᵒᵖ (WithLp.ofLp w)
        (fun h ↦ hw ((WithLp.ofLp_eq_zero 2).1 h)) := by rfl

/-- Evaluating `(projectivizationPiLpHomeomorphPi n).symm` on the right-line class of `w` applies
`WithLp.toLp 2`. -/
@[simp, grind =]
theorem projectivizationPiLpHomeomorphPi_symm_mk (w : Fin (n + 1) → ℍ) (hw : w ≠ 0) :
    (projectivizationPiLpHomeomorphPi n).symm (Projectivization.mk ℍᵐᵒᵖ w hw) =
      Projectivization.mk ℍᵐᵒᵖ (WithLp.toLp 2 w)
        (fun h ↦ hw ((WithLp.toLp_eq_zero 2).1 h)) := by rfl

/-- Explicit homeomorphism identifying `QuaternionicProjectiveSpace n` with the right-line
projectivization `ℙ ℍᵐᵒᵖ (Fin (n + 1) → ℍ)` of the product coordinate space, obtained by composing
`homeomorphProjectivizationPiLp` with `projectivizationPiLpHomeomorphPi`. -/
def homeomorphProjectivizationPi :
    QuaternionicProjectiveSpace n ≃ₜ ℙ ℍᵐᵒᵖ (Fin (n + 1) → ℍ) :=
  (homeomorphProjectivizationPiLp n).trans (projectivizationPiLpHomeomorphPi n)

/-- Unfolding formula for `homeomorphProjectivizationPi`. -/
theorem homeomorphProjectivizationPi_def :
    homeomorphProjectivizationPi n =
      (homeomorphProjectivizationPiLp n).trans (projectivizationPiLpHomeomorphPi n) := by rfl

/-- Evaluating `homeomorphProjectivizationPi n` on `[v]` yields the right-line class of
`WithLp.ofLp v`. -/
@[simp, grind =]
theorem homeomorphProjectivizationPi_mk (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    homeomorphProjectivizationPi n (mk n v) =
      Projectivization.mk ℍᵐᵒᵖ (WithLp.ofLp (v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ))
        (fun h ↦ ne_zero_of_mem_unit_sphere v ((WithLp.ofLp_eq_zero 2).1 h)) := by
  rw [homeomorphProjectivizationPi_def, Homeomorph.trans_apply,
    homeomorphProjectivizationPiLp_mk, projectivizationPiLpHomeomorphPi_mk]

/-- Evaluating `(homeomorphProjectivizationPi n).symm` on the right-line class of `w ≠ 0`
normalizes `WithLp.toLp 2 w` onto the unit sphere and projects via `mk n`. -/
@[simp, grind =]
theorem homeomorphProjectivizationPi_symm_mk (w : Fin (n + 1) → ℍ) (hw : w ≠ 0) :
    (homeomorphProjectivizationPi n).symm (Projectivization.mk ℍᵐᵒᵖ w hw) =
      mk n ⟨NormedSpace.normalize (WithLp.toLp 2 w),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize
          (fun h ↦ hw ((WithLp.toLp_eq_zero 2).1 h)))⟩ := by
  rw [homeomorphProjectivizationPi_def, Homeomorph.symm_trans_apply,
    projectivizationPiLpHomeomorphPi_symm_mk, homeomorphProjectivizationPiLp_symm_mk]

/-- Quaternionic projective space `HPⁿ` is second-countable, as the image of the second-countable
unit sphere `S⁴ⁿ⁺³` under the open quotient map `mk n`. -/
instance instSecondCountableTopology : SecondCountableTopology (QuaternionicProjectiveSpace n) :=
  (isOpenQuotientMap_mk n).secondCountableTopology

/-- Quaternionic projective space `HPⁿ` is metrizable by Urysohn's metrization theorem, being
compact Hausdorff (hence $T_3$) and second-countable. -/
instance instMetrizableSpace : TopologicalSpace.MetrizableSpace (QuaternionicProjectiveSpace n) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable (QuaternionicProjectiveSpace n)

end ProjectivizationHomeomorph

end QuaternionicProjectiveSpace

section ProjectivizationTopology

/-- The right-line projectivization `ℙ ℍᵐᵒᵖ (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)` is compact,
transferred along `QuaternionicProjectiveSpace.homeomorphProjectivizationPiLp`. -/
instance instCompactSpaceProjectivizationPiLpQuaternion (n : ℕ) :
    CompactSpace (ℙ ℍᵐᵒᵖ (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) :=
  (QuaternionicProjectiveSpace.homeomorphProjectivizationPiLp n).compactSpace

/-- The right-line projectivization `ℙ ℍᵐᵒᵖ (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)` is Hausdorff,
transferred along `QuaternionicProjectiveSpace.homeomorphProjectivizationPiLp`. -/
instance instT2SpaceProjectivizationPiLpQuaternion (n : ℕ) :
    T2Space (ℙ ℍᵐᵒᵖ (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) :=
  (QuaternionicProjectiveSpace.homeomorphProjectivizationPiLp n).t2Space

/-- The right-line projectivization `ℙ ℍᵐᵒᵖ (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)` is metrizable. -/
instance instMetrizableSpaceProjectivizationPiLpQuaternion (n : ℕ) :
    TopologicalSpace.MetrizableSpace (ℙ ℍᵐᵒᵖ (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) :=
  (QuaternionicProjectiveSpace.homeomorphProjectivizationPiLp n).symm.isEmbedding.metrizableSpace

/-- The right-line projectivization `ℙ ℍᵐᵒᵖ (Fin (n + 1) → ℍ)` is compact, transferred along
`QuaternionicProjectiveSpace.homeomorphProjectivizationPi`. -/
instance instCompactSpaceProjectivizationPiQuaternion (n : ℕ) :
    CompactSpace (ℙ ℍᵐᵒᵖ (Fin (n + 1) → ℍ)) :=
  (QuaternionicProjectiveSpace.homeomorphProjectivizationPi n).compactSpace

/-- The right-line projectivization `ℙ ℍᵐᵒᵖ (Fin (n + 1) → ℍ)` is Hausdorff, transferred along
`QuaternionicProjectiveSpace.homeomorphProjectivizationPi`. -/
instance instT2SpaceProjectivizationPiQuaternion (n : ℕ) :
    T2Space (ℙ ℍᵐᵒᵖ (Fin (n + 1) → ℍ)) :=
  (QuaternionicProjectiveSpace.homeomorphProjectivizationPi n).t2Space

/-- The right-line projectivization `ℙ ℍᵐᵒᵖ (Fin (n + 1) → ℍ)` is metrizable. -/
instance instMetrizableSpaceProjectivizationPiQuaternion (n : ℕ) :
    TopologicalSpace.MetrizableSpace (ℙ ℍᵐᵒᵖ (Fin (n + 1) → ℍ)) :=
  (QuaternionicProjectiveSpace.homeomorphProjectivizationPi n).symm.isEmbedding.metrizableSpace

end ProjectivizationTopology

namespace QuaternionicProjectiveSpace

section Cardinality

/-- `HP⁰` has a unique point, with default `[e₀]`. -/
instance instUniqueZero : Unique (QuaternionicProjectiveSpace 0) where
  default := mk 0 ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩
  uniq _ := Subsingleton.elim _ _

private lemma infinite_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Infinite (QuaternionicProjectiveSpace n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
  refine Infinite.of_injective
    (fun t : ℝ ↦ affineParam (0 : Fin (m + 2)) (Pi.single 0 (t : ℍ))) fun t₁ t₂ ht ↦ ?_
  have hrat := congrArg (fun p ↦ (ratio (0 : Fin (m + 2))
    ((0 : Fin (m + 2)).succAbove 0) p).re) ht
  simpa only [ratio_affineParam, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
    inv_one, mul_one, Pi.single_eq_same, Quaternion.re_coe] using hrat

/-- For every nonzero dimension `n`, `QuaternionicProjectiveSpace n` is infinite. -/
instance instInfinite (n : ℕ) [NeZero n] : Infinite (QuaternionicProjectiveSpace n) :=
  infinite_of_one_le (Nat.one_le_iff_ne_zero.2 (NeZero.ne n))

/-- For every nonzero dimension `n`, `QuaternionicProjectiveSpace n` has at least two distinct
points. -/
instance instNontrivial (n : ℕ) [NeZero n] : Nontrivial (QuaternionicProjectiveSpace n) :=
  inferInstance

/-- Sharp characterization: `QuaternionicProjectiveSpace n` is a subsingleton if and only if
`n = 0`. -/
@[simp, grind =]
theorem subsingleton_iff {n : ℕ} : Subsingleton (QuaternionicProjectiveSpace n) ↔ n = 0 := by
  refine ⟨fun hsub ↦ ?_, ?_⟩
  · by_contra hn
    have : NeZero n := ⟨hn⟩
    exact false_of_nontrivial_of_subsingleton (QuaternionicProjectiveSpace n)
  · rintro rfl
    exact instSubsingletonZero

/-- Sharp characterization: `QuaternionicProjectiveSpace n` is nontrivial if and only if
`1 ≤ n`. -/
@[simp, grind =]
theorem nontrivial_iff {n : ℕ} : Nontrivial (QuaternionicProjectiveSpace n) ↔ 1 ≤ n := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff, Nat.one_le_iff_ne_zero]

/-- Sharp characterization: `QuaternionicProjectiveSpace n` is infinite if and only if `1 ≤ n`. -/
@[simp, grind =]
theorem infinite_iff {n : ℕ} : Infinite (QuaternionicProjectiveSpace n) ↔ 1 ≤ n := by
  refine ⟨fun hinf ↦ ?_, infinite_of_one_le⟩
  by_contra hn
  obtain rfl : n = 0 := by omega
  exact not_finite (QuaternionicProjectiveSpace 0)

/-- Sharp characterization: `QuaternionicProjectiveSpace n` is finite if and only if `n = 0`. -/
@[simp, grind =]
theorem finite_iff {n : ℕ} : Finite (QuaternionicProjectiveSpace n) ↔ n = 0 := by
  rw [← not_infinite_iff_finite, infinite_iff]
  omega

end Cardinality

/-! ### 2. Coordinate flag embeddings and hyperplane inclusion -/

section FlagEmbeddings

/-- The zero-extension $\mathbb{H}^{\mathrm{op}}$-linear isometry
$E_{m, n} : \ell^2(\{0,\dots,m\}, \mathbb{H}) \to \ell^2(\{0,\dots,n\}, \mathbb{H})$ for $m \le n$,
copying coordinates $0 \le j \le m$ and padding coordinates $m < j \le n$ by $0$. -/
def flagLinearIsometry {m n : ℕ} (h : m ≤ n) :
    (PiLp 2 fun _ : Fin (m + 1) ↦ ℍ) →ₗᵢ[ℍᵐᵒᵖ] (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :=
  LinearIsometry.piLpExtendByZero 2 ℍᵐᵒᵖ ℍ (Fin.castLEEmb (Nat.add_le_add_right h 1))

/-- Pointwise coordinate formula for `flagLinearIsometry`. -/
theorem flagLinearIsometry_def {m n : ℕ} (h : m ≤ n) (x : PiLp 2 fun _ : Fin (m + 1) ↦ ℍ) :
    flagLinearIsometry h x = WithLp.toLp 2 fun j : Fin (n + 1) ↦
      if hj : (j : ℕ) < m + 1 then x ⟨j, hj⟩ else 0 :=
  PiLp.ext fun j ↦ LinearIsometry.piLpExtendByZero_castLEEmb_apply _ x j

/-- At indices `j < m + 1`, `flagLinearIsometry h x` agrees with `x`. -/
@[simp, grind =]
theorem flagLinearIsometry_apply_of_lt {m n : ℕ} (h : m ≤ n)
    (x : PiLp 2 fun _ : Fin (m + 1) ↦ ℍ) {j : Fin (n + 1)} (hj : (j : ℕ) < m + 1) :
    flagLinearIsometry h x j = x ⟨j, hj⟩ := by
  rw [flagLinearIsometry_def, WithLp.ofLp_toLp, dite_eq_left hj]

/-- At indices `j > m`, `flagLinearIsometry h x` vanishes. -/
@[simp, grind =]
theorem flagLinearIsometry_apply_of_gt {m n : ℕ} (h : m ≤ n)
    (x : PiLp 2 fun _ : Fin (m + 1) ↦ ℍ) {j : Fin (n + 1)} (hj : m < (j : ℕ)) :
    flagLinearIsometry h x j = 0 := by
  rw [flagLinearIsometry_def, WithLp.ofLp_toLp, dite_eq_right (by omega)]

/-- Evaluating `flagLinearIsometry h x` at `Fin.castLE _ i` recovers `x i`. -/
@[simp, grind =]
theorem flagLinearIsometry_apply_castLE {m n : ℕ} (h : m ≤ n)
    (x : PiLp 2 fun _ : Fin (m + 1) ↦ ℍ) (i : Fin (m + 1)) :
    flagLinearIsometry h x (Fin.castLE (Nat.add_le_add_right h 1) i) = x i :=
  flagLinearIsometry_apply_of_lt h x i.is_lt

/-- Right $\mathbb{H}$-equivariance of `flagLinearIsometry`. -/
@[grind =]
theorem flagLinearIsometry_op_smul {m n : ℕ} (h : m ≤ n) (q : ℍ)
    (x : PiLp 2 fun _ : Fin (m + 1) ↦ ℍ) :
    flagLinearIsometry h (x <• q) = flagLinearIsometry h x <• q :=
  (flagLinearIsometry h).map_smul (op q) x

/-- Identity law for zero-extension isometries: `flagLinearIsometry (le_refl n)` is the identity. -/
@[simp, grind =]
theorem flagLinearIsometry_refl (n : ℕ) :
    flagLinearIsometry (le_refl n) = LinearIsometry.id :=
  LinearIsometry.ext fun x ↦ PiLp.ext fun j ↦ flagLinearIsometry_apply_of_lt (le_refl n) x j.is_lt

/-- Functorial composition law $E_{k, n} \circ E_{m, k} = E_{m, n}$ for $m \le k \le n$. -/
theorem flagLinearIsometry_comp {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    (flagLinearIsometry hkn).comp (flagLinearIsometry hmk) =
      flagLinearIsometry (hmk.trans hkn) := by
  refine LinearIsometry.ext fun x ↦ PiLp.ext fun j ↦ ?_
  change flagLinearIsometry hkn (flagLinearIsometry hmk x) j =
    flagLinearIsometry (hmk.trans hkn) x j
  by_cases hj : (j : ℕ) < m + 1
  · have hjk : (j : ℕ) < k + 1 := by omega
    rw [flagLinearIsometry_apply_of_lt hkn _ hjk,
      flagLinearIsometry_apply_of_lt hmk x hj,
      flagLinearIsometry_apply_of_lt (hmk.trans hkn) x hj]
  · by_cases hjk : (j : ℕ) < k + 1
    · rw [flagLinearIsometry_apply_of_lt hkn _ hjk,
        flagLinearIsometry_apply_of_gt hmk x (by simp; omega),
        flagLinearIsometry_apply_of_gt (hmk.trans hkn) x (by omega)]
    · rw [flagLinearIsometry_apply_of_gt hkn _ (by omega),
        flagLinearIsometry_apply_of_gt (hmk.trans hkn) x (by omega)]

private lemma unitSphereMap_flagLinearIsometry_op_smul {m n : ℕ} (h : m ≤ n)
    (q : sphere (0 : ℍ) 1) (v : sphere (0 : PiLp 2 fun _ : Fin (m + 1) ↦ ℍ) 1) :
    (flagLinearIsometry h).unitSphereMap (v <• q) =
      (flagLinearIsometry h).unitSphereMap v <• q := by
  apply Subtype.ext
  rw [LinearIsometry.coe_unitSphereMap_apply, Sphere.coe_op_sphere_smul,
    Sphere.coe_op_sphere_smul, LinearIsometry.coe_unitSphereMap_apply, unop_op]
  exact flagLinearIsometry_op_smul h (q : ℍ) v.1

/-- The **coordinate flag inclusion** $\iota_{m, n} : \mathbb{HP}^m \to \mathbb{HP}^n$ for
$m \le n$, descending the zero-extension linear isometry `flagLinearIsometry h` on unit spheres to
quaternionic projective spaces. -/
def flagMap {m n : ℕ} (h : m ≤ n) :
    QuaternionicProjectiveSpace m → QuaternionicProjectiveSpace n :=
  QuaternionicProjectiveSpace.lift m
    (fun v ↦ mk n ((flagLinearIsometry h).unitSphereMap v))
    fun q v ↦ by rw [unitSphereMap_flagLinearIsometry_op_smul, mk_op_smul]

/-- Unfolding formula for `flagMap` via `QuaternionicProjectiveSpace.lift`. -/
theorem flagMap_def {m n : ℕ} (h : m ≤ n) (p : QuaternionicProjectiveSpace m) :
    flagMap h p =
      QuaternionicProjectiveSpace.lift m
        (fun v ↦ mk n ((flagLinearIsometry h).unitSphereMap v))
        (fun q v ↦ by rw [unitSphereMap_flagLinearIsometry_op_smul, mk_op_smul]) p := by rfl

/-- On a unit representative `v`, `flagMap h (mk m v)` applies
`(flagLinearIsometry h).unitSphereMap` and projects via `mk n`. -/
@[simp, grind =]
theorem flagMap_mk {m n : ℕ} (h : m ≤ n)
    (v : sphere (0 : PiLp 2 fun _ : Fin (m + 1) ↦ ℍ) 1) :
    flagMap h (mk m v) = mk n ((flagLinearIsometry h).unitSphereMap v) :=
  QuaternionicProjectiveSpace.lift_mk m _ _ v

/-- The coordinate flag inclusion $\iota_{m, n} : \mathbb{HP}^m \to \mathbb{HP}^n$ is continuous. -/
@[fun_prop]
theorem continuous_flagMap {m n : ℕ} (h : m ≤ n) : Continuous (flagMap h) := by
  refine (isOpenQuotientMap_mk m).isQuotientMap.continuous_iff.2 ?_
  simpa only [Function.comp_def, flagMap_mk] using
    (continuous_mk n).comp (flagLinearIsometry h).continuous_unitSphereMap

/-- The coordinate flag inclusion $\iota_{m, n} : \mathbb{HP}^m \to \mathbb{HP}^n$ is injective. -/
theorem flagMap_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (flagMap h) := by
  intro p₁ p₂ hp
  induction p₁ using QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction p₂ using QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [flagMap_mk, flagMap_mk, mk_eq_mk_iff] at hp
  obtain ⟨q, hq⟩ := hp
  refine (mk_eq_mk_iff m u v).2 ⟨q, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
  have hi := congrArg (fun w : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦
    w.1 (Fin.castLE (Nat.add_le_add_right h 1) i)) hq
  simpa only [Sphere.coe_op_sphere_smul, PiLp.smul_apply, LinearIsometry.coe_unitSphereMap_apply,
    flagLinearIsometry_apply_castLE] using hi

/-- The coordinate flag inclusion $\iota_{m, n} : \mathbb{HP}^m \to \mathbb{HP}^n$ is a closed
topological embedding. -/
theorem isClosedEmbedding_flagMap {m n : ℕ} (h : m ≤ n) : IsClosedEmbedding (flagMap h) :=
  (continuous_flagMap h).isClosedEmbedding (flagMap_injective h)

/-- Identity law for coordinate flag inclusions: $\iota_{n, n} = \mathrm{id}_{\mathbb{HP}^n}$. -/
@[simp, grind =]
theorem flagMap_refl (n : ℕ) : flagMap (le_refl n) = id := by
  funext p
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h v =>
    rw [flagMap_mk, id_eq]
    exact congrArg (mk n) (Subtype.ext (by simp))

/-- Functorial composition law for coordinate flag inclusions:
$\iota_{k, n} \circ \iota_{m, k} = \iota_{m, n}$ whenever $m \le k \le n$. -/
@[simp, grind =]
theorem flagMap_comp {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    flagMap hkn ∘ flagMap hmk = flagMap (hmk.trans hkn) := by
  funext p
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h v =>
    rw [Function.comp_apply, flagMap_mk, flagMap_mk, flagMap_mk]
    refine congrArg (mk n) (Subtype.ext ?_)
    rw [LinearIsometry.coe_unitSphereMap_apply, LinearIsometry.coe_unitSphereMap_apply,
      LinearIsometry.coe_unitSphereMap_apply]
    exact DFunLike.congr_fun (flagLinearIsometry_comp hmk hkn) v.1

/-- Pointwise composition law for coordinate flag inclusions:
`flagMap hkn (flagMap hmk p) = flagMap (hmk.trans hkn) p`. -/
@[simp, grind =]
theorem flagMap_apply_flagMap {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n)
    (p : QuaternionicProjectiveSpace m) :
    flagMap hkn (flagMap hmk p) = flagMap (hmk.trans hkn) p :=
  congrFun (flagMap_comp hmk hkn) p

/-- The **standard coordinate hyperplane inclusion**
$\iota_n := \iota_{n, n+1} : \mathbb{HP}^n \to \mathbb{HP}^{n+1}$. -/
def hyperplaneInclusion (n : ℕ) :
    QuaternionicProjectiveSpace n → QuaternionicProjectiveSpace (n + 1) :=
  flagMap (Nat.le_succ n)

/-- Unfolding formula for `hyperplaneInclusion` as `flagMap (Nat.le_succ n)`. -/
theorem hyperplaneInclusion_def (n : ℕ) :
    hyperplaneInclusion n = flagMap (Nat.le_succ n) := by rfl

/-- On a unit representative `v`, `hyperplaneInclusion n (mk n v)` pads `v` with a zero last
coordinate and projects to `HPⁿ⁺¹`. -/
@[simp, grind =]
theorem hyperplaneInclusion_mk (n : ℕ)
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    hyperplaneInclusion n (mk n v) =
      mk (n + 1) ((flagLinearIsometry (Nat.le_succ n)).unitSphereMap v) :=
  flagMap_mk (Nat.le_succ n) v

/-- The standard hyperplane inclusion $\iota_n : \mathbb{HP}^n \to \mathbb{HP}^{n+1}$ is
continuous. -/
@[fun_prop]
theorem continuous_hyperplaneInclusion (n : ℕ) : Continuous (hyperplaneInclusion n) :=
  continuous_flagMap (Nat.le_succ n)

/-- The standard hyperplane inclusion $\iota_n : \mathbb{HP}^n \to \mathbb{HP}^{n+1}$ is
injective. -/
theorem hyperplaneInclusion_injective (n : ℕ) : Function.Injective (hyperplaneInclusion n) :=
  flagMap_injective (Nat.le_succ n)

/-- The standard hyperplane inclusion $\iota_n : \mathbb{HP}^n \to \mathbb{HP}^{n+1}$ is a closed
topological embedding. -/
theorem isClosedEmbedding_hyperplaneInclusion (n : ℕ) :
    IsClosedEmbedding (hyperplaneInclusion n) :=
  isClosedEmbedding_flagMap (Nat.le_succ n)

/-- **Affine-complement identity**: the image of the hyperplane inclusion
$\iota_n : \mathbb{HP}^n \to \mathbb{HP}^{n+1}$ is the exact complement of the last standard affine
open $U_{n+1} = \{[w] \in \mathbb{HP}^{n+1} \mid w_{n+1} \neq 0\}$. -/
theorem range_hyperplaneInclusion (n : ℕ) :
    Set.range (hyperplaneInclusion n) = (affineOpen (Fin.last (n + 1)))ᶜ := by
  ext p
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h w =>
    rw [mem_compl_iff, mk_mem_affineOpen_iff, Classical.not_not]
    constructor
    · rintro ⟨q, hq⟩
      induction q using QuaternionicProjectiveSpace.inductionOn with
      | h v =>
        rw [hyperplaneInclusion_mk, eq_comm, mk_eq_mk_iff] at hq
        obtain ⟨u, rfl⟩ := hq
        have hlast : flagLinearIsometry (Nat.le_succ n) v.1 (Fin.last (n + 1)) = 0 :=
          flagLinearIsometry_apply_of_gt (Nat.le_succ n) v.1
            (by rw [Fin.val_last]; exact Nat.lt_succ_self n)
        rw [Sphere.coe_op_sphere_smul, PiLp.smul_apply, LinearIsometry.coe_unitSphereMap_apply,
          hlast, smul_zero]
    · intro hw
      let v0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ :=
        WithLp.toLp 2 fun i : Fin (n + 1) ↦ w.1 i.castSucc
      have hv_norm : ‖v0‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        have hsq := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin (n + 2) ↦ ℍ) w.1).symm
        rw [Fin.sum_univ_castSucc, hw, norm_zero, sq, mul_zero, add_zero,
          mem_sphere_zero_iff_norm.1 w.2] at hsq
        rw [PiLp.norm_sq_eq_of_L2]
        simpa [v0] using hsq
      let v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 :=
        ⟨v0, mem_sphere_zero_iff_norm.2 hv_norm⟩
      refine ⟨mk n v, ?_⟩
      rw [hyperplaneInclusion_mk]
      refine congrArg (mk (n + 1)) (Subtype.ext (PiLp.ext fun j ↦ ?_))
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [LinearIsometry.coe_unitSphereMap_apply,
          flagLinearIsometry_apply_of_gt (Nat.le_succ n) v.1
            (by rw [Fin.val_last]; exact Nat.lt_succ_self n), hw]
      · rw [LinearIsometry.coe_unitSphereMap_apply,
          flagLinearIsometry_apply_of_lt (Nat.le_succ n) v.1 i.is_lt]
        rfl

/-- The hyperplane at infinity $\iota_n(\mathbb{HP}^n)$ and the last standard affine chart domain
$U_{n+1}$ are disjoint in $\mathbb{HP}^{n+1}$. -/
theorem disjoint_range_hyperplaneInclusion_affineOpen (n : ℕ) :
    Disjoint (Set.range (hyperplaneInclusion n)) (affineOpen (Fin.last (n + 1))) :=
  range_hyperplaneInclusion n ▸ disjoint_compl_left

/-- Disjoint decomposition $\mathbb{HP}^{n+1} = \iota_n(\mathbb{HP}^n) \cup U_{n+1}$ of
quaternionic projective $(n + 1)$-space into a closed hyperplane $\mathbb{HP}^n$ at infinity and an
open affine chart $U_{n+1} \cong \mathbb{H}^{n+1}$. -/
theorem range_hyperplaneInclusion_union_affineOpen (n : ℕ) :
    Set.range (hyperplaneInclusion n) ∪ affineOpen (Fin.last (n + 1)) = Set.univ :=
  range_hyperplaneInclusion n ▸ compl_union_self _

end FlagEmbeddings

/-! ### 3. Section obstruction and essentiality of quaternionic Hopf projections -/

section HopfObstruction

/-- For $n \neq 0$, the quaternionic Hopf projection $p_n : S^{4n+3} \to \mathbb{HP}^n$ admits no
continuous homotopy right inverse. -/
theorem not_exists_homotopic_mk_comp_id (n : ℕ) [NeZero n] :
    ¬ ∃ s : C(QuaternionicProjectiveSpace n, sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1),
      ContinuousMap.Homotopic
        ((⟨mk n, continuous_mk n⟩ :
          C(sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1,
            QuaternionicProjectiveSpace n)).comp s)
        (ContinuousMap.id (QuaternionicProjectiveSpace n)) := by
  rintro ⟨s, ⟨H⟩⟩
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  let v₀ : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 :=
    ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩
  let x₀ : QuaternionicProjectiveSpace n := mk n v₀
  have hbij := HomotopyGroup.map_comp_map_bijective_of_homotopy_id
    (N := Option (Fin 3)) H x₀
  have hinj : Function.Injective
      (HomotopyGroup.map (N := Option (Fin 3)) s (rfl : s x₀ = s x₀)) :=
    hbij.injective.of_comp
  have : Subsingleton (HomotopyGroup (Option (Fin 3))
      (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) (s x₀)) :=
    subsingleton_homotopyGroup_sphere_piLp_quaternion (by simp; omega) (s x₀)
  have : Subsingleton (HomotopyGroup (Option (Fin 3))
      (QuaternionicProjectiveSpace n) x₀) := hinj.subsingleton
  have : Nontrivial (π_ 3 (sphere (0 : ℍ) 1) 1) :=
    (Additive.ofMul.trans (homotopyGroupSphereAddEquiv (n := 1)
      Quaternion.orthonormalBasisOneIJK 1).toEquiv).nontrivial
  have : Nontrivial (HomotopyGroup (Option (Fin 3))
      (QuaternionicProjectiveSpace n) x₀) :=
    (hopfBoundaryMulEquiv v₀ (N := Fin 3) (by simp; omega)).toEquiv.nontrivial
  exact false_of_nontrivial_of_subsingleton (HomotopyGroup (Option (Fin 3))
    (QuaternionicProjectiveSpace n) x₀)

/-- For $n \neq 0$, the quaternionic Hopf projection $p_n : S^{4n+3} \to \mathbb{HP}^n$ admits no
continuous global section. -/
theorem not_exists_section_mk (n : ℕ) [NeZero n] :
    ¬ ∃ s : C(QuaternionicProjectiveSpace n, sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1),
      ∀ p, mk n (s p) = p := by
  rintro ⟨s, hs⟩
  refine not_exists_homotopic_mk_comp_id n ⟨s, ?_⟩
  have hcomp : ((⟨mk n, continuous_mk n⟩ :
      C(sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1,
        QuaternionicProjectiveSpace n)).comp s) = ContinuousMap.id _ :=
    ContinuousMap.ext hs
  rw [hcomp]

/-- **Section obstruction for quaternionic Hopf projections (`TFAE`)**: for every $n \in
\mathbb{N}$, the following three conditions are equivalent:
1. `mk n` admits a continuous global section $s : \mathbb{HP}^n \to S^{4n+3}$ with
   `mk n (s p) = p` for all $p$;
2. `mk n` admits a continuous homotopy right inverse $s : \mathbb{HP}^n \to S^{4n+3}$ such that
   `mk n ∘ s` is freely homotopic to $\mathrm{id}_{\mathbb{HP}^n}$;
3. $n = 0$. -/
theorem exists_section_mk_tfae (n : ℕ) :
    [∃ s : C(QuaternionicProjectiveSpace n, sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1),
        ∀ p, mk n (s p) = p,
      ∃ s : C(QuaternionicProjectiveSpace n, sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1),
        ContinuousMap.Homotopic
          ((⟨mk n, continuous_mk n⟩ :
            C(sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1,
              QuaternionicProjectiveSpace n)).comp s)
          (ContinuousMap.id (QuaternionicProjectiveSpace n)),
      n = 0].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have hcomp : ((⟨mk n, continuous_mk n⟩ :
        C(sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1,
          QuaternionicProjectiveSpace n)).comp s) = ContinuousMap.id _ :=
      ContinuousMap.ext hs
    rw [hcomp]
  tfae_have 2 → 3 := fun h ↦ by
    by_contra hn
    have : NeZero n := ⟨hn⟩
    exact not_exists_homotopic_mk_comp_id n h
  tfae_have 3 → 1 := by
    rintro rfl
    let e₀ : sphere (0 : PiLp 2 fun _ : Fin 1 ↦ ℍ) 1 := ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩
    exact ⟨ContinuousMap.const _ e₀, fun p ↦ Subsingleton.elim _ _⟩
  tfae_finish

/-- Sharp characterization: `mk n` admits a continuous global section if and only if $n = 0$. -/
@[simp]
theorem exists_section_mk_iff (n : ℕ) :
    (∃ s : C(QuaternionicProjectiveSpace n, sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1),
      ∀ p, mk n (s p) = p) ↔ n = 0 :=
  (exists_section_mk_tfae n).out 1 3

/-- Sharp characterization: `mk n` admits a continuous homotopy right inverse if and only if
$n = 0$. -/
@[simp]
theorem exists_homotopic_mk_comp_id_iff (n : ℕ) :
    (∃ s : C(QuaternionicProjectiveSpace n, sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1),
      ContinuousMap.Homotopic
        ((⟨mk n, continuous_mk n⟩ :
          C(sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1,
            QuaternionicProjectiveSpace n)).comp s)
        (ContinuousMap.id (QuaternionicProjectiveSpace n))) ↔ n = 0 :=
  (exists_section_mk_tfae n).out 2 3

/-- `mk n` admits a continuous global section if and only if it admits a continuous homotopy right
inverse. -/
theorem exists_section_mk_iff_exists_homotopic_mk_comp_id (n : ℕ) :
    (∃ s : C(QuaternionicProjectiveSpace n, sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1),
      ∀ p, mk n (s p) = p) ↔
    (∃ s : C(QuaternionicProjectiveSpace n, sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1),
      ContinuousMap.Homotopic
        ((⟨mk n, continuous_mk n⟩ :
          C(sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1,
            QuaternionicProjectiveSpace n)).comp s)
        (ContinuousMap.id (QuaternionicProjectiveSpace n))) :=
  (exists_section_mk_tfae n).out 1 2

/-- For every $n \ge 1$, the quaternionic Hopf projection $p_n : S^{4n+3} \to \mathbb{HP}^n$ is
essential (not null-homotopic). -/
theorem not_nullhomotopic_mk (n : ℕ) [NeZero n] :
    ¬ (⟨mk n, continuous_mk n⟩ :
      C(sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1,
        QuaternionicProjectiveSpace n)).Nullhomotopic := by
  intro hnull
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  let v₀ : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 :=
    ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩
  let orb : C(sphere (0 : ℍ) 1, sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :=
    ⟨fun q ↦ op q • v₀, continuous_op.smul continuous_const⟩
  have hsurj : Function.Surjective
      (HomotopyGroup.map (N := Fin (4 * n + 3)) (x := (1 : sphere (0 : ℍ) 1)) orb
        (one_smul _ v₀)) := fun d ↦ by
    refine (mem_range_homotopyGroupMap_op_smul_iff v₀ (N := Fin (4 * n + 3)) (d := d)).2 ?_
    rw [HomotopyGroup.mk_const_eq_one]
    exact HomotopyGroup.map_eq_one_of_nullhomotopic hnull rfl d
  have hconn : ∀ k < 4 * n + 1 + 2, Subsingleton (HomotopyGroup (Fin k)
      (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) v₀) :=
    fun k hk ↦ subsingleton_homotopyGroup_sphere_piLp_quaternion (by simp; omega) v₀
  let hEquiv := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv (n := 4 * n + 1) hconn
  have hzeroS3 : IsZero (((singularChains ℤ).obj (TopCat.of (sphere (0 : ℍ) 1))).homology
      (4 * n + 3)) := by
    have hz := isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ)
      (E := ℍ) (n := 3) (k := 4 * n + 3) Quaternion.finrank_eq_four (by omega)
    exact hz.of_iso (((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (4 * n + 2)).app
      (TopCat.of (sphere (0 : ℍ) 1)))).symm
  have : Subsingleton (((singularChains ℤ).obj
      (TopCat.of (sphere (0 : ℍ) 1))).homology (4 * n + 3)) :=
    ModuleCat.subsingleton_of_isZero hzeroS3
  have hAllZero : ∀ a : Additive (HomotopyGroup (Fin (4 * n + 3))
      (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) v₀), hEquiv a = 0 := fun a ↦ by
    obtain ⟨c, hc⟩ := hsurj a.toMul
    have hnat := HomotopyGroup.singularCubicalHomologyIso_inv_cubicalHurewiczHom_naturality ℤ
      (n := 4 * n + 2) orb (one_smul _ v₀) (Additive.ofMul c)
    rw [toMul_ofMul, hc] at hnat
    have heq : hEquiv a =
        HomologicalComplex.homologyMap ((singularChains ℤ).map (TopCat.ofHom orb)) (4 * n + 3)
          ((singularCubicalHomologyIso ℤ (TopCat.of (sphere (0 : ℍ) 1)) (4 * n + 3)).inv
            (HomotopyGroup.cubicalHurewiczHom ℤ (4 * n + 2) (Additive.ofMul c))) := by
      rw [HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv_apply]
      exact hnat.symm
    rw [heq, Subsingleton.elim
      ((singularCubicalHomologyIso ℤ (TopCat.of (sphere (0 : ℍ) 1)) (4 * n + 3)).inv _) 0,
      map_zero]
  have : Nontrivial (HomotopyGroup (Fin (4 * n + 3))
      (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) v₀) :=
    nontrivial_homotopyGroup_sphere (n := 4 * n + 1)
      (by rw [finrank_piLp_quaternion, Fintype.card_fin]; omega) v₀
  have : Nontrivial (Additive (HomotopyGroup (Fin (4 * n + 3))
      (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) v₀)) :=
    Additive.ofMul.nontrivial
  obtain ⟨a, ha⟩ := exists_ne (0 : Additive (HomotopyGroup (Fin (4 * n + 3))
      (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) v₀))
  exact ha (hEquiv.injective ((hAllZero a).trans hEquiv.map_zero.symm))

/-- Sharp characterization: the quaternionic Hopf projection $p_n : S^{4n+3} \to \mathbb{HP}^n$ is
null-homotopic if and only if $n = 0$. -/
@[simp, grind =]
theorem nullhomotopic_mk_iff (n : ℕ) :
    (⟨mk n, continuous_mk n⟩ :
      C(sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1,
        QuaternionicProjectiveSpace n)).Nullhomotopic ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hn
    have : NeZero n := ⟨hn⟩
    exact not_nullhomotopic_mk n h
  · rintro rfl
    let p₀ : QuaternionicProjectiveSpace 0 := default
    have hconst : (⟨mk 0, continuous_mk 0⟩ :
        C(sphere (0 : PiLp 2 fun _ : Fin 1 ↦ ℍ) 1, QuaternionicProjectiveSpace 0)) =
        ContinuousMap.const _ p₀ :=
      ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]
    exact ContinuousMap.nullhomotopic_of_constant p₀

end HopfObstruction

end QuaternionicProjectiveSpace

section QuaternionicHopfMapEssentiality

/-- The quadratic quaternionic Hopf map $\eta_{\mathbb{H}} : S^7 \to S^4$ is essential (not
null-homotopic). -/
theorem not_nullhomotopic_quaternionicHopfMap : ¬ quaternionicHopfMap.Nullhomotopic := by
  intro h
  have hfac : (⟨QuaternionicProjectiveSpace.hopfHomeomorphSphere4.symm,
      QuaternionicProjectiveSpace.hopfHomeomorphSphere4.symm.continuous⟩ : C(_, _)).comp
      quaternionicHopfMap =
      ⟨QuaternionicProjectiveSpace.mk 1, QuaternionicProjectiveSpace.continuous_mk 1⟩ :=
    ContinuousMap.ext fun v ↦ by
      simp [← QuaternionicProjectiveSpace.hopfHomeomorphSphere4_mk]
  have hmk := h.comp_right ⟨QuaternionicProjectiveSpace.hopfHomeomorphSphere4.symm,
    QuaternionicProjectiveSpace.hopfHomeomorphSphere4.symm.continuous⟩
  rw [hfac] at hmk
  exact QuaternionicProjectiveSpace.not_nullhomotopic_mk 1 hmk

/-- The quadratic quaternionic Hopf map $\eta_{\mathbb{H}} : S^7 \to S^4$ induces the zero morphism
on reduced singular homology in every degree $q \in \mathbb{N}$ for every abelian coefficient
category with coproducts and coefficient object $R$. -/
@[simp]
theorem reducedSingularHomologyFunctor_map_quaternionicHopfMap.{u, v}
    {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C) (q : ℕ) :
    (reducedSingularHomologyFunctor R q).map (TopCat.ofHom quaternionicHopfMap) = 0 :=
  reducedSingularHomologyFunctor_map_sphere_eq_zero_of_ne R
    (m := 7) (n := 4)
    (by rw [finrank_piLp_quaternion, Fintype.card_fin])
    (finrank_euclideanSpace_fin (n := 5))
    (by decide) quaternionicHopfMap q

/-- The quadratic quaternionic Hopf map $\eta_{\mathbb{H}} : S^7 \to S^4$ induces the zero linear
map on positive-degree ordinary singular homology over every coefficient ring $k$. -/
@[simp]
theorem singularHomologyMap_quaternionicHopfMap (k : Type) [Ring k] (q : ℕ) :
    quaternionicHopfMap.singularHomologyMap k (q + 1) = 0 :=
  singularHomologyMap_sphere_eq_zero_of_ne (m := 7) (n := 4)
    (by rw [finrank_piLp_quaternion, Fintype.card_fin])
    (finrank_euclideanSpace_fin (n := 5))
    (by decide) quaternionicHopfMap k q

/-- Concrete witness of homological invisibility for the quaternionic Hopf map:
`quaternionicHopfMap` ($S^7 \to S^4$) is essential (`¬ quaternionicHopfMap.Nullhomotopic`), yet its
induced map on positive-degree ordinary singular homology vanishes over every ring and in every
degree. -/
theorem quaternionicHopfMap_not_nullhomotopic_and_singularHomologyMap_eq_zero :
    ¬ quaternionicHopfMap.Nullhomotopic ∧
      ∀ (k : Type) [Ring k] (q : ℕ), quaternionicHopfMap.singularHomologyMap k (q + 1) = 0 :=
  ⟨not_nullhomotopic_quaternionicHopfMap,
    fun k _ q ↦ singularHomologyMap_quaternionicHopfMap k q⟩

end QuaternionicHopfMapEssentiality

end TauCeti

end
