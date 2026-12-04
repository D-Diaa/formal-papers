module

public import PaperLib.Topology.QuaternionicProjectiveSpace.ProjectorMetric.Projector

/-!
# Tautological Quaternionic Line Bundle: Core Definitions and Actions

Using the rank-one Hermitian projector
`TauCeti.QuaternionicProjectiveSpace.hermitianProjector`, every projective point
$p = [v] \in \mathbb{HP}^n$ canonically cuts out its one-dimensional right $\mathbb{H}$-subspace
$v \cdot \mathbb{H} = \{w \in \ell^2(\{0,\dots,n\}, \mathbb{H}) \mid \mathcal{P}(p) w = w\}$
without choosing a unit-sphere representative. This module defines the incidence total space
$E(\gamma_{\mathbb{H}}^n)$, its bundle projection $\pi_\gamma$, closed-embedding zero section
$\sigma_0$, fiberwise right $\mathbb{H}$-action, unit sphere subbundle $S(\gamma_{\mathbb{H}}^n)$
with fiberwise right $S^3$-action, and quaternionic origin blow-down map $\beta_n$.

## Main declarations

- `TauCeti.QuaternionicProjectiveSpace.tautologicalTotalSpace`: the incidence subspace
  $E(\gamma_{\mathbb{H}}^n) = \{(p, w) \mid \mathcal{P}(p) w = w\}$ in
  `QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)`, carrying a continuous
  fiberwise right $\mathbb{H}$-action (`SMul`, `MulAction`, `ContinuousSMul` for `ℍᵐᵒᵖ`).
- `TauCeti.QuaternionicProjectiveSpace.hermitianProjector_mk_mulVec`,
  `TauCeti.QuaternionicProjectiveSpace.mk_mem_tautologicalTotalSpace_iff_eq_smul_quatInner`,
  `TauCeti.QuaternionicProjectiveSpace.mk_mem_tautologicalTotalSpace_iff_exists_smul`, and
  `TauCeti.QuaternionicProjectiveSpace.tfae_mk_mem_tautologicalTotalSpace`: three-way fiber
  characterization identifying projector invariance, orthogonal projection onto `u.1`, and right
  $\mathbb{H}$-line membership.
- `TauCeti.QuaternionicProjectiveSpace.tautologicalProj` and
  `TauCeti.QuaternionicProjectiveSpace.tautologicalZeroSection`: the bundle projection
  $\pi_\gamma : E(\gamma_{\mathbb{H}}^n) \to \mathbb{HP}^n$ and closed-embedding zero section
  $\sigma_0 : \mathbb{HP}^n \to E(\gamma_{\mathbb{H}}^n)$.
- `TauCeti.QuaternionicProjectiveSpace.tautologicalSphereSubbundle` and
  `TauCeti.QuaternionicProjectiveSpace.tautologicalSphereProj`: the unit sphere subbundle
  $S(\gamma_{\mathbb{H}}^n)$ with its continuous fiberwise right $S^3$-action and bundle
  projection.
- `TauCeti.QuaternionicProjectiveSpace.tautologicalBlowDown`: the quaternionic origin blow-down
  map $\beta_n : E(\gamma_{\mathbb{H}}^n) \to \ell^2(\{0,\dots,n\}, \mathbb{H})$.
-/

public section

noncomputable section

open Metric Matrix MulOpposite Set Topology
open scoped Quaternion RightActions

namespace TauCeti

namespace QuaternionicProjectiveSpace

section TautologicalBundle

variable {n : ℕ}

variable (n) in
/-- The **total space of the tautological right quaternionic line bundle** over
`QuaternionicProjectiveSpace n`, realized as the incidence set of pairs `(p, w)` in
`QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)` fixed by the rank-one
Hermitian projector `hermitianProjector p`. -/
def tautologicalTotalSpace :
    Set (QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) :=
  {x | WithLp.toLp 2 ((hermitianProjector x.1).mulVec (WithLp.ofLp x.2)) = x.2}

/-- Unfolding formula for `tautologicalTotalSpace`. -/
theorem tautologicalTotalSpace_def (n : ℕ) :
    tautologicalTotalSpace n =
      {x | WithLp.toLp 2 ((hermitianProjector x.1).mulVec (WithLp.ofLp x.2)) = x.2} := by
  rfl

/-- Membership in `tautologicalTotalSpace n` is equivalent to invariance under
`hermitianProjector x.1`. -/
@[simp, grind =]
theorem mem_tautologicalTotalSpace_iff
    {x : QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)} :
    x ∈ tautologicalTotalSpace n ↔
      WithLp.toLp 2 ((hermitianProjector x.1).mulVec (WithLp.ofLp x.2)) = x.2 := by
  rfl

/-- Applying the Hermitian projector of `[u]` to a vector `w` multiplies `u` on the right by the
quaternionic Hermitian inner product `quatInner u.1 w`. -/
@[grind =]
theorem hermitianProjector_mk_mulVec
    (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    WithLp.toLp 2 ((hermitianProjector (mk n u)).mulVec (WithLp.ofLp w)) =
      u.1 <• quatInner u.1 w := by
  refine PiLp.ext fun i ↦ ?_
  simp only [hermitianProjector_mk, Matrix.mulVec, dotProduct, Matrix.of_apply,
    PiLp.smul_apply, op_smul_eq_mul, quatInner_def]
  simp [Finset.mul_sum, mul_assoc]

/-- For a unit vector `u` and `w : PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ)`, `(mk n u, w)` lies in
`tautologicalTotalSpace n` if and only if `w = u.1 <• quatInner u.1 w`. -/
theorem mk_mem_tautologicalTotalSpace_iff_eq_smul_quatInner
    (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    (mk n u, w) ∈ tautologicalTotalSpace n ↔ w = u.1 <• quatInner u.1 w := by
  rw [mem_tautologicalTotalSpace_iff, hermitianProjector_mk_mulVec, eq_comm]

/-- A vector `w` satisfies `w = u.1 <• quatInner u.1 w` for a unit vector `u` if and only if `w`
lies in the right `ℍ`-line `u.1 · ℍ`. -/
theorem eq_smul_quatInner_iff_exists_smul
    (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    w = u.1 <• quatInner u.1 w ↔ ∃ q : ℍ, w = u.1 <• q := by
  refine ⟨fun h ↦ ⟨quatInner u.1 w, h⟩, ?_⟩
  rintro ⟨q, rfl⟩
  rw [quatInner_op_smul_right, quatInner_self, mem_sphere_zero_iff_norm.1 u.2, one_pow,
    Quaternion.coe_one, one_mul]

/-- For a unit vector `u` and `w : PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ)`, `(mk n u, w)` lies in
`tautologicalTotalSpace n` if and only if `w` is a right quaternion multiple of `u.1`. -/
theorem mk_mem_tautologicalTotalSpace_iff_exists_smul
    (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    (mk n u, w) ∈ tautologicalTotalSpace n ↔ ∃ q : ℍ, w = u.1 <• q :=
  (mk_mem_tautologicalTotalSpace_iff_eq_smul_quatInner u w).trans
    (eq_smul_quatInner_iff_exists_smul u w)

/-- **Three-way fiber characterization** for `tautologicalTotalSpace n` over `mk n u`:
projector invariance, orthogonal projection onto `u.1`, and membership in the right `ℍ`-line
spanned by `u.1` are equivalent. -/
theorem tfae_mk_mem_tautologicalTotalSpace
    (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    List.TFAE
      [ (mk n u, w) ∈ tautologicalTotalSpace n,
        w = u.1 <• quatInner u.1 w,
        ∃ q : ℍ, w = u.1 <• q ] := by
  tfae_have 1 ↔ 2 := mk_mem_tautologicalTotalSpace_iff_eq_smul_quatInner u w
  tfae_have 2 ↔ 3 := eq_smul_quatInner_iff_exists_smul u w
  tfae_finish

/-- Every unit sphere vector `u` belongs to the tautological fiber over `mk n u`. -/
theorem mk_self_mem_tautologicalTotalSpace
    (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    (mk n u, u.1) ∈ tautologicalTotalSpace n :=
  (mk_mem_tautologicalTotalSpace_iff_exists_smul u u.1).2 ⟨1, (one_smul _ _).symm⟩

/-- Every right quaternion multiple `u.1 <• q` lies in the tautological fiber over `mk n u`. -/
theorem mk_op_smul_mem_tautologicalTotalSpace
    (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) (q : ℍ) :
    (mk n u, u.1 <• q) ∈ tautologicalTotalSpace n :=
  (mk_mem_tautologicalTotalSpace_iff_exists_smul u _).2 ⟨q, rfl⟩

variable (n) in
/-- The **bundle projection** `π_γ : E(γ_ℍⁿ) → HPⁿ` of the tautological quaternionic line bundle. -/
def tautologicalProj (x : tautologicalTotalSpace n) : QuaternionicProjectiveSpace n :=
  x.1.1

/-- Unfolding formula for `tautologicalProj`. -/
theorem tautologicalProj_def (n : ℕ) :
    tautologicalProj n = fun x : tautologicalTotalSpace n ↦ x.1.1 := by
  rfl

/-- Evaluating `tautologicalProj n` on `x` extracts the base point `x.1.1`. -/
@[simp, grind =]
theorem tautologicalProj_apply (x : tautologicalTotalSpace n) :
    tautologicalProj n x = x.1.1 := by
  rfl

/-- Continuity of the tautological bundle projection `tautologicalProj n`. -/
@[fun_prop]
theorem continuous_tautologicalProj : Continuous (tautologicalProj n) :=
  continuous_fst.comp continuous_subtype_val

/-- The zero vector belongs to every tautological fiber over `HPⁿ`. -/
theorem zero_mem_tautologicalTotalSpace (p : QuaternionicProjectiveSpace n) :
    (p, 0) ∈ tautologicalTotalSpace n := by
  simp [mem_tautologicalTotalSpace_iff]

variable (n) in
/-- The continuous **zero section** `σ₀ : HPⁿ → E(γ_ℍⁿ)` sending `p` to `(p, 0)`. -/
def tautologicalZeroSection : C(QuaternionicProjectiveSpace n, tautologicalTotalSpace n) where
  toFun p := ⟨(p, 0), zero_mem_tautologicalTotalSpace p⟩
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _

/-- Unfolding formula for `tautologicalZeroSection`. -/
theorem tautologicalZeroSection_def (n : ℕ) :
    tautologicalZeroSection n =
      ⟨fun p ↦ ⟨(p, 0), zero_mem_tautologicalTotalSpace p⟩,
        (continuous_id.prodMk continuous_const).subtype_mk _⟩ := by
  rfl

/-- Coercing `tautologicalZeroSection n p` to the product space yields `(p, 0)`. -/
@[simp, grind =]
theorem coe_tautologicalZeroSection_apply (p : QuaternionicProjectiveSpace n) :
    (tautologicalZeroSection n p :
      QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) = (p, 0) := by
  rfl

/-- `tautologicalZeroSection n` is a right inverse to `tautologicalProj n`. -/
@[grind =]
theorem tautologicalProj_zeroSection (p : QuaternionicProjectiveSpace n) :
    tautologicalProj n (tautologicalZeroSection n p) = p := by
  rfl

/-- Composing `tautologicalProj n` with `tautologicalZeroSection n` yields the identity. -/
@[simp]
theorem tautologicalProj_comp_zeroSection :
    tautologicalProj n ∘ tautologicalZeroSection n = id := by
  rfl

/-- The zero section `tautologicalZeroSection n` is injective. -/
theorem tautologicalZeroSection_injective : Function.Injective (tautologicalZeroSection n) :=
  Function.LeftInverse.injective tautologicalProj_zeroSection

/-- The zero section `tautologicalZeroSection n` is a closed topological embedding. -/
theorem isClosedEmbedding_tautologicalZeroSection :
    IsClosedEmbedding (tautologicalZeroSection n) :=
  (tautologicalZeroSection n).continuous.isClosedEmbedding tautologicalZeroSection_injective

/-- Each fiber of `tautologicalTotalSpace n` is preserved under right multiplication by `ℍ`. -/
theorem op_smul_mem_tautologicalTotalSpace {p : QuaternionicProjectiveSpace n}
    {w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ} (hw : (p, w) ∈ tautologicalTotalSpace n) (q : ℍ) :
    (p, w <• q) ∈ tautologicalTotalSpace n := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h u =>
    obtain ⟨c, rfl⟩ := (mk_mem_tautologicalTotalSpace_iff_exists_smul u w).1 hw
    rw [← mul_smul, ← op_mul]
    exact mk_op_smul_mem_tautologicalTotalSpace u (c * q)

/-- Fiberwise right `ℍ`-action on `tautologicalTotalSpace n`, modeled as a left `ℍᵐᵒᵖ`-action. -/
instance instSMulOpQuaternionTautologicalTotalSpace : SMul ℍᵐᵒᵖ (tautologicalTotalSpace n) where
  smul q x := ⟨(x.1.1, q • x.1.2), by
    simpa only [op_unop] using op_smul_mem_tautologicalTotalSpace x.2 (unop q)⟩

/-- Unfolding formula for scalar multiplication by `ℍᵐᵒᵖ` on `tautologicalTotalSpace n`. -/
theorem smul_tautologicalTotalSpace_def (q : ℍᵐᵒᵖ) (x : tautologicalTotalSpace n) :
    q • x = ⟨(x.1.1, q • x.1.2), by
      simpa only [op_unop] using op_smul_mem_tautologicalTotalSpace x.2 (unop q)⟩ := by
  rfl

/-- Coercing `q • x` in `tautologicalTotalSpace n` preserves the base point and scales the vector
component by `q`. -/
@[simp, grind =]
theorem coe_smul_tautologicalTotalSpace (q : ℍᵐᵒᵖ) (x : tautologicalTotalSpace n) :
    ((q • x : tautologicalTotalSpace n) :
      QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) = (x.1.1, q • x.1.2) := by
  rfl

/-- The fiberwise right `ℍ`-action preserves `tautologicalProj n`. -/
@[grind =]
theorem tautologicalProj_smul (q : ℍᵐᵒᵖ) (x : tautologicalTotalSpace n) :
    tautologicalProj n (q • x) = tautologicalProj n x := by
  rfl

/-- Fiberwise right `ℍ`-module multiplicative action on `tautologicalTotalSpace n`. -/
instance instMulActionOpQuaternionTautologicalTotalSpace :
    MulAction ℍᵐᵒᵖ (tautologicalTotalSpace n) where
  one_smul x := Subtype.ext (Prod.ext rfl (one_smul _ x.1.2))
  mul_smul p q x := Subtype.ext (Prod.ext rfl (mul_smul p q x.1.2))

/-- Joint continuity of the fiberwise right `ℍ`-action on `tautologicalTotalSpace n`. -/
instance instContinuousSMulOpQuaternionTautologicalTotalSpace :
    ContinuousSMul ℍᵐᵒᵖ (tautologicalTotalSpace n) where
  continuous_smul :=
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    ).subtype_mk _

/-- Positive non-vacuity witness: the standard first basis vector `e₀` lies in the tautological
fiber over `basePoint n`. -/
theorem basePoint_single_zero_mem_tautologicalTotalSpace (n : ℕ) :
    (basePoint n, WithLp.toLp 2 (Pi.single 0 1)) ∈ tautologicalTotalSpace n := by
  rw [basePoint_def]
  exact mk_self_mem_tautologicalTotalSpace ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩

/-- Every `tautologicalTotalSpace n` contains a point with nonzero vector component. -/
theorem exists_ne_zero_mem_tautologicalTotalSpace (n : ℕ) :
    ∃ x ∈ tautologicalTotalSpace n, x.2 ≠ 0 := by
  refine ⟨(basePoint n, WithLp.toLp 2 (Pi.single 0 1)),
    basePoint_single_zero_mem_tautologicalTotalSpace n, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ ↦ v 0) h
  simp at h0

/-- Negative non-vacuity witness: in projective dimension `n + 1 ≥ 1`, the second basis vector
`e₁` does not lie in the tautological line over `basePoint (n + 1) = [e₀]`. -/
theorem basePoint_single_one_notMem_tautologicalTotalSpace (n : ℕ) :
    (basePoint (n + 1), WithLp.toLp 2 (Pi.single 1 1)) ∉ tautologicalTotalSpace (n + 1) := by
  rw [basePoint_def, mk_mem_tautologicalTotalSpace_iff_exists_smul]
  rintro ⟨q, hq⟩
  have h1 := congrArg (fun v : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ ↦ v 1) hq
  simp at h1

variable (n) in
/-- The **unit sphere subbundle** `S(γ_ℍⁿ)` of the tautological quaternionic line bundle, consisting
of pairs `(p, w) ∈ tautologicalTotalSpace n` with `‖w‖ = 1`. -/
def tautologicalSphereSubbundle :
    Set (QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) :=
  {x ∈ tautologicalTotalSpace n | ‖x.2‖ = 1}

/-- Unfolding formula for `tautologicalSphereSubbundle`. -/
theorem tautologicalSphereSubbundle_def (n : ℕ) :
    tautologicalSphereSubbundle n = {x ∈ tautologicalTotalSpace n | ‖x.2‖ = 1} := by
  rfl

/-- Membership in `tautologicalSphereSubbundle n` means belonging to `tautologicalTotalSpace n`
with unit norm. -/
@[simp, grind =]
theorem mem_tautologicalSphereSubbundle_iff
    {x : QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)} :
    x ∈ tautologicalSphereSubbundle n ↔ x ∈ tautologicalTotalSpace n ∧ ‖x.2‖ = 1 := by
  rfl

/-- Every unit vector `v ∈ S⁴ⁿ⁺³` defines a tautological unit-sphere element `([v], v)`. -/
theorem mk_self_mem_tautologicalSphereSubbundle
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    (mk n v, v.1) ∈ tautologicalSphereSubbundle n :=
  ⟨mk_self_mem_tautologicalTotalSpace v, mem_sphere_zero_iff_norm.1 v.2⟩

/-- No zero vector belongs to `tautologicalSphereSubbundle n`. -/
theorem zero_notMem_tautologicalSphereSubbundle (p : QuaternionicProjectiveSpace n) :
    (p, 0) ∉ tautologicalSphereSubbundle n := by
  simp

variable (n) in
/-- Bundle projection `S(γ_ℍⁿ) → HPⁿ` on the unit sphere subbundle. -/
def tautologicalSphereProj (x : tautologicalSphereSubbundle n) : QuaternionicProjectiveSpace n :=
  x.1.1

/-- Unfolding formula for `tautologicalSphereProj`. -/
theorem tautologicalSphereProj_def (n : ℕ) :
    tautologicalSphereProj n = fun x : tautologicalSphereSubbundle n ↦ x.1.1 := by
  rfl

/-- Evaluating `tautologicalSphereProj n` on `x` extracts the base point `x.1.1`. -/
@[simp, grind =]
theorem tautologicalSphereProj_apply (x : tautologicalSphereSubbundle n) :
    tautologicalSphereProj n x = x.1.1 := by
  rfl

/-- Continuity of `tautologicalSphereProj n`. -/
@[fun_prop]
theorem continuous_tautologicalSphereProj : Continuous (tautologicalSphereProj n) :=
  continuous_fst.comp continuous_subtype_val

/-- Right multiplication by a unit quaternion preserves `tautologicalSphereSubbundle n`. -/
theorem op_sphere_smul_mem_tautologicalSphereSubbundle
    {x : QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)}
    (hx : x ∈ tautologicalSphereSubbundle n) (q : sphere (0 : ℍ) 1) :
    (x.1, x.2 <• (q : ℍ)) ∈ tautologicalSphereSubbundle n := by
  refine ⟨op_smul_mem_tautologicalTotalSpace hx.1 (q : ℍ), ?_⟩
  rw [norm_smul, norm_op, mem_sphere_zero_iff_norm.1 q.2, hx.2, one_mul]

/-- Fiberwise right `S³`-action on `tautologicalSphereSubbundle n`. -/
instance instSMulOpSphereTautologicalSphereSubbundle :
    SMul (sphere (0 : ℍ) 1)ᵐᵒᵖ (tautologicalSphereSubbundle n) where
  smul q x := ⟨(x.1.1, x.1.2 <• ((unop q : sphere (0 : ℍ) 1) : ℍ)),
    op_sphere_smul_mem_tautologicalSphereSubbundle x.2 (unop q)⟩

/-- Unfolding formula for the right `S³`-action on `tautologicalSphereSubbundle n`. -/
theorem smul_tautologicalSphereSubbundle_def (q : (sphere (0 : ℍ) 1)ᵐᵒᵖ)
    (x : tautologicalSphereSubbundle n) :
    q • x = ⟨(x.1.1, x.1.2 <• ((unop q : sphere (0 : ℍ) 1) : ℍ)),
      op_sphere_smul_mem_tautologicalSphereSubbundle x.2 (unop q)⟩ := by
  rfl

/-- Coercing `q • x` in `tautologicalSphereSubbundle n` preserves the base point and multiplies
the vector component on the right by `unop q`. -/
@[simp, grind =]
theorem coe_smul_tautologicalSphereSubbundle (q : (sphere (0 : ℍ) 1)ᵐᵒᵖ)
    (x : tautologicalSphereSubbundle n) :
    ((q • x : tautologicalSphereSubbundle n) :
      QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) =
      (x.1.1, x.1.2 <• ((unop q : sphere (0 : ℍ) 1) : ℍ)) := by
  rfl

/-- Associative multiplicative right `S³`-action on `tautologicalSphereSubbundle n`. -/
instance instMulActionOpSphereTautologicalSphereSubbundle :
    MulAction (sphere (0 : ℍ) 1)ᵐᵒᵖ (tautologicalSphereSubbundle n) where
  one_smul x := Subtype.ext (Prod.ext rfl (by simp))
  mul_smul p q x := Subtype.ext (Prod.ext rfl (by
    change x.1.2 <• (((unop q * unop p : sphere (0 : ℍ) 1) : ℍ)) =
      (x.1.2 <• ((unop q : sphere (0 : ℍ) 1) : ℍ)) <• ((unop p : sphere (0 : ℍ) 1) : ℍ)
    rw [Metric.unitSphere.coe_mul, op_mul, mul_smul]))

/-- Continuity of the right `S³`-action on `tautologicalSphereSubbundle n`. -/
instance instContinuousSMulOpSphereTautologicalSphereSubbundle :
    ContinuousSMul (sphere (0 : ℍ) 1)ᵐᵒᵖ (tautologicalSphereSubbundle n) where
  continuous_smul :=
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      ((continuous_op.comp (continuous_subtype_val.comp (continuous_unop.comp continuous_fst))).smul
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _

variable (n) in
/-- The **quaternionic origin blow-down map** `βₙ : E(γ_ℍⁿ) → ℍⁿ⁺¹` sending `(p, w)` to `w`. -/
def tautologicalBlowDown (x : tautologicalTotalSpace n) : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ :=
  x.1.2

/-- Unfolding formula for `tautologicalBlowDown`. -/
theorem tautologicalBlowDown_def (n : ℕ) :
    tautologicalBlowDown n = fun x : tautologicalTotalSpace n ↦ x.1.2 := by
  rfl

/-- Evaluating `tautologicalBlowDown n` on `x` extracts the vector component `x.1.2`. -/
@[simp, grind =]
theorem tautologicalBlowDown_apply (x : tautologicalTotalSpace n) :
    tautologicalBlowDown n x = x.1.2 := by
  rfl

/-- `tautologicalBlowDown n` vanishes identically along `tautologicalZeroSection n`. -/
@[grind =]
theorem tautologicalBlowDown_zeroSection (p : QuaternionicProjectiveSpace n) :
    tautologicalBlowDown n (tautologicalZeroSection n p) = 0 := by
  rfl

/-- `tautologicalBlowDown n` is equivariant for the right `ℍ`-action. -/
@[grind =]
theorem tautologicalBlowDown_smul (q : ℍᵐᵒᵖ) (x : tautologicalTotalSpace n) :
    tautologicalBlowDown n (q • x) = q • tautologicalBlowDown n x := by
  rfl

/-- Continuity of the blow-down map `tautologicalBlowDown n`. -/
@[fun_prop]
theorem continuous_tautologicalBlowDown : Continuous (tautologicalBlowDown n) :=
  continuous_snd.comp continuous_subtype_val

end TautologicalBundle

end QuaternionicProjectiveSpace

end TauCeti
