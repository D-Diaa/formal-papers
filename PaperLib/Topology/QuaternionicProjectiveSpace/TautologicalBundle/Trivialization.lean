module

public import PaperLib.Topology.QuaternionicProjectiveSpace.TautologicalBundle.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

import PaperLib.Topology.QuaternionicProjectiveSpace.Projectivization

/-!
# Local Trivializations, Sphere Subbundle, and Origin Blow-Up of the Tautological Bundle

Building on the core tautological quaternionic line bundle definitions in
`PaperLib.Topology.QuaternionicProjectiveSpace.TautologicalBundle.Basic`, this module constructs
explicit fiberwise right $\mathbb{H}$-linear local trivializations of $\gamma_{\mathbb{H}}^n$ over
the standard affine charts `affineOpen k`, deduces that the bundle projection
`tautologicalProj n` is a Serre fibration, identifies the unit sphere subbundle
$S(\gamma_{\mathbb{H}}^n)$ right-$S^3$-equivariantly with $S^{4n+3}$, and establishes the
closedness, local compactness, properness, surjectivity, exceptional fiber, and punctured blow-up
homeomorphisms for the quaternionic origin blow-down map $\beta_n$.

## Main declarations

- `TauCeti.QuaternionicProjectiveSpace.tautologicalTrivialization` and
  `TauCeti.QuaternionicProjectiveSpace.tautologicalAffineOpenHomeomorph`: explicit fiberwise right
  $\mathbb{H}$-linear local trivializations over `affineOpen k`, proving that `tautologicalProj` is
  a Serre fibration (`tautologicalProj_mem_serreFibrations`).
- `TauCeti.QuaternionicProjectiveSpace.sphereHomeomorphTautologicalSphereSubbundle`: explicit
  right-$S^3$-equivariant homeomorphism $S^{4n+3} \simeq_t S(\gamma_{\mathbb{H}}^n)$ commuting with
  projection to $\mathbb{HP}^n$.
- `TauCeti.QuaternionicProjectiveSpace.isClosed_tautologicalTotalSpace`,
  `TauCeti.QuaternionicProjectiveSpace.instLocallyCompactSpaceTautologicalTotalSpace`,
  `TauCeti.QuaternionicProjectiveSpace.isProperMap_tautologicalBlowDown`,
  `TauCeti.QuaternionicProjectiveSpace.tautologicalBlowDown_surjective`, and
  `TauCeti.QuaternionicProjectiveSpace.preimage_tautologicalBlowDown_zero`: closedness, local
  compactness, properness, surjectivity, and exceptional fiber of the blow-down map.
- `TauCeti.QuaternionicProjectiveSpace.tautologicalBlowUpPuncturedHomeomorph` and
  `TauCeti.QuaternionicProjectiveSpace.tautologicalZeroSectionComplHomeomorph`: explicit blow-up
  homeomorphisms off the zero section and origin.
-/

public section

noncomputable section

open Metric MulOpposite Set Topology
open scoped Quaternion RightActions

namespace TauCeti

namespace QuaternionicProjectiveSpace

section TrivializationAndBlowUp

variable {n : ℕ}

/-- Multiplying the column of ratios `(ratio k j p)_j` on the right by `q : ℍ` always lands in the
tautological line over `p` (vanishing outside `affineOpen k`). -/
theorem ratioVec_mem_tautologicalTotalSpace (k : Fin (n + 1))
    (p : QuaternionicProjectiveSpace n) (q : ℍ) :
    (p, WithLp.toLp 2 fun j ↦ ratio k j p * q) ∈ tautologicalTotalSpace n := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h u =>
    refine (mk_mem_tautologicalTotalSpace_iff_exists_smul u _).2 ⟨(u.1 k)⁻¹ * q, ?_⟩
    exact PiLp.ext fun j ↦ by simp [ratio_mk, mul_assoc]

private lemma ratioVec_eq_self_of_mem_affineOpen (k : Fin (n + 1))
    {x : tautologicalTotalSpace n} (hx : x.1.1 ∈ affineOpen k) :
    (WithLp.toLp 2 fun j ↦ ratio k j x.1.1 * x.1.2 k) = x.1.2 := by
  rcases x with ⟨⟨p, w⟩, hpw⟩
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h u =>
    have huk : u.1 k ≠ 0 := (mk_mem_affineOpen_iff k u).1 hx
    obtain ⟨c, rfl⟩ := (mk_mem_tautologicalTotalSpace_iff_exists_smul u w).1 hpw
    refine PiLp.ext fun j ↦ ?_
    simp only [ratio_mk, PiLp.smul_apply, op_smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ huk]

private lemma continuousOn_ratioVec (k : Fin (n + 1)) :
    ContinuousOn
      (fun pq : QuaternionicProjectiveSpace n × ℍ ↦
        (⟨(pq.1, WithLp.toLp 2 fun j ↦ ratio k j pq.1 * pq.2),
          ratioVec_mem_tautologicalTotalSpace k pq.1 pq.2⟩ : tautologicalTotalSpace n))
      (affineOpen k ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hp : ∀ pq : affineOpen k ×ˢ (univ : Set ℍ), pq.1.1 ∈ affineOpen k := fun pq ↦ pq.2.1
  have hvec : Continuous fun pq : affineOpen k ×ˢ (univ : Set ℍ) ↦
      (WithLp.toLp 2 fun j ↦ ratio k j pq.1.1 * pq.1.2 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    exact ((continuousOn_ratio k j).comp_continuous
      (continuous_fst.comp continuous_subtype_val) hp).mul
      (continuous_snd.comp continuous_subtype_val)
  exact ((continuous_fst.comp continuous_subtype_val).prodMk hvec).subtype_mk _

/-- **Local trivialization of the tautological line bundle** over `affineOpen k`: reading the `k`-th
quaternionic coordinate sends `(p, w)` to `(p, w k)` with explicit inverse
`(p, q) ↦ (p, fun j ↦ ratio k j p * q)`. -/
def tautologicalTrivialization (k : Fin (n + 1)) :
    Bundle.Trivialization ℍ (tautologicalProj n) where
  toFun x := (x.1.1, x.1.2 k)
  invFun pq := ⟨(pq.1, WithLp.toLp 2 fun j ↦ ratio k j pq.1 * pq.2),
    ratioVec_mem_tautologicalTotalSpace k pq.1 pq.2⟩
  source := tautologicalProj n ⁻¹' affineOpen k
  target := affineOpen k ×ˢ univ
  map_source' _ hx := ⟨by simpa using hx, mem_univ _⟩
  map_target' _ hpq := by simpa using hpq.1
  left_inv' x hx := Subtype.ext (Prod.ext rfl
    (ratioVec_eq_self_of_mem_affineOpen k (by simpa using hx)))
  right_inv' pq hpq := Prod.ext rfl (by simp [ratio_self_eq_one k hpq.1])
  open_source := (isOpen_affineOpen k).preimage continuous_tautologicalProj
  open_target := (isOpen_affineOpen k).prod isOpen_univ
  continuousOn_toFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((PiLp.continuous_apply 2 _ k).comp
        (continuous_snd.comp continuous_subtype_val))).continuousOn
  continuousOn_invFun := continuousOn_ratioVec k
  baseSet := affineOpen k
  open_baseSet := isOpen_affineOpen k
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := (tautologicalProj_apply _).symm

/-- The base set of `tautologicalTrivialization k` is `affineOpen k`. -/
@[simp, grind =]
theorem tautologicalTrivialization_baseSet (k : Fin (n + 1)) :
    (tautologicalTrivialization (n := n) k).baseSet = affineOpen k := by
  rfl

/-- The source of `tautologicalTrivialization k` is the preimage of `affineOpen k` under
`tautologicalProj n`. -/
@[simp, grind =]
theorem tautologicalTrivialization_source (k : Fin (n + 1)) :
    (tautologicalTrivialization (n := n) k).source = tautologicalProj n ⁻¹' affineOpen k := by
  rfl

/-- The target of `tautologicalTrivialization k` is `affineOpen k ×ˢ univ`. -/
@[simp, grind =]
theorem tautologicalTrivialization_target (k : Fin (n + 1)) :
    (tautologicalTrivialization (n := n) k).target = affineOpen k ×ˢ univ := by
  rfl

/-- Evaluating `tautologicalTrivialization k` on `x` extracts `(x.1.1, x.1.2 k)`. -/
@[simp, grind =]
theorem tautologicalTrivialization_apply (k : Fin (n + 1)) (x : tautologicalTotalSpace n) :
    tautologicalTrivialization k x = (x.1.1, x.1.2 k) := by
  rfl

/-- Coercing the inverse of `tautologicalTrivialization k` at `(p, q)` yields the ratio vector
`(p, fun j ↦ ratio k j p * q)`. -/
@[simp, grind =]
theorem coe_tautologicalTrivialization_symm_apply (k : Fin (n + 1))
    (p : QuaternionicProjectiveSpace n) (q : ℍ) :
    ((tautologicalTrivialization k).toOpenPartialHomeomorph.symm (p, q) :
      QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) =
      (p, WithLp.toLp 2 fun j ↦ ratio k j p * q) := by
  rfl

/-- **Fiberwise right `ℍ`-linearity** of `tautologicalTrivialization k`. -/
@[grind =]
theorem tautologicalTrivialization_op_smul (k : Fin (n + 1)) (q : ℍᵐᵒᵖ)
    (x : tautologicalTotalSpace n) :
    tautologicalTrivialization k (q • x) = (x.1.1, q • (tautologicalTrivialization k x).2) := by
  rfl

/-- **Fiberwise right `ℍ`-linearity** of the inverse of `tautologicalTrivialization k`. -/
theorem tautologicalTrivialization_symm_op_smul (k : Fin (n + 1))
    (p : QuaternionicProjectiveSpace n) (q : ℍ) (a : ℍᵐᵒᵖ) :
    (tautologicalTrivialization k).toOpenPartialHomeomorph.symm (p, a • q) =
      a • (tautologicalTrivialization k).toOpenPartialHomeomorph.symm (p, q) :=
  Subtype.ext (Prod.ext rfl (PiLp.ext fun j ↦ by simp [mul_assoc]))

/-- **Explicit subtype homeomorphism** trivializing `tautologicalTotalSpace n` over `affineOpen k`:
`π_γ⁻¹(U_k) ≃ₜ U_k × ℍ` via `(p, w) ↦ (p, w k)` and `(p, q) ↦ (p, fun j ↦ ratio k j p * q)`. -/
def tautologicalAffineOpenHomeomorph (k : Fin (n + 1)) :
    {x : tautologicalTotalSpace n // x.1.1 ∈ affineOpen k} ≃ₜ affineOpen k × ℍ where
  toFun x := (⟨x.1.1.1, x.2⟩, x.1.1.2 k)
  invFun pq := ⟨⟨(pq.1.1, WithLp.toLp 2 fun j ↦ ratio k j pq.1.1 * pq.2),
    ratioVec_mem_tautologicalTotalSpace k pq.1.1 pq.2⟩, pq.1.2⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl
    (ratioVec_eq_self_of_mem_affineOpen k x.2)))
  right_inv _ := Prod.ext (Subtype.ext rfl) (by simp)
  continuous_toFun :=
    (((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk
      fun x ↦ x.2).prodMk
      ((PiLp.continuous_apply 2 _ k).comp
        ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val))
  continuous_invFun :=
    ((continuousOn_ratioVec k).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun pq ↦ ⟨pq.1.2, trivial⟩).subtype_mk _

/-- Evaluating `tautologicalAffineOpenHomeomorph k` on `x` yields `(⟨x.1.1.1, x.2⟩, x.1.1.2 k)`. -/
@[simp, grind =]
theorem tautologicalAffineOpenHomeomorph_apply (k : Fin (n + 1))
    (x : {x : tautologicalTotalSpace n // x.1.1 ∈ affineOpen k}) :
    tautologicalAffineOpenHomeomorph k x = (⟨x.1.1.1, x.2⟩, x.1.1.2 k) := by
  rfl

/-- Coercing `(tautologicalAffineOpenHomeomorph k).symm pq` to the product space yields
`(pq.1.1, fun j ↦ ratio k j pq.1.1 * pq.2)`. -/
@[simp, grind =]
theorem coe_tautologicalAffineOpenHomeomorph_symm_apply (k : Fin (n + 1))
    (pq : affineOpen k × ℍ) :
    (((tautologicalAffineOpenHomeomorph k).symm pq :
      {x : tautologicalTotalSpace n // x.1.1 ∈ affineOpen k}).1 :
      QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) =
      (pq.1.1, WithLp.toLp 2 fun j ↦ ratio k j pq.1.1 * pq.2) := by
  rfl

/-- Fiberwise right `ℍ`-linearity of `tautologicalAffineOpenHomeomorph k`. -/
theorem tautologicalAffineOpenHomeomorph_op_smul (k : Fin (n + 1)) (a : ℍᵐᵒᵖ)
    (x : {x : tautologicalTotalSpace n // x.1.1 ∈ affineOpen k}) :
    tautologicalAffineOpenHomeomorph k ⟨a • x.1, x.2⟩ =
      (⟨x.1.1.1, x.2⟩, a • (tautologicalAffineOpenHomeomorph k x).2) := by
  rfl

variable (n) in
/-- **Local triviality of the tautological line bundle**: every point of `HPⁿ` belongs to the base
set of a local trivialization of `tautologicalProj n` with fiber `ℍ`. -/
theorem exists_trivialization_tautologicalProj (p : QuaternionicProjectiveSpace n) :
    ∃ e : Bundle.Trivialization ℍ (tautologicalProj n), p ∈ e.baseSet :=
  let ⟨k, hk⟩ := exists_mem_affineOpen p
  ⟨tautologicalTrivialization k, by rwa [tautologicalTrivialization_baseSet]⟩

variable (n) in
/-- The tautological bundle projection `E(γ_ℍⁿ) → HPⁿ` as a morphism in `TopCat`. -/
abbrev tautologicalProjHom :
    _root_.TopCat.of (tautologicalTotalSpace n) ⟶
      _root_.TopCat.of (QuaternionicProjectiveSpace n) :=
  _root_.TopCat.ofHom ⟨tautologicalProj n, continuous_tautologicalProj⟩

variable (n) in
/-- **The tautological line bundle projection `E(γ_ℍⁿ) → HPⁿ` is a Serre fibration.** -/
theorem tautologicalProj_mem_serreFibrations :
    TopCat.serreFibrations (tautologicalProjHom n) :=
  TopCat.mem_serreFibrations_of_exists_trivialization (exists_trivialization_tautologicalProj n)

private lemma mk_eq_of_mem_tautologicalSphereSubbundle
    (x : tautologicalSphereSubbundle n) :
    mk n ⟨x.1.2, mem_sphere_zero_iff_norm.2 (mem_tautologicalSphereSubbundle_iff.1 x.2).2⟩ =
      x.1.1 := by
  rcases x with ⟨⟨p, w⟩, hx⟩
  obtain ⟨htot, hnorm⟩ := mem_tautologicalSphereSubbundle_iff.1 hx
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h u =>
    obtain ⟨q, hq⟩ := (mk_mem_tautologicalTotalSpace_iff_exists_smul u w).1 htot
    have hq_norm : ‖q‖ = 1 := by
      have h := congrArg norm hq
      rwa [hnorm, norm_smul, norm_op, mem_sphere_zero_iff_norm.1 u.2, mul_one, eq_comm] at h
    exact (mk_eq_mk_iff n _ u).2 ⟨⟨q, mem_sphere_zero_iff_norm.2 hq_norm⟩, Subtype.ext hq.symm⟩

variable (n) in
/-- **Sphere subbundle homeomorphism**: sending `v ∈ S⁴ⁿ⁺³` to `([v], v)` identifies the unit sphere
homeomorphically with the unit sphere subbundle `tautologicalSphereSubbundle n`. -/
def sphereHomeomorphTautologicalSphereSubbundle :
    sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ≃ₜ tautologicalSphereSubbundle n where
  toFun v := ⟨(mk n v, v.1), mk_self_mem_tautologicalSphereSubbundle v⟩
  invFun x := ⟨x.1.2, mem_sphere_zero_iff_norm.2 (mem_tautologicalSphereSubbundle_iff.1 x.2).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv x := Subtype.ext (Prod.ext (mk_eq_of_mem_tautologicalSphereSubbundle x) rfl)
  continuous_toFun := ((continuous_mk n).prodMk continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _

/-- Unfolding formula for the forward map of `sphereHomeomorphTautologicalSphereSubbundle n`. -/
theorem sphereHomeomorphTautologicalSphereSubbundle_def
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    sphereHomeomorphTautologicalSphereSubbundle n v =
      ⟨(mk n v, v.1), mk_self_mem_tautologicalSphereSubbundle v⟩ := by
  rfl

/-- Coercing `sphereHomeomorphTautologicalSphereSubbundle n v` yields `(mk n v, v.1)`. -/
@[simp, grind =]
theorem coe_sphereHomeomorphTautologicalSphereSubbundle_apply
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    (sphereHomeomorphTautologicalSphereSubbundle n v :
      QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) = (mk n v, v.1) := by
  rfl

/-- Coercing `(sphereHomeomorphTautologicalSphereSubbundle n).symm x` extracts `x.1.2`. -/
@[simp, grind =]
theorem coe_sphereHomeomorphTautologicalSphereSubbundle_symm_apply
    (x : tautologicalSphereSubbundle n) :
    ((sphereHomeomorphTautologicalSphereSubbundle n).symm x :
      PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) = x.1.2 := by
  rfl

/-- Evaluating `tautologicalSphereProj n` after `sphereHomeomorphTautologicalSphereSubbundle n`
recovers `mk n`. -/
@[grind =]
theorem tautologicalSphereProj_sphereHomeomorphTautologicalSphereSubbundle
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    tautologicalSphereProj n (sphereHomeomorphTautologicalSphereSubbundle n v) = mk n v := by
  simp

/-- `sphereHomeomorphTautologicalSphereSubbundle n` commutes with projection to `HPⁿ`. -/
theorem tautologicalSphereProj_comp_sphereHomeomorphTautologicalSphereSubbundle :
    tautologicalSphereProj n ∘ sphereHomeomorphTautologicalSphereSubbundle n = mk n :=
  funext tautologicalSphereProj_sphereHomeomorphTautologicalSphereSubbundle

/-- Projecting `(sphereHomeomorphTautologicalSphereSubbundle n).symm x` via `mk n` recovers the
base point `x.1.1`. -/
@[simp, grind =]
theorem mk_sphereHomeomorphTautologicalSphereSubbundle_symm
    (x : tautologicalSphereSubbundle n) :
    mk n ((sphereHomeomorphTautologicalSphereSubbundle n).symm x) = x.1.1 :=
  mk_eq_of_mem_tautologicalSphereSubbundle x

/-- `sphereHomeomorphTautologicalSphereSubbundle n` intertwines the right `S³`-actions. -/
@[simp, grind =]
theorem sphereHomeomorphTautologicalSphereSubbundle_op_smul
    (q : sphere (0 : ℍ) 1) (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    sphereHomeomorphTautologicalSphereSubbundle n (v <• q) =
      sphereHomeomorphTautologicalSphereSubbundle n v <• q :=
  Subtype.ext (Prod.ext (mk_op_smul n q v) rfl)

/-- The inverse of `sphereHomeomorphTautologicalSphereSubbundle n` intertwines the right
`S³`-actions. -/
@[simp, grind =]
theorem sphereHomeomorphTautologicalSphereSubbundle_symm_op_smul
    (q : sphere (0 : ℍ) 1) (x : tautologicalSphereSubbundle n) :
    (sphereHomeomorphTautologicalSphereSubbundle n).symm (x <• q) =
      (sphereHomeomorphTautologicalSphereSubbundle n).symm x <• q :=
  Subtype.ext rfl

/-- The total space `tautologicalTotalSpace n` is closed in
`QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)`. -/
theorem isClosed_tautologicalTotalSpace (n : ℕ) :
    IsClosed (tautologicalTotalSpace n) := by
  rw [tautologicalTotalSpace_def]
  refine isClosed_eq ?_ continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hsum : (fun x : QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) ↦
      (hermitianProjector x.1).mulVec (WithLp.ofLp x.2) i) =
      fun x ↦ ∑ j : Fin (n + 1), hermitianProjector x.1 i j * x.2 j := rfl
  rw [hsum]
  fun_prop

/-- The unit sphere subbundle `tautologicalSphereSubbundle n` is closed in
`QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)`. -/
theorem isClosed_tautologicalSphereSubbundle (n : ℕ) :
    IsClosed (tautologicalSphereSubbundle n) := by
  rw [tautologicalSphereSubbundle_def]
  exact (isClosed_tautologicalTotalSpace n).inter
    (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const)

/-- `tautologicalTotalSpace n` is locally compact as a closed subspace of the locally compact
product `QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)`. -/
instance instLocallyCompactSpaceTautologicalTotalSpace :
    LocallyCompactSpace (tautologicalTotalSpace n) :=
  (isClosed_tautologicalTotalSpace n).locallyCompactSpace

/-- **Properness of the blow-down map**: `tautologicalBlowDown n` is a proper map into
`PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ)`. -/
theorem isProperMap_tautologicalBlowDown (n : ℕ) :
    IsProperMap (tautologicalBlowDown n) := by
  rw [tautologicalBlowDown_def]
  exact isProperMap_snd_of_compactSpace.restrict (isClosed_tautologicalTotalSpace n)

/-- The blow-down map `tautologicalBlowDown n` is a closed map. -/
theorem isClosedMap_tautologicalBlowDown (n : ℕ) :
    IsClosedMap (tautologicalBlowDown n) :=
  (isProperMap_tautologicalBlowDown n).isClosedMap

private lemma normalize_mk_mem_tautologicalTotalSpace
    {w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ} (hw : w ≠ 0) :
    (mk n ⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩, w)
      ∈ tautologicalTotalSpace n := by
  refine (mk_mem_tautologicalTotalSpace_iff_exists_smul _ w).2 ⟨((‖w‖ : ℝ) : ℍ), ?_⟩
  refine (NormedSpace.norm_smul_normalize w).symm.trans (PiLp.ext fun j ↦ ?_)
  change ‖w‖ • (NormedSpace.normalize w j) = (NormedSpace.normalize w j) * ((‖w‖ : ℝ) : ℍ)
  rw [← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]

private lemma mk_normalize_eq_of_mem_tautologicalTotalSpace
    {p : QuaternionicProjectiveSpace n} {w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ}
    (hpw : (p, w) ∈ tautologicalTotalSpace n) (hw : w ≠ 0) :
    mk n ⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩ =
      p := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h u =>
    obtain ⟨c, rfl⟩ := (mk_mem_tautologicalTotalSpace_iff_exists_smul u w).1 hpw
    have hc : c ≠ 0 := fun hc0 ↦ hw (by simp [hc0])
    simpa [NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 u.2)] using
      mk_normalize_op_smul n (ne_zero_of_mem_unit_sphere u) hc

/-- **Surjectivity of the blow-down map**: every vector in `PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ)` lies
in at least one tautological line. -/
theorem tautologicalBlowDown_surjective (n : ℕ) :
    Function.Surjective (tautologicalBlowDown n) := by
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨tautologicalZeroSection n (basePoint n), tautologicalBlowDown_zeroSection _⟩
  · exact ⟨⟨(mk n ⟨NormedSpace.normalize w,
      mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩, w),
      normalize_mk_mem_tautologicalTotalSpace hw⟩, tautologicalBlowDown_apply _⟩

/-- A point of `tautologicalTotalSpace n` belongs to the range of `tautologicalZeroSection n` if
and only if its vector component vanishes. -/
@[grind =]
theorem mem_range_tautologicalZeroSection_iff {x : tautologicalTotalSpace n} :
    x ∈ Set.range (tautologicalZeroSection n) ↔ x.1.2 = 0 := by
  refine ⟨?_, fun hx0 ↦ ⟨x.1.1, Subtype.ext ?_⟩⟩
  · rintro ⟨p, rfl⟩
    simp
  · rw [coe_tautologicalZeroSection_apply]
    exact Prod.ext rfl hx0.symm

/-- **Exceptional fiber of the blow-down map**: the preimage of `0` under `tautologicalBlowDown n`
is the image of `tautologicalZeroSection n`. -/
theorem preimage_tautologicalBlowDown_zero (n : ℕ) :
    tautologicalBlowDown n ⁻¹' {0} = Set.range (tautologicalZeroSection n) := by
  ext x
  rw [mem_preimage, mem_singleton_iff, tautologicalBlowDown_apply,
    mem_range_tautologicalZeroSection_iff]

variable (n) in
/-- **Punctured origin blow-up homeomorphism**: away from `x.1.2 = 0`, `tautologicalBlowDown n`
restricts to a homeomorphism onto `{w : PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ) // w ≠ 0}` with explicit
inverse `w ↦ ([normalize w], w)`. -/
def tautologicalBlowUpPuncturedHomeomorph :
    {x : tautologicalTotalSpace n // x.1.2 ≠ 0} ≃ₜ
      {w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ // w ≠ 0} where
  toFun x := ⟨x.1.1.2, x.2⟩
  invFun w := ⟨⟨(mk n ⟨NormedSpace.normalize w.1,
    mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize w.2)⟩, w.1),
    normalize_mk_mem_tautologicalTotalSpace w.2⟩, w.2⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext
    (mk_normalize_eq_of_mem_tautologicalTotalSpace x.1.2 x.2) rfl))
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((continuous_mk_normalize n).prodMk continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Unfolding formula for the forward map of `tautologicalBlowUpPuncturedHomeomorph n`. -/
theorem tautologicalBlowUpPuncturedHomeomorph_def
    (x : {x : tautologicalTotalSpace n // x.1.2 ≠ 0}) :
    tautologicalBlowUpPuncturedHomeomorph n x = ⟨x.1.1.2, x.2⟩ := by
  rfl

/-- Coercing `tautologicalBlowUpPuncturedHomeomorph n x` yields its vector component `x.1.1.2`. -/
@[simp, grind =]
theorem coe_tautologicalBlowUpPuncturedHomeomorph_apply
    (x : {x : tautologicalTotalSpace n // x.1.2 ≠ 0}) :
    (tautologicalBlowUpPuncturedHomeomorph n x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) = x.1.1.2 := by
  rfl

/-- Coercing `(tautologicalBlowUpPuncturedHomeomorph n).symm w` to the product space yields
`([normalize w.1], w.1)`. -/
@[simp, grind =]
theorem coe_tautologicalBlowUpPuncturedHomeomorph_symm_apply
    (w : {w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ // w ≠ 0}) :
    (((tautologicalBlowUpPuncturedHomeomorph n).symm w :
      {x : tautologicalTotalSpace n // x.1.2 ≠ 0}).1 :
      QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) =
      (mk n ⟨NormedSpace.normalize w.1,
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize w.2)⟩, w.1) := by
  rfl

variable (n) in
/-- **Zero-section complement blow-up homeomorphism**: `E(γ_ℍⁿ) \ σ₀(HPⁿ) ≃ₜ ℍⁿ⁺¹ \ {0}` induced by
`tautologicalBlowDown n` with explicit inverse `w ↦ ([normalize w], w)`. -/
def tautologicalZeroSectionComplHomeomorph :
    ((Set.range (tautologicalZeroSection n))ᶜ : Set (tautologicalTotalSpace n)) ≃ₜ
      ({0}ᶜ : Set (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) where
  toFun x := ⟨x.1.1.2, mem_compl_singleton_iff.2
    (fun h0 ↦ x.2 (mem_range_tautologicalZeroSection_iff.2 h0))⟩
  invFun w := ⟨⟨(mk n ⟨NormedSpace.normalize w.1,
    mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize (mem_compl_singleton_iff.1 w.2))⟩, w.1),
    normalize_mk_mem_tautologicalTotalSpace (mem_compl_singleton_iff.1 w.2)⟩,
    fun hmem ↦ mem_compl_singleton_iff.1 w.2 (mem_range_tautologicalZeroSection_iff.1 hmem)⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext
    (mk_normalize_eq_of_mem_tautologicalTotalSpace x.1.2
      (fun h0 ↦ x.2 (mem_range_tautologicalZeroSection_iff.2 h0))) rfl))
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((continuous_mk_normalize n).prodMk continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Coercing `tautologicalZeroSectionComplHomeomorph n x` yields its vector component `x.1.1.2`. -/
@[simp, grind =]
theorem coe_tautologicalZeroSectionComplHomeomorph_apply
    (x : ((Set.range (tautologicalZeroSection n))ᶜ : Set (tautologicalTotalSpace n))) :
    (tautologicalZeroSectionComplHomeomorph n x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) = x.1.1.2 := by
  rfl

/-- Coercing `(tautologicalZeroSectionComplHomeomorph n).symm w` to the product space yields
`([normalize w.1], w.1)`. -/
@[simp, grind =]
theorem coe_tautologicalZeroSectionComplHomeomorph_symm_apply
    (w : ({0}ᶜ : Set (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ))) :
    (((tautologicalZeroSectionComplHomeomorph n).symm w :
      ((Set.range (tautologicalZeroSection n))ᶜ : Set (tautologicalTotalSpace n))).1 :
      QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ)) =
      (mk n ⟨NormedSpace.normalize w.1,
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize (mem_compl_singleton_iff.1 w.2))⟩,
        w.1) := by
  rfl

end TrivializationAndBlowUp

end QuaternionicProjectiveSpace

end TauCeti
