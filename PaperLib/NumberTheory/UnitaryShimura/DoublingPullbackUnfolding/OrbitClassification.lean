module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import PaperLib.NumberTheory.UnitaryShimura.ZeroLocusLattice
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Garrett--Piatetski-Shapiro--Rallis Double-Coset Orbit Classification

Formalizes the algebraic geometry of the doubling Lagrangian Grassmannian attached to an arbitrary
nondegenerate Hermitian space `(V, H)` over `(K, σ)` and classifies the double cosets
`P(Δ⁺) \ U(V ⊕ (-V)) / (U(V) × U(-V))` following Garrett (1987), Piatetski-Shapiro and Rallis
(1987), J.-S. Li (1992, §3), and Lapid and Rallis (2005, §2).

Given `H : HermitianSpace K σ V`, the doubled space `V × V` carries the split sesquilinear form
`h□(x, y) = h(x₁, y₁) - h(x₂, y₂)`. Self-orthogonal subspaces `L = L^⊥ ≤ V × V`
(`IsDoublingLagrangian H L`) model points of `P(Δ⁺) \ U(V ⊕ (-V))`. Each Lagrangian `L` carries
left and right isotropic kernels `leftKernel L`, `rightKernel L` and factor projections
`leftProj L`, `rightProj L` linked by exact orthogonal duality `leftProj L = (leftKernel L)^⊥`.
The open full-rank stratum (`defectRank L = 0`) consists precisely of graphs `graphSubspace u` of
`H`-isometries `u : V ≃ₗ[K] V`, forming a single `(U(V) × U(V))`-orbit with diagonal stabilizer,
whereas positive defect rank `0 < defectRank L` forces the stabilizer into a proper parabolic
subgroup preserving a nonzero totally isotropic subspace, and vanishes identically when `(V, H)` is
anisotropic. Concrete witnesses on `sig11Space` (`ℚ(√-3)²` of signature `(1, 1)`) and rank-one
definite space over `ℚ(√-3)` establish non-vacuity and sharpness of the anisotropy hypothesis.

## Main declarations

* `UnitaryShimura.DoublingPullback.OrbitClassification.doubledSesqForm`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.doubledOrtho`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.IsDoublingLagrangian`: doubled sesquilinear
  form `h₁ - h₂`, orthogonal complement in `V × V`, and self-orthogonal doubling Lagrangians.
* `UnitaryShimura.DoublingPullback.OrbitClassification.IsTotallyIsotropic`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.leftKernel`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.rightKernel`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.leftProj`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.rightProj`: totally isotropic subspaces,
  left/right kernels, and left/right factor projections of `L ≤ V × V`.
* `UnitaryShimura.DoublingPullback.OrbitClassification.finrank_add_finrank_orthoCompl`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.orthoCompl_orthoCompl`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.leftProj_eq_orthoCompl_leftKernel`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.rightProj_eq_orthoCompl_rightKernel`:
  orthogonal dimension formula, biduality `(W^⊥)^⊥ = W`, and exact projection-kernel duality.
* `UnitaryShimura.DoublingPullback.OrbitClassification.graphSubspace`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.isDoublingLagrangian_graphSubspace_iff`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.lagrangian_eq_graph_iff`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.lagrangian_eq_graph_iff_of_finiteDimensional`
  : graph subspaces and exact characterization of full-rank doubling Lagrangians by `H`-isometries.
* `UnitaryShimura.DoublingPullback.OrbitClassification.prodAct`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.IsOpenDoublingOrbit`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.defectRank`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.transitivity_openDoublingOrbit`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.stabilizer_projects_to_parabolic`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.all_lagrangians_open_of_anisotropic`:
  product unitary action, single open double-coset theorem, parabolic boundary stabilizer
  projection, and anisotropic collapse of boundary orbits.
* `UnitaryShimura.DoublingPullback.OrbitClassification.sig11OpenWitness`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.sig11BdryWitness`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.isDoublingLagrangian_sig11BdryWitness`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.sig11BdryWitness_not_in_open_orbit`,
  `UnitaryShimura.DoublingPullback.OrbitClassification.defectRank_eq_zero_of_rank1_quadNeg3`:
  explicit open and boundary doubling Lagrangians on `ℚ(√-3)²` of signature `(1, 1)` and rank-one
  anisotropic collapse over `ℚ(√-3)`.
-/

@[expose] public section

namespace UnitaryShimura.DoublingPullback.OrbitClassification

/-! ### Doubled Hermitian Form, Orthogonal Complements, and Doubling Lagrangians -/

section DoubledHermitian

variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The split doubled sesquilinear form `h□(x, y) = h(x₁, y₁) - h(x₂, y₂)` on `V × V` attached to
`H : HermitianSpace K σ V` (`\label{def:us-oc-doubled-lagrangian}`). -/
def doubledSesqForm (H : HermitianSpace K σ V) (x y : V × V) : K :=
  H.form x.1 y.1 - H.form x.2 y.2

/-- Defining formula for `doubledSesqForm` (`\label{def:us-oc-doubled-lagrangian}`). -/
@[scoped simp]
theorem doubledSesqForm_apply (H : HermitianSpace K σ V) (x y : V × V) :
    doubledSesqForm H x y = H.form x.1 y.1 - H.form x.2 y.2 := rfl

/-- Left vanishing of `doubledSesqForm` at `0`. -/
theorem doubledSesqForm_zero_left (H : HermitianSpace K σ V) (y : V × V) :
    doubledSesqForm H 0 y = 0 := by
  rw [doubledSesqForm_apply, Prod.fst_zero, Prod.snd_zero]
  rw [H.form_zero_left, H.form_zero_left, sub_self]

/-- Right vanishing of `doubledSesqForm` at `0`. -/
theorem doubledSesqForm_zero_right (H : HermitianSpace K σ V) (x : V × V) :
    doubledSesqForm H x 0 = 0 := by
  rw [doubledSesqForm_apply, Prod.fst_zero, Prod.snd_zero]
  rw [H.form_zero_right, H.form_zero_right, sub_self]

/-- Left additivity of `doubledSesqForm`. -/
theorem doubledSesqForm_add_left (H : HermitianSpace K σ V) (x₁ x₂ y : V × V) :
    doubledSesqForm H (x₁ + x₂) y = doubledSesqForm H x₁ y + doubledSesqForm H x₂ y := by
  rw [doubledSesqForm_apply, doubledSesqForm_apply, doubledSesqForm_apply]
  rw [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
  ring

/-- Right additivity of `doubledSesqForm`. -/
theorem doubledSesqForm_add_right (H : HermitianSpace K σ V) (x y₁ y₂ : V × V) :
    doubledSesqForm H x (y₁ + y₂) = doubledSesqForm H x y₁ + doubledSesqForm H x y₂ := by
  rw [doubledSesqForm_apply, doubledSesqForm_apply, doubledSesqForm_apply]
  rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
  ring

/-- Left `K`-linearity of `doubledSesqForm`. -/
theorem doubledSesqForm_smul_left (H : HermitianSpace K σ V) (a : K) (x y : V × V) :
    doubledSesqForm H (a • x) y = a * doubledSesqForm H x y := by
  rw [doubledSesqForm_apply, doubledSesqForm_apply, Prod.smul_fst, Prod.smul_snd]
  rw [H.form_smul_left, H.form_smul_left]
  ring

/-- Right `σ`-semilinearity of `doubledSesqForm`. -/
theorem doubledSesqForm_smul_right (H : HermitianSpace K σ V) (a : K) (x y : V × V) :
    doubledSesqForm H x (a • y) = σ a * doubledSesqForm H x y := by
  rw [doubledSesqForm_apply, doubledSesqForm_apply, Prod.smul_fst, Prod.smul_snd]
  rw [H.form_smul_right, H.form_smul_right]
  ring

/-- Hermitian `σ`-symmetry of `doubledSesqForm`. -/
theorem doubledSesqForm_symm (H : HermitianSpace K σ V) (x y : V × V) :
    doubledSesqForm H y x = σ (doubledSesqForm H x y) := by
  rw [doubledSesqForm_apply, doubledSesqForm_apply, H.symm x.1 y.1, H.symm x.2 y.2, map_sub]

/-- Left nondegeneracy of `doubledSesqForm` on `V × V`. -/
theorem doubledSesqForm_nondegenerate (H : HermitianSpace K σ V) {x : V × V}
    (hx : ∀ y : V × V, doubledSesqForm H x y = 0) : x = 0 := by
  have hx1 : x.1 = 0 := by
    refine H.nondegenerate x.1 fun y₁ ↦ ?_
    have h0 := hx (y₁, 0)
    rw [doubledSesqForm_apply, H.form_zero_right, sub_zero] at h0
    exact h0
  have hx2 : x.2 = 0 := by
    refine H.nondegenerate x.2 fun y₂ ↦ ?_
    have h0 := hx (0, y₂)
    rw [doubledSesqForm_apply, H.form_zero_right, zero_sub, neg_eq_zero] at h0
    exact h0
  exact Prod.ext hx1 hx2

/-- Internal packaging of `(V × V, doubledSesqForm H)` as a `HermitianSpace K σ (V × V)`. -/
private def doubledSpace (H : HermitianSpace K σ V) : HermitianSpace K σ (V × V) where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ doubledSesqForm H x y
          map_add' := fun y₁ y₂ ↦ doubledSesqForm_add_right H x y₁ y₂
          map_smul' := fun a y ↦ by
            rw [doubledSesqForm_smul_right, smul_eq_mul]
            rfl }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        exact doubledSesqForm_add_left H x₁ x₂ y
      map_smul' := fun a x ↦ by
        ext y
        change doubledSesqForm H (a • x) y = a * doubledSesqForm H x y
        exact doubledSesqForm_smul_left H a x y }
  symm := doubledSesqForm_symm H
  nondegenerate := fun _ hx ↦ doubledSesqForm_nondegenerate H hx

/-- The orthogonal complement `L^⊥ = {x ∈ V × V | ∀ y ∈ L, h□(y, x) = 0}` with respect to the
doubled sesquilinear form (`\label{def:us-oc-doubled-lagrangian}`). -/
def doubledOrtho (H : HermitianSpace K σ V) (L : Submodule K (V × V)) :
    Submodule K (V × V) where
  carrier := {x : V × V | ∀ y ∈ L, doubledSesqForm H y x = 0}
  zero_mem' := fun y _ ↦ doubledSesqForm_zero_right H y
  add_mem' := fun {x₁ x₂} hx₁ hx₂ y hy ↦ by
    rw [doubledSesqForm_add_right, hx₁ y hy, hx₂ y hy, add_zero]
  smul_mem' := fun c {x} hx y hy ↦ by
    rw [doubledSesqForm_smul_right, hx y hy, mul_zero]

/-- Membership in `doubledOrtho H L` (`\label{def:us-oc-doubled-lagrangian}`). -/
@[scoped simp]
theorem mem_doubledOrtho_iff (H : HermitianSpace K σ V) {L : Submodule K (V × V)}
    {x : V × V} : x ∈ doubledOrtho H L ↔ ∀ y ∈ L, doubledSesqForm H y x = 0 := Iff.rfl

/-- Symmetric left-slot characterization of membership in `doubledOrtho H L`. -/
theorem mem_doubledOrtho_iff_left (H : HermitianSpace K σ V) {L : Submodule K (V × V)}
    {x : V × V} : x ∈ doubledOrtho H L ↔ ∀ y ∈ L, doubledSesqForm H x y = 0 := by
  rw [mem_doubledOrtho_iff]
  constructor
  · intro hx y hy
    rw [doubledSesqForm_symm, hx y hy, map_zero]
  · intro hx y hy
    apply σ.injective
    rw [← doubledSesqForm_symm, hx y hy, map_zero]

private theorem doubledOrtho_eq_doubledSpace_orthoCompl (H : HermitianSpace K σ V)
    (L : Submodule K (V × V)) :
    doubledOrtho H L = (doubledSpace H).orthoCompl L := rfl

/-- A `K`-subspace `L ≤ V × V` is a **doubling Lagrangian** if it is self-orthogonal under
`doubledSesqForm H`, i.e., `doubledOrtho H L = L` (`\label{def:us-oc-doubled-lagrangian}`). -/
def IsDoublingLagrangian (H : HermitianSpace K σ V) (L : Submodule K (V × V)) : Prop :=
  doubledOrtho H L = L

/-- Unfolding characterization of `IsDoublingLagrangian`
(`\label{def:us-oc-doubled-lagrangian}`). -/
theorem isDoublingLagrangian_iff {H : HermitianSpace K σ V} {L : Submodule K (V × V)} :
    IsDoublingLagrangian H L ↔ doubledOrtho H L = L := Iff.rfl

/-- Every doubling Lagrangian is totally isotropic for `doubledSesqForm H`. -/
theorem doubledSesqForm_eq_zero_of_lagrangian {H : HermitianSpace K σ V}
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) {x y : V × V}
    (hx : x ∈ L) (hy : y ∈ L) : doubledSesqForm H x y = 0 := by
  have hy_orth : y ∈ doubledOrtho H L := by
    rw [hL]
    exact hy
  exact hy_orth x hx

/-- A `K`-subspace `W ≤ V` is **totally isotropic** for `H` if `h(x, y) = 0` for all `x, y ∈ W`
(`\label{def:us-oc-totally-isotropic}`). -/
def IsTotallyIsotropic (H : HermitianSpace K σ V) (W : Submodule K V) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, H.form x y = 0

/-- Total isotropy of `W ≤ V` is equivalent to the inclusion `W ≤ H.orthoCompl W`
(`\label{def:us-oc-totally-isotropic}`). -/
theorem isTotallyIsotropic_iff_le_orthoCompl {H : HermitianSpace K σ V} {W : Submodule K V} :
    IsTotallyIsotropic H W ↔ W ≤ H.orthoCompl W := by
  constructor
  · intro hW y hy
    rw [H.mem_orthoCompl_iff]
    intro x hx
    exact hW x hx y hy
  · intro hle x hx y hy
    have hy_orth : y ∈ H.orthoCompl W := hle hy
    rw [H.mem_orthoCompl_iff] at hy_orth
    exact hy_orth x hx

/-- The zero subspace `⊥ ≤ V` is unconditionally totally isotropic
(`\label{def:us-oc-totally-isotropic}`). -/
theorem isTotallyIsotropic_bot (H : HermitianSpace K σ V) :
    IsTotallyIsotropic H ⊥ := by
  intro x hx y _
  rw [Submodule.mem_bot] at hx
  rw [hx, H.form_zero_left]

/-! ### Orthogonal Dimension Formula and Double-Orthogonal Involution -/

/-- Orthogonal complement of `⊥` in `H` is `⊤`. -/
@[scoped simp]
theorem orthoCompl_bot (H : HermitianSpace K σ V) : H.orthoCompl ⊥ = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [H.mem_orthoCompl_iff]
  intro w hw
  rw [Submodule.mem_bot] at hw
  rw [hw, H.form_zero_left]

/-- Orthogonal complement of `⊤` in `H` is `⊥` by nondegeneracy. -/
@[scoped simp]
theorem orthoCompl_top (H : HermitianSpace K σ V) : H.orthoCompl ⊤ = ⊥ := by
  ext v
  rw [H.mem_orthoCompl_iff, Submodule.mem_bot]
  constructor
  · intro hv
    exact H.nondegenerate_right fun w ↦ hv w Submodule.mem_top
  · intro hv w _
    rw [hv, H.form_zero_right]

/-- Canonical inclusion `W ≤ (W^⊥)^⊥` for any `K`-subspace `W ≤ V`. -/
theorem le_orthoCompl_orthoCompl (H : HermitianSpace K σ V) (W : Submodule K V) :
    W ≤ H.orthoCompl (H.orthoCompl W) := by
  intro w hw
  rw [H.mem_orthoCompl_iff_left]
  intro u hu
  rw [H.mem_orthoCompl_iff] at hu
  exact hu w hw

/-- **Orthogonal dimension formula**: on a finite-dimensional Hermitian space `(V, H)`,
`finrank K W + finrank K (W^⊥) = finrank K V` for every subspace `W ≤ V`
(`\label{lem:us-oc-ortho-involutive}`). -/
theorem finrank_add_finrank_orthoCompl [FiniteDimensional K V] (H : HermitianSpace K σ V)
    (W : Submodule K V) :
    Module.finrank K W + Module.finrank K (H.orthoCompl W) = Module.finrank K V := by
  let m : ℕ := Module.finrank K W
  let bW : Module.Basis (Fin m) K W := Module.finBasis K W
  let evalBasis : V →ₗ[K] (Fin m → K) :=
    { toFun := fun x i ↦ H.form x (bW i).1
      map_add' := fun x₁ x₂ ↦ funext fun i ↦ by
        rw [map_add, LinearMap.add_apply, Pi.add_apply]
      map_smul' := fun a x ↦ funext fun i ↦ by
        rw [H.form_smul_left, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
  have hker : LinearMap.ker evalBasis = H.orthoCompl W := by
    ext x
    rw [LinearMap.mem_ker, H.mem_orthoCompl_iff_left]
    constructor
    · intro hx w hw
      have hw_eq : (∑ i : Fin m, bW.repr ⟨w, hw⟩ i • (bW i).1) = w := by
        have h1 := congrArg W.subtype (bW.sum_repr ⟨w, hw⟩)
        rw [map_sum] at h1
        exact (Finset.sum_congr rfl fun i _ ↦ rfl).trans h1
      rw [← hw_eq, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [H.form_smul_right]
      have hxi : H.form x (bW i).1 = 0 := congrFun hx i
      rw [hxi, mul_zero]
    · intro hx
      ext i
      exact hx (bW i).1 (bW i).2
  have hrange : LinearMap.range evalBasis = ⊤ := by
    rw [eq_top_iff]
    intro u _
    by_contra hu
    let S : Submodule K (Fin m → K) := LinearMap.range evalBasis
    let q : (Fin m → K) ⧸ S := Submodule.mkQ S u
    have hq : q ≠ 0 := by
      intro h0
      change Submodule.mkQ S u = 0 at h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact hu h0
    let bQ := Module.Basis.ofVectorSpace K ((Fin m → K) ⧸ S)
    have hrepr_ne : bQ.repr q ≠ 0 := by
      intro h0
      exact hq (bQ.repr.injective (h0.trans (map_zero bQ.repr).symm))
    have hex_j : ∃ j, bQ.repr q j ≠ 0 := by
      by_contra hall
      apply hrepr_ne
      ext j
      by_contra hj0
      exact hall ⟨j, hj0⟩
    obtain ⟨j, hj⟩ := hex_j
    let φ : (Fin m → K) →ₗ[K] K :=
      { toFun := fun f ↦ bQ.repr (Submodule.mkQ S f) j
        map_add' := fun f₁ f₂ ↦ by
          rw [map_add, map_add, Finsupp.coe_add, Pi.add_apply]
        map_smul' := fun c f ↦ by
          rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply] }
    let d : Fin m → K := fun i ↦ φ (Pi.single i (1 : K))
    have hφ_sum : ∀ f : Fin m → K, φ f = ∑ i : Fin m, f i * d i := fun f ↦ by
      have hf : (∑ i : Fin m, f i • (Pi.single i (1 : K) : Fin m → K)) = f := by
        ext k
        simp [Pi.single_apply]
      conv_lhs => rw [← hf]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hd_zero : ∀ i : Fin m, d i = 0 := by
      have hvec_zero : (∑ i : Fin m, σ.symm (d i) • (bW i).1) = 0 := by
        refine H.nondegenerate_right fun x ↦ ?_
        have hxS : evalBasis x ∈ S := ⟨x, rfl⟩
        have hφx : φ (evalBasis x) = 0 := by
          change bQ.repr (Submodule.mkQ S (evalBasis x)) j = 0
          have hmk0 : Submodule.mkQ S (evalBasis x) = 0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact hxS
          rw [hmk0, map_zero, Finsupp.zero_apply]
        rw [hφ_sum (evalBasis x)] at hφx
        rw [map_sum, ← hφx]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [H.form_smul_right, σ.apply_symm_apply]
        exact mul_comm _ _
      have hW_zero : (∑ i : Fin m, σ.symm (d i) • bW i) = 0 := by
        apply Subtype.ext
        have h1 : W.subtype (∑ i : Fin m, σ.symm (d i) • bW i) =
            ∑ i : Fin m, σ.symm (d i) • (bW i).1 := map_sum W.subtype _ _
        exact h1.trans hvec_zero
      intro i
      have hrep_i : σ.symm (d i) = 0 :=
        Fintype.linearIndependent_iff.mp bW.linearIndependent (fun j ↦ σ.symm (d j)) hW_zero i
      have hsymm := congrArg σ hrep_i
      rw [σ.apply_symm_apply, map_zero] at hsymm
      exact hsymm
    have hφu : φ u = 0 := by
      rw [hφ_sum u]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hd_zero i, mul_zero]
    exact hj hφu
  have hrn := LinearMap.finrank_range_add_finrank_ker evalBasis
  rw [hrange, hker, finrank_top, Module.finrank_fin_fun] at hrn
  exact hrn

/-- **Double-orthogonal involution**: `(W^⊥)^⊥ = W` on any finite-dimensional Hermitian space
(`\label{lem:us-oc-ortho-involutive}`). -/
theorem orthoCompl_orthoCompl [FiniteDimensional K V] (H : HermitianSpace K σ V)
    (W : Submodule K V) :
    H.orthoCompl (H.orthoCompl W) = W := by
  have h1 := finrank_add_finrank_orthoCompl H W
  have h2 := finrank_add_finrank_orthoCompl H (H.orthoCompl W)
  have hdim : Module.finrank K W = Module.finrank K (H.orthoCompl (H.orthoCompl W)) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq (le_orthoCompl_orthoCompl H W) hdim).symm

/-- Dimension formula for `doubledOrtho H L` on finite-dimensional `V`. -/
theorem finrank_add_finrank_doubledOrtho [FiniteDimensional K V] (H : HermitianSpace K σ V)
    (L : Submodule K (V × V)) :
    Module.finrank K L + Module.finrank K (doubledOrtho H L) = 2 * Module.finrank K V := by
  rw [doubledOrtho_eq_doubledSpace_orthoCompl]
  rw [finrank_add_finrank_orthoCompl (doubledSpace H) L]
  rw [Module.finrank_prod, two_mul]

/-- Every doubling Lagrangian `L ≤ V × V` has `K`-dimension equal to `finrank K V`
(`\label{lem:us-oc-ortho-involutive}`). -/
theorem finrank_of_isDoublingLagrangian [FiniteDimensional K V] {H : HermitianSpace K σ V}
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    Module.finrank K L = Module.finrank K V := by
  have hsum := finrank_add_finrank_doubledOrtho H L
  rw [hL] at hsum
  omega

/-- Any totally isotropic subspace `L ≤ doubledOrtho H L` of half dimension `finrank K V` is a
doubling Lagrangian (`\label{lem:us-oc-ortho-involutive}`). -/
theorem isDoublingLagrangian_of_totallyIsotropic_finrank [FiniteDimensional K V]
    {H : HermitianSpace K σ V} {L : Submodule K (V × V)}
    (hiso : L ≤ doubledOrtho H L) (hdim : Module.finrank K L = Module.finrank K V) :
    IsDoublingLagrangian H L := by
  rw [isDoublingLagrangian_iff]
  have hsum := finrank_add_finrank_doubledOrtho H L
  have hd : Module.finrank K L = Module.finrank K (doubledOrtho H L) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hiso hd).symm

end DoubledHermitian

/-! ### Left and Right Kernels, Factor Projections, Graphs, and Product Action -/

section PureSubspaceOps

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The left kernel `κ₁(L) = {v ∈ V | (v, 0) ∈ L}` of `L ≤ V × V`
(`\label{def:us-oc-kernels-projections}`). -/
def leftKernel (L : Submodule K (V × V)) : Submodule K V :=
  L.comap (LinearMap.inl K V V)

/-- The right kernel `κ₂(L) = {v ∈ V | (0, v) ∈ L}` of `L ≤ V × V`
(`\label{def:us-oc-kernels-projections}`). -/
def rightKernel (L : Submodule K (V × V)) : Submodule K V :=
  L.comap (LinearMap.inr K V V)

/-- The left factor projection `pr₁(L)` of `L ≤ V × V`
(`\label{def:us-oc-kernels-projections}`). -/
def leftProj (L : Submodule K (V × V)) : Submodule K V :=
  Submodule.map (LinearMap.fst K V V) L

/-- The right factor projection `pr₂(L)` of `L ≤ V × V`
(`\label{def:us-oc-kernels-projections}`). -/
def rightProj (L : Submodule K (V × V)) : Submodule K V :=
  Submodule.map (LinearMap.snd K V V) L

/-- Membership in `leftKernel L` (`\label{def:us-oc-kernels-projections}`). -/
@[scoped simp]
theorem mem_leftKernel_iff {L : Submodule K (V × V)} {v : V} :
    v ∈ leftKernel L ↔ (v, (0 : V)) ∈ L := Iff.rfl

/-- Membership in `rightKernel L` (`\label{def:us-oc-kernels-projections}`). -/
@[scoped simp]
theorem mem_rightKernel_iff {L : Submodule K (V × V)} {v : V} :
    v ∈ rightKernel L ↔ ((0 : V), v) ∈ L := Iff.rfl

/-- Membership in `leftProj L` (`\label{def:us-oc-kernels-projections}`). -/
@[scoped simp]
theorem mem_leftProj_iff {L : Submodule K (V × V)} {v : V} :
    v ∈ leftProj L ↔ ∃ w : V, (v, w) ∈ L := by
  change v ∈ Submodule.map (LinearMap.fst K V V) L ↔ ∃ w : V, (v, w) ∈ L
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, hx, rfl⟩
    exact ⟨x₂, hx⟩
  · rintro ⟨w, hw⟩
    exact ⟨(v, w), hw, rfl⟩

/-- Membership in `rightProj L` (`\label{def:us-oc-kernels-projections}`). -/
@[scoped simp]
theorem mem_rightProj_iff {L : Submodule K (V × V)} {w : V} :
    w ∈ rightProj L ↔ ∃ v : V, (v, w) ∈ L := by
  change w ∈ Submodule.map (LinearMap.snd K V V) L ↔ ∃ v : V, (v, w) ∈ L
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, hx, rfl⟩
    exact ⟨x₁, hx⟩
  · rintro ⟨v, hv⟩
    exact ⟨(v, w), hv, rfl⟩

/-- Rank-nullity identity `finrank K (leftProj L) + finrank K (rightKernel L) = finrank K L`
for any subspace `L ≤ V × V` on finite-dimensional `V`. -/
theorem finrank_leftProj_add_finrank_rightKernel [FiniteDimensional K V]
    (L : Submodule K (V × V)) :
    Module.finrank K (leftProj L) + Module.finrank K (rightKernel L) = Module.finrank K L := by
  let fstL : L →ₗ[K] V := (LinearMap.fst K V V).domRestrict L
  have hrange : LinearMap.range fstL = leftProj L := by
    ext v
    rw [LinearMap.mem_range, mem_leftProj_iff]
    constructor
    · rintro ⟨⟨⟨x₁, x₂⟩, hx⟩, rfl⟩
      exact ⟨x₂, hx⟩
    · rintro ⟨w, hw⟩
      exact ⟨⟨(v, w), hw⟩, rfl⟩
  let eKer : rightKernel L ≃ₗ[K] LinearMap.ker fstL :=
    { toFun := fun v ↦ ⟨⟨(0, v.1), v.2⟩, rfl⟩
      invFun := fun z ↦
        ⟨z.1.1.2, by
          have hz0 : z.1.1.1 = 0 := z.2
          have hmem : (z.1.1.1, z.1.1.2) ∈ L := z.1.2
          rwa [hz0] at hmem⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (zero_add (0 : V)).symm rfl
      map_smul' := fun c v ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (smul_zero c).symm rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hz0 : z.1.1.1 = 0 := z.2
        exact Prod.ext hz0.symm rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker fstL
  rw [hrange, ← eKer.finrank_eq] at hrn
  exact hrn

/-- The graph subspace `Γ(u) = {(v, u v) | v ∈ V} ≤ V × V` of a `K`-linear equivalence
`u : V ≃ₗ[K] V` (`\label{def:us-oc-graph-subspace}`). -/
def graphSubspace (u : V ≃ₗ[K] V) : Submodule K (V × V) where
  carrier := {x : V × V | x.2 = u x.1}
  zero_mem' := by
    change (0 : V) = u 0
    rw [map_zero]
  add_mem' := fun {x y} hx hy ↦ by
    change x.2 + y.2 = u (x.1 + y.1)
    rw [map_add, ← hx, ← hy]
  smul_mem' := fun c {x} hx ↦ by
    change c • x.2 = u (c • x.1)
    rw [map_smul, ← hx]

/-- Membership in `graphSubspace u` (`\label{def:us-oc-graph-subspace}`). -/
@[scoped simp]
theorem mem_graphSubspace_iff {u : V ≃ₗ[K] V} {x : V × V} :
    x ∈ graphSubspace u ↔ x.2 = u x.1 := Iff.rfl

/-- Two `K`-linear equivalences have equal graph subspaces if and only if they are equal. -/
theorem graphSubspace_inj {u₁ u₂ : V ≃ₗ[K] V} (h : graphSubspace u₁ = graphSubspace u₂) :
    u₁ = u₂ := by
  ext v
  have hmem : (v, u₁ v) ∈ graphSubspace u₁ := rfl
  rw [h, mem_graphSubspace_iff] at hmem
  exact hmem

/-- Left kernel of `graphSubspace u` is `⊥` (`\label{prop:us-oc-graph-lagrangian-iff}`). -/
@[scoped simp]
theorem leftKernel_graphSubspace (u : V ≃ₗ[K] V) :
    leftKernel (graphSubspace u) = ⊥ := by
  ext v
  rw [mem_leftKernel_iff, mem_graphSubspace_iff, Submodule.mem_bot]
  constructor
  · intro hv
    exact u.injective (hv.symm.trans (map_zero u).symm)
  · intro hv
    rw [hv, map_zero]

/-- Right kernel of `graphSubspace u` is `⊥` (`\label{prop:us-oc-graph-lagrangian-iff}`). -/
@[scoped simp]
theorem rightKernel_graphSubspace (u : V ≃ₗ[K] V) :
    rightKernel (graphSubspace u) = ⊥ := by
  ext v
  rw [mem_rightKernel_iff, mem_graphSubspace_iff, Submodule.mem_bot, map_zero]

/-- Left projection of `graphSubspace u` is `⊤` (`\label{prop:us-oc-graph-lagrangian-iff}`). -/
@[scoped simp]
theorem leftProj_graphSubspace (u : V ≃ₗ[K] V) :
    leftProj (graphSubspace u) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_leftProj_iff]
  exact ⟨u v, rfl⟩

/-- Right projection of `graphSubspace u` is `⊤` (`\label{prop:us-oc-graph-lagrangian-iff}`). -/
@[scoped simp]
theorem rightProj_graphSubspace (u : V ≃ₗ[K] V) :
    rightProj (graphSubspace u) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [mem_rightProj_iff]
  exact ⟨u.symm w, (u.apply_symm_apply w).symm⟩

/-- The componentwise product action `(g₁, g₂) · L = {(g₁ v₁, g₂ v₂) | (v₁, v₂) ∈ L}` of
`g₁, g₂ : V ≃ₗ[K] V` on subspaces of `V × V` (`\label{def:us-oc-prod-act-open-orbit}`). -/
def prodAct (g₁ g₂ : V ≃ₗ[K] V) (L : Submodule K (V × V)) : Submodule K (V × V) :=
  Submodule.map (g₁.prodCongr g₂).toLinearMap L

/-- Membership in `prodAct g₁ g₂ L` (`\label{def:us-oc-prod-act-open-orbit}`). -/
@[scoped simp]
theorem mem_prodAct_iff {g₁ g₂ : V ≃ₗ[K] V} {L : Submodule K (V × V)} {x : V × V} :
    x ∈ prodAct g₁ g₂ L ↔ (g₁.symm x.1, g₂.symm x.2) ∈ L := by
  change x ∈ Submodule.map (g₁.prodCongr g₂).toLinearMap L ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨y₁, y₂⟩, hy, rfl⟩
    change (g₁.symm (g₁ y₁), g₂.symm (g₂ y₂)) ∈ L
    rwa [g₁.symm_apply_apply, g₂.symm_apply_apply]
  · intro hx
    refine ⟨(g₁.symm x.1, g₂.symm x.2), hx, ?_⟩
    exact Prod.ext (g₁.apply_symm_apply x.1) (g₂.apply_symm_apply x.2)

/-- Action of `prodAct` on any `graphSubspace u`. -/
theorem prodAct_graphSubspace (g₁ g₂ u : V ≃ₗ[K] V) :
    prodAct g₁ g₂ (graphSubspace u) = graphSubspace ((g₁.symm.trans u).trans g₂) := by
  ext ⟨x₁, x₂⟩
  rw [mem_prodAct_iff, mem_graphSubspace_iff, mem_graphSubspace_iff]
  change g₂.symm x₂ = u (g₁.symm x₁) ↔ x₂ = g₂ (u (g₁.symm x₁))
  constructor
  · intro h
    have h2 := congrArg g₂ h
    rwa [g₂.apply_symm_apply] at h2
  · intro h
    rw [h, g₂.symm_apply_apply]

/-- Equivariance of `leftKernel` under `prodAct`:
`leftKernel ((g₁, g₂) · L) = g₁ (leftKernel L)` (`\label{lem:us-oc-prod-act-invariance}`). -/
theorem leftKernel_prodAct (g₁ g₂ : V ≃ₗ[K] V) (L : Submodule K (V × V)) :
    leftKernel (prodAct g₁ g₂ L) = Submodule.map g₁.toLinearMap (leftKernel L) := by
  ext v
  rw [mem_leftKernel_iff, mem_prodAct_iff, map_zero, Submodule.mem_map]
  constructor
  · intro hv
    exact ⟨g₁.symm v, hv, g₁.apply_symm_apply v⟩
  · rintro ⟨w, hw, rfl⟩
    change (g₁.symm (g₁ w), (0 : V)) ∈ L
    rwa [g₁.symm_apply_apply]

/-- Equivariance of `rightKernel` under `prodAct`:
`rightKernel ((g₁, g₂) · L) = g₂ (rightKernel L)`. -/
theorem rightKernel_prodAct (g₁ g₂ : V ≃ₗ[K] V) (L : Submodule K (V × V)) :
    rightKernel (prodAct g₁ g₂ L) = Submodule.map g₂.toLinearMap (rightKernel L) := by
  ext v
  rw [mem_rightKernel_iff, mem_prodAct_iff, map_zero, Submodule.mem_map]
  constructor
  · intro hv
    exact ⟨g₂.symm v, hv, g₂.apply_symm_apply v⟩
  · rintro ⟨w, hw, rfl⟩
    change ((0 : V), g₂.symm (g₂ w)) ∈ L
    rwa [g₂.symm_apply_apply]

/-- Equivariance of `leftProj` under `prodAct`. -/
theorem leftProj_prodAct (g₁ g₂ : V ≃ₗ[K] V) (L : Submodule K (V × V)) :
    leftProj (prodAct g₁ g₂ L) = Submodule.map g₁.toLinearMap (leftProj L) := by
  ext v
  rw [mem_leftProj_iff, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw⟩
    rw [mem_prodAct_iff] at hw
    exact ⟨g₁.symm v, mem_leftProj_iff.mpr ⟨g₂.symm w, hw⟩, g₁.apply_symm_apply v⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw⟩ := mem_leftProj_iff.mp hu
    refine ⟨g₂ w, ?_⟩
    rw [mem_prodAct_iff]
    change (g₁.symm (g₁ u), g₂.symm (g₂ w)) ∈ L
    rwa [g₁.symm_apply_apply, g₂.symm_apply_apply]

/-- Equivariance of `rightProj` under `prodAct`. -/
theorem rightProj_prodAct (g₁ g₂ : V ≃ₗ[K] V) (L : Submodule K (V × V)) :
    rightProj (prodAct g₁ g₂ L) = Submodule.map g₂.toLinearMap (rightProj L) := by
  ext w
  rw [mem_rightProj_iff, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv⟩
    rw [mem_prodAct_iff] at hv
    exact ⟨g₂.symm w, mem_rightProj_iff.mpr ⟨g₁.symm v, hv⟩, g₂.apply_symm_apply w⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := mem_rightProj_iff.mp hu
    refine ⟨g₁ v, ?_⟩
    rw [mem_prodAct_iff]
    change (g₁.symm (g₁ v), g₂.symm (g₂ u)) ∈ L
    rwa [g₁.symm_apply_apply, g₂.symm_apply_apply]

/-- Stabilizer of `Δ⁺ = graphSubspace (LinearEquiv.refl K V)` under `prodAct` is the diagonal
`g₁ = g₂` (`\label{thm:us-oc-open-orbit-transitivity}`). -/
theorem prodAct_diag_eq_diag_iff (g₁ g₂ : V ≃ₗ[K] V) :
    prodAct g₁ g₂ (graphSubspace (LinearEquiv.refl K V)) =
      graphSubspace (LinearEquiv.refl K V) ↔ g₁ = g₂ := by
  rw [prodAct_graphSubspace]
  constructor
  · intro h
    have heq := graphSubspace_inj h
    ext v
    have hv := congrArg (fun f : V ≃ₗ[K] V ↦ f (g₁ v)) heq
    change g₂ (g₁.symm (g₁ v)) = g₁ v at hv
    rw [g₁.symm_apply_apply] at hv
    exact hv.symm
  · rintro rfl
    congr 1
    ext v
    exact g₁.apply_symm_apply v

/-- The **defect rank** `r(L) = finrank K (leftKernel L)` measuring departure of `L ≤ V × V` from
the open full-rank doubling orbit (`\label{def:us-oc-prod-act-open-orbit}`). -/
noncomputable def defectRank (L : Submodule K (V × V)) : ℕ :=
  Module.finrank K (leftKernel L)

/-- Defining formula for `defectRank` (`\label{def:us-oc-prod-act-open-orbit}`). -/
theorem defectRank_def (L : Submodule K (V × V)) :
    defectRank L = Module.finrank K (leftKernel L) := rfl

/-- Defect rank of any `graphSubspace u` is `0`. -/
@[scoped simp]
theorem defectRank_graphSubspace (u : V ≃ₗ[K] V) :
    defectRank (graphSubspace u) = 0 := by
  rw [defectRank_def, leftKernel_graphSubspace, finrank_bot]

/-- `(GL_K(V) × GL_K(V))`-invariance of `defectRank` (`\label{lem:us-oc-prod-act-invariance}`). -/
theorem defectRank_prodAct_eq (g₁ g₂ : V ≃ₗ[K] V) (L : Submodule K (V × V)) :
    defectRank (prodAct g₁ g₂ L) = defectRank L := by
  rw [defectRank_def, defectRank_def, leftKernel_prodAct]
  let e : leftKernel L ≃ₗ[K] Submodule.map g₁.toLinearMap (leftKernel L) :=
    g₁.submoduleMap (leftKernel L)
  exact e.finrank_eq.symm

/-- Upper bound `defectRank L ≤ finrank K V` on finite-dimensional `V`
(`\label{lem:us-oc-prod-act-invariance}`). -/
theorem defectRank_le_finrank [FiniteDimensional K V] (L : Submodule K (V × V)) :
    defectRank L ≤ Module.finrank K V := by
  rw [defectRank_def]
  exact Submodule.finrank_le (leftKernel L)

/-- On finite-dimensional `V`, `defectRank L = 0` if and only if `leftKernel L = ⊥`
(`\label{prop:us-oc-parabolic-stabilizer}`). -/
theorem defectRank_eq_zero_iff_leftKernel_eq_bot [FiniteDimensional K V]
    (L : Submodule K (V × V)) :
    defectRank L = 0 ↔ leftKernel L = ⊥ := by
  rw [defectRank_def]
  exact Submodule.finrank_eq_zero

/-- **Parabolic projection of boundary stabilizers**: every `(g₁, g₂)` stabilizing `L` stabilizes
its left kernel `leftKernel L` (`\label{prop:us-oc-parabolic-stabilizer}`). -/
theorem stabilizer_projects_to_parabolic {g₁ g₂ : V ≃ₗ[K] V} {L : Submodule K (V × V)}
    (hstab : prodAct g₁ g₂ L = L) :
    Submodule.map g₁.toLinearMap (leftKernel L) = leftKernel L := by
  rw [← leftKernel_prodAct g₁ g₂ L, hstab]

end PureSubspaceOps

/-! ### Projection-Kernel Duality, Open Double Coset, and Anisotropic Collapse -/

section OrbitClassificationTheorems

variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The left kernel of any doubling Lagrangian `L` is totally isotropic in `(V, H)`
(`\label{prop:us-oc-kernel-projection-duality}`). -/
theorem isTotallyIsotropic_leftKernel_of_lagrangian {H : HermitianSpace K σ V}
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    IsTotallyIsotropic H (leftKernel L) := by
  intro x hx y hy
  rw [mem_leftKernel_iff] at hx hy
  have h0 := doubledSesqForm_eq_zero_of_lagrangian hL hx hy
  rw [doubledSesqForm_apply, H.form_zero_left, sub_zero] at h0
  exact h0

/-- The right kernel of any doubling Lagrangian `L` is totally isotropic in `(V, H)`
(`\label{prop:us-oc-kernel-projection-duality}`). -/
theorem isTotallyIsotropic_rightKernel_of_lagrangian {H : HermitianSpace K σ V}
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    IsTotallyIsotropic H (rightKernel L) := by
  intro x hx y hy
  rw [mem_rightKernel_iff] at hx hy
  have h0 := doubledSesqForm_eq_zero_of_lagrangian hL hx hy
  rw [doubledSesqForm_apply, H.form_zero_left, zero_sub, neg_eq_zero] at h0
  exact h0

/-- Exact orthogonal identity `leftKernel L = (leftProj L)^⊥` for any doubling Lagrangian `L`
(`\label{prop:us-oc-kernel-projection-duality}`). -/
theorem leftKernel_eq_orthoCompl_leftProj {H : HermitianSpace K σ V}
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    leftKernel L = H.orthoCompl (leftProj L) := by
  ext w
  have hmemL : (w, (0 : V)) ∈ L ↔ (w, (0 : V)) ∈ doubledOrtho H L := by
    rw [hL]
  rw [mem_leftKernel_iff, hmemL, mem_doubledOrtho_iff, H.mem_orthoCompl_iff]
  constructor
  · intro hw u hu
    obtain ⟨v₂, hv₂⟩ := mem_leftProj_iff.mp hu
    have h0 := hw (u, v₂) hv₂
    rw [doubledSesqForm_apply, H.form_zero_right, sub_zero] at h0
    exact h0
  · intro hw y hy
    rw [doubledSesqForm_apply, H.form_zero_right, sub_zero]
    exact hw y.1 (mem_leftProj_iff.mpr ⟨y.2, hy⟩)

/-- Exact orthogonal identity `rightKernel L = (rightProj L)^⊥` for any doubling Lagrangian `L`
(`\label{prop:us-oc-kernel-projection-duality}`). -/
theorem rightKernel_eq_orthoCompl_rightProj {H : HermitianSpace K σ V}
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    rightKernel L = H.orthoCompl (rightProj L) := by
  ext w
  have hmemL : ((0 : V), w) ∈ L ↔ ((0 : V), w) ∈ doubledOrtho H L := by
    rw [hL]
  rw [mem_rightKernel_iff, hmemL, mem_doubledOrtho_iff, H.mem_orthoCompl_iff]
  constructor
  · intro hw u hu
    obtain ⟨v₁, hv₁⟩ := mem_rightProj_iff.mp hu
    have h0 := hw (v₁, u) hv₁
    rw [doubledSesqForm_apply, H.form_zero_right, zero_sub, neg_eq_zero] at h0
    exact h0
  · intro hw y hy
    rw [doubledSesqForm_apply, H.form_zero_right, zero_sub, neg_eq_zero]
    exact hw y.2 (mem_rightProj_iff.mpr ⟨y.1, hy⟩)

/-- Inclusion `leftProj L ≤ (leftKernel L)^⊥` for any doubling Lagrangian `L`
(`\label{prop:us-oc-kernel-projection-duality}`). -/
theorem leftProj_le_orthoCompl_leftKernel {H : HermitianSpace K σ V}
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    leftProj L ≤ H.orthoCompl (leftKernel L) := by
  rw [leftKernel_eq_orthoCompl_leftProj hL]
  exact le_orthoCompl_orthoCompl H (leftProj L)

/-- Inclusion `rightProj L ≤ (rightKernel L)^⊥` for any doubling Lagrangian `L`
(`\label{prop:us-oc-kernel-projection-duality}`). -/
theorem rightProj_le_orthoCompl_rightKernel {H : HermitianSpace K σ V}
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    rightProj L ≤ H.orthoCompl (rightKernel L) := by
  rw [rightKernel_eq_orthoCompl_rightProj hL]
  exact le_orthoCompl_orthoCompl H (rightProj L)

/-- **Exact left projection-kernel duality**: `leftProj L = (leftKernel L)^⊥` when `V` is
finite-dimensional (`\label{prop:us-oc-kernel-projection-duality}`). -/
theorem leftProj_eq_orthoCompl_leftKernel [FiniteDimensional K V] {H : HermitianSpace K σ V}
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    leftProj L = H.orthoCompl (leftKernel L) := by
  rw [leftKernel_eq_orthoCompl_leftProj hL]
  exact (orthoCompl_orthoCompl H (leftProj L)).symm

/-- **Exact right projection-kernel duality**: `rightProj L = (rightKernel L)^⊥` when `V` is
finite-dimensional (`\label{prop:us-oc-kernel-projection-duality}`). -/
theorem rightProj_eq_orthoCompl_rightKernel [FiniteDimensional K V] {H : HermitianSpace K σ V}
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    rightProj L = H.orthoCompl (rightKernel L) := by
  rw [rightKernel_eq_orthoCompl_rightProj hL]
  exact (orthoCompl_orthoCompl H (rightProj L)).symm

/-- Left and right kernels of any doubling Lagrangian have equal `K`-dimension when `V` is
finite-dimensional (`\label{prop:us-oc-kernel-projection-duality}`). -/
theorem finrank_leftKernel_eq_finrank_rightKernel [FiniteDimensional K V]
    {H : HermitianSpace K σ V} {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    Module.finrank K (leftKernel L) = Module.finrank K (rightKernel L) := by
  have h1 := finrank_leftProj_add_finrank_rightKernel L
  rw [finrank_of_isDoublingLagrangian hL] at h1
  have h2 := finrank_add_finrank_orthoCompl H (leftProj L)
  rw [← leftKernel_eq_orthoCompl_leftProj hL] at h2
  omega

/-- **Unitarity criterion for graph subspaces**: `graphSubspace u` is a doubling Lagrangian if
and only if `u` preserves `H` (`\label{prop:us-oc-graph-lagrangian-iff}`). -/
theorem isDoublingLagrangian_graphSubspace_iff (H : HermitianSpace K σ V) (u : V ≃ₗ[K] V) :
    IsDoublingLagrangian H (graphSubspace u) ↔ ∀ x y : V, H.form (u x) (u y) = H.form x y := by
  rw [isDoublingLagrangian_iff]
  constructor
  · intro hL x y
    have hx : (x, u x) ∈ graphSubspace u := rfl
    have hy : (y, u y) ∈ doubledOrtho H (graphSubspace u) := by
      rw [hL]
      exact rfl
    have h0 := hy (x, u x) hx
    rw [doubledSesqForm_apply, sub_eq_zero] at h0
    exact h0.symm
  · intro hu
    apply le_antisymm
    · intro z hz
      rw [mem_graphSubspace_iff]
      have hdiff : z.2 - u z.1 = 0 := by
        refine H.nondegenerate_right fun w ↦ ?_
        have hmem : (u.symm w, u (u.symm w)) ∈ graphSubspace u := rfl
        have h0 := hz (u.symm w, u (u.symm w)) hmem
        rw [doubledSesqForm_apply, ← hu (u.symm w) z.1, u.apply_symm_apply] at h0
        rw [map_sub]
        linear_combination -h0
      exact sub_eq_zero.mp hdiff
    · intro z hz y hy
      rw [mem_graphSubspace_iff] at hz hy
      rw [doubledSesqForm_apply, hz, hy, hu y.1 z.1, sub_self]

/-- Every `H`-preserving `K`-linear equivalence `u : V ≃ₗ[K] V` defines a doubling Lagrangian
`graphSubspace u` (`\label{prop:us-oc-graph-lagrangian-iff}`). -/
theorem isDoublingLagrangian_graphSubspace_of_isometry {H : HermitianSpace K σ V}
    {u : V ≃ₗ[K] V} (hu : ∀ x y : V, H.form (u x) (u y) = H.form x y) :
    IsDoublingLagrangian H (graphSubspace u) :=
  (isDoublingLagrangian_graphSubspace_iff H u).mpr hu

/-- The diagonal subspace `Δ⁺ = graphSubspace (LinearEquiv.refl K V)` is unconditionally a
doubling Lagrangian (`\label{prop:us-oc-graph-lagrangian-iff}`). -/
theorem isDoublingLagrangian_graphSubspace_id (H : HermitianSpace K σ V) :
    IsDoublingLagrangian H (graphSubspace (LinearEquiv.refl K V)) :=
  isDoublingLagrangian_graphSubspace_of_isometry fun _ _ ↦ rfl

/-- **Characterization of full-rank doubling Lagrangians**: for any doubling Lagrangian `L`,
`leftKernel L = ⊥ ∧ leftProj L = ⊤ ∧ rightProj L = ⊤` holds if and only if there exists a unique
`H`-isometry `u : V ≃ₗ[K] V` with `L = graphSubspace u`
(`\label{thm:us-oc-lagrangian-eq-graph}`). -/
theorem lagrangian_eq_graph_iff {H : HermitianSpace K σ V} {L : Submodule K (V × V)}
    (hL : IsDoublingLagrangian H L) :
    (leftKernel L = ⊥ ∧ leftProj L = ⊤ ∧ rightProj L = ⊤) ↔
      ∃! u : V ≃ₗ[K] V, (∀ x y : V, H.form (u x) (u y) = H.form x y) ∧
        L = graphSubspace u := by
  constructor
  · rintro ⟨hlk, hlp, hrp⟩
    have hrk : rightKernel L = ⊥ := by
      rw [rightKernel_eq_orthoCompl_rightProj hL, hrp, orthoCompl_top]
    have hex_w : ∀ v : V, ∃ w : V, (v, w) ∈ L := fun v ↦ by
      have hv : v ∈ leftProj L := hlp.symm ▸ Submodule.mem_top
      exact mem_leftProj_iff.mp hv
    have huniq_w : ∀ {v w₁ w₂ : V}, (v, w₁) ∈ L → (v, w₂) ∈ L → w₁ = w₂ := by
      intro v w₁ w₂ h1 h2
      have hsub : ((0 : V), w₁ - w₂) ∈ L := by
        have hdiff := L.sub_mem h1 h2
        simpa only [Prod.mk_sub_mk, sub_self] using hdiff
      have hmem : w₁ - w₂ ∈ rightKernel L := hsub
      rw [hrk, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    let uMap : V →ₗ[K] V :=
      { toFun := fun v ↦ (hex_w v).choose
        map_add' := fun v₁ v₂ ↦ by
          refine huniq_w (hex_w (v₁ + v₂)).choose_spec ?_
          simpa only [Prod.mk_add_mk] using
            L.add_mem (hex_w v₁).choose_spec (hex_w v₂).choose_spec
        map_smul' := fun c v ↦ by
          change (hex_w (c • v)).choose = c • (hex_w v).choose
          refine huniq_w (hex_w (c • v)).choose_spec ?_
          simpa only [Prod.smul_mk] using L.smul_mem c (hex_w v).choose_spec }
    have huMap_mem : ∀ v : V, (v, uMap v) ∈ L := fun v ↦ (hex_w v).choose_spec
    have huMap_inj : Function.Injective uMap := by
      intro v₁ v₂ heq
      have hmem : (v₁ - v₂, (0 : V)) ∈ L := by
        have hdiff := L.sub_mem (huMap_mem v₁) (huMap_mem v₂)
        simpa only [Prod.mk_sub_mk, heq, sub_self] using hdiff
      have hlk_mem : v₁ - v₂ ∈ leftKernel L := hmem
      rw [hlk, Submodule.mem_bot] at hlk_mem
      exact sub_eq_zero.mp hlk_mem
    have huMap_surj : Function.Surjective uMap := by
      intro w
      have hw : w ∈ rightProj L := hrp.symm ▸ Submodule.mem_top
      obtain ⟨v, hv⟩ := mem_rightProj_iff.mp hw
      exact ⟨v, huniq_w (huMap_mem v) hv⟩
    let u : V ≃ₗ[K] V := LinearEquiv.ofBijective uMap ⟨huMap_inj, huMap_surj⟩
    have hL_eq : L = graphSubspace u := by
      ext ⟨v, w⟩
      rw [mem_graphSubspace_iff]
      constructor
      · intro hvw
        exact huniq_w hvw (huMap_mem v)
      · intro hw_eq
        change w = u v at hw_eq
        rw [hw_eq]
        exact huMap_mem v
    have hu_iso : ∀ x y : V, H.form (u x) (u y) = H.form x y := by
      have hLag : IsDoublingLagrangian H (graphSubspace u) := hL_eq ▸ hL
      exact (isDoublingLagrangian_graphSubspace_iff H u).mp hLag
    refine ⟨u, ⟨hu_iso, hL_eq⟩, ?_⟩
    rintro u' ⟨_, hL_eq'⟩
    exact graphSubspace_inj (hL_eq'.symm.trans hL_eq)
  · rintro ⟨u, ⟨_, rfl⟩, _⟩
    exact ⟨leftKernel_graphSubspace u, leftProj_graphSubspace u, rightProj_graphSubspace u⟩

/-- On finite-dimensional `(V, H)`, `leftKernel L = ⊥` alone characterizes graph doubling
Lagrangians (`\label{thm:us-oc-lagrangian-eq-graph}`). -/
theorem lagrangian_eq_graph_iff_of_finiteDimensional [FiniteDimensional K V]
    {H : HermitianSpace K σ V} {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    leftKernel L = ⊥ ↔
      ∃! u : V ≃ₗ[K] V, (∀ x y : V, H.form (u x) (u y) = H.form x y) ∧
        L = graphSubspace u := by
  rw [← lagrangian_eq_graph_iff hL]
  constructor
  · intro hlk
    have hlp : leftProj L = ⊤ := by
      rw [leftProj_eq_orthoCompl_leftKernel hL, hlk, orthoCompl_bot]
    have hrk_dim : Module.finrank K (rightKernel L) = 0 := by
      rw [← finrank_leftKernel_eq_finrank_rightKernel hL, hlk, finrank_bot]
    have hrk : rightKernel L = ⊥ := Submodule.finrank_eq_zero.mp hrk_dim
    have hrp : rightProj L = ⊤ := by
      rw [rightProj_eq_orthoCompl_rightKernel hL, hrk, orthoCompl_bot]
    exact ⟨hlk, hlp, hrp⟩
  · exact fun h ↦ h.1

/-- `doubledOrtho` commutes with `prodAct g₁ g₂` whenever `g₁` and `g₂` preserve `H`. -/
theorem doubledOrtho_prodAct {H : HermitianSpace K σ V} {g₁ g₂ : V ≃ₗ[K] V}
    (hg₁ : ∀ x y : V, H.form (g₁ x) (g₁ y) = H.form x y)
    (hg₂ : ∀ x y : V, H.form (g₂ x) (g₂ y) = H.form x y)
    (L : Submodule K (V × V)) :
    doubledOrtho H (prodAct g₁ g₂ L) = prodAct g₁ g₂ (doubledOrtho H L) := by
  ext ⟨x₁, x₂⟩
  rw [mem_doubledOrtho_iff, mem_prodAct_iff, mem_doubledOrtho_iff]
  constructor
  · intro hx y hy
    have hmem : (g₁ y.1, g₂ y.2) ∈ prodAct g₁ g₂ L := by
      rw [mem_prodAct_iff]
      change (g₁.symm (g₁ y.1), g₂.symm (g₂ y.2)) ∈ L
      rwa [g₁.symm_apply_apply, g₂.symm_apply_apply]
    have h0 := hx (g₁ y.1, g₂ y.2) hmem
    rw [doubledSesqForm_apply] at h0
    rw [doubledSesqForm_apply]
    have heq1 : H.form y.1 (g₁.symm x₁) = H.form (g₁ y.1) x₁ := by
      rw [← hg₁ y.1 (g₁.symm x₁), g₁.apply_symm_apply]
    have heq2 : H.form y.2 (g₂.symm x₂) = H.form (g₂ y.2) x₂ := by
      rw [← hg₂ y.2 (g₂.symm x₂), g₂.apply_symm_apply]
    rw [heq1, heq2]
    exact h0
  · intro hx y hy
    rw [mem_prodAct_iff] at hy
    have h0 := hx (g₁.symm y.1, g₂.symm y.2) hy
    rw [doubledSesqForm_apply] at h0
    rw [doubledSesqForm_apply]
    have heq1 : H.form y.1 x₁ = H.form (g₁.symm y.1) (g₁.symm x₁) := by
      rw [← hg₁ (g₁.symm y.1) (g₁.symm x₁), g₁.apply_symm_apply, g₁.apply_symm_apply]
    have heq2 : H.form y.2 x₂ = H.form (g₂.symm y.2) (g₂.symm x₂) := by
      rw [← hg₂ (g₂.symm y.2) (g₂.symm x₂), g₂.apply_symm_apply, g₂.apply_symm_apply]
    rw [heq1, heq2]
    exact h0

/-- The `U(V) × U(V)` action preserves doubling Lagrangians
(`\label{lem:us-oc-prod-act-invariance}`). -/
theorem isDoublingLagrangian_prodAct {H : HermitianSpace K σ V} {g₁ g₂ : V ≃ₗ[K] V}
    (hg₁ : ∀ x y : V, H.form (g₁ x) (g₁ y) = H.form x y)
    (hg₂ : ∀ x y : V, H.form (g₂ x) (g₂ y) = H.form x y)
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    IsDoublingLagrangian H (prodAct g₁ g₂ L) := by
  rw [isDoublingLagrangian_iff, doubledOrtho_prodAct hg₁ hg₂ L, hL]

/-- A subspace `L ≤ V × V` lies in the **open doubling orbit** for `H` if `L` is a doubling
Lagrangian with trivial left kernel and surjective left and right factor projections
(`\label{def:us-oc-prod-act-open-orbit}`). -/
def IsOpenDoublingOrbit (H : HermitianSpace K σ V) (L : Submodule K (V × V)) : Prop :=
  IsDoublingLagrangian H L ∧ leftKernel L = ⊥ ∧ leftProj L = ⊤ ∧ rightProj L = ⊤

/-- Unfolding equivalence for `IsOpenDoublingOrbit`
(`\label{def:us-oc-prod-act-open-orbit}`). -/
theorem isOpenDoublingOrbit_iff {H : HermitianSpace K σ V} {L : Submodule K (V × V)} :
    IsOpenDoublingOrbit H L ↔
      IsDoublingLagrangian H L ∧ leftKernel L = ⊥ ∧ leftProj L = ⊤ ∧ rightProj L = ⊤ := Iff.rfl

/-- The diagonal `Δ⁺ = graphSubspace (LinearEquiv.refl K V)` belongs to the open doubling orbit
(`\label{lem:us-oc-prod-act-invariance}`). -/
theorem isOpenDoublingOrbit_diag (H : HermitianSpace K σ V) :
    IsOpenDoublingOrbit H (graphSubspace (LinearEquiv.refl K V)) :=
  ⟨isDoublingLagrangian_graphSubspace_id H,
    leftKernel_graphSubspace _,
    leftProj_graphSubspace _,
    rightProj_graphSubspace _⟩

/-- Every `H`-isometry `u : V ≃ₗ[K] V` produces an open-orbit Lagrangian `graphSubspace u`
(`\label{lem:us-oc-prod-act-invariance}`). -/
theorem isOpenDoublingOrbit_graphSubspace_of_isometry {H : HermitianSpace K σ V}
    {u : V ≃ₗ[K] V} (hu : ∀ x y : V, H.form (u x) (u y) = H.form x y) :
    IsOpenDoublingOrbit H (graphSubspace u) :=
  ⟨isDoublingLagrangian_graphSubspace_of_isometry hu,
    leftKernel_graphSubspace u,
    leftProj_graphSubspace u,
    rightProj_graphSubspace u⟩

/-- Closure of `IsOpenDoublingOrbit H` under `U(V) × U(V)`
(`\label{lem:us-oc-prod-act-invariance}`). -/
theorem isOpenDoublingOrbit_prodAct {H : HermitianSpace K σ V} {g₁ g₂ : V ≃ₗ[K] V}
    (hg₁ : ∀ x y : V, H.form (g₁ x) (g₁ y) = H.form x y)
    (hg₂ : ∀ x y : V, H.form (g₂ x) (g₂ y) = H.form x y)
    {L : Submodule K (V × V)} (hL : IsOpenDoublingOrbit H L) :
    IsOpenDoublingOrbit H (prodAct g₁ g₂ L) := by
  rcases hL with ⟨hLag, hlk, hlp, hrp⟩
  refine ⟨isDoublingLagrangian_prodAct hg₁ hg₂ hLag, ?_, ?_, ?_⟩
  · rw [leftKernel_prodAct, hlk, Submodule.map_bot]
  · rw [leftProj_prodAct, hlp, eq_top_iff]
    intro v _
    exact ⟨g₁.symm v, Submodule.mem_top, g₁.apply_symm_apply v⟩
  · rw [rightProj_prodAct, hrp, eq_top_iff]
    intro w _
    exact ⟨g₂.symm w, Submodule.mem_top, g₂.apply_symm_apply w⟩

/-- **Single open double-coset theorem**: every `L` satisfying `IsOpenDoublingOrbit H L` has the
form `prodAct (LinearEquiv.refl K V) u (graphSubspace (LinearEquiv.refl K V))` for a unique
`H`-isometry `u`, and the stabilizer of `Δ⁺` is the diagonal `g₁ = g₂`
(`\label{thm:us-oc-open-orbit-transitivity}`). -/
theorem transitivity_openDoublingOrbit {H : HermitianSpace K σ V} {L : Submodule K (V × V)}
    (hL : IsOpenDoublingOrbit H L) :
    (∃! u : V ≃ₗ[K] V, (∀ x y : V, H.form (u x) (u y) = H.form x y) ∧
      L = prodAct (LinearEquiv.refl K V) u (graphSubspace (LinearEquiv.refl K V))) ∧
    (∀ g₁ g₂ : V ≃ₗ[K] V,
      prodAct g₁ g₂ (graphSubspace (LinearEquiv.refl K V)) =
        graphSubspace (LinearEquiv.refl K V) ↔ g₁ = g₂) := by
  rcases hL with ⟨hLag, hlk, hlp, hrp⟩
  have hact_eq : ∀ u : V ≃ₗ[K] V,
      prodAct (LinearEquiv.refl K V) u (graphSubspace (LinearEquiv.refl K V)) =
        graphSubspace u := fun u ↦ by
    rw [prodAct_graphSubspace]
    rfl
  simp only [hact_eq]
  exact ⟨(lagrangian_eq_graph_iff hLag).mp ⟨hlk, hlp, hrp⟩, prodAct_diag_eq_diag_iff⟩

/-- On finite-dimensional `(V, H)`, a doubling Lagrangian `L` lies in the open doubling orbit if
and only if `defectRank L = 0` (`\label{prop:us-oc-parabolic-stabilizer}`). -/
theorem isOpenDoublingOrbit_iff_defectRank_eq_zero_of_lagrangian [FiniteDimensional K V]
    {H : HermitianSpace K σ V} {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) :
    IsOpenDoublingOrbit H L ↔ defectRank L = 0 := by
  rw [defectRank_eq_zero_iff_leftKernel_eq_bot]
  rw [lagrangian_eq_graph_iff_of_finiteDimensional hL, ← lagrangian_eq_graph_iff hL]
  rw [isOpenDoublingOrbit_iff]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hL, h.1, h.2.1, h.2.2⟩⟩

/-- Boundary defect dichotomy: if `IsDoublingLagrangian H L` and `0 < defectRank L`, then
`leftKernel L` is a nonzero totally isotropic subspace stabilized by every `(g₁, g₂)` fixing `L`
(`\label{prop:us-oc-parabolic-stabilizer}`). -/
theorem boundary_stabilizer_isotropic_flag [FiniteDimensional K V] {H : HermitianSpace K σ V}
    {L : Submodule K (V × V)} (hL : IsDoublingLagrangian H L) (hpos : 0 < defectRank L) :
    leftKernel L ≠ ⊥ ∧
      IsTotallyIsotropic H (leftKernel L) ∧
      ∀ g₁ g₂ : V ≃ₗ[K] V, prodAct g₁ g₂ L = L →
        Submodule.map g₁.toLinearMap (leftKernel L) = leftKernel L := by
  refine ⟨?_, isTotallyIsotropic_leftKernel_of_lagrangian hL, ?_⟩
  · intro hbot
    rw [← defectRank_eq_zero_iff_leftKernel_eq_bot] at hbot
    omega
  · intro g₁ g₂ hstab
    exact stabilizer_projects_to_parabolic hstab

/-- **Anisotropic collapse theorem**: if `(V, H)` is finite-dimensional and anisotropic
(`∀ v ≠ 0, h(v, v) ≠ 0`), then every doubling Lagrangian `L ≤ V × V` has `leftKernel L = ⊥`,
`defectRank L = 0`, and lies in the single open `(U(V) × U(V))`-orbit
(`\label{thm:us-oc-anisotropic-collapse}`). -/
theorem all_lagrangians_open_of_anisotropic [FiniteDimensional K V] {H : HermitianSpace K σ V}
    (haniso : ∀ v : V, v ≠ 0 → H.form v v ≠ 0) {L : Submodule K (V × V)}
    (hL : IsDoublingLagrangian H L) :
    leftKernel L = ⊥ ∧ defectRank L = 0 ∧ IsOpenDoublingOrbit H L := by
  have hlk : leftKernel L = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hv0
    have hiso := isTotallyIsotropic_leftKernel_of_lagrangian hL v hv v hv
    exact haniso v hv0 hiso
  have hrk : defectRank L = 0 := (defectRank_eq_zero_iff_leftKernel_eq_bot L).mpr hlk
  have hopen : IsOpenDoublingOrbit H L :=
    (isOpenDoublingOrbit_iff_defectRank_eq_zero_of_lagrangian hL).mpr hrk
  exact ⟨hlk, hrk, hopen⟩

end OrbitClassificationTheorems

/-! ### Concrete Open and Boundary Witnesses on `ℚ(√-3)` -/

section QuadNeg3Witnesses

/-- The concrete diagonal open-orbit witness `L_open = Δ⁺` on `sig11Space` over `ℚ(√-3)`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
noncomputable def sig11OpenWitness :
    Submodule QuadNeg3 ((Fin 2 → QuadNeg3) × (Fin 2 → QuadNeg3)) :=
  graphSubspace (LinearEquiv.refl QuadNeg3 (Fin 2 → QuadNeg3))

/-- `sig11OpenWitness` is a doubling Lagrangian for `sig11Space`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
theorem isDoublingLagrangian_sig11OpenWitness :
    IsDoublingLagrangian sig11Space sig11OpenWitness :=
  isDoublingLagrangian_graphSubspace_id sig11Space

/-- `sig11OpenWitness` lies in the open doubling orbit of `sig11Space`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
theorem isOpenDoublingOrbit_sig11OpenWitness :
    IsOpenDoublingOrbit sig11Space sig11OpenWitness :=
  isOpenDoublingOrbit_diag sig11Space

/-- Anti-diagonal graph subspace `Δ⁻ = graphSubspace (-id)` on `sig11Space`, providing a second
distinct concrete open-orbit doubling Lagrangian (`\label{ex:us-oc-quadneg3-witnesses}`). -/
noncomputable def sig11AntiDiagWitness :
    Submodule QuadNeg3 ((Fin 2 → QuadNeg3) × (Fin 2 → QuadNeg3)) :=
  graphSubspace (LinearEquiv.neg QuadNeg3)

/-- `sig11AntiDiagWitness` lies in the open doubling orbit of `sig11Space`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
theorem isOpenDoublingOrbit_sig11AntiDiagWitness :
    IsOpenDoublingOrbit sig11Space sig11AntiDiagWitness := by
  refine isOpenDoublingOrbit_graphSubspace_of_isometry fun x y ↦ ?_
  change sig11Space.form (-x) (-y) = sig11Space.form x y
  rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]

/-- `sig11OpenWitness` has defect rank `0` (`\label{ex:us-oc-quadneg3-witnesses}`). -/
@[scoped simp]
theorem defectRank_sig11OpenWitness :
    defectRank sig11OpenWitness = 0 :=
  defectRank_graphSubspace (LinearEquiv.refl QuadNeg3 (Fin 2 → QuadNeg3))

/-- Explicit nonzero isotropic vector `e_iso = ![1, 1]` in `sig11Space` over `ℚ(√-3)`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
def sig11IsoVec : Fin 2 → QuadNeg3 := ![1, 1]

/-- `sig11IsoVec` is nonzero. -/
theorem sig11IsoVec_ne_zero : sig11IsoVec ≠ 0 := by
  intro h0
  exact one_ne_zero (congrFun h0 0 : (1 : QuadNeg3) = 0)

/-- `sig11IsoVec` has zero Hermitian norm `1² - 1² = 0` in `sig11Space`. -/
theorem sig11Space_form_sig11IsoVec_self :
    sig11Space.form sig11IsoVec sig11IsoVec = 0 := by
  rw [sig11Space_def, diagHermitianSpace_form, Fin.sum_univ_two]
  simp only [sig11IsoVec, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one,
    Units.val_neg, Int.cast_one, Int.cast_neg, map_one]
  ring

/-- The rank-one isotropic line `K · e_iso ≤ K²` in `sig11Space`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
def sig11IsoSpan : Submodule QuadNeg3 (Fin 2 → QuadNeg3) :=
  Submodule.span QuadNeg3 {sig11IsoVec}

/-- `sig11IsoSpan` is totally isotropic in `sig11Space`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
theorem isTotallyIsotropic_sig11IsoSpan :
    IsTotallyIsotropic sig11Space sig11IsoSpan := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [sig11Space.form_smul_left, sig11Space.form_smul_right]
  rw [sig11Space_form_sig11IsoVec_self, mul_zero, mul_zero]

/-- Second linearly independent isotropic vector `![1, -1]` in `sig11Space` over `ℚ(√-3)`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
def sig11NegIsoVec : Fin 2 → QuadNeg3 := ![1, -1]

/-- Complementary rank-one isotropic line `K · ![1, -1] ≤ K²` in `sig11Space`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
def sig11NegIsoSpan : Submodule QuadNeg3 (Fin 2 → QuadNeg3) :=
  Submodule.span QuadNeg3 {sig11NegIsoVec}

/-- `sig11NegIsoSpan` is totally isotropic in `sig11Space`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
theorem isTotallyIsotropic_sig11NegIsoSpan :
    IsTotallyIsotropic sig11Space sig11NegIsoSpan := by
  have hself : sig11Space.form sig11NegIsoVec sig11NegIsoVec = 0 := by
    rw [sig11Space_def, diagHermitianSpace_form, Fin.sum_univ_two]
    simp only [sig11NegIsoVec, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one,
      Units.val_neg, Int.cast_one, Int.cast_neg, map_one, map_neg]
    ring
  intro x hx y hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [sig11Space.form_smul_left, sig11Space.form_smul_right, hself, mul_zero, mul_zero]

/-- `sig11IsoSpan` has `QuadNeg3`-dimension `1`. -/
theorem finrank_sig11IsoSpan :
    Module.finrank QuadNeg3 sig11IsoSpan = 1 :=
  finrank_span_singleton sig11IsoVec_ne_zero

/-- Explicit `r = 1` boundary doubling Lagrangian `(K · e_iso) × (K · e_iso)` on `sig11Space`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
def sig11BdryWitness :
    Submodule QuadNeg3 ((Fin 2 → QuadNeg3) × (Fin 2 → QuadNeg3)) :=
  sig11IsoSpan.prod sig11IsoSpan

/-- `sig11BdryWitness` is a doubling Lagrangian (`L^⊥ = L`) for `sig11Space`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
theorem isDoublingLagrangian_sig11BdryWitness :
    IsDoublingLagrangian sig11Space sig11BdryWitness := by
  refine isDoublingLagrangian_of_totallyIsotropic_finrank ?_ ?_
  · intro x hx y hy
    rw [doubledSesqForm_apply]
    have h1 : sig11Space.form y.1 x.1 = 0 := isTotallyIsotropic_sig11IsoSpan y.1 hy.1 x.1 hx.1
    have h2 : sig11Space.form y.2 x.2 = 0 := isTotallyIsotropic_sig11IsoSpan y.2 hy.2 x.2 hx.2
    rw [h1, h2, sub_self]
  · have hprod : Module.finrank QuadNeg3 sig11BdryWitness =
        Module.finrank QuadNeg3 sig11IsoSpan + Module.finrank QuadNeg3 sig11IsoSpan :=
      (Submodule.prodEquiv sig11IsoSpan sig11IsoSpan).finrank_eq.trans Module.finrank_prod
    rw [hprod, finrank_sig11IsoSpan, Module.finrank_fin_fun]

/-- Left kernel of `sig11BdryWitness` equals `sig11IsoSpan`. -/
@[scoped simp]
theorem leftKernel_sig11BdryWitness :
    leftKernel sig11BdryWitness = sig11IsoSpan := by
  ext v
  rw [mem_leftKernel_iff]
  change v ∈ sig11IsoSpan ∧ (0 : Fin 2 → QuadNeg3) ∈ sig11IsoSpan ↔ v ∈ sig11IsoSpan
  exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, sig11IsoSpan.zero_mem⟩⟩

/-- `sig11BdryWitness` has boundary defect rank `1` (`\label{ex:us-oc-quadneg3-witnesses}`). -/
@[scoped simp]
theorem defectRank_sig11BdryWitness :
    defectRank sig11BdryWitness = 1 := by
  rw [defectRank_def, leftKernel_sig11BdryWitness, finrank_sig11IsoSpan]

/-- **Sharpness counterexample**: `sig11BdryWitness` is a doubling Lagrangian on `sig11Space`
outside the `(U(V) × U(V))`-orbit (indeed outside the `(GL_K(V) × GL_K(V))`-orbit) of
`sig11OpenWitness` (`\label{ex:us-oc-quadneg3-witnesses}`). -/
theorem sig11BdryWitness_not_in_open_orbit :
    ¬ IsOpenDoublingOrbit sig11Space sig11BdryWitness ∧
      ∀ g₁ g₂ : (Fin 2 → QuadNeg3) ≃ₗ[QuadNeg3] (Fin 2 → QuadNeg3),
        prodAct g₁ g₂ sig11OpenWitness ≠ sig11BdryWitness := by
  constructor
  · rw [isOpenDoublingOrbit_iff_defectRank_eq_zero_of_lagrangian
      isDoublingLagrangian_sig11BdryWitness]
    rw [defectRank_sig11BdryWitness]
    exact one_ne_zero
  · intro g₁ g₂ heq
    have hd := congrArg defectRank heq
    rw [defectRank_prodAct_eq, defectRank_sig11OpenWitness, defectRank_sig11BdryWitness] at hd
    exact zero_ne_one hd

/-- Rank-one positive-definite Hermitian space `(K¹, x₀ ȳ₀)` over `ℚ(√-3)`
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
noncomputable def rank1QuadNeg3Space :
    HermitianSpace QuadNeg3 conjNeg3 (Fin 1 → QuadNeg3) :=
  diagHermitianSpace conjNeg3 (involutive_of_ne_one conjNeg3_ne_one) ![1]

/-- Defining formula for `rank1QuadNeg3Space`. -/
theorem rank1QuadNeg3Space_def :
    rank1QuadNeg3Space =
      diagHermitianSpace conjNeg3 (involutive_of_ne_one conjNeg3_ne_one) ![1] := rfl

/-- Anisotropy of `rank1QuadNeg3Space` via nonvanishing of the quadratic field norm on `ℚ(√-3)`. -/
theorem rank1QuadNeg3Space_anisotropic :
    ∀ v : Fin 1 → QuadNeg3, v ≠ 0 → rank1QuadNeg3Space.form v v ≠ 0 := by
  intro v hv
  have hv0 : v 0 ≠ 0 := by
    intro h0
    refine hv (funext fun i ↦ ?_)
    fin_cases i
    exact h0
  rw [rank1QuadNeg3Space_def, diagHermitianSpace_form, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Units.val_one, Int.cast_one, one_mul]
  rw [← algebraMap_norm_eq_mul_conj conjNeg3_ne_one (v 0)]
  exact (map_ne_zero_iff (algebraMap ℚ QuadNeg3) (algebraMap ℚ QuadNeg3).injective).mpr
    (norm_ne_zero_of_ne_zero conjNeg3_ne_one hv0)

/-- On the rank-one anisotropic space `rank1QuadNeg3Space` over `ℚ(√-3)`, every doubling
Lagrangian has `defectRank = 0` and lies in the open orbit
(`\label{ex:us-oc-quadneg3-witnesses}`). -/
theorem defectRank_eq_zero_of_rank1_quadNeg3
    (L : Submodule QuadNeg3 ((Fin 1 → QuadNeg3) × (Fin 1 → QuadNeg3)))
    (hL : IsDoublingLagrangian rank1QuadNeg3Space L) :
    defectRank L = 0 ∧ IsOpenDoublingOrbit rank1QuadNeg3Space L := by
  have hall := all_lagrangians_open_of_anisotropic rank1QuadNeg3Space_anisotropic hL
  exact ⟨hall.2.1, hall.2.2⟩

end QuadNeg3Witnesses

end UnitaryShimura.DoublingPullback.OrbitClassification
