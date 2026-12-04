module

public import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
public import PaperLib.Geometry.HyperplaneArrangement.Regions
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.Chain

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedral Cone Decompositions of ReLU Networks and Arrangement Chambers

Polyhedral cone closure and linear-image/difference operations in arbitrary normed spaces,
chamber-to-cone decompositions of finite real central hyperplane arrangements, exponential bounds
on binomial prefix sums, and inductive polyhedral cone decompositions for iterated ReLU networks:

- **Polyhedral cone operations (`PaperLib.PointedCone`)**: preservation of finite generation under
  linear images (`PaperLib.PointedCone.FG.map_of_orderedSemiring`), finite-dimensional intersections
  via Minkowski–Weyl duality (`PaperLib.PointedCone.FG.inf`), generator-count bounds on
  `PointedCone.linearSpan` (`PaperLib.PointedCone.FG.finrank_linearSpan_le`), topological closedness
  of finitely generated cones in arbitrary (possibly infinite-dimensional) real normed spaces
  (`PaperLib.PointedCone.FG.isClosed_of_normedSpace`), and Minkowski differences
  `C₁ ⊔ C₂.map (-LinearMap.id)` (`PaperLib.PointedCone.coe_sup_map_neg`,
  `PaperLib.PointedCone.FG.sub`, `PaperLib.PointedCone.linearSpan_sup_map_neg`,
  `PaperLib.PointedCone.FG.finrank_linearSpan_sub_le`).
- **Central hyperplane-arrangement chamber cones (`PaperLib.HyperplaneArrangement`)**: central
  arrangements `PaperLib.HyperplaneArrangement.centralArrangement`, closed sign cones
  `PaperLib.HyperplaneArrangement.closedSignCone`, polyhedral finite generation
  `PaperLib.HyperplaneArrangement.closedSignCone_fg`, and full-space covering by top-dimensional
  chamber cones `PaperLib.HyperplaneArrangement.iUnion_closedSignCone_top`.
- **Binomial prefix-sum bounds (`PaperLib.Real`)**: exponential upper bounds
  `PaperLib.Real.sum_choose_le_exp_mul_div_pow` and
  `PaperLib.Real.sum_choose_le_two_mul_exp_mul_div_pow`.
- **Iterated ReLU networks (`PaperLib.Neuromanifold`)**: coordinatewise ReLU evaluation `reluEval`,
  deep ReLU composition `iteratedReLU`, inductive decomposition into finitely many polyhedral
  cones on each of which `iteratedReLU` is linear with Buck–binomial region bound
  `exists_polyhedralCones_iterated_relu` and uniform-width bound
  `exists_polyhedralCones_iterated_relu_of_le`, plus concrete `ℝ²` positive and negative witnesses.

## Main declarations

- `PaperLib.PointedCone.FG.map_of_orderedSemiring`, `PaperLib.PointedCone.FG.inf`,
  `PaperLib.PointedCone.FG.finrank_linearSpan_le`,
  `PaperLib.PointedCone.FG.isClosed_of_normedSpace`, `PaperLib.PointedCone.coe_sup_map_neg`,
  `PaperLib.PointedCone.FG.sub`, `PaperLib.PointedCone.linearSpan_sup_map_neg`,
  `PaperLib.PointedCone.FG.finrank_linearSpan_sub_le`.
- `PaperLib.HyperplaneArrangement.centralArrangement`,
  `PaperLib.HyperplaneArrangement.closedSignCone`,
  `PaperLib.HyperplaneArrangement.mem_closedSignCone_iff`,
  `PaperLib.HyperplaneArrangement.closedSignCone_fg`,
  `PaperLib.HyperplaneArrangement.iUnion_closedSignCone_top`.
- `PaperLib.Real.sum_choose_le_exp_mul_div_pow`,
  `PaperLib.Real.sum_choose_le_two_mul_exp_mul_div_pow`.
- `PaperLib.Neuromanifold.reluEval`, `PaperLib.Neuromanifold.iteratedReLU`,
  `PaperLib.Neuromanifold.exists_polyhedralCones_iterated_relu`,
  `PaperLib.Neuromanifold.exists_polyhedralCones_iterated_relu_of_le`.
- Concrete `ℝ²` witnesses: `PaperLib.PointedCone.nonnegOrthantTwo`,
  `PaperLib.PointedCone.isClosed_nonnegOrthantTwo`, `PaperLib.PointedCone.openUpperHalfCone`,
  `PaperLib.PointedCone.not_isClosed_openUpperHalfCone`,
  `PaperLib.PointedCone.not_fg_openUpperHalfCone`, `PaperLib.Neuromanifold.card_reluTwo_chambers`,
  `PaperLib.Neuromanifold.not_linear_reluEval_two`,
  `PaperLib.Neuromanifold.card_threeConcurrentReLU_chambers_lt`,
  `PaperLib.Neuromanifold.exists_polyhedralCones_reluTwo`.

## References

* G. Montúfar, R. Pascanu, K. Cho, Y. Bengio, *On the Number of Linear Regions of Deep Neural
  Networks*, Adv. Neural Inf. Process. Syst. **27** (2014), arXiv:1402.1869.
* V. L. Klee, *Separation Properties of Convex Cones*, Proc. Amer. Math. Soc. **6** (1955),
  no. 2, 313–318, DOI `10.1090/s0002-9939-1955-0068113-7`.
* J. Matoušek, *Lectures on Discrete Geometry*, Springer, New York, 2002,
  ISBN 978-0-387-95373-1, DOI `10.1007/978-1-4613-0039-7`.
* R. T. Rockafellar, *Convex Analysis*, Princeton Univ. Press, Princeton, NJ, 1970,
  ISBN 0-691-08069-0, DOI `10.1515/9781400873173`.
-/

public section

open scoped Finset Topology
open Filter

/-! ### 1. Polyhedral cone operations, closedness, and Minkowski differences -/

namespace PaperLib.PointedCone

open _root_.PointedCone

section PolyhedralOperations

variable {R E F : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]

/-- The image of a conic hull under an `R`-linear map is the conic hull of the image. -/
theorem map_hull (f : E →ₗ[R] F) (s : Set E) :
    (hull R s).map f = hull R (f '' s) :=
  Submodule.map_span (f.restrictScalars (Nonneg R)) s

/-- The linear image of a finitely generated pointed cone is finitely generated. -/
theorem FG.map_of_orderedSemiring {C : _root_.PointedCone R E} (hC : C.FG) (f : E →ₗ[R] F) :
    (C.map f).FG :=
  Submodule.FG.map (f.restrictScalars (Nonneg R)) hC

end PolyhedralOperations

section DivisionRingSpan

variable {K V : Type*} [DivisionRing K] [PartialOrder K] [IsOrderedRing K]
  [AddCommMonoid V] [Module K V]

/-- The dimension of the linear span of a cone generated by a finite set `s` is at most
`s.card`. -/
theorem FG.finrank_linearSpan_le {C : _root_.PointedCone K V} {s : Finset V}
    (h : C = hull K (s : Set V)) :
    Module.finrank K C.linearSpan ≤ s.card := by
  rw [h, linearSpan_hull]
  exact finrank_span_finset_le_card s

end DivisionRingSpan

section FiniteDimensionalInf

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- The intersection of two finitely generated pointed cones in a finite-dimensional space over a
linearly ordered field is finitely generated. -/
theorem FG.inf {C₁ C₂ : _root_.PointedCone K V} (h₁ : C₁.FG) (h₂ : C₂.FG) : (C₁ ⊓ C₂).FG :=
  ((_root_.PointedCone.fg_iff_dualFG.mp h₁).inf (_root_.PointedCone.fg_iff_dualFG.mp h₂)).fg

end FiniteDimensionalInf

section NormedClosed

/-- Every finitely generated pointed cone in an arbitrary (possibly infinite-dimensional) real
normed space is topologically closed. -/
theorem FG.isClosed_of_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : _root_.PointedCone ℝ E} (hC : C.FG) : IsClosed (C : Set E) := by
  classical
  obtain ⟨s, hs⟩ := hC
  let V : Submodule ℝ E := C.linearSpan
  have _ : Module.Finite ℝ V :=
    Module.Finite.iff_fg.mpr (_root_.PointedCone.FG.linearSpan_fg ⟨s, hs⟩)
  have hEmb := V.subtype.isClosedEmbedding_of_injective (Submodule.ker_subtype V)
  let C' : _root_.PointedCone ℝ V := C.comap V.subtype
  have hmap : C'.map V.subtype = C := by
    ext x
    simp only [_root_.PointedCone.mem_map, _root_.PointedCone.mem_comap,
      Submodule.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right, C']
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨mem_linearSpan_of_mem hx, hx⟩⟩
  let sV : Finset V :=
    s.attach.image fun x ↦ ⟨x.1, mem_linearSpan_of_mem (hs ▸ subset_hull x.2)⟩
  have hC'_eq : hull ℝ (sV : Set V) = C' := by
    apply Submodule.map_injective_of_injective
      (f := V.subtype.restrictScalars (Nonneg ℝ)) (Submodule.subtype_injective V)
    change (hull ℝ (sV : Set V)).map V.subtype = C'.map V.subtype
    rw [hmap, map_hull]
    have himg : V.subtype '' (sV : Set V) = (s : Set E) := by
      ext y
      rw [Set.mem_image]
      constructor
      · rintro ⟨⟨z, hz⟩, hzs, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image] at hzs
        obtain ⟨⟨x, hx⟩, _, hxz⟩ := hzs
        have hzx : z = x := (congrArg Subtype.val hxz).symm
        exact hzx ▸ hx
      · intro hy
        exact ⟨⟨y, mem_linearSpan_of_mem (hs ▸ subset_hull hy)⟩,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
    rw [himg]
    exact hs
  obtain ⟨F, hF⟩ := (_root_.PointedCone.fg_iff_dualFG (C := C')).mp ⟨sV, hC'_eq⟩
  have hC'_set : (C' : Set V) = ⋂ φ : F, {v : V | 0 ≤ φ.1 v} := by
    ext v
    rw [← hF]
    simp
  have hC'_closed : IsClosed (C' : Set V) := by
    rw [hC'_set]
    exact isClosed_iInter fun φ ↦
      isClosed_Ici.preimage φ.1.continuous_of_finiteDimensional
  have hC_set : (C : Set E) = V.subtype '' (C' : Set V) := by
    rw [← hmap, coe_map]
  rw [hC_set]
  exact hEmb.isClosedMap _ hC'_closed

end NormedClosed

section MinkowskiDifference

variable {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- Membership characterization of the Minkowski difference cone `C₁ ⊔ C₂.map (-LinearMap.id)`. -/
theorem mem_sup_map_neg_iff (C₁ C₂ : _root_.PointedCone R E) (z : E) :
    z ∈ C₁ ⊔ C₂.map (-LinearMap.id) ↔ ∃ x ∈ C₁, ∃ y ∈ C₂, x - y = z := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, sub_eq_add_neg x y⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, -y, ⟨y, hy, rfl⟩, (sub_eq_add_neg x y).symm⟩

/-- Underlying set of the Minkowski difference cone `C₁ ⊔ C₂.map (-LinearMap.id)`. -/
theorem coe_sup_map_neg (C₁ C₂ : _root_.PointedCone R E) :
    ((C₁ ⊔ C₂.map (-LinearMap.id) : _root_.PointedCone R E) : Set E) =
      {z | ∃ x ∈ C₁, ∃ y ∈ C₂, x - y = z} := by
  ext z
  exact mem_sup_map_neg_iff C₁ C₂ z

/-- The Minkowski difference of two finitely generated pointed cones is finitely generated. -/
theorem FG.sub {C₁ C₂ : _root_.PointedCone R E} (h₁ : C₁.FG) (h₂ : C₂.FG) :
    (C₁ ⊔ C₂.map (-LinearMap.id)).FG :=
  h₁.sup (h₂.map (-LinearMap.id))

/-- The linear span of the Minkowski difference cone `C₁ ⊔ C₂.map (-LinearMap.id)` is
`C₁.linearSpan ⊔ C₂.linearSpan`. -/
theorem linearSpan_sup_map_neg (C₁ C₂ : _root_.PointedCone R E) :
    (C₁ ⊔ C₂.map (-LinearMap.id)).linearSpan = C₁.linearSpan ⊔ C₂.linearSpan := by
  rw [linearSpan_sup, linearSpan_map]
  congr 1
  ext x
  simp only [Submodule.mem_map, LinearMap.neg_apply, LinearMap.id_apply]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ C₂.linearSpan.neg_mem hy,
    fun hx ↦ ⟨-x, C₂.linearSpan.neg_mem hx, neg_neg x⟩⟩

end MinkowskiDifference

section MinkowskiDifferenceFinrank

variable {K E : Type*} [DivisionRing K] [PartialOrder K] [IsOrderedRing K]
  [AddCommGroup E] [Module K E]

/-- Dimension bound for the linear span of the Minkowski difference of two finitely generated
pointed cones. -/
theorem FG.finrank_linearSpan_sub_le {C₁ C₂ : _root_.PointedCone K E} (h₁ : C₁.FG) (h₂ : C₂.FG) :
    Module.finrank K (C₁ ⊔ C₂.map (-LinearMap.id)).linearSpan ≤
      Module.finrank K C₁.linearSpan + Module.finrank K C₂.linearSpan := by
  rw [linearSpan_sup_map_neg]
  have _ : Module.Finite K C₁.linearSpan :=
    Module.Finite.iff_fg.mpr (_root_.PointedCone.FG.linearSpan_fg h₁)
  have _ : Module.Finite K C₂.linearSpan :=
    Module.Finite.iff_fg.mpr (_root_.PointedCone.FG.linearSpan_fg h₂)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq C₁.linearSpan C₂.linearSpan
  omega

end MinkowskiDifferenceFinrank

end PaperLib.PointedCone

/-! ### 2. Central hyperplane-arrangement chamber-to-cone decomposition -/

namespace PaperLib.HyperplaneArrangement

open _root_.HyperplaneArrangement

section CentralCones

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The central real hyperplane arrangement associated to an indexed family of linear functionals
`L : ι → (V →ₗ[ℝ] ℝ)`. -/
def centralArrangement (L : ι → (V →ₗ[ℝ] ℝ)) : ι → (V →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦ (L i, 0)

/-- Definitional unfolding of `PaperLib.HyperplaneArrangement.centralArrangement`. -/
theorem centralArrangement_def (L : ι → (V →ₗ[ℝ] ℝ)) :
    centralArrangement L = fun i ↦ (L i, 0) := by rfl

/-- Entrywise evaluation of `PaperLib.HyperplaneArrangement.centralArrangement`. -/
@[simp, grind =] theorem centralArrangement_apply (L : ι → (V →ₗ[ℝ] ℝ)) (i : ι) :
    centralArrangement L i = (L i, 0) := by rfl

/-- Signed evaluation of `centralArrangement L` reduces to applying `L i`. -/
@[grind =] theorem eval_centralArrangement (L : ι → (V →ₗ[ℝ] ℝ)) (i : ι) (x : V) :
    eval (centralArrangement L i) x = L i x :=
  sub_zero (L i x)

/-- Every arrangement `centralArrangement L` passes through the origin. -/
theorem isCentral_centralArrangement (L : ι → (V →ₗ[ℝ] ℝ)) :
    IsCentral (centralArrangement L) :=
  (isCentral_iff (centralArrangement L)).mpr fun _ ↦ rfl

/-- The closed polyhedral cone cut out by a sign vector `σ : ι → SignType` relative to
`L : ι → (V →ₗ[ℝ] ℝ)`. -/
def closedSignCone (L : ι → (V →ₗ[ℝ] ℝ)) (σ : ι → SignType) : _root_.PointedCone ℝ V :=
  ⨅ i : ι, _root_.PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
    {((σ i : ℤ) : ℝ) • L i}

/-- Definitional unfolding of `PaperLib.HyperplaneArrangement.closedSignCone`. -/
theorem closedSignCone_def (L : ι → (V →ₗ[ℝ] ℝ)) (σ : ι → SignType) :
    closedSignCone L σ =
      ⨅ i : ι, _root_.PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
        {((σ i : ℤ) : ℝ) • L i} := by rfl

/-- Membership in `closedSignCone L σ` is nonnegativity of `((σ i : ℤ) : ℝ) * L i v` for every
`i`. -/
theorem mem_closedSignCone_iff (L : ι → (V →ₗ[ℝ] ℝ)) (σ : ι → SignType) (v : V) :
    v ∈ closedSignCone L σ ↔ ∀ i : ι, 0 ≤ ((σ i : ℤ) : ℝ) * L i v := by
  simp [closedSignCone, Submodule.mem_iInf]

private lemma zero_le_sign_coe_mul_self (r : ℝ) :
    0 ≤ ((SignType.sign r : ℤ) : ℝ) * r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [sign_neg hr]
    norm_num
    exact hr.le
  · simp
  · rw [sign_pos hr]
    norm_num
    exact hr.le

private def faceOfDimVal {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {k : ℕ} (F : FaceOfDim A k) : Face A :=
  F.1

/-- Every closed sign cone of a finite linear family on a finite-dimensional real vector space
is finitely generated. -/
theorem closedSignCone_fg [Finite ι] [FiniteDimensional ℝ V]
    (L : ι → (V →ₗ[ℝ] ℝ)) (σ : ι → SignType) :
    (closedSignCone L σ).FG := by
  classical
  have := Fintype.ofFinite ι
  let F : Finset (Module.Dual ℝ V) := Finset.univ.image fun i : ι ↦ ((σ i : ℤ) : ℝ) • L i
  have hEq : _root_.PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
      (F : Set (Module.Dual ℝ V)) = closedSignCone L σ := by
    ext v
    simp [F, mem_closedSignCone_iff]
  rw [← hEq]
  exact (_root_.PointedCone.DualFG.dual_of_finset LinearMap.id F).fg

/-- The closed sign cones of the full-dimensional chambers of a finite central hyperplane
arrangement cover the entire finite-dimensional vector space `V`. -/
theorem iUnion_closedSignCone_top [Finite ι] [FiniteDimensional ℝ V]
    (L : ι → (V →ₗ[ℝ] ℝ)) :
    (⋃ F : FaceOfDim (centralArrangement L) (Module.finrank ℝ V),
      (closedSignCone L (signOfFace (centralArrangement L) F.1) : Set V)) = Set.univ := by
  classical
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  let B := Module.Free.chooseBasis ℝ V
  let E := Module.Free.ChooseBasisIndex ℝ V → ℝ
  let e : E ≃ₗ[ℝ] V := B.equivFun.symm
  let M : ι → (E →ₗ[ℝ] ℝ) := fun i ↦ (L i).comp e.toLinearMap
  let S : Set (Set E) :=
    Set.range fun i : {i : ι // L i ≠ 0} ↦ (LinearMap.ker (M i.1) : Set E)ᶜ
  have hS_fin : S.Finite := Set.finite_range _
  have hS_open : ∀ U ∈ S, IsOpen U := by
    rintro _ ⟨i, rfl⟩
    exact (isClosed_singleton.preimage (M i.1).continuous_of_finiteDimensional).isOpen_compl
  have hS_dense : ∀ U ∈ S, Dense U := by
    rintro _ ⟨i, rfl⟩
    rw [← interior_eq_empty_iff_dense_compl, Set.eq_empty_iff_forall_notMem]
    intro x hx
    have htop : LinearMap.ker (M i.1) = ⊤ :=
      (LinearMap.ker (M i.1)).eq_top_of_nonempty_interior' ⟨x, hx⟩
    apply i.2
    ext u
    have hu : e.symm u ∈ LinearMap.ker (M i.1) := htop ▸ Submodule.mem_top
    simpa [M] using hu
  have hU_dense : Dense (⋂₀ S) := hS_fin.dense_sInter hS_open hS_dense
  have hv_clos : e.symm v ∈ closure (⋂₀ S) := hU_dense.closure_eq ▸ Set.mem_univ _
  obtain ⟨y, hyU, hy_tendsto⟩ := mem_closure_iff_seq_limit.mp hv_clos
  let z : ℕ → V := fun n ↦ e (y n)
  have hz_ne : ∀ n i, L i ≠ 0 → L i (z n) ≠ 0 := by
    intro n i hLi hzero
    have hmem : y n ∈ (LinearMap.ker (M i) : Set E)ᶜ :=
      Set.mem_sInter.mp (hyU n) _ ⟨⟨i, hLi⟩, rfl⟩
    apply hmem
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simpa [M, z] using hzero
  have hdim : ∀ n : ℕ,
      faceDim (faceAt (centralArrangement L) (z n)).1 = Module.finrank ℝ V := by
    intro n
    rw [faceDim_eq_finrank_zeroSubspace (isCentral_centralArrangement L), signOfFace_faceAt]
    have htop :
        zeroSubspace (centralArrangement L) (signVector (centralArrangement L) (z n)) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      rw [mem_zeroSubspace_iff]
      intro i hi
      rw [signVector_apply, eval_centralArrangement, sign_eq_zero_iff] at hi
      by_cases hLi : L i = 0
      · simp [hLi]
      · exact absurd hi (hz_ne n i hLi)
    rw [htop, finrank_top]
  let F_seq : ℕ → FaceOfDim (centralArrangement L) (Module.finrank ℝ V) :=
    fun n ↦ ⟨faceAt (centralArrangement L) (z n), hdim n⟩
  obtain ⟨F, hF_inf⟩ := Finite.exists_infinite_fiber F_seq
  refine Set.mem_iUnion.mpr ⟨F, ?_⟩
  change v ∈ closedSignCone L (signOfFace (centralArrangement L) (faceOfDimVal F))
  rw [mem_closedSignCone_iff]
  intro i
  set c : ℝ := ((signOfFace (centralArrangement L) (faceOfDimVal F) i : ℤ) : ℝ)
  have hfreq : ∃ᶠ n in atTop, 0 ≤ c * L i (z n) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn_mem, hn_gt⟩ := (Set.infinite_coe_iff.mp hF_inf).exists_gt N
    refine ⟨n, hn_gt.le, ?_⟩
    have hface : faceAt (centralArrangement L) (z n) = faceOfDimVal F :=
      congrArg faceOfDimVal hn_mem
    have hsign : signOfFace (centralArrangement L) (faceOfDimVal F) =
        signVector (centralArrangement L) (z n) := by
      rw [← hface, signOfFace_faceAt]
    have hci : c = ((SignType.sign (L i (z n)) : ℤ) : ℝ) := by
      simp [c, hsign]
    rw [hci]
    exact zero_le_sign_coe_mul_self (L i (z n))
  have htendsto : Tendsto (fun n ↦ c * L i (z n)) atTop (𝓝 (c * L i v)) := by
    have hcont : Continuous (fun x : E ↦ c * M i x) :=
      continuous_const.mul (M i).continuous_of_finiteDimensional
    have hlim := (hcont.tendsto (e.symm v)).comp hy_tendsto
    simpa [Function.comp_def, M, z] using hlim
  exact ge_of_tendsto_of_frequently htendsto hfreq

end CentralCones

end PaperLib.HyperplaneArrangement

/-! ### 3. Combinatorial binomial prefix-sum bounds -/

namespace PaperLib.Real

/-- Exponential upper bound on the binomial prefix sum `∑_{r=0}^k \binom{m}{r}` for
`1 ≤ k ≤ m`: `∑_{r=0}^k \binom{m}{r} ≤ (e · m / k)^k`. -/
theorem sum_choose_le_exp_mul_div_pow {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (∑ r ∈ Finset.range (k + 1), (m.choose r : ℝ)) ≤
      (_root_.Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hk.trans hkm)
  set x : ℝ := (k : ℝ) / (m : ℝ)
  have hx_pos : 0 < x := div_pos hk_pos hm_pos
  have hx_le : x ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hkm)
  have hterm : ∀ r ∈ Finset.range (k + 1),
      (m.choose r : ℝ) * x ^ k ≤ (m.choose r : ℝ) * x ^ r := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx_pos.le hx_le hrk) (Nat.cast_nonneg _)
  have hsum_le : (∑ r ∈ Finset.range (k + 1), (m.choose r : ℝ)) * x ^ k ≤
      ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * x ^ r := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum hterm).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hkm 1))
      fun r _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx_pos.le r)
  have hbinom : ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * x ^ r = (x + 1) ^ m := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hexp : (x + 1) ^ m ≤ (_root_.Real.exp 1) ^ k := by
    calc (x + 1) ^ m
      _ ≤ (_root_.Real.exp x) ^ m :=
          pow_le_pow_left₀ (by positivity) (_root_.Real.add_one_le_exp x) m
      _ = _root_.Real.exp ((m : ℝ) * x) := (_root_.Real.exp_nat_mul x m).symm
      _ = _root_.Real.exp ((k : ℝ) * 1) := by
          congr 1
          dsimp only [x]
          rw [mul_div_cancel₀ _ hm_pos.ne', mul_one]
      _ = (_root_.Real.exp 1) ^ k := _root_.Real.exp_nat_mul 1 k
  have hmul : (∑ r ∈ Finset.range (k + 1), (m.choose r : ℝ)) * x ^ k ≤ (_root_.Real.exp 1) ^ k :=
    hsum_le.trans (hbinom.symm ▸ hexp)
  rw [div_pow, le_div_iff₀ (pow_pos hk_pos k)]
  calc (∑ r ∈ Finset.range (k + 1), (m.choose r : ℝ)) * (k : ℝ) ^ k
    _ = ((∑ r ∈ Finset.range (k + 1), (m.choose r : ℝ)) * x ^ k) * (m : ℝ) ^ k := by
        dsimp only [x]
        rw [div_pow]
        field_simp [hm_pos.ne']
    _ ≤ (_root_.Real.exp 1) ^ k * (m : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hmul (pow_nonneg hm_pos.le k)
    _ = (_root_.Real.exp 1 * (m : ℝ)) ^ k := (mul_pow _ _ _).symm

/-- Exponential upper bound `∑_{r=0}^k \binom{m}{r} ≤ (2 e · m / k)^k` for `1 ≤ k ≤ m`. -/
theorem sum_choose_le_two_mul_exp_mul_div_pow {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (∑ r ∈ Finset.range (k + 1), (m.choose r : ℝ)) ≤
      (2 * _root_.Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
  refine (sum_choose_le_exp_mul_div_pow hk hkm).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ k
  gcongr
  linarith [_root_.Real.exp_pos 1]

end PaperLib.Real

/-! ### 4. Iterated ReLU network piecewise-linear cone decomposition -/

namespace PaperLib.Neuromanifold

open Matrix TauCeti.Neuromanifold

/-- Coordinatewise ReLU activation on `Fin k → ℝ`. -/
def reluEval (k : ℕ) (x : Fin k → ℝ) : Fin k → ℝ :=
  reluActivation.{0, 0} PUnit.unit x

/-- Definitional unfolding of `reluEval`. -/
theorem reluEval_def (k : ℕ) (x : Fin k → ℝ) :
    reluEval k x = reluActivation.{0, 0} PUnit.unit x := by rfl

/-- Coordinate formula for `reluEval`. -/
@[simp, grind =] theorem reluEval_apply (k : ℕ) (x : Fin k → ℝ) (i : Fin k) :
    reluEval k x i = max 0 (x i) :=
  reluActivation_apply PUnit.unit x i

/-- The `d`-fold iterated bias-free ReLU network map `z ↦ relu (W_{d-1} ... relu (W_0 z))`. -/
def iteratedReLU : {d : ℕ} → (w : Fin (d + 1) → ℕ) →
    ((i : Fin d) → Matrix (Fin (w i.succ)) (Fin (w i.castSucc)) ℝ) →
    (Fin (w 0) → ℝ) → (Fin (w (Fin.last d)) → ℝ)
  | 0, _, _, z => z
  | d + 1, w, W, z =>
    reluEval (w (Fin.last (d + 1)))
      (W (Fin.last d) *ᵥ iteratedReLU (fun i ↦ w i.castSucc) (fun i ↦ W i.castSucc) z)

/-- Depth-zero `iteratedReLU` is the identity map. -/
@[simp] theorem iteratedReLU_zero (w : Fin 1 → ℕ)
    (W : (i : Fin 0) → Matrix (Fin (w i.succ)) (Fin (w i.castSucc)) ℝ) :
    iteratedReLU w W = id := by rfl

/-- Splitting off the final layer of `iteratedReLU`. -/
@[simp] theorem iteratedReLU_succ {d : ℕ} (w : Fin (d + 2) → ℕ)
    (W : (i : Fin (d + 1)) → Matrix (Fin (w i.succ)) (Fin (w i.castSucc)) ℝ)
    (z : Fin (w 0) → ℝ) :
    iteratedReLU w W z =
      reluEval (w (Fin.last (d + 1)))
        (W (Fin.last d) *ᵥ iteratedReLU (fun i ↦ w i.castSucc) (fun i ↦ W i.castSucc) z) := by
  rfl

/-- Agreement of `iteratedReLU` with `TauCeti.Neuromanifold.chain`. -/
theorem iteratedReLU_eq_chain : ∀ {d : ℕ} (w : Fin (d + 1) → ℕ)
    (W : (i : Fin d) → Matrix (Fin (w i.succ)) (Fin (w i.castSucc)) ℝ)
    (z : Fin (w 0) → ℝ),
    iteratedReLU w W z =
      chain (X := fun i ↦ Fin (w i) → ℝ) (fun i M x ↦ reluEval (w i.succ) (M *ᵥ x)) W z
  | 0, w, W, z => by simp [chain_zero]
  | d + 1, w, W, z => by
    rw [iteratedReLU_succ, chain_succ_last]
    exact congrArg (fun x ↦ reluEval (w (Fin.last (d + 1))) (W (Fin.last d) *ᵥ x))
      (iteratedReLU_eq_chain (fun i ↦ w i.castSucc) (fun i ↦ W i.castSucc) z)

private def faceVal {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {k : ℕ} (F : _root_.HyperplaneArrangement.FaceOfDim A k) :
    _root_.HyperplaneArrangement.Face A :=
  F.1

private lemma faceDim_faceVal {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {k : ℕ} (F : _root_.HyperplaneArrangement.FaceOfDim A k) :
    _root_.HyperplaneArrangement.faceDim (faceVal F).1 = k :=
  F.2

private noncomputable def reluBranch {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Fin m → (V →ₗ[ℝ] ℝ))
    (F : _root_.HyperplaneArrangement.FaceOfDim (HyperplaneArrangement.centralArrangement L)
      (Module.finrank ℝ V)) :
    V →ₗ[ℝ] (Fin m → ℝ) where
  toFun v r :=
    if _root_.HyperplaneArrangement.signOfFace (HyperplaneArrangement.centralArrangement L)
        (faceVal F) r = 1
    then L r v else 0
  map_add' u v := by
    ext r
    by_cases h :
        _root_.HyperplaneArrangement.signOfFace (HyperplaneArrangement.centralArrangement L)
          (faceVal F) r = 1
    · simp [h]
    · simp [h]
  map_smul' c v := by
    ext r
    by_cases h :
        _root_.HyperplaneArrangement.signOfFace (HyperplaneArrangement.centralArrangement L)
          (faceVal F) r = 1
    · simp [h]
    · simp [h]

private lemma reluEval_comp_eq_reluBranch {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] (Fin m → ℝ))
    (F : _root_.HyperplaneArrangement.FaceOfDim
      (HyperplaneArrangement.centralArrangement (fun r ↦ (LinearMap.proj r).comp T))
      (Module.finrank ℝ V))
    {v : V}
    (hv : v ∈ HyperplaneArrangement.closedSignCone (fun r ↦ (LinearMap.proj r).comp T)
      (_root_.HyperplaneArrangement.signOfFace
        (HyperplaneArrangement.centralArrangement (fun r ↦ (LinearMap.proj r).comp T))
        (faceVal F))) :
    reluEval m (T v) =
      reluBranch (fun r ↦ (LinearMap.proj r).comp T) F v := by
  let L : Fin m → (V →ₗ[ℝ] ℝ) := fun r ↦ (LinearMap.proj r).comp T
  let A := HyperplaneArrangement.centralArrangement L
  let σ := _root_.HyperplaneArrangement.signOfFace A (faceVal F)
  have hmem := (HyperplaneArrangement.mem_closedSignCone_iff L σ v).mp hv
  ext r
  rw [reluEval_apply]
  change max 0 (L r v) = if σ r = 1 then L r v else 0
  rcases (σ r).trichotomy with hneg | hzero | hpos
  · have hne : σ r ≠ 1 := by rw [hneg]; decide
    simp only [hne, ↓reduceIte]
    have hr := hmem r
    change 0 ≤ ((σ r : ℤ) : ℝ) * L r v at hr
    rw [hneg] at hr
    norm_num at hr
    exact max_eq_left hr
  · have hne : σ r ≠ 1 := by rw [hzero]; decide
    simp only [hne, ↓reduceIte]
    have hzs : _root_.HyperplaneArrangement.zeroSubspace A σ = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← _root_.HyperplaneArrangement.faceDim_eq_finrank_zeroSubspace
        (HyperplaneArrangement.isCentral_centralArrangement L) (faceVal F), faceDim_faceVal F]
    have hv_zs : v ∈ _root_.HyperplaneArrangement.zeroSubspace A σ := hzs ▸ Submodule.mem_top
    have hLr0 : L r v = 0 :=
      (_root_.HyperplaneArrangement.mem_zeroSubspace_iff A σ v).mp hv_zs r hzero
    simp [hLr0]
  · simp only [hpos, ↓reduceIte]
    have hr := hmem r
    change 0 ≤ ((σ r : ℤ) : ℝ) * L r v at hr
    rw [hpos] at hr
    norm_num at hr
    exact max_eq_right hr

/-- Every `d`-layer bias-free ReLU network with widths `w` satisfying `1 ≤ w 0` and
`w 0 ≤ w (i + 1)` decomposes `ℝ^(w 0)` into finitely many finitely generated polyhedral cones on
each of which the network agrees with a linear map, with region count at most
`∏_{i=0}^{d-1} (2 e · w_{i+1} / w_0)^{w_0}`. -/
theorem exists_polyhedralCones_iterated_relu (d : ℕ) (w : Fin (d + 1) → ℕ)
    (hw0 : 1 ≤ w 0) (hwi : ∀ i : Fin d, w 0 ≤ w i.succ)
    (W : (i : Fin d) → Matrix (Fin (w i.succ)) (Fin (w i.castSucc)) ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → _root_.PointedCone ℝ (Fin (w 0) → ℝ))
      (T : ι → (Fin (w 0) → ℝ) →ₗ[ℝ] (Fin (w (Fin.last d)) → ℝ)),
      (∀ i, (C i).FG) ∧
      (⋃ i : ι, (C i : Set (Fin (w 0) → ℝ))) = Set.univ ∧
      (∀ i, ∀ z ∈ C i, iteratedReLU w W z = T i z) ∧
      (Fintype.card ι : ℝ) ≤
        ∏ i : Fin d, (2 * _root_.Real.exp 1 * (w i.succ : ℝ) / (w 0 : ℝ)) ^ (w 0) := by
  induction d with
  | zero =>
    let id0 : (Fin (w 0) → ℝ) →ₗ[ℝ] (Fin (w (Fin.last 0)) → ℝ) :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ⟨PUnit, inferInstance, fun _ ↦ (⊤ : _root_.PointedCone ℝ (Fin (w 0) → ℝ)), fun _ ↦ id0,
      ?_, ?_, ?_, ?_⟩
    · intro _
      exact (_root_.PointedCone.DualFG.top
        (p := (LinearMap.id : Module.Dual ℝ (Fin (w 0) → ℝ) →ₗ[ℝ]
          Module.Dual ℝ (Fin (w 0) → ℝ)))).fg
    · exact Set.iUnion_const (Set.univ : Set (Fin (w 0) → ℝ))
    · intro _ z _; rfl
    · simp
  | succ n ih =>
    let w' : Fin (n + 1) → ℕ := fun i ↦ w i.castSucc
    let W' : (i : Fin n) → Matrix (Fin (w' i.succ)) (Fin (w' i.castSucc)) ℝ :=
      fun i ↦ W i.castSucc
    obtain ⟨ι₀, _, C₀, T₀, hC₀_fg, hC₀_cov, hC₀_eq, hC₀_card⟩ :=
      ih w' hw0 (fun i ↦ hwi i.castSucc) W'
    set m := w (Fin.last (n + 1))
    let M : Matrix (Fin m) (Fin (w' (Fin.last n))) ℝ := W (Fin.last n)
    let L : ι₀ → Fin m → ((Fin (w 0) → ℝ) →ₗ[ℝ] ℝ) :=
      fun i r ↦ (LinearMap.proj r).comp (M.mulVecLin.comp (T₀ i))
    let A := fun i ↦ HyperplaneArrangement.centralArrangement (L i)
    let ι :=
      (i : ι₀) × _root_.HyperplaneArrangement.FaceOfDim (A i) (Module.finrank ℝ (Fin (w 0) → ℝ))
    refine ⟨ι, inferInstance,
      fun p ↦ C₀ p.1 ⊓ HyperplaneArrangement.closedSignCone (L p.1)
        (_root_.HyperplaneArrangement.signOfFace (A p.1) (faceVal p.2)),
      fun p ↦ reluBranch (L p.1) p.2,
      ?_, ?_, ?_, ?_⟩
    · intro p
      have hfg₁ : (C₀ p.1 : _root_.PointedCone ℝ (Fin (w 0) → ℝ)).FG := hC₀_fg p.1
      exact @PaperLib.PointedCone.FG.inf ℝ (Fin (w 0) → ℝ) _ _ _ _ _
        (Module.Finite.of_basis (Pi.basisFun ℝ (Fin (w 0)))) _ _
        hfg₁ (HyperplaneArrangement.closedSignCone_fg (L p.1) _)
    · refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
      have hz₀ : (z : Fin (w' 0) → ℝ) ∈ ⋃ i : ι₀, (C₀ i : Set (Fin (w' 0) → ℝ)) := by
        rw [hC₀_cov]
        trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz₀
      have hz₁ :
          z ∈ ⋃ F : _root_.HyperplaneArrangement.FaceOfDim (A i) (Module.finrank ℝ (Fin (w 0) → ℝ)),
            (HyperplaneArrangement.closedSignCone (L i)
              (_root_.HyperplaneArrangement.signOfFace (A i) (faceVal F)) :
                Set (Fin (w 0) → ℝ)) :=
        HyperplaneArrangement.iUnion_closedSignCone_top (L i) ▸ Set.mem_univ z
      obtain ⟨F, hF⟩ := Set.mem_iUnion.mp hz₁
      exact Set.mem_iUnion.mpr ⟨⟨i, F⟩, ⟨hi, hF⟩⟩
    · rintro ⟨i, F⟩ z ⟨hz₀, hz₁⟩
      rw [iteratedReLU_succ, hC₀_eq i z hz₀]
      exact reluEval_comp_eq_reluBranch (M.mulVecLin.comp (T₀ i)) F hz₁
    · rw [Fintype.card_sigma, Nat.cast_sum]
      have hcard_m : @Fintype.card (Fin m) (Fintype.ofFinite (Fin m)) = m := by
        rw [Subsingleton.elim (Fintype.ofFinite (Fin m)) inferInstance, Fintype.card_fin]
      have hlayer : ∀ i : ι₀,
          (Fintype.card
            (_root_.HyperplaneArrangement.FaceOfDim (A i)
              (Module.finrank ℝ (Fin (w 0) → ℝ))) : ℝ) ≤
            (2 * _root_.Real.exp 1 * (m : ℝ) / (w 0 : ℝ)) ^ (w 0) := by
        intro i
        have h := _root_.HyperplaneArrangement.card_faceOfDim_top_le (A i)
        dsimp only at h
        rw [hcard_m, Module.finrank_fin_fun] at h
        have hbuckR :
            (Fintype.card
              (_root_.HyperplaneArrangement.FaceOfDim (A i)
                (Module.finrank ℝ (Fin (w 0) → ℝ))) : ℝ) ≤
              ∑ r ∈ Finset.range (w 0 + 1), (m.choose r : ℝ) := by
          rw [Module.finrank_fin_fun]
          exact_mod_cast h
        exact hbuckR.trans
          (PaperLib.Real.sum_choose_le_two_mul_exp_mul_div_pow hw0 (hwi (Fin.last n)))
      calc ∑ i : ι₀,
            (Fintype.card
              (_root_.HyperplaneArrangement.FaceOfDim (A i)
                (Module.finrank ℝ (Fin (w 0) → ℝ))) : ℝ)
        _ ≤ ∑ _ : ι₀, (2 * _root_.Real.exp 1 * (m : ℝ) / (w 0 : ℝ)) ^ (w 0) :=
            Finset.sum_le_sum fun i _ ↦ hlayer i
        _ = (Fintype.card ι₀ : ℝ) * (2 * _root_.Real.exp 1 * (m : ℝ) / (w 0 : ℝ)) ^ (w 0) := by
            simp
        _ ≤ (∏ i : Fin n, (2 * _root_.Real.exp 1 * (w' i.succ : ℝ) / (w' 0 : ℝ)) ^ (w' 0)) *
              (2 * _root_.Real.exp 1 * (m : ℝ) / (w 0 : ℝ)) ^ (w 0) :=
            mul_le_mul_of_nonneg_right hC₀_card (by positivity)
        _ = ∏ i : Fin (n + 1), (2 * _root_.Real.exp 1 * (w i.succ : ℝ) / (w 0 : ℝ)) ^ (w 0) := by
            rw [Fin.prod_univ_castSucc]
            rfl

/-- Uniform-width exponential bound `(2 e · k_d / w_0)^{w_0 d}` when every hidden/output width
satisfies `w (i + 1) ≤ k_d`. -/
theorem exists_polyhedralCones_iterated_relu_of_le (d : ℕ) (w : Fin (d + 1) → ℕ)
    (k_d : ℕ) (hw0 : 1 ≤ w 0) (hwi : ∀ i : Fin d, w 0 ≤ w i.succ)
    (hwk : ∀ i : Fin d, w i.succ ≤ k_d)
    (W : (i : Fin d) → Matrix (Fin (w i.succ)) (Fin (w i.castSucc)) ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → _root_.PointedCone ℝ (Fin (w 0) → ℝ))
      (T : ι → (Fin (w 0) → ℝ) →ₗ[ℝ] (Fin (w (Fin.last d)) → ℝ)),
      (∀ i, (C i).FG) ∧
      (⋃ i : ι, (C i : Set (Fin (w 0) → ℝ))) = Set.univ ∧
      (∀ i, ∀ z ∈ C i, iteratedReLU w W z = T i z) ∧
      (Fintype.card ι : ℝ) ≤
        (2 * _root_.Real.exp 1 * (k_d : ℝ) / (w 0 : ℝ)) ^ (w 0 * d) := by
  obtain ⟨ι, hfin, C, T, hfg, hcov, heq, hcard⟩ :=
    exists_polyhedralCones_iterated_relu d w hw0 hwi W
  refine ⟨ι, hfin, C, T, hfg, hcov, heq, hcard.trans ?_⟩
  calc ∏ i : Fin d, (2 * _root_.Real.exp 1 * (w i.succ : ℝ) / (w 0 : ℝ)) ^ (w 0)
    _ ≤ ∏ _ : Fin d, (2 * _root_.Real.exp 1 * (k_d : ℝ) / (w 0 : ℝ)) ^ (w 0) := by
        gcongr with i
        exact hwk i
    _ = ((2 * _root_.Real.exp 1 * (k_d : ℝ) / (w 0 : ℝ)) ^ (w 0)) ^ d := by simp
    _ = (2 * _root_.Real.exp 1 * (k_d : ℝ) / (w 0 : ℝ)) ^ (w 0 * d) := (pow_mul _ _ _).symm

end PaperLib.Neuromanifold

/-! ### 5. Concrete `ℝ²` positive and negative witnesses -/

namespace PaperLib.PointedCone

open _root_.PointedCone

/-- Positive `ℝ²` cone witness: the nonnegative orthant in `Fin 2 → ℝ` generated by the two
standard basis vectors. -/
def nonnegOrthantTwo : _root_.PointedCone ℝ (Fin 2 → ℝ) :=
  hull ℝ ({Pi.single 0 (1 : ℝ), Pi.single 1 (1 : ℝ)} : Set (Fin 2 → ℝ))

/-- Definitional unfolding of `nonnegOrthantTwo`. -/
theorem nonnegOrthantTwo_def :
    nonnegOrthantTwo =
      hull ℝ ({Pi.single 0 (1 : ℝ), Pi.single 1 (1 : ℝ)} : Set (Fin 2 → ℝ)) := by rfl

/-- `nonnegOrthantTwo` is finitely generated. -/
theorem fg_nonnegOrthantTwo : nonnegOrthantTwo.FG :=
  Submodule.fg_span (Set.toFinite _)

/-- Positive `ℝ²` closure witness: `nonnegOrthantTwo` is topologically closed in `Fin 2 → ℝ`. -/
theorem isClosed_nonnegOrthantTwo : IsClosed (nonnegOrthantTwo : Set (Fin 2 → ℝ)) :=
  FG.isClosed_of_normedSpace fg_nonnegOrthantTwo

/-- Membership in `nonnegOrthantTwo` is coordinatewise nonnegativity. -/
theorem mem_nonnegOrthantTwo_iff (x : Fin 2 → ℝ) :
    x ∈ nonnegOrthantTwo ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  constructor
  · intro hx
    rw [nonnegOrthantTwo_def] at hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      rcases hv with rfl | rfl <;> simp
    | zero => simp
    | add _ _ _ _ ha hb => exact ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩
    | smul c _ _ ha =>
      simp only [← Nonneg.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg c.2 ha.1, mul_nonneg c.2 ha.2⟩
  · rintro ⟨h0, h1⟩
    have hx : x = x 0 • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) +
        x 1 • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) := by
      ext i
      fin_cases i <;> simp
    rw [hx, nonnegOrthantTwo_def]
    exact add_mem
      (smul_mem _ h0 (subset_hull (Set.mem_insert _ _)))
      (smul_mem _ h1 (subset_hull (Set.mem_insert_of_mem _ rfl)))

/-- Negative `ℝ²` cone witness: the open upper half-plane together with the origin is a pointed
cone in `Fin 2 → ℝ` that is neither closed nor finitely generated. -/
def openUpperHalfCone : _root_.PointedCone ℝ (Fin 2 → ℝ) where
  carrier := {x : Fin 2 → ℝ | x = 0 ∨ 0 < x 1}
  zero_mem' := Or.inl rfl
  add_mem' {x y} hx hy := by
    rcases hx with rfl | hx
    · simpa using hy
    · rcases hy with rfl | hy
      · simpa using Or.inr hx
      · exact Or.inr (add_pos hx hy)
  smul_mem' c x hx := by
    rcases eq_or_lt_of_le c.2 with hc0 | hcpos
    · left
      ext i
      simp [← Nonneg.coe_smul, ← hc0]
    · rcases hx with rfl | hx
      · simp
      · exact Or.inr (mul_pos hcpos hx)

/-- Membership in `openUpperHalfCone`. -/
theorem mem_openUpperHalfCone_iff (x : Fin 2 → ℝ) :
    x ∈ openUpperHalfCone ↔ x = 0 ∨ 0 < x 1 := by rfl

/-- `openUpperHalfCone` is not topologically closed in `Fin 2 → ℝ`: `(1, 0)` is the limit of
`(1, 1 / (n + 1))` without belonging to the cone. -/
theorem not_isClosed_openUpperHalfCone :
    ¬ IsClosed (openUpperHalfCone : Set (Fin 2 → ℝ)) := by
  intro hclosed
  let p : Fin 2 → ℝ := ![1, 0]
  let seq : ℕ → Fin 2 → ℝ := fun n ↦ ![1, (n + 1 : ℝ)⁻¹]
  have hmem : ∀ n : ℕ, seq n ∈ (openUpperHalfCone : Set (Fin 2 → ℝ)) := fun n ↦
    Or.inr (by simp only [seq, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity)
  have htendsto : Tendsto seq atTop (𝓝 p) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [seq, p]
    · have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr (fun _ ↦ rfl)
      simpa [seq, p] using hlim
  have hp_mem : p ∈ openUpperHalfCone := hclosed.mem_of_tendsto htendsto (Eventually.of_forall hmem)
  rw [mem_openUpperHalfCone_iff] at hp_mem
  rcases hp_mem with hp0 | hp1
  · have h0 : p 0 = 0 := congrFun hp0 0
    norm_num [p] at h0
  · norm_num [p] at hp1

/-- By contrapositive of `PaperLib.PointedCone.FG.isClosed_of_normedSpace`, `openUpperHalfCone` is
not finitely generated. -/
theorem not_fg_openUpperHalfCone : ¬ openUpperHalfCone.FG :=
  fun hfg ↦ not_isClosed_openUpperHalfCone (FG.isClosed_of_normedSpace hfg)

end PaperLib.PointedCone

namespace PaperLib.Neuromanifold

/-- Positive `ℝ²` 1-layer ReLU chamber-count witness: the two coordinate linear functionals of
`reluEval 2` partition `ℝ²` into `4` top-dimensional chambers, attaining Buck's bound
`∑_{k=0}^2 \binom{2}{k} = 4`. -/
theorem card_reluTwo_chambers :
    Fintype.card
      (_root_.HyperplaneArrangement.FaceOfDim
        (HyperplaneArrangement.centralArrangement
          (fun i : Fin 2 ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i))
        (Module.finrank ℝ (Fin 2 → ℝ))) = 4 :=
  _root_.HyperplaneArrangement.card_faceOfDim_coordPlanes_two

/-- Negative `ℝ²` ReLU witness: `reluEval 2` is not globally linear on `Fin 2 → ℝ`. -/
theorem not_linear_reluEval_two :
    ¬ ∃ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ x : Fin 2 → ℝ, reluEval 2 x = T x := by
  rintro ⟨T, hT⟩
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  have hadd : reluEval 2 (e₀ + -e₀) = reluEval 2 e₀ + reluEval 2 (-e₀) := by
    rw [hT, hT, hT, map_add]
  have h0 : (reluEval 2 (e₀ + -e₀)) 0 = 0 := by simp [e₀]
  have h1 : (reluEval 2 e₀ + reluEval 2 (-e₀)) 0 = 1 := by simp [e₀]
  rw [hadd] at h0
  linarith

/-- Strict-inequality `ℝ²` 1-layer ReLU witness: a 3-neuron layer in `ℝ²` with concurrent
hyperplanes `x₀ = 0`, `x₁ = 0`, `x₀ - x₁ = 0` has strictly fewer than `∑_{k=0}^2 \binom{3}{k} = 7`
chambers. -/
theorem card_threeConcurrentReLU_chambers_lt :
    Fintype.card
      (_root_.HyperplaneArrangement.FaceOfDim
        (HyperplaneArrangement.centralArrangement
          (Fin.cases (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
            (Fin.cases (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
              (fun _ : Fin 1 ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
                LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))))
        (Module.finrank ℝ (Fin 2 → ℝ))) <
      ∑ k ∈ Finset.range (Module.finrank ℝ (Fin 2 → ℝ) + 1), (Fintype.card (Fin 3)).choose k := by
  have hA :
      HyperplaneArrangement.centralArrangement
          (Fin.cases (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
            (Fin.cases (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
              (fun _ : Fin 1 ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
                LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))) =
        Fin.cases (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0, (0 : ℝ))
          (Fin.cases (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1, (0 : ℝ))
            (fun _ ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
              LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1, (0 : ℝ)))) := by
    ext i
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  rw [hA]
  exact _root_.HyperplaneArrangement.card_faceOfDim_three_concurrent_lines_lt

/-- Concrete `ℝ²` 1-layer ReLU witness instantiating `exists_polyhedralCones_iterated_relu` on
width `![2, 2]` and the identity weight matrix. -/
theorem exists_polyhedralCones_reluTwo :
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → _root_.PointedCone ℝ (Fin 2 → ℝ))
      (T : ι → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      (∀ i, (C i).FG) ∧
      (⋃ i : ι, (C i : Set (Fin 2 → ℝ))) = Set.univ ∧
      (∀ i, ∀ z ∈ C i, reluEval 2 z = T i z) ∧
      (Fintype.card ι : ℝ) ≤ (2 * _root_.Real.exp 1) ^ 2 := by
  let w : Fin 2 → ℕ := fun _ ↦ 2
  let W : (i : Fin 1) → Matrix (Fin (w i.succ)) (Fin (w i.castSucc)) ℝ :=
    fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨ι, hfin, C, T, hfg, hcov, heq, hcard⟩ :=
    exists_polyhedralCones_iterated_relu 1 w (by decide) (fun _ ↦ le_rfl) W
  refine ⟨ι, hfin, C, T, hfg, hcov, ?_, ?_⟩
  · intro i z hz
    have h1 := heq i z hz
    simpa [iteratedReLU, W, w] using h1
  · simpa [w] using hcard

end PaperLib.Neuromanifold
