module

public import PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.WeakGradient

import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Interior and Edge $L^2$-Orthogonal Polynomial Projections for Weak Galerkin Elements

This module develops element-interior and edge $L^2$-orthogonal polynomial projection operators
on simple planar polygonal finite elements `T : PolygonalElement N`:

1. **Scalar and vector $L^2(T^\circ)$ projections**:
   `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.cellScalarInner`,
   `cellScalarNormSq`, `ScalarPolyCell`, `scalarProjCell`, `inner_scalarProjCell_eq`,
   `cellScalarNormSq_sub_scalarProjCell_le`, `vecProjCell`, `inner_vecProjCell_eq`,
   `eq_vecProjCell`, `cellVecNormSq_sub_vecProjCell_le`, and the commuting projection identity
   `discreteWeakGrad_ofFun_eq_vecProjCell`.
2. **Edge $L^2(e_i)$ polynomial projection**: affine coordinate `edgeCoord T i`, affine/segment
   polynomial composition lemmas `affine_comp_mem_polyFunSubmodule` and
   `polyFunSubmodule_comp_segment_mem_degreeLE`, orthogonal edge projection
   `edgeProj T i q u`, `edgeProj_mem_polyFunSubmodule`, `edgeIntegral_edgeProj_mul_eq`,
   `edgeIntegral_sub_edgeProj_sq_le`, and `edgeProj_eq_self_on_edge`.

## Main declarations

* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.cellScalarInner`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.cellScalarNormSq`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.ScalarPolyCell`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.scalarProjCell`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.inner_scalarProjCell_eq`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.cellScalarNormSq_sub_scalarProjCell_le`.
* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.vecProjCell`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.inner_vecProjCell_eq`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.eq_vecProjCell`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.cellVecNormSq_sub_vecProjCell_le`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.discreteWeakGrad_ofFun_eq_vecProjCell`.
* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.edgeCoord`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.affine_comp_mem_polyFunSubmodule`,
  `polyFunSubmodule_comp_segment_mem_degreeLE`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.edgeProj`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.edgeProj_mem_polyFunSubmodule`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.edgeIntegral_edgeProj_mul_eq`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.edgeIntegral_sub_edgeProj_sq_le`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.edgeProj_eq_self_on_edge`.
-/

public section

open _root_.FiniteElement

namespace PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin

open MeasureTheory Set
open scoped InnerProductSpace

/-! ### 1. Scalar and Vector $L^2(T^\circ)$ Polynomial Projections -/

section CellProjections

variable {N : ℕ}

/-- Elementwise $L^2(T^\circ)$ scalar inner product `(f, g)_{T°} = ∫_{T°} f(x) g(x) dx`. -/
@[expose] noncomputable def cellScalarInner (T : PolygonalElement N) (f g : Vec2 → ℝ) : ℝ :=
  ∫ x in T.interiorSet, f x * g x

theorem cellScalarInner_def (T : PolygonalElement N) (f g : Vec2 → ℝ) :
    cellScalarInner T f g = ∫ x in T.interiorSet, f x * g x := rfl

/-- Squared elementwise $L^2(T^\circ)$ scalar norm `‖f‖_{T°}^2 = ∫_{T°} f(x)^2 dx`. -/
@[expose] noncomputable def cellScalarNormSq (T : PolygonalElement N) (f : Vec2 → ℝ) : ℝ :=
  ∫ x in T.interiorSet, f x ^ 2

theorem cellScalarNormSq_def (T : PolygonalElement N) (f : Vec2 → ℝ) :
    cellScalarNormSq T f = ∫ x in T.interiorSet, f x ^ 2 := rfl

theorem cellScalarInner_self_eq_normSq (T : PolygonalElement N) (f : Vec2 → ℝ) :
    cellScalarInner T f f = cellScalarNormSq T f := by
  simp only [cellScalarInner_def, cellScalarNormSq_def, sq]

theorem cellScalarInner_comm (T : PolygonalElement N) (f g : Vec2 → ℝ) :
    cellScalarInner T f g = cellScalarInner T g f := by
  simp only [cellScalarInner_def, mul_comm]

theorem cellScalarInner_nonneg_self (T : PolygonalElement N) (f : Vec2 → ℝ) :
    0 ≤ cellScalarInner T f f := by
  rw [cellScalarInner_self_eq_normSq, cellScalarNormSq_def]
  exact setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _

private lemma setIntegral_add_fun {s : Set Vec2} {f g : Vec2 → ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    (∫ x in s, f x + g x) = (∫ x in s, f x) + ∫ x in s, g x :=
  integral_add hf hg

private lemma setIntegral_sub_fun {s : Set Vec2} {f g : Vec2 → ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    (∫ x in s, f x - g x) = (∫ x in s, f x) - ∫ x in s, g x :=
  integral_sub hf hg

private lemma intervalIntegral_add_fun {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t + g t) = (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, g t :=
  intervalIntegral.integral_add hf hg

private lemma intervalIntegral_sub_fun {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t - g t) = (∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t :=
  intervalIntegral.integral_sub hf hg

private lemma integrableOn_cell_of_continuous (T : PolygonalElement N) {f : Vec2 → ℝ}
    (hf : Continuous f) : IntegrableOn f T.interiorSet volume :=
  hf.continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
    |>.mono_set subset_closure

private lemma continuous_of_mem_poly {k : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 k) : Continuous p :=
  (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous

private lemma cellScalarInner_eq_zero_iff_of_nonempty {T : PolygonalElement N}
    (hne : T.interiorSet.Nonempty) {k : ℕ} {p : Module.polyFunSubmodule Vec2 k} :
    cellScalarInner T p.1 p.1 = 0 ↔ p = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; simp [cellScalarInner_def]⟩
  rw [cellScalarInner_self_eq_normSq, cellScalarNormSq_def] at h0
  have hcont : Continuous (fun x ↦ p.1 x ^ 2) := (continuous_of_mem_poly p.2).pow 2
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrableOn_cell_of_continuous T hcont)).mp h0
  have hzero_on : ∀ x ∈ T.interiorSet, p.1 x = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' T.isOpen_interiorSet.measurableSet] at hae
    intro x hx; by_contra hne0
    have hopen : IsOpen (T.interiorSet ∩ {y | 0 < p.1 y ^ 2}) :=
      T.isOpen_interiorSet.inter (isOpen_lt continuous_const hcont)
    have hsub : T.interiorSet ∩ {y | 0 < p.1 y ^ 2} ⊆
        {y | ¬(y ∈ T.interiorSet → p.1 y ^ 2 = 0)} := fun y hy h ↦ hy.2.ne' (h hy.1)
    exact (hopen.measure_pos volume ⟨x, hx, sq_pos_of_ne_zero hne0⟩).ne'
      (measure_mono_null hsub (ae_iff.mp hae))
  have hint_int : (interior T.interiorSet).Nonempty := by rwa [T.isOpen_interiorSet.interior_eq]
  exact Subtype.ext (polyFunSubmodule_eq_zero_of_eqOn_zero hint_int p.2 hzero_on)

/-- Scalar polynomial space `P_k(ℝ²)` equipped with the $L^2(T^\circ)$ inner product on `T`. -/
@[ext]
structure ScalarPolyCell (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (k : ℕ) where
  /-- Underlying scalar polynomial function on `Vec2`. -/
  toFun : Vec2 → ℝ
  /-- Membership in `Module.polyFunSubmodule Vec2 k`. -/
  mem_poly : toFun ∈ Module.polyFunSubmodule Vec2 k

namespace ScalarPolyCell

instance instCoeFun (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (k : ℕ) :
    CoeFun (ScalarPolyCell T hne k) (fun _ ↦ Vec2 → ℝ) where coe p := p.toFun

instance instZero (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (k : ℕ) :
    Zero (ScalarPolyCell T hne k) where zero := ⟨0, (Module.polyFunSubmodule Vec2 k).zero_mem⟩

instance instAdd (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (k : ℕ) :
    Add (ScalarPolyCell T hne k) where
  add p q := ⟨p.toFun + q.toFun, (Module.polyFunSubmodule Vec2 k).add_mem p.mem_poly q.mem_poly⟩

instance instNeg (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (k : ℕ) :
    Neg (ScalarPolyCell T hne k) where
  neg p := ⟨-p.toFun, (Module.polyFunSubmodule Vec2 k).neg_mem p.mem_poly⟩

instance instSub (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (k : ℕ) :
    Sub (ScalarPolyCell T hne k) where
  sub p q := ⟨p.toFun - q.toFun, (Module.polyFunSubmodule Vec2 k).sub_mem p.mem_poly q.mem_poly⟩

instance instSMul (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (k : ℕ) :
    SMul ℝ (ScalarPolyCell T hne k) where
  smul c p := ⟨c • p.toFun, (Module.polyFunSubmodule Vec2 k).smul_mem c p.mem_poly⟩

@[simp] theorem zero_apply {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {k : ℕ}
    (x : Vec2) : (0 : ScalarPolyCell T hne k) x = 0 := rfl

@[simp] theorem add_apply {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {k : ℕ}
    (p q : ScalarPolyCell T hne k) (x : Vec2) : (p + q) x = p x + q x := rfl

@[simp] theorem neg_apply {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {k : ℕ}
    (p : ScalarPolyCell T hne k) (x : Vec2) : (-p) x = -p x := rfl

@[simp] theorem sub_apply {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {k : ℕ}
    (p q : ScalarPolyCell T hne k) (x : Vec2) : (p - q) x = p x - q x := rfl

@[simp] theorem smul_apply {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {k : ℕ}
    (c : ℝ) (p : ScalarPolyCell T hne k) (x : Vec2) : (c • p) x = c • p x := rfl

instance instAddCommGroup (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (k : ℕ) :
    AddCommGroup (ScalarPolyCell T hne k) where
  add_assoc _ _ _ := by ext x; simp [add_assoc]
  zero_add _ := by ext x; simp
  add_zero _ := by ext x; simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext x; simp
  add_comm _ _ := by ext x; simp [add_comm]
  sub_eq_add_neg _ _ := by ext x; simp [sub_eq_add_neg]

instance instModule (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (k : ℕ) :
    Module ℝ (ScalarPolyCell T hne k) where
  one_smul _ := by ext x; simp
  mul_smul _ _ _ := by ext x; simp [mul_assoc]
  smul_zero _ := by ext x; simp
  smul_add _ _ _ := by ext x; simp [mul_add]
  add_smul _ _ _ := by ext x; simp [add_mul]
  zero_smul _ := by ext x; simp

/-- View a `ScalarPolyCell T hne k` as a subtype element of `Module.polyFunSubmodule Vec2 k`. -/
def toSubmodule (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (k : ℕ) :
    ScalarPolyCell T hne k ≃ₗ[ℝ] Module.polyFunSubmodule Vec2 k where
  toFun p := ⟨p.toFun, p.mem_poly⟩; invFun p := ⟨p.1, p.2⟩
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

instance instFiniteDimensional (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (k : ℕ) :
    FiniteDimensional ℝ (ScalarPolyCell T hne k) :=
  LinearEquiv.finiteDimensional (toSubmodule T hne k).symm

/-- Inner product space core on `ScalarPolyCell T hne k` induced by `cellScalarInner T`. -/
@[expose, instance_reducible]
noncomputable def innerProductCore (T : PolygonalElement N)
    (hne : T.interiorSet.Nonempty) (k : ℕ) :
    InnerProductSpace.Core ℝ (ScalarPolyCell T hne k) where
  inner p q := cellScalarInner T p.toFun q.toFun
  conj_inner_symm _ _ := by simp [cellScalarInner_comm]
  re_inner_nonneg p := by simpa using cellScalarInner_nonneg_self T p.toFun
  definite p h0 := by
    have hsub : (⟨p.toFun, p.mem_poly⟩ : Module.polyFunSubmodule Vec2 k) = 0 :=
      (cellScalarInner_eq_zero_iff_of_nonempty hne).mp h0
    ext x; exact congrFun (congrArg Subtype.val hsub) x
  add_left p₁ p₂ q := by
    simp only [cellScalarInner_def]
    have hadd : ∀ x, (p₁ + p₂).toFun x = p₁.toFun x + p₂.toFun x := fun _ ↦ rfl
    simp_rw [hadd, add_mul]
    exact setIntegral_add_fun
      (integrableOn_cell_of_continuous T
        ((continuous_of_mem_poly p₁.mem_poly).mul (continuous_of_mem_poly q.mem_poly)))
      (integrableOn_cell_of_continuous T
        ((continuous_of_mem_poly p₂.mem_poly).mul (continuous_of_mem_poly q.mem_poly)))
  smul_left p q c := by
    simp only [cellScalarInner_def]
    have hsmul : ∀ x, (c • p).toFun x = c * p.toFun x := fun _ ↦ rfl
    simp_rw [hsmul, mul_assoc, conj_trivial]; exact integral_const_mul c _

noncomputable instance instNormedAddCommGroup (T : PolygonalElement N)
    (hne : T.interiorSet.Nonempty) (k : ℕ) :
    NormedAddCommGroup (ScalarPolyCell T hne k) :=
  (innerProductCore T hne k).toNormedAddCommGroup

noncomputable instance instInnerProductSpace (T : PolygonalElement N)
    (hne : T.interiorSet.Nonempty) (k : ℕ) :
    InnerProductSpace ℝ (ScalarPolyCell T hne k) :=
  InnerProductSpace.ofCore (innerProductCore T hne k).toCore

theorem inner_eq_cellScalarInner {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {k : ℕ}
    (p q : ScalarPolyCell T hne k) :
    ⟪p, q⟫_ℝ = cellScalarInner T p.toFun q.toFun := rfl

end ScalarPolyCell

private lemma inner_sum_orthonormalBasis_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] ℝ) (p : E) :
    ⟪∑ j, L (stdOrthonormalBasis ℝ E j) • stdOrthonormalBasis ℝ E j, p⟫_ℝ = L p := by
  let b := stdOrthonormalBasis ℝ E
  calc ⟪∑ j, L (b j) • b j, p⟫_ℝ
    _ = ∑ j, L (b j) * ⟪b j, p⟫_ℝ := by simp [sum_inner, real_inner_smul_left]
    _ = ∑ j, L (⟪b j, p⟫_ℝ • b j) := Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, smul_eq_mul, mul_comm]
    _ = L (∑ j, ⟪b j, p⟫_ℝ • b j) := (map_sum L _ _).symm
    _ = L (∑ j, b.repr p j • b j) := by simp_rw [← b.repr_apply_apply]
    _ = L p := by rw [b.sum_repr p]

/-- Elementwise $L^2(T^\circ)$-orthogonal projection `Q_{0,k} : (Vec2 → ℝ) → ScalarPolyCell T hne k`
onto `P_k(ℝ²)`. -/
noncomputable def scalarProjCell {T : PolygonalElement N} (hne : T.interiorSet.Nonempty)
    (k : ℕ) (u : Vec2 → ℝ) : ScalarPolyCell T hne k :=
  let b := stdOrthonormalBasis ℝ (ScalarPolyCell T hne k)
  ∑ j, cellScalarInner T u (b j).toFun • b j

private lemma integrableOn_mul_poly_cell (T : PolygonalElement N) {u : Vec2 → ℝ}
    (hu : IntegrableOn u T.interiorSet volume) {k : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 k) :
    IntegrableOn (fun x ↦ u x * p x) T.interiorSet volume := by
  obtain ⟨M, hM⟩ := (T.isBounded_interiorSet.isCompact_closure.image
    (continuous_of_mem_poly hp).norm).bddAbove
  have hswap : (fun x ↦ u x * p x) = fun x ↦ p x * u x := funext fun _ ↦ mul_comm _ _
  rw [hswap]; refine hu.bdd_mul (c := M) (continuous_of_mem_poly hp).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem T.isOpen_interiorSet.measurableSet] with x hx
  exact hM ⟨x, subset_closure hx, rfl⟩

/-- Characteristic orthogonality identity for `scalarProjCell`:
`∫_{T°} (Q_{0,k} u)(x) p(x) dx = ∫_{T°} u(x) p(x) dx` for every `p ∈ P_k(ℝ²)`. -/
theorem inner_scalarProjCell_eq {T : PolygonalElement N} (hne : T.interiorSet.Nonempty)
    (k : ℕ) {u : Vec2 → ℝ} (hu : IntegrableOn u T.interiorSet volume)
    (p : ScalarPolyCell T hne k) :
    cellScalarInner T (scalarProjCell hne k u).toFun p.toFun = cellScalarInner T u p.toFun := by
  let L : ScalarPolyCell T hne k →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ cellScalarInner T u q.toFun
      map_add' := fun q₁ q₂ ↦ by
        simp only [cellScalarInner_def, ScalarPolyCell.add_apply, mul_add]
        exact integral_add (integrableOn_mul_poly_cell T hu q₁.mem_poly)
          (integrableOn_mul_poly_cell T hu q₂.mem_poly)
      map_smul' := fun c q ↦ by
        simp only [cellScalarInner_def, ScalarPolyCell.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun x ↦ u x * (c * q.toFun x)) = fun x ↦ c * (u x * q.toFun x) := by
          ext x; ring
        rw [hmul, integral_const_mul] }
  rw [← ScalarPolyCell.inner_eq_cellScalarInner]; exact inner_sum_orthonormalBasis_eq L p

private lemma cellScalarNormSq_sub_eq_add (T : PolygonalElement N) {u q p : Vec2 → ℝ}
    (h1 : IntegrableOn (fun x ↦ (u x - q x) ^ 2) T.interiorSet volume)
    (h2 : IntegrableOn (fun x ↦ (q x - p x) ^ 2) T.interiorSet volume)
    (h3 : IntegrableOn (fun x ↦ (u x - q x) * (q x - p x)) T.interiorSet volume)
    (horth : (∫ x in T.interiorSet, (u x - q x) * (q x - p x)) = 0) :
    cellScalarNormSq T (u - p) = cellScalarNormSq T (u - q) + cellScalarNormSq T (q - p) := by
  simp only [cellScalarNormSq_def, Pi.sub_apply]
  let f1 : Vec2 → ℝ := fun x ↦ (u x - q x) ^ 2
  let f2 : Vec2 → ℝ := fun x ↦ (q x - p x) ^ 2
  let f3 : Vec2 → ℝ := fun x ↦ 2 * ((u x - q x) * (q x - p x))
  have h12 : IntegrableOn (fun x ↦ f1 x + f2 x) T.interiorSet volume := h1.add h2
  have hpt : ∀ x ∈ T.interiorSet, (u x - p x) ^ 2 = (f1 x + f2 x) + f3 x := fun _ _ ↦ by
    dsimp [f1, f2, f3]; ring
  rw [setIntegral_congr_fun T.isOpen_interiorSet.measurableSet hpt,
    setIntegral_add_fun h12 (h3.const_mul 2), setIntegral_add_fun h1 h2]
  have hf3 : (∫ x in T.interiorSet, f3 x) = 0 := by
    dsimp [f3]; rw [integral_const_mul, horth, mul_zero]
  linarith

/-- Best-approximation contraction for `scalarProjCell` in $L^2(T^\circ)$:
`‖u - Q_{0,k} u‖_{T°}^2 ≤ ‖u - p‖_{T°}^2` for every `p ∈ P_k(ℝ²)`. -/
theorem cellScalarNormSq_sub_scalarProjCell_le {T : PolygonalElement N}
    (hne : T.interiorSet.Nonempty) (k : ℕ) {u : Vec2 → ℝ}
    (hu : IntegrableOn u T.interiorSet volume)
    (hu_sq : IntegrableOn (fun x ↦ u x ^ 2) T.interiorSet volume)
    (p : ScalarPolyCell T hne k) :
    cellScalarNormSq T (u - (scalarProjCell hne k u).toFun) ≤
      cellScalarNormSq T (u - p.toFun) := by
  let q := scalarProjCell hne k u
  have h1 : IntegrableOn (fun x ↦ (u x - q.toFun x) ^ 2) T.interiorSet volume := by
    have heq : (fun x ↦ (u x - q.toFun x) ^ 2) =
        fun x ↦ (u x ^ 2 + q.toFun x ^ 2) - 2 * (u x * q.toFun x) := by ext x; ring
    rw [heq]; exact (hu_sq.add (integrableOn_cell_of_continuous T
      ((continuous_of_mem_poly q.mem_poly).pow 2))).sub
      ((integrableOn_mul_poly_cell T hu q.mem_poly).const_mul 2)
  have h2 : IntegrableOn (fun x ↦ (q.toFun x - p.toFun x) ^ 2) T.interiorSet volume :=
    integrableOn_cell_of_continuous T ((continuous_of_mem_poly (q - p).mem_poly).pow 2)
  let g1 : Vec2 → ℝ := fun x ↦ u x * (q.toFun x - p.toFun x)
  let g2 : Vec2 → ℝ := fun x ↦ q.toFun x * (q.toFun x - p.toFun x)
  have hsub : (fun x ↦ (u x - q.toFun x) * (q.toFun x - p.toFun x)) = fun x ↦ g1 x - g2 x := by
    ext x; dsimp [g1, g2]; ring
  have hg1 : IntegrableOn g1 T.interiorSet volume :=
    integrableOn_mul_poly_cell T hu (q - p).mem_poly
  have hg2 : IntegrableOn g2 T.interiorSet volume :=
    integrableOn_cell_of_continuous T
      ((continuous_of_mem_poly q.mem_poly).mul (continuous_of_mem_poly (q - p).mem_poly))
  have h3 : IntegrableOn (fun x ↦ (u x - q.toFun x) * (q.toFun x - p.toFun x))
      T.interiorSet volume := by
    rw [hsub]; exact hg1.sub hg2
  have horth : (∫ x in T.interiorSet, (u x - q.toFun x) * (q.toFun x - p.toFun x)) = 0 := by
    have h1' : (∫ x in T.interiorSet, g2 x) = ∫ x in T.interiorSet, g1 x := by
      have h0 := inner_scalarProjCell_eq hne k hu (q - p)
      simp only [cellScalarInner_def, ScalarPolyCell.sub_apply] at h0
      exact h0
    rw [hsub, setIntegral_sub_fun hg1 hg2, h1', sub_self]
  rw [cellScalarNormSq_sub_eq_add T h1 h2 h3 horth]
  have hnn : 0 ≤ cellScalarNormSq T (q.toFun - p.toFun) :=
    setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
  linarith

/-- Elementwise $L^2(T^\circ)$-orthogonal projection `Q_r : (Vec2 → Vec2) → VecPolyCell T hne r`
onto `[P_r(ℝ²)]^2`. -/
noncomputable def vecProjCell {T : PolygonalElement N} (hne : T.interiorSet.Nonempty)
    (r : ℕ) (φ : Vec2 → Vec2) : VecPolyCell T hne r :=
  let b := stdOrthonormalBasis ℝ (VecPolyCell T hne r)
  ∑ j, cellVecInner T φ (b j).toFun • b j

private lemma continuous_vecPolyCell {T : PolygonalElement N} {hne : T.interiorSet.Nonempty}
    {r : ℕ} (χ : VecPolyCell T hne r) : Continuous χ.toFun := by
  have heq : χ.toFun = fun x ↦ (χ.toFun x 0) • EuclideanSpace.single 0 1 +
      (χ.toFun x 1) • EuclideanSpace.single 1 1 := funext fun x ↦ by
    ext i; fin_cases i <;> simp
  have hmem := mem_vecPolySubmodule_iff.mp χ.mem_vecPoly
  rw [heq]; exact ((continuous_of_mem_poly hmem.1).smul continuous_const).add
    ((continuous_of_mem_poly hmem.2).smul continuous_const)

private lemma integrableOn_inner_vecPolyCell (T : PolygonalElement N)
    {hne : T.interiorSet.Nonempty} {φ : Vec2 → Vec2}
    (hφ : IntegrableOn φ T.interiorSet volume) {r : ℕ} (χ : VecPolyCell T hne r) :
    IntegrableOn (fun x ↦ ⟪φ x, χ.toFun x⟫_ℝ) T.interiorSet volume := by
  obtain ⟨M, hM⟩ :=
    (T.isBounded_interiorSet.isCompact_closure.image (continuous_vecPolyCell χ).norm).bddAbove
  refine Integrable.mono' (g := fun x ↦ M * ‖φ x‖) (hφ.norm.const_mul M)
    (continuous_inner.comp_aestronglyMeasurable
      (hφ.aestronglyMeasurable.prodMk (continuous_vecPolyCell χ).aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem T.isOpen_interiorSet.measurableSet] with x hx
  calc ‖⟪φ x, χ.toFun x⟫_ℝ‖ ≤ ‖φ x‖ * ‖χ.toFun x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖φ x‖ * M := mul_le_mul_of_nonneg_left (hM ⟨x, subset_closure hx, rfl⟩) (norm_nonneg _)
    _ = M * ‖φ x‖ := mul_comm _ _

/-- Characteristic orthogonality identity for `vecProjCell`:
`(Q_r φ, ψ)_{T°} = (φ, ψ)_{T°}` for every `ψ ∈ [P_r(ℝ²)]^2`. -/
theorem inner_vecProjCell_eq {T : PolygonalElement N} (hne : T.interiorSet.Nonempty)
    (r : ℕ) {φ : Vec2 → Vec2} (hφ : IntegrableOn φ T.interiorSet volume)
    (ψ : VecPolyCell T hne r) :
    cellVecInner T (vecProjCell hne r φ).toFun ψ.toFun = cellVecInner T φ ψ.toFun := by
  let L : VecPolyCell T hne r →ₗ[ℝ] ℝ :=
    { toFun := fun χ ↦ cellVecInner T φ χ.toFun
      map_add' := fun χ₁ χ₂ ↦ by
        simp only [cellVecInner_def, VecPolyCell.add_apply, inner_add_right]
        exact integral_add (integrableOn_inner_vecPolyCell T hφ χ₁)
          (integrableOn_inner_vecPolyCell T hφ χ₂)
      map_smul' := fun c χ ↦ by
        simp only [cellVecInner_def, VecPolyCell.smul_apply, inner_smul_right, RingHom.id_apply]
        exact integral_const_mul c _ }
  rw [← VecPolyCell.inner_eq_cellVecInner]; exact inner_sum_orthonormalBasis_eq L ψ

/-- Uniqueness of `vecProjCell`: any `g ∈ VecPolyCell T hne r` satisfying
`(g, ψ)_{T°} = (φ, ψ)_{T°}` for all `ψ ∈ VecPolyCell T hne r` equals `vecProjCell hne r φ`. -/
theorem eq_vecProjCell {T : PolygonalElement N} (hne : T.interiorSet.Nonempty)
    (r : ℕ) {φ : Vec2 → Vec2} (hφ : IntegrableOn φ T.interiorSet volume)
    (g : VecPolyCell T hne r)
    (hg : ∀ ψ : VecPolyCell T hne r, cellVecInner T g.toFun ψ.toFun = cellVecInner T φ ψ.toFun) :
    g = vecProjCell hne r φ := by
  apply ext_inner_right ℝ; intro ψ
  rw [VecPolyCell.inner_eq_cellVecInner, VecPolyCell.inner_eq_cellVecInner,
    hg ψ, inner_vecProjCell_eq hne r hφ ψ]

private lemma cellVecNormSq_sub_eq_add (T : PolygonalElement N) {φ q ψ : Vec2 → Vec2}
    (h1 : IntegrableOn (fun x ↦ ‖φ x - q x‖ ^ 2) T.interiorSet volume)
    (h2 : IntegrableOn (fun x ↦ ‖q x - ψ x‖ ^ 2) T.interiorSet volume)
    (h3 : IntegrableOn (fun x ↦ ⟪φ x - q x, q x - ψ x⟫_ℝ) T.interiorSet volume)
    (horth : (∫ x in T.interiorSet, ⟪φ x - q x, q x - ψ x⟫_ℝ) = 0) :
    cellVecNormSq T (φ - ψ) = cellVecNormSq T (φ - q) + cellVecNormSq T (q - ψ) := by
  simp only [cellVecNormSq_def, Pi.sub_apply]
  let f1 : Vec2 → ℝ := fun x ↦ ‖φ x - q x‖ ^ 2
  let f2 : Vec2 → ℝ := fun x ↦ ‖q x - ψ x‖ ^ 2
  let f3 : Vec2 → ℝ := fun x ↦ 2 * ⟪φ x - q x, q x - ψ x⟫_ℝ
  have h12 : IntegrableOn (fun x ↦ f1 x + f2 x) T.interiorSet volume := h1.add h2
  have hpt : ∀ x ∈ T.interiorSet, ‖φ x - ψ x‖ ^ 2 = (f1 x + f2 x) + f3 x := fun x _ ↦ by
    have hs : φ x - ψ x = (φ x - q x) + (q x - ψ x) := by abel
    dsimp [f1, f2, f3]; rw [hs, norm_add_sq_real]; ring
  rw [setIntegral_congr_fun T.isOpen_interiorSet.measurableSet hpt,
    setIntegral_add_fun h12 (h3.const_mul 2), setIntegral_add_fun h1 h2]
  have hf3 : (∫ x in T.interiorSet, f3 x) = 0 := by
    dsimp [f3]; rw [integral_const_mul, horth, mul_zero]
  linarith

/-- Best-approximation contraction for `vecProjCell` in $L^2(T^\circ)$:
`‖φ - Q_r φ‖_{T°}^2 ≤ ‖φ - ψ‖_{T°}^2` for every `ψ ∈ [P_r(ℝ²)]^2`. -/
theorem cellVecNormSq_sub_vecProjCell_le {T : PolygonalElement N}
    (hne : T.interiorSet.Nonempty) (r : ℕ) {φ : Vec2 → Vec2}
    (hφ : IntegrableOn φ T.interiorSet volume)
    (hφ_sq : IntegrableOn (fun x ↦ ‖φ x‖ ^ 2) T.interiorSet volume)
    (ψ : VecPolyCell T hne r) :
    cellVecNormSq T (φ - (vecProjCell hne r φ).toFun) ≤
      cellVecNormSq T (φ - ψ.toFun) := by
  let q := vecProjCell hne r φ
  have h1 : IntegrableOn (fun x ↦ ‖φ x - q.toFun x‖ ^ 2) T.interiorSet volume := by
    have heq : (fun x ↦ ‖φ x - q.toFun x‖ ^ 2) =
        fun x ↦ (‖φ x‖ ^ 2 + ‖q.toFun x‖ ^ 2) - 2 * ⟪φ x, q.toFun x⟫_ℝ := by
      ext x; rw [norm_sub_sq_real]; ring
    rw [heq]; exact (hφ_sq.add (integrableOn_cell_of_continuous T
      ((continuous_vecPolyCell q).norm.pow 2))).sub
      ((integrableOn_inner_vecPolyCell T hφ q).const_mul 2)
  have h2 : IntegrableOn (fun x ↦ ‖q.toFun x - ψ.toFun x‖ ^ 2) T.interiorSet volume :=
    integrableOn_cell_of_continuous T ((continuous_vecPolyCell (q - ψ)).norm.pow 2)
  let g1 : Vec2 → ℝ := fun x ↦ ⟪φ x, q.toFun x - ψ.toFun x⟫_ℝ
  let g2 : Vec2 → ℝ := fun x ↦ ⟪q.toFun x, q.toFun x - ψ.toFun x⟫_ℝ
  have hsub : (fun x ↦ ⟪φ x - q.toFun x, q.toFun x - ψ.toFun x⟫_ℝ) = fun x ↦ g1 x - g2 x := by
    ext x; dsimp [g1, g2]; simp [inner_sub_left]
  have hg1 : IntegrableOn g1 T.interiorSet volume :=
    integrableOn_inner_vecPolyCell T hφ (q - ψ)
  have hg2 : IntegrableOn g2 T.interiorSet volume :=
    integrableOn_cell_of_continuous T
      ((continuous_vecPolyCell q).inner (continuous_vecPolyCell (q - ψ)))
  have h3 : IntegrableOn (fun x ↦ ⟪φ x - q.toFun x, q.toFun x - ψ.toFun x⟫_ℝ)
      T.interiorSet volume := by
    rw [hsub]; exact hg1.sub hg2
  have horth : (∫ x in T.interiorSet, ⟪φ x - q.toFun x, q.toFun x - ψ.toFun x⟫_ℝ) = 0 := by
    have h1' : (∫ x in T.interiorSet, g2 x) = ∫ x in T.interiorSet, g1 x := by
      have h0 := inner_vecProjCell_eq hne r hφ (q - ψ)
      simp only [cellVecInner_def, VecPolyCell.sub_apply] at h0
      exact h0
    rw [hsub, setIntegral_sub_fun hg1 hg2, h1', sub_self]
  rw [cellVecNormSq_sub_eq_add T h1 h2 h3 horth]
  have hnn : 0 ≤ cellVecNormSq T (q.toFun - ψ.toFun) :=
    setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
  linarith

private lemma continuous_gradVec {u : Vec2 → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (gradVec u) := by
  have h0 : Continuous (fun x ↦ fderiv ℝ u x (EuclideanSpace.single 0 1)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 : Continuous (fun x ↦ fderiv ℝ u x (EuclideanSpace.single 1 1)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have heq : gradVec u = fun x ↦ (gradVec u x 0) • EuclideanSpace.single 0 1 +
      (gradVec u x 1) • EuclideanSpace.single 1 1 := funext fun x ↦ by
    ext i; fin_cases i <;> simp
  rw [heq]; exact (h0.smul continuous_const).add (h1.smul continuous_const)

/-- **Commuting discrete weak gradient identity**: for every `C¹` function `u : Vec2 → ℝ`,
`discreteWeakGrad hne r (WeakFunction.ofFun u) = vecProjCell hne r (gradVec u)`. -/
theorem discreteWeakGrad_ofFun_eq_vecProjCell {T : PolygonalElement N}
    (hne : T.interiorSet.Nonempty) (r : ℕ) {u : Vec2 → ℝ} (hu : ContDiff ℝ 1 u) :
    discreteWeakGrad hne r (WeakFunction.ofFun u) = vecProjCell hne r (gradVec u) := by
  have hint : IntegrableOn (gradVec u) T.interiorSet volume :=
    (continuous_gradVec hu).continuousOn.integrableOn_compact
      T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure
  exact eq_vecProjCell hne r hint _ fun ψ ↦ discreteWeakGrad_ofFun_eq_proj hne r hu ψ

end CellProjections

/-! ### 2. Edge $L^2(e_i)$ Polynomial Projection -/

section EdgeProjection

variable {N : ℕ}

/-- Normalized affine arc-length coordinate `(edgeLength T.poly i)⁻¹ * ⟪x - p_i, t_i⟫` along
the `i`-th edge of `T`, mapping `(1 - t) • p_i + t • p_{i+1}` to `t`. -/
@[expose] noncomputable def edgeCoord (T : PolygonalElement N) (i : Fin N) (x : Vec2) : ℝ :=
  (edgeLength T.poly i)⁻¹ * ⟪x - T.poly i, edgeTangent T.poly i⟫_ℝ

theorem edgeCoord_def (T : PolygonalElement N) (i : Fin N) (x : Vec2) :
    edgeCoord T i x = (edgeLength T.poly i)⁻¹ * ⟪x - T.poly i, edgeTangent T.poly i⟫_ℝ := rfl

private lemma norm_edgeTangent_of_isSimple {poly : Polygon Vec2 N} (hs : poly.IsSimple ℝ)
    (i : Fin N) : ‖edgeTangent poly i‖ = 1 := by
  have hlen : 0 < edgeLength poly i := edgeLength_pos_of_isSimple hs i
  rw [edgeTangent_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hlen.le),
    ← edgeLength_def, inv_mul_cancel₀ hlen.ne']

theorem edgeCoord_apply_segment (T : PolygonalElement N) (i : Fin N) (t : ℝ) :
    edgeCoord T i ((1 - t) • T.poly i + t • T.poly (finRotate N i)) = t := by
  have hlen : 0 < edgeLength T.poly i := edgeLength_pos_of_isSimple T.isSimple i
  have hsub : (1 - t) • T.poly i + t • T.poly (finRotate N i) - T.poly i =
      (t * edgeLength T.poly i) • edgeTangent T.poly i := by
    rw [edgeTangent_def, smul_smul, mul_assoc, mul_inv_cancel₀ hlen.ne', mul_one]; module
  rw [edgeCoord_def, hsub, inner_smul_left, real_inner_self_eq_norm_sq,
    norm_edgeTangent_of_isSimple T.isSimple i]
  simp only [conj_trivial, one_pow, mul_one]; field_simp [hlen.ne']

/-- Composing a univariate polynomial of degree at most `k` with an affine functional on `Vec2`
produces a polynomial function in `Module.polyFunSubmodule Vec2 k`. -/
theorem affine_comp_mem_polyFunSubmodule {k : ℕ} {f : Polynomial ℝ}
    (hf : f ∈ Polynomial.degreeLE ℝ k) (l : Vec2 → ℝ)
    (hl : ∃ c : ℝ, ∃ v : Vec2, ∀ x : Vec2, l x = c + ⟪x, v⟫_ℝ) :
    (fun x ↦ f.eval (l x)) ∈ Module.polyFunSubmodule Vec2 k := by
  obtain ⟨c, v, hlv⟩ := hl
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv
  rw [Module.mem_polyFunSubmodule_iff_of_affineEquiv e]
  let lin : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C c + MvPolynomial.C (v 0) * MvPolynomial.X 0 +
      MvPolynomial.C (v 1) * MvPolynomial.X 1
  have hlin_deg : lin.totalDegree ≤ 1 := by
    have h0 : (MvPolynomial.C (v 0) * MvPolynomial.X (0 : Fin 2)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])
    have h1 : (MvPolynomial.C (v 1) * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1) h0)) h1)
  have hdeg : f.natDegree ≤ k :=
    Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hf)
  let P : MvPolynomial (Fin 2) ℝ := f.sum fun m a ↦ MvPolynomial.C a * lin ^ m
  refine ⟨P, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_).trans le_rfl
    have hm_le : m ≤ f.natDegree := Polynomial.le_natDegree_of_mem_supp m hm
    calc (MvPolynomial.C (f.coeff m) * lin ^ m).totalDegree
      _ ≤ (MvPolynomial.C (f.coeff m)).totalDegree + (lin ^ m).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + m * lin.totalDegree := by
          rw [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add_left (MvPolynomial.totalDegree_pow _ _) 0
      _ ≤ m * 1 := by simpa using Nat.mul_le_mul_left m hlin_deg
      _ ≤ k := by omega
  · have heval_lin : MvPolynomial.eval (e x) lin = l x := by
      have he0 : e x 0 = x 0 := rfl; have he1 : e x 1 = x 1 := rfl
      simp only [lin, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, he0, he1, hlv x,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
    simp only [P, Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_pow, heval_lin]

/-- Restricting a bivariate polynomial function `p ∈ Module.polyFunSubmodule Vec2 k` along an
affine segment `(1 - t) • a + t • b` yields a univariate polynomial of degree at most `k`. -/
theorem polyFunSubmodule_comp_segment_mem_degreeLE {k : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 k) (a b : Vec2) :
    ∃ f ∈ Polynomial.degreeLE ℝ k,
      ∀ t : ℝ, p ((1 - t) • a + t • b) = f.eval t := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv
  obtain ⟨P, hP, hpP⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hp
  rw [MvPolynomial.mem_restrictTotalDegree] at hP
  let g : Fin 2 → Polynomial ℝ := fun m ↦
    Polynomial.C (a m) + Polynomial.C (b m - a m) * Polynomial.X
  have hg_deg : ∀ m : Fin 2, (g m).degree ≤ (1 : ℕ) := fun m ↦
    (Polynomial.degree_add_le _ _).trans
      (max_le (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr zero_le_one))
        (Polynomial.degree_C_mul_X_le _))
  let f : Polynomial ℝ := ∑ s ∈ P.support, Polynomial.C (P.coeff s) * s.prod fun m n ↦ g m ^ n
  refine ⟨f, Polynomial.mem_degreeLE.mpr ((Polynomial.degree_sum_le _ _).trans
    (Finset.sup_le fun s hs ↦ ?_)), fun t ↦ ?_⟩
  · have hs_deg : s.sum (fun _ n ↦ n) ≤ k := (MvPolynomial.le_totalDegree hs).trans hP
    have hprod_le : (s.prod fun m n ↦ g m ^ n).degree ≤
        ((s.sum fun _ n ↦ n : ℕ) : WithBot ℕ) := by
      rw [Finsupp.prod, Finsupp.sum, Nat.cast_sum]
      refine (Polynomial.degree_prod_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      refine (Polynomial.degree_pow_le _ _).trans ?_; rw [nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left (hg_deg m) (Nat.cast_nonneg _)
    calc (Polynomial.C (P.coeff s) * s.prod fun m n ↦ g m ^ n).degree
      _ ≤ (Polynomial.C (P.coeff s)).degree + (s.prod fun m n ↦ g m ^ n).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + ((s.sum fun _ n ↦ n : ℕ) : WithBot ℕ) :=
          add_le_add Polynomial.degree_C_le hprod_le
      _ = ((s.sum fun _ n ↦ n : ℕ) : WithBot ℕ) := zero_add _
      _ ≤ (k : WithBot ℕ) := WithBot.coe_le_coe.mpr hs_deg
  · rw [hpP]
    have hcoord : (fun m : Fin 2 ↦ (g m).eval t) = e ((1 - t) • a + t • b) := by
      ext m; have hem : e ((1 - t) • a + t • b) m = (1 - t) * a m + t * b m := rfl
      simp only [g, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        hem]; ring
    rw [MvPolynomial.eval_eq']
    change (∑ d ∈ P.support, P.coeff d * ∏ i, e ((1 - t) • a + t • b) i ^ d i) =
      Polynomial.evalRingHom t f
    simp only [f, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    change (∏ i, e ((1 - t) • a + t • b) i ^ d i) =
      Polynomial.evalRingHom t (d.prod fun m n ↦ g m ^ n)
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, Polynomial.coe_evalRingHom, congrFun hcoord i]

private lemma continuous_eq_zero_on_Icc_of_intervalIntegral_sq_eq_zero {g : ℝ → ℝ}
    (hg : Continuous g) (hint : (∫ t in (0 : ℝ)..1, g t ^ 2) = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : g t = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one] at hint
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    ((hg.pow 2).intervalIntegrable 0 1).1).mp hint
  have hzero_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, g s = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
    intro s hs; by_contra hne0
    have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ {u | 0 < g u ^ 2}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const (hg.pow 2))
    have hsub : Ioo (0 : ℝ) 1 ∩ {u | 0 < g u ^ 2} ⊆
        {y | ¬(y ∈ Ioc (0 : ℝ) 1 → g y ^ 2 = 0)} := fun y hy h ↦
      hy.2.ne' (h (Ioo_subset_Ioc_self hy.1))
    exact (hopen.measure_pos volume ⟨s, hs, sq_pos_of_ne_zero hne0⟩).ne'
      (measure_mono_null hsub (ae_iff.mp hae))
  have hmem_cl : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  exact (isClosed_eq hg continuous_const).closure_subset_iff.mpr hzero_Ioo hmem_cl

private noncomputable def unitIntervalInner (f g : Polynomial ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f.eval t * g.eval t

private lemma unitIntervalInner_eq_zero_iff {q : ℕ} {f : Polynomial.degreeLE ℝ q} :
    unitIntervalInner f.1 f.1 = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; simp [unitIntervalInner]⟩
  have hsq : (∫ t in (0 : ℝ)..1, (f.1.eval t) ^ 2) = 0 := by
    simpa [unitIntervalInner, sq] using h0
  have hzero_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, f.1.eval t = 0 := fun t ht ↦
    continuous_eq_zero_on_Icc_of_intervalIntegral_sq_eq_zero f.1.continuous hsq
      (Ioo_subset_Icc_self ht)
  have hfun0 : (fun t ↦ f.1.eval t) = 0 :=
    polyFunSubmodule_eq_zero_of_eqOn_zero (by rw [interior_Ioo]; exact ⟨1 / 2, by norm_num⟩)
      (Polynomial.mem_polyFunSubmodule_real_iff.mpr ⟨f.1, f.2, fun _ ↦ rfl⟩) hzero_Ioo
  exact Subtype.ext (Polynomial.funext fun t ↦ by simpa using congrFun hfun0 t)

@[instance_reducible]
private noncomputable def unitIntervalInnerCore (q : ℕ) :
    InnerProductSpace.Core ℝ (Polynomial.degreeLE ℝ q) where
  inner f g := unitIntervalInner f.1 g.1
  conj_inner_symm _ _ := by simp [unitIntervalInner, mul_comm]
  re_inner_nonneg f := by
    simpa [unitIntervalInner] using
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ mul_self_nonneg (f.1.eval t)
  definite _ h0 := unitIntervalInner_eq_zero_iff.mp h0
  add_left f₁ f₂ g := by
    simp only [unitIntervalInner, Submodule.coe_add, Polynomial.eval_add, add_mul]
    exact intervalIntegral_add_fun
      ((f₁.1.continuous.mul g.1.continuous).intervalIntegrable 0 1)
      ((f₂.1.continuous.mul g.1.continuous).intervalIntegrable 0 1)
  smul_left _ _ c := by
    simp only [unitIntervalInner, Submodule.coe_smul, Polynomial.eval_smul, smul_eq_mul,
      conj_trivial, mul_assoc, intervalIntegral.integral_const_mul]

private noncomputable instance instNormedAddCommGroupDegreeLE (q : ℕ) :
    NormedAddCommGroup (Polynomial.degreeLE ℝ q) :=
  (unitIntervalInnerCore q).toNormedAddCommGroup

private noncomputable instance instInnerProductSpaceDegreeLE (q : ℕ) :
    InnerProductSpace ℝ (Polynomial.degreeLE ℝ q) :=
  InnerProductSpace.ofCore (unitIntervalInnerCore q).toCore

private noncomputable instance instFiniteDimensionalDegreeLE (q : ℕ) :
    FiniteDimensional ℝ (Polynomial.degreeLE ℝ q) := by
  rw [← Polynomial.degreeLT_succ_eq_degreeLE]
  exact LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv ℝ (q + 1)).symm

private noncomputable def unitIntervalPolyProj (q : ℕ) (w : ℝ → ℝ) : Polynomial.degreeLE ℝ q :=
  let b := stdOrthonormalBasis ℝ (Polynomial.degreeLE ℝ q)
  ∑ j, (∫ t in (0 : ℝ)..1, w t * (b j).1.eval t) • b j

private lemma intervalIntegrable_mul_continuous {w g : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 1) (hg : Continuous g) :
    IntervalIntegrable (fun t ↦ w t * g t) volume 0 1 := by
  have heq : (fun t ↦ g t * w t) = fun t ↦ w t * g t := funext fun _ ↦ mul_comm _ _
  exact heq ▸ hw.continuousOn_mul hg.continuousOn

private lemma inner_unitIntervalPolyProj_eq (q : ℕ) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 1) (f : Polynomial.degreeLE ℝ q) :
    unitIntervalInner (unitIntervalPolyProj q w).1 f.1 = ∫ t in (0 : ℝ)..1, w t * f.1.eval t := by
  let L : Polynomial.degreeLE ℝ q →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ t in (0 : ℝ)..1, w t * g.1.eval t
      map_add' := fun g₁ g₂ ↦ by
        simp only [Submodule.coe_add, Polynomial.eval_add, mul_add]
        exact intervalIntegral_add_fun
          (intervalIntegrable_mul_continuous hw g₁.1.continuous)
          (intervalIntegrable_mul_continuous hw g₂.1.continuous)
      map_smul' := fun c g ↦ by
        simp only [Submodule.coe_smul, Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun t ↦ w t * (c * g.1.eval t)) = fun t ↦ c * (w t * g.1.eval t) := by
          ext t; ring
        rw [hmul, intervalIntegral.integral_const_mul] }
  exact inner_sum_orthonormalBasis_eq L f

/-- Edge $L^2(e_i)$-orthogonal projection `edgeProj T i q u : Vec2 → ℝ` onto `P_q(ℝ²)` along
the `i`-th edge of `T`. -/
noncomputable def edgeProj (T : PolygonalElement N) (i : Fin N) (q : ℕ)
    (u : Vec2 → ℝ) (x : Vec2) : ℝ :=
  (unitIntervalPolyProj q (fun t ↦ u ((1 - t) • T.poly i + t • T.poly (finRotate N i)))).1.eval
    (edgeCoord T i x)

/-- `edgeProj T i q u` belongs to `Module.polyFunSubmodule Vec2 q`. -/
theorem edgeProj_mem_polyFunSubmodule (T : PolygonalElement N) (i : Fin N) (q : ℕ)
    (u : Vec2 → ℝ) :
    edgeProj T i q u ∈ Module.polyFunSubmodule Vec2 q := by
  have heq : edgeProj T i q u = fun x ↦
      (unitIntervalPolyProj q
        (fun t ↦ u ((1 - t) • T.poly i + t • T.poly (finRotate N i)))).1.eval
        (edgeCoord T i x) := rfl
  rw [heq]; refine affine_comp_mem_polyFunSubmodule
    (unitIntervalPolyProj q (fun t ↦ u ((1 - t) • T.poly i + t • T.poly (finRotate N i)))).2
    (edgeCoord T i) ⟨-(edgeLength T.poly i)⁻¹ * ⟪T.poly i, edgeTangent T.poly i⟫_ℝ,
      (edgeLength T.poly i)⁻¹ • edgeTangent T.poly i, fun x ↦ ?_⟩
  rw [edgeCoord_def, inner_sub_left, inner_smul_right]; ring

/-- `edgeProj T i q u x` evaluates a univariate polynomial of degree at most `q` at the
normalized edge coordinate `edgeCoord T i x`. -/
theorem exists_degreeLE_edgeProj (T : PolygonalElement N) (i : Fin N) (q : ℕ)
    (u : Vec2 → ℝ) :
    ∃ f ∈ Polynomial.degreeLE ℝ q, ∀ x : Vec2, edgeProj T i q u x = f.eval (edgeCoord T i x) :=
  ⟨(unitIntervalPolyProj q (fun t ↦ u ((1 - t) • T.poly i + t • T.poly (finRotate N i)))).1,
   (unitIntervalPolyProj q (fun t ↦ u ((1 - t) • T.poly i + t • T.poly (finRotate N i)))).2,
   fun _ ↦ rfl⟩

/-- Characteristic $L^2(e_i)$-orthogonality of `edgeProj`: `∫_{e_i} (edgeProj T i q u) p ds =
∫_{e_i} u p ds` for every `p ∈ Module.polyFunSubmodule Vec2 q`. -/
theorem edgeIntegral_edgeProj_mul_eq (T : PolygonalElement N) (i : Fin N) (q : ℕ)
    {u : Vec2 → ℝ}
    (hu : IntervalIntegrable (fun t ↦ u ((1 - t) • T.poly i + t • T.poly (finRotate N i)))
      volume 0 1)
    {p : Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule Vec2 q) :
    edgeIntegral T.poly i (fun x ↦ edgeProj T i q u x * p x) =
      edgeIntegral T.poly i (fun x ↦ u x * p x) := by
  obtain ⟨f, hf, hpf⟩ := polyFunSubmodule_comp_segment_mem_degreeLE hp (T.poly i)
    (T.poly (finRotate N i))
  rw [edgeIntegral_def, edgeIntegral_def]; congr 1
  simp_rw [edgeProj, edgeCoord_apply_segment, hpf]
  exact inner_unitIntervalPolyProj_eq q hu ⟨f, hf⟩

/-- Best-approximation contraction for `edgeProj` in $L^2(e_i)$:
`∫_{e_i} (u - edgeProj T i q u)^2 ds ≤ ∫_{e_i} (u - p)^2 ds` for every `p ∈ P_q(ℝ²)`. -/
theorem edgeIntegral_sub_edgeProj_sq_le (T : PolygonalElement N) (i : Fin N) (q : ℕ)
    {u : Vec2 → ℝ}
    (hu : IntervalIntegrable (fun t ↦ u ((1 - t) • T.poly i + t • T.poly (finRotate N i)))
      volume 0 1)
    (hu_sq : IntervalIntegrable
      (fun t ↦ u ((1 - t) • T.poly i + t • T.poly (finRotate N i)) ^ 2) volume 0 1)
    {p : Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule Vec2 q) :
    edgeIntegral T.poly i (fun x ↦ (u x - edgeProj T i q u x) ^ 2) ≤
      edgeIntegral T.poly i (fun x ↦ (u x - p x) ^ 2) := by
  let w : ℝ → ℝ := fun t ↦ u ((1 - t) • T.poly i + t • T.poly (finRotate N i))
  let π1 := unitIntervalPolyProj q w
  obtain ⟨f, hf, hpf⟩ := polyFunSubmodule_comp_segment_mem_degreeLE hp (T.poly i)
    (T.poly (finRotate N i))
  rw [edgeIntegral_def, edgeIntegral_def]
  refine mul_le_mul_of_nonneg_left ?_ (edgeLength_nonneg T.poly i)
  have hπ_eval : ∀ t : ℝ,
      edgeProj T i q u ((1 - t) • T.poly i + t • T.poly (finRotate N i)) = π1.1.eval t := fun t ↦ by
    change (unitIntervalPolyProj q w).1.eval
      (edgeCoord T i ((1 - t) • T.poly i + t • T.poly (finRotate N i))) = π1.1.eval t
    rw [edgeCoord_apply_segment]
  simp_rw [hπ_eval, hpf]
  have hd_cont : Continuous (fun t ↦ π1.1.eval t - f.eval t) := π1.1.continuous.sub f.continuous
  let g1 : ℝ → ℝ := fun t ↦ w t * (π1.1.eval t - f.eval t)
  let g2 : ℝ → ℝ := fun t ↦ π1.1.eval t * (π1.1.eval t - f.eval t)
  have hsub : (fun t ↦ (w t - π1.1.eval t) * (π1.1.eval t - f.eval t)) = fun t ↦ g1 t - g2 t := by
    ext t; dsimp [g1, g2]; ring
  have hg1 : IntervalIntegrable g1 volume 0 1 := intervalIntegrable_mul_continuous hu hd_cont
  have hg2 : IntervalIntegrable g2 volume 0 1 :=
    (π1.1.continuous.mul hd_cont).intervalIntegrable 0 1
  have horth : (∫ t in (0 : ℝ)..1, (w t - π1.1.eval t) * (π1.1.eval t - f.eval t)) = 0 := by
    have h1 : (∫ t in (0 : ℝ)..1, g2 t) = ∫ t in (0 : ℝ)..1, g1 t := by
      have h0 := inner_unitIntervalPolyProj_eq q hu (π1 - ⟨f, hf⟩)
      simp only [unitIntervalInner, Submodule.coe_sub, Polynomial.eval_sub] at h0
      exact h0
    rw [hsub, intervalIntegral_sub_fun hg1 hg2, h1, sub_self]
  let f1 : ℝ → ℝ := fun t ↦ (w t - π1.1.eval t) ^ 2
  let f2 : ℝ → ℝ := fun t ↦ (π1.1.eval t - f.eval t) ^ 2
  let f3 : ℝ → ℝ := fun t ↦ 2 * ((w t - π1.1.eval t) * (π1.1.eval t - f.eval t))
  have hint_wπ : IntervalIntegrable f1 volume 0 1 := by
    have heq : f1 = fun t ↦ (w t ^ 2 + π1.1.eval t ^ 2) - 2 * (w t * π1.1.eval t) := by ext t; ring
    rw [heq]; exact (hu_sq.add ((π1.1.continuous.pow 2).intervalIntegrable 0 1)).sub
      ((intervalIntegrable_mul_continuous hu π1.1.continuous).const_mul 2)
  have hint_f2 : IntervalIntegrable f2 volume 0 1 := (hd_cont.pow 2).intervalIntegrable 0 1
  have hint_f3 : IntervalIntegrable f3 volume 0 1 := by
    have heq : f3 = fun t ↦ 2 * (g1 t - g2 t) := by ext t; dsimp [f3, g1, g2]; ring
    rw [heq]; exact (hg1.sub hg2).const_mul 2
  have hpt : ∀ t ∈ uIcc (0 : ℝ) 1, (w t - f.eval t) ^ 2 = (f1 t + f2 t) + f3 t := fun _ _ ↦ by
    dsimp [f1, f2, f3]; ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral_add_fun (hint_wπ.add hint_f2) hint_f3,
    intervalIntegral_add_fun hint_wπ hint_f2]
  have hf3_zero : (∫ t in (0 : ℝ)..1, f3 t) = 0 := by
    dsimp [f3]; rw [intervalIntegral.integral_const_mul, horth, mul_zero]
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, f2 t :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  linarith

/-- If `u` agrees on the `i`-th edge of `T` with some polynomial
`p ∈ Module.polyFunSubmodule Vec2 q`, then `edgeProj T i q u` reproduces `u` pointwise along that
edge. -/
theorem edgeProj_eq_self_on_edge (T : PolygonalElement N) (i : Fin N) (q : ℕ) {u : Vec2 → ℝ}
    (hu : ∃ p ∈ Module.polyFunSubmodule Vec2 q, ∀ x ∈ T.poly.edgeSet ℝ i, u x = p x) :
    ∀ x ∈ T.poly.edgeSet ℝ i, edgeProj T i q u x = u x := by
  obtain ⟨p, hp, hup⟩ := hu
  have hp_cont : Continuous p :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • T.poly i + t • T.poly (finRotate N i) ∈ T.poly.edgeSet ℝ i := by
    intro t ht; rw [Polygon.edgeSet]; refine ⟨t, ht, ?_⟩
    rw [AffineMap.lineMap_apply_module']; module
  have hseg_cont : Continuous (fun t : ℝ ↦ (1 - t) • T.poly i + t • T.poly (finRotate N i)) :=
    ((continuous_const.sub continuous_id').smul (continuous_const (y := T.poly i))).add
      (continuous_id'.smul (continuous_const (y := T.poly (finRotate N i))))
  have hu_int : IntervalIntegrable
      (fun t ↦ u ((1 - t) • T.poly i + t • T.poly (finRotate N i))) volume 0 1 :=
    ((hp_cont.comp hseg_cont).intervalIntegrable 0 1).congr fun t ht ↦
      (hup _ (hseg t (Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ ht)))).symm
  have hu_sq : IntervalIntegrable
      (fun t ↦ u ((1 - t) • T.poly i + t • T.poly (finRotate N i)) ^ 2) volume 0 1 :=
    (((hp_cont.pow 2).comp hseg_cont).intervalIntegrable 0 1).congr fun t ht ↦ by
      dsimp
      rw [hup _ (hseg t (Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ ht)))]
  have hle0 := edgeIntegral_sub_edgeProj_sq_le T i q hu_int hu_sq hp
  have hzero_rhs : edgeIntegral T.poly i (fun x ↦ (u x - p x) ^ 2) = 0 := by
    rw [edgeIntegral_def]
    have h0 : (∫ t in (0 : ℝ)..1,
        (u ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
          p ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
      rw [hup _ (hseg t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)), sub_self, sq, mul_zero]
    rw [h0, mul_zero]
  rw [hzero_rhs, edgeIntegral_def] at hle0
  have hint0 : (∫ t in (0 : ℝ)..1,
      (u ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
        edgeProj T i q u ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle0 (edgeLength_pos_of_isSimple T.isSimple i))
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have hint0_p : (∫ t in (0 : ℝ)..1,
      (p ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
        edgeProj T i q u ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2) = 0 := by
    refine (intervalIntegral.integral_congr (E := ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
      fun t ht ↦ ?_).trans hint0
    rw [hup _ (hseg t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht))]
  have hproj_cont : Continuous (edgeProj T i q u) :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (edgeProj_mem_polyFunSubmodule T i q u)).1.continuous
  intro x hx; rw [Polygon.edgeSet] at hx; rcases hx with ⟨t, ht, rfl⟩
  have hline : AffineMap.lineMap (k := ℝ) (p₀ := T.poly i) (p₁ := T.poly (finRotate N i)) t =
      (1 - t) • T.poly i + t • T.poly (finRotate N i) := by
    rw [AffineMap.lineMap_apply_module' (k := ℝ)]; module
  rw [hline]
  have ht0 := continuous_eq_zero_on_Icc_of_intervalIntegral_sq_eq_zero
    ((hp_cont.sub hproj_cont).comp hseg_cont) hint0_p ht
  have hup_t := hup _ (hseg t ht)
  dsimp at ht0
  linarith

end EdgeProjection

end PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin
