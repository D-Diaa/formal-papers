module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.SMul
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Scaling
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import TauCeti.Analysis.Convex.Gauge.Basic

import TauCeti.Analysis.Convex.Gauge.Rescale
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Minkowski Successive Minima, Reduced Basis Covolume Bounds, and Mahler–Banaszczyk Transference

In Gillet–Soulé arithmetic intersection theory, asymptotic comparisons between the Euclidean
covolume of a global section lattice and the norms of independent integral sections or dual
covectors rest on Euclidean successive minima (`euclideanMinima`, `minimaProd`) for the closed
unit ball (`unitBallBody`), Minkowski–Cassels reduced $\mathbb{Z}$-basis covolume bounds,
Mahler–Banaszczyk covector transference $1 \le \lambda_i(L)\lambda_{n-1-i}(L^\vee) \le
(2^n / \mathrm{vol}(B_E))^2$, and concrete sharpness/skewness on $\mathbb{Z}^n$ and
$\mathrm{diag}(\alpha_0, \dots, \alpha_{n-1})\mathbb{Z}^n$.

## Main declarations

* `unitBallBody`, `gauge_unitBallBody`, `euclideanMinima`, `minimaProd`.
* `exists_basis_prod_norm_le_minimaProd`, `covolume_le_factorial_div_two_pow_mul_minimaProd`,
  `covolume_two_sided_bounds_minimaProd`, `minima_exists_basis_prod_norm_le_covolume`.
* `one_le_euclideanMinima_mul_dual`, `transference_two_sided_bounds`.
* `minimaStandardLattice`, `minimaDiagLattice`, `transference_sharp_minimaStandardLattice`,
  `transference_sharp_minimaDiagLattice`, `transference_exists_minimaDiagLattice_unpaired_top_gt`,
  `minima_not_isometric_minimaDiagLattice_standard`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.CovectorVolume

open Module Submodule MeasureTheory
open scoped Pointwise RealInnerProductSpace Topology

/-! ### 1. Euclidean Unit-Ball Convex Body, Minkowskian Gauge, and Successive Minima -/

section UnitBallAndMinima

universe u v

/-- The closed Euclidean unit ball `{x : E | ‖x‖ ≤ 1}` packaged as a `ConvexBody E`. -/
def unitBallBody (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ConvexBody E where
  carrier := Metric.closedBall 0 1
  convex' := convex_closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  nonempty' := Metric.nonempty_closedBall.mpr zero_le_one

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem coe_unitBallBody :
    ((unitBallBody E : ConvexBody E) : Set E) = Metric.closedBall 0 1 := rfl

/-- Membership in `unitBallBody E` is characterized by `‖x‖ ≤ 1`. -/
theorem mem_unitBallBody_iff {x : E} : x ∈ unitBallBody E ↔ ‖x‖ ≤ 1 :=
  mem_closedBall_zero_iff

/-- `unitBallBody E` is centrally symmetric about the origin. -/
theorem neg_mem_unitBallBody {x : E} (hx : x ∈ unitBallBody E) : -x ∈ unitBallBody E :=
  mem_unitBallBody_iff.mpr (norm_neg x ▸ mem_unitBallBody_iff.mp hx)

/-- The origin lies in the topological interior of `unitBallBody E`. -/
theorem zero_mem_interior_unitBallBody : (0 : E) ∈ interior (unitBallBody E : Set E) :=
  mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
    Metric.mem_ball_self zero_lt_one⟩

/-- For `0 ≤ t`, scaling `unitBallBody E` by `t` gives `Metric.closedBall 0 t`. -/
theorem smul_unitBallBody {t : ℝ} (ht : 0 ≤ t) :
    t • (unitBallBody E : Set E) = Metric.closedBall 0 t := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [coe_unitBallBody, Set.zero_smul_set (Metric.nonempty_closedBall.mpr zero_le_one),
      Metric.closedBall_zero]
    exact Set.singleton_zero.symm
  · ext x
    rw [coe_unitBallBody, Set.mem_smul_set_iff_inv_smul_mem₀ htpos.ne',
      mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr htpos.le), inv_mul_le_iff₀ htpos, mul_one]

/-- The Minkowskian gauge functional of `unitBallBody E` equals the Euclidean norm `‖x‖`. -/
theorem gauge_unitBallBody (x : E) : gauge (unitBallBody E : Set E) x = ‖x‖ := by
  rw [coe_unitBallBody, gauge_closedBall zero_le_one, div_one]

/-- A linear isometry equivalence maps `unitBallBody` onto `unitBallBody`. -/
theorem unitBallBody_map_linearIsometryEquiv {F : Type v} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    (unitBallBody E).map (e.toContinuousLinearEquiv : E →L[ℝ] F) = unitBallBody F := by
  apply ConvexBody.ext
  ext y
  simp only [ConvexBody.coe_map, Set.mem_image, SetLike.mem_coe, mem_unitBallBody_iff]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, by simpa [e.symm.norm_map] using hy, e.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa [e.norm_map] using hx

/-- The `i`-th Euclidean successive minimum `λ_i(L)` of a `ℤ`-submodule `L ⊆ E`. -/
noncomputable def euclideanMinima (L : Submodule ℤ E) (i : Fin (Module.finrank ℝ E)) : ℝ :=
  ZLattice.successiveMin L (unitBallBody E) i

private theorem euclideanMinima_def (L : Submodule ℤ E) (i : Fin (Module.finrank ℝ E)) :
    euclideanMinima L i = ZLattice.successiveMin L (unitBallBody E) i := rfl

/-- The product `∏ i, λ_i(L)` of all `n = Module.finrank ℝ E` Euclidean successive minima of `L`. -/
noncomputable def minimaProd (L : Submodule ℤ E) : ℝ :=
  ∏ i : Fin (Module.finrank ℝ E), euclideanMinima L i

private theorem minimaProd_def (L : Submodule ℤ E) :
    minimaProd L = ∏ i : Fin (Module.finrank ℝ E), euclideanMinima L i := rfl

/-- On a zero-dimensional inner product space, `minimaProd L = 1`. -/
@[scoped simp] theorem minimaProd_subsingleton [Subsingleton E] (L : Submodule ℤ E) :
    minimaProd L = 1 := by
  have hfin : IsEmpty (Fin (Module.finrank ℝ E)) :=
    Module.finrank_zero_of_subsingleton (R := ℝ) (M := E) ▸ inferInstance
  exact minimaProd_def L ▸ Finset.prod_of_isEmpty _

private theorem euclideanMinima_nonneg (L : Submodule ℤ E) (i : Fin (Module.finrank ℝ E)) :
    0 ≤ euclideanMinima L i :=
  ZLattice.successiveMin_nonneg L (unitBallBody E) i

private theorem minimaProd_nonneg (L : Submodule ℤ E) : 0 ≤ minimaProd L :=
  Finset.prod_nonneg fun i _ ↦ euclideanMinima_nonneg L i

private theorem euclideanMinima_le_of_linearIndependent {L : Submodule ℤ E}
    {i : Fin (Module.finrank ℝ E)} {t : ℝ} (ht : 0 ≤ t) {v : Fin (i + 1) → E}
    (hv : LinearIndependent ℝ v) (hvL : ∀ j, v j ∈ L) (hvn : ∀ j, ‖v j‖ ≤ t) :
    euclideanMinima L i ≤ t := by
  rw [euclideanMinima_def]
  refine ZLattice.successiveMin_le ht hv hvL fun j ↦ ?_
  rw [smul_unitBallBody ht, mem_closedBall_zero_iff]
  exact hvn j

/-- For a discrete full `ℤ`-lattice `L`, every Euclidean successive minimum is strictly positive. -/
theorem euclideanMinima_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin (Module.finrank ℝ E)) : 0 < euclideanMinima L i :=
  ZLattice.successiveMin_pos L zero_mem_interior_unitBallBody i

/-- For a discrete full `ℤ`-lattice `L`, `0 < minimaProd L`. -/
theorem minimaProd_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 < minimaProd L :=
  Finset.prod_pos fun i _ ↦ euclideanMinima_pos L i

/-- For a discrete full `ℤ`-lattice `L`, `euclideanMinima L` is monotone in `i`. -/
theorem monotone_euclideanMinima (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Monotone (euclideanMinima L) :=
  ZLattice.monotone_successiveMin L zero_mem_interior_unitBallBody

/-- Norm threshold characterization of `euclideanMinima L i ≤ t` for `0 ≤ t`. -/
theorem euclideanMinima_le_iff (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {i : Fin (Module.finrank ℝ E)} {t : ℝ} (ht : 0 ≤ t) :
    euclideanMinima L i ≤ t ↔
      ∃ v : Fin (i + 1) → E, LinearIndependent ℝ v ∧ ∀ j, v j ∈ L ∧ ‖v j‖ ≤ t := by
  rw [euclideanMinima_def, ZLattice.successiveMin_le_iff L zero_mem_interior_unitBallBody ht]
  simp only [smul_unitBallBody ht, mem_closedBall_zero_iff]

/-- Norm threshold characterization of the first Euclidean minimum `λ_0(L)`. -/
theorem euclideanMinima_zero_le_iff (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hE : 0 < Module.finrank ℝ E) {t : ℝ} (ht : 0 ≤ t) :
    euclideanMinima L ⟨0, hE⟩ ≤ t ↔ ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ ≤ t := by
  rw [euclideanMinima_def,
    ZLattice.successiveMin_zero_le_iff L zero_mem_interior_unitBallBody hE ht,
    smul_unitBallBody ht]
  simp only [mem_closedBall_zero_iff]

private theorem euclideanMinima_zero_le_norm (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hE : 0 < Module.finrank ℝ E) {x : E} (hxL : x ∈ L) (hx0 : x ≠ 0) :
    euclideanMinima L ⟨0, hE⟩ ≤ ‖x‖ :=
  (euclideanMinima_zero_le_iff L hE (norm_nonneg x)).mpr ⟨x, hxL, hx0, le_rfl⟩

/-- **Simultaneous Attainment of Euclidean Successive Minima.** Every discrete full `ℤ`-lattice
`L ⊆ E` has `n` `ℝ`-linearly independent vectors in `L` with `‖v i‖ = euclideanMinima L i`. -/
theorem exists_linearIndependent_norm_eq_euclideanMinima (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ v : Fin (Module.finrank ℝ E) → E, LinearIndependent ℝ v ∧
      ∀ i, v i ∈ L ∧ ‖v i‖ = euclideanMinima L i := by
  obtain ⟨v, hv, hvL⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMin L zero_mem_interior_unitBallBody
  refine ⟨v, hv, fun i ↦ ⟨(hvL i).1, ?_⟩⟩
  rw [← gauge_unitBallBody, (hvL i).2, euclideanMinima_def]

/-- Flag-adapted real basis in `L` attaining every `euclideanMinima L i` in Euclidean norm. -/
theorem exists_basis_norm_eq_euclideanMinima (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, (∀ i, b i ∈ L) ∧
      (∀ i, ‖b i‖ = euclideanMinima L i) ∧
      ∀ i, ∀ x ∈ L, ‖x‖ < euclideanMinima L i → x ∈ b.flag i.castSucc := by
  obtain ⟨b, hbL, hbg, -, hbflag⟩ :=
    ZLattice.exists_basis_gauge_eq_successiveMin L zero_mem_interior_unitBallBody
  refine ⟨b, hbL, fun i ↦ ?_, fun i x hxL hx ↦ hbflag i x hxL ?_⟩
  · rw [← gauge_unitBallBody, hbg i, euclideanMinima_def]
  · rw [gauge_unitBallBody, ← euclideanMinima_def]
    exact hx

/-- **Scaling Homogeneity of Euclidean Successive Minima.** For every `L : Submodule ℤ E` and
`c : ℝ`, `euclideanMinima (c • L) i = |c| * euclideanMinima L i`. -/
theorem euclideanMinima_smul (L : Submodule ℤ E) (c : ℝ) (i : Fin (Module.finrank ℝ E)) :
    euclideanMinima (c • L) i = |c| * euclideanMinima L i := by
  have hpos_case : ∀ {r : ℝ}, 0 < r → euclideanMinima (r • L) i = r * euclideanMinima L i := by
    intro r hr
    let f : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
    have hf_inj : Function.Injective f := smul_right_injective E hr.ne'
    have hL_map : L.map ((f : E →ₗ[ℝ] E).restrictScalars ℤ) = r • L := by
      ext x
      simp [f, Submodule.mem_smul_pointwise_iff_exists]
    have hK_map : (unitBallBody E).map f = r • unitBallBody E := by
      apply ConvexBody.ext
      ext x
      simp [f, ConvexBody.coe_map, Set.mem_smul_set]
    have hmap := ZLattice.successiveMin_map L (unitBallBody E) hf_inj (i := i) (j := i) rfl
    rw [hL_map, hK_map, ZLattice.successiveMin_smul (r • L) (unitBallBody E) hr i] at hmap
    rw [euclideanMinima_def, euclideanMinima_def, mul_comm]
    exact (div_eq_iff hr.ne').mp hmap
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hneg : (-c) • L = c • L := by
      ext x
      simp only [Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨-y, L.neg_mem hy, by simpa [neg_smul, smul_neg] using hyx⟩,
        fun ⟨y, hy, hyx⟩ ↦ ⟨-y, L.neg_mem hy, by simpa [neg_smul, smul_neg] using hyx⟩⟩
    rw [← hneg, hpos_case (neg_pos.mpr hc), abs_of_neg hc]
  · rw [zero_smul, abs_zero, zero_mul, euclideanMinima_def, ZLattice.successiveMin_def]
    have hempty : {t : ℝ | 0 ≤ t ∧ ∃ v : Fin (i + 1) → E,
        LinearIndependent ℝ v ∧ ∀ j, v j ∈ (0 : Submodule ℤ E) ∧
          v j ∈ t • (unitBallBody E : Set E)} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ ⟨v, hv, hv0⟩
      exact hv.ne_zero 0 ((Submodule.mem_bot ℤ).mp (hv0 0).1)
    rw [hempty, Real.sInf_empty]
  · rw [hpos_case hc, abs_of_pos hc]

/-- Scaling `L` by `c : ℝ` multiplies `minimaProd L` by `|c| ^ Module.finrank ℝ E`. -/
theorem minimaProd_smul (L : Submodule ℤ E) (c : ℝ) :
    minimaProd (c • L) = |c| ^ Module.finrank ℝ E * minimaProd L := by
  simp only [minimaProd_def, euclideanMinima_smul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- **Isometric Invariance of Euclidean Successive Minima.** -/
theorem euclideanMinima_comap_linearIsometryEquiv {F : Type v} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E)
    {i : Fin (Module.finrank ℝ E)} {j : Fin (Module.finrank ℝ F)} (hij : (i : ℕ) = j) :
    euclideanMinima (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) j = euclideanMinima L i := by
  have heq : ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap =
      ZLattice.comap ℝ L e.toContinuousLinearEquiv.toLinearMap := rfl
  have hK : (unitBallBody E).map (e.toContinuousLinearEquiv.symm : E →L[ℝ] F) = unitBallBody F :=
    unitBallBody_map_linearIsometryEquiv e.symm
  rw [euclideanMinima_def, euclideanMinima_def, heq,
    ← ZLattice.successiveMin_comap L (unitBallBody E) e.toContinuousLinearEquiv hij, hK]

/-- Isometric invariance of `minimaProd`. -/
theorem minimaProd_comap_linearIsometryEquiv {F : Type v} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    minimaProd (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) = minimaProd L := by
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := e.toLinearEquiv.finrank_eq
  rw [minimaProd_def, minimaProd_def]
  refine Finset.prod_bij (fun j _ ↦ Fin.cast hdim j) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.cast_injective hdim h)
    (fun i _ ↦ ⟨Fin.cast hdim.symm i, Finset.mem_univ _, by simp⟩) fun j _ ↦ ?_
  exact euclideanMinima_comap_linearIsometryEquiv L e rfl

end UnitBallAndMinima

/-! ### 2. Minkowski Reduced Bases, Unit-Ball Volume, and Two-Sided Covolume Comparison -/

section ReducedBasisAndCovolume

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Minkowski–Cassels Reduced Lattice Basis (Pointwise Bound).** Every discrete full `ℤ`-lattice
`L ⊆ E` has a `ℤ`-basis `b` with
`‖(b i : E)‖ ≤ max 1 (((i : ℝ) + 1) / 2) * euclideanMinima L i` for every `i`. -/
theorem exists_basis_norm_le_max_mul_euclideanMinima (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L,
      ∀ i : Fin (Module.finrank ℝ E),
        ‖(b i : E)‖ ≤ max 1 ((((i : ℕ) : ℝ) + 1) / 2) * euclideanMinima L i := by
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_mem_smul_successiveMin L zero_mem_interior_unitBallBody
    fun _ hx ↦ neg_mem_unitBallBody hx
  refine ⟨b, fun i ↦ ?_⟩
  have hpos : 0 < max 1 ((((i : ℕ) : ℝ) + 1) / 2) * euclideanMinima L i :=
    mul_pos (lt_max_of_lt_left one_pos) (euclideanMinima_pos L i)
  rw [← gauge_unitBallBody,
    ConvexBody.gauge_le_iff_mem_smul zero_mem_interior_unitBallBody hpos, euclideanMinima_def]
  exact hb i

/-- In positive dimension, a Cassels–Minkowski basis vector at index `0` has norm equal to
`euclideanMinima L ⟨0, hE⟩`. -/
theorem norm_zero_eq_euclideanMinima_of_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hE : 0 < Module.finrank ℝ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L)
    (hb0 : ‖(b ⟨0, hE⟩ : E)‖ ≤
      max 1 (((((⟨0, hE⟩ : Fin (Module.finrank ℝ E)) : ℕ) : ℝ) + 1) / 2) *
        euclideanMinima L ⟨0, hE⟩) :
    ‖(b ⟨0, hE⟩ : E)‖ = euclideanMinima L ⟨0, hE⟩ := by
  have hmax : max (1 : ℝ) 2⁻¹ = 1 := max_eq_left (by norm_num)
  have hle : ‖(b ⟨0, hE⟩ : E)‖ ≤ euclideanMinima L ⟨0, hE⟩ := by simpa [hmax] using hb0
  have hne : (b ⟨0, hE⟩ : E) ≠ 0 := fun h0 ↦ b.ne_zero ⟨0, hE⟩ (Subtype.ext h0)
  exact le_antisymm hle (euclideanMinima_zero_le_norm L hE (b ⟨0, hE⟩).2 hne)

/-- **Minkowski Reduced Basis Product Bound.** Every discrete full `ℤ`-lattice `L ⊆ E` of rank
`n = Module.finrank ℝ E` has a `ℤ`-basis `b` with
`∏ i, ‖(b i : E)‖ ≤ n! / 2 ^ (n - 1) * minimaProd L`. -/
theorem exists_basis_prod_norm_le_minimaProd (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L,
      ∏ i, ‖(b i : E)‖ ≤
        ((Module.finrank ℝ E).factorial : ℝ) / 2 ^ (Module.finrank ℝ E - 1) * minimaProd L := by
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_prod_gauge_le_prod_successiveMin L
    zero_mem_interior_unitBallBody fun _ hx ↦ neg_mem_unitBallBody hx
  refine ⟨b, ?_⟩
  simpa only [gauge_unitBallBody, minimaProd_def, euclideanMinima_def] using hb

section WithBorelMeasure

variable [MeasurableSpace E] [BorelSpace E]

/-- **Hadamard Covolume Bound.** For any `ℤ`-basis `b` of `L`,
`ZLattice.covolume L ≤ ∏ i, ‖(b i : E)‖`. -/
theorem minimaCovolume_le_prod_norm_basis (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L) :
    ZLattice.covolume L ≤ ∏ i, ‖(b i : E)‖ := by
  classical
  have hcov_nonneg : 0 ≤ ZLattice.covolume L := (ZLattice.covolume_pos L MeasureTheory.volume).le
  have hprod_nonneg : 0 ≤ ∏ i, ‖(b i : E)‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg _
  have hsq : ZLattice.covolume L ^ 2 ≤ (∏ i, ‖(b i : E)‖) ^ 2 := by
    rw [ZLattice.covolume_sq_eq_det_gram L b, ← Finset.prod_pow]
    simpa using Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) (fun i ↦ (b i : E))
  exact (sq_le_sq₀ hcov_nonneg hprod_nonneg).mp hsq

/-- **Reduced Basis Covolume Comparison.** Every discrete full `ℤ`-lattice `L ⊆ E` of rank
`n = Module.finrank ℝ E` has a `ℤ`-basis `b` with `ZLattice.covolume L ≤ ∏ i, ‖(b i : E)‖` and
`∏ i, ‖(b i : E)‖ ≤ n! / 2 ^ (n - 1) * minimaProd L`. -/
theorem exists_basis_covolume_le_prod_norm_le_minimaProd (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L,
      ZLattice.covolume L ≤ ∏ i, ‖(b i : E)‖ ∧
        ∏ i, ‖(b i : E)‖ ≤
          ((Module.finrank ℝ E).factorial : ℝ) / 2 ^ (Module.finrank ℝ E - 1) * minimaProd L := by
  obtain ⟨b, hb⟩ := exists_basis_prod_norm_le_minimaProd L
  exact ⟨b, minimaCovolume_le_prod_norm_basis L b, hb⟩

/-- **Reduced Basis Upper Bound on Covolume.** For every discrete full `ℤ`-lattice `L ⊆ E` of rank
`n = Module.finrank ℝ E`, `ZLattice.covolume L ≤ n! / 2 ^ (n - 1) * minimaProd L`. -/
theorem covolume_le_factorial_div_two_pow_mul_minimaProd (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ZLattice.covolume L ≤
      ((Module.finrank ℝ E).factorial : ℝ) / 2 ^ (Module.finrank ℝ E - 1) * minimaProd L :=
  let ⟨_, hcov, hb⟩ := exists_basis_covolume_le_prod_norm_le_minimaProd L
  hcov.trans hb

variable (E) in
/-- The real Euclidean Haar volume `volume.real (unitBallBody E)` of the closed unit ball in `E`. -/
noncomputable def unitBallVolume : ℝ := MeasureTheory.volume.real (unitBallBody E : Set E)

private theorem unitBallVolume_def :
    unitBallVolume E = MeasureTheory.volume.real (unitBallBody E : Set E) := rfl

/-- Gamma-function formula `unitBallVolume E = π ^ (d / 2) / Γ(d / 2 + 1)` in dimension `d`. -/
theorem unitBallVolume_eq_pi_div_gamma :
    unitBallVolume E =
      Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) / Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
  rw [unitBallVolume_def, coe_unitBallBody, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.addHaar_unitClosedBall_eq_addHaar_unitBall,
    ← MeasureTheory.measureReal_def, TauCeti.volume_real_unitBall]

/-- In a zero-dimensional inner product space, `unitBallVolume E = 1`. -/
@[scoped simp] theorem unitBallVolume_subsingleton [Subsingleton E] : unitBallVolume E = 1 := by
  rw [unitBallVolume_eq_pi_div_gamma, Module.finrank_zero_of_subsingleton]
  simp

private theorem unitBallVolume_eq_two_of_finrank_eq_one (hE : Module.finrank ℝ E = 1) :
    unitBallVolume E = 2 := by
  rw [unitBallVolume_def, coe_unitBallBody,
    TauCeti.volume_real_closedBall_of_finrank_eq_one hE 0 zero_le_one, mul_one]

/-- `unitBallVolume E` is strictly positive in every finite dimension. -/
theorem unitBallVolume_pos : 0 < unitBallVolume E := by
  rw [unitBallVolume_eq_pi_div_gamma]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- **Minkowski's Second Theorem (Upper Bound) for Euclidean Lattices.** For every discrete full
`ℤ`-lattice `L ⊆ E`, `minimaProd L * unitBallVolume E ≤ 2 ^ n * ZLattice.covolume L`. -/
theorem minimaProd_mul_unitBallVolume_le_two_pow_mul_covolume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    minimaProd L * unitBallVolume E ≤ 2 ^ Module.finrank ℝ E * ZLattice.covolume L := by
  simpa only [minimaProd_def, euclideanMinima_def, unitBallVolume_def] using
    ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L MeasureTheory.volume
      (K := unitBallBody E) fun _ hx ↦ neg_mem_unitBallBody hx

private theorem minimaProd_le_two_pow_div_unitBallVolume_mul_covolume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    minimaProd L ≤ (2 ^ Module.finrank ℝ E / unitBallVolume E) * ZLattice.covolume L := by
  rw [div_mul_eq_mul_div, le_div_iff₀ unitBallVolume_pos]
  exact minimaProd_mul_unitBallVolume_le_two_pow_mul_covolume L

private theorem unitBallVolume_div_two_pow_mul_minimaProd_le_covolume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    (unitBallVolume E / 2 ^ Module.finrank ℝ E) * minimaProd L ≤ ZLattice.covolume L := by
  have h2 : (0 : ℝ) < 2 ^ Module.finrank ℝ E := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  linarith [minimaProd_mul_unitBallVolume_le_two_pow_mul_covolume L]

/-- **Minkowski's Second Theorem (Lower Bound) for Euclidean Lattices.** Cross-polytope containment
gives `(2 ^ n / n!) * ZLattice.covolume L ≤ minimaProd L * unitBallVolume E`. -/
theorem two_pow_div_factorial_mul_covolume_le_minimaProd_mul_unitBallVolume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    (2 ^ Module.finrank ℝ E / ((Module.finrank ℝ E).factorial : ℝ)) * ZLattice.covolume L ≤
      minimaProd L * unitBallVolume E := by
  simpa only [minimaProd_def, euclideanMinima_def, unitBallVolume_def] using
    ZLattice.two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measureReal L
      MeasureTheory.volume (K := unitBallBody E) zero_mem_interior_unitBallBody
      fun _ hx ↦ neg_mem_unitBallBody hx

/-- **Two-Sided Minkowski Volume Comparison.** -/
theorem minimaProd_two_sided_volume_bounds (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    (2 ^ Module.finrank ℝ E / ((Module.finrank ℝ E).factorial : ℝ)) * ZLattice.covolume L ≤
        minimaProd L * unitBallVolume E ∧
      minimaProd L * unitBallVolume E ≤ 2 ^ Module.finrank ℝ E * ZLattice.covolume L :=
  ⟨two_pow_div_factorial_mul_covolume_le_minimaProd_mul_unitBallVolume L,
    minimaProd_mul_unitBallVolume_le_two_pow_mul_covolume L⟩

/-- **Two-Sided Covolume Comparison against Successive Minima Product.** -/
theorem covolume_two_sided_bounds_minimaProd (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    (unitBallVolume E / 2 ^ Module.finrank ℝ E) * minimaProd L ≤ ZLattice.covolume L ∧
      ZLattice.covolume L ≤
        ((Module.finrank ℝ E).factorial : ℝ) / 2 ^ (Module.finrank ℝ E - 1) * minimaProd L :=
  ⟨unitBallVolume_div_two_pow_mul_minimaProd_le_covolume L,
    covolume_le_factorial_div_two_pow_mul_minimaProd L⟩

/-- **Hermite–Minkowski Bounded Orthogonality Defect.** Every discrete full `ℤ`-lattice `L ⊆ E`
has a `ℤ`-basis `b` with
`ZLattice.covolume L ≤ ∏ i, ‖(b i : E)‖ ≤ (2 * n! / unitBallVolume E) * ZLattice.covolume L`. -/
theorem minima_exists_basis_prod_norm_le_covolume (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L,
      ZLattice.covolume L ≤ ∏ i, ‖(b i : E)‖ ∧
        ∏ i, ‖(b i : E)‖ ≤
          (2 * ((Module.finrank ℝ E).factorial : ℝ) / unitBallVolume E) * ZLattice.covolume L := by
  obtain ⟨b, hcov, hb⟩ := exists_basis_covolume_le_prod_norm_le_minimaProd L
  refine ⟨b, hcov, hb.trans ?_⟩
  let n := Module.finrank ℝ E
  have h2 : (2 : ℝ) ^ n ≤ 2 * 2 ^ (n - 1) := by
    rcases n with _ | m
    · norm_num
    · simp [pow_succ']
  have hv : 0 < unitBallVolume E := unitBallVolume_pos
  have hpow_le : ((n.factorial : ℝ) / 2 ^ (n - 1)) * (2 ^ n / unitBallVolume E) ≤
      2 * (n.factorial : ℝ) / unitBallVolume E := by
    calc ((n.factorial : ℝ) / 2 ^ (n - 1)) * (2 ^ n / unitBallVolume E)
        = (n.factorial : ℝ) * 2 ^ n / (2 ^ (n - 1) * unitBallVolume E) := by ring
      _ ≤ (n.factorial : ℝ) * (2 * 2 ^ (n - 1)) / (2 ^ (n - 1) * unitBallVolume E) := by gcongr
      _ = (2 * (n.factorial : ℝ) * 2 ^ (n - 1)) / (unitBallVolume E * 2 ^ (n - 1)) := by ring
      _ = 2 * (n.factorial : ℝ) / unitBallVolume E :=
        mul_div_mul_right (2 * (n.factorial : ℝ)) (unitBallVolume E) (by positivity)
  have hstep1 : ((n.factorial : ℝ) / 2 ^ (n - 1)) * minimaProd L ≤
      ((n.factorial : ℝ) / 2 ^ (n - 1)) *
        ((2 ^ n / unitBallVolume E) * ZLattice.covolume L MeasureTheory.volume) :=
    mul_le_mul_of_nonneg_left (minimaProd_le_two_pow_div_unitBallVolume_mul_covolume L)
      (by positivity)
  have hstep2 : (((n.factorial : ℝ) / 2 ^ (n - 1)) * (2 ^ n / unitBallVolume E)) *
      ZLattice.covolume L MeasureTheory.volume ≤
      (2 * (n.factorial : ℝ) / unitBallVolume E) * ZLattice.covolume L MeasureTheory.volume :=
    mul_le_mul_of_nonneg_right hpow_le (ZLattice.covolume_pos L MeasureTheory.volume).le
  linarith

/-- **Logarithmic Arakelov Covolume Comparison.** `Real.log (ZLattice.covolume L)` agrees with
`∑ i, Real.log (euclideanMinima L i)` up to explicit dimensional constants. -/
theorem log_covolume_two_sided_bounds_sum_log_euclideanMinima (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    (∑ i, Real.log (euclideanMinima L i)) +
        Real.log (unitBallVolume E / 2 ^ Module.finrank ℝ E) ≤
      Real.log (ZLattice.covolume L) ∧
      Real.log (ZLattice.covolume L) ≤
        (∑ i, Real.log (euclideanMinima L i)) +
          Real.log (((Module.finrank ℝ E).factorial : ℝ) / 2 ^ (Module.finrank ℝ E - 1)) := by
  set n := Module.finrank ℝ E
  have hprod_pos : 0 < minimaProd L := minimaProd_pos L
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L MeasureTheory.volume
  have hc1_pos : 0 < unitBallVolume E / 2 ^ n := div_pos unitBallVolume_pos (by positivity)
  have hc2_pos : 0 < (n.factorial : ℝ) / 2 ^ (n - 1) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (by positivity)
  have hlog_prod : Real.log (minimaProd L) = ∑ i, Real.log (euclideanMinima L i) := by
    rw [minimaProd_def, Real.log_prod fun i _ ↦ (euclideanMinima_pos L i).ne']
  obtain ⟨hlo, hhi⟩ := covolume_two_sided_bounds_minimaProd L
  refine ⟨?_, ?_⟩
  · have h1 := Real.log_le_log (mul_pos hc1_pos hprod_pos) hlo
    rw [Real.log_mul hc1_pos.ne' hprod_pos.ne', hlog_prod, add_comm] at h1
    exact h1
  · have h2 := Real.log_le_log hcov_pos hhi
    rw [Real.log_mul hc2_pos.ne' hprod_pos.ne', hlog_prod, add_comm] at h2
    exact h2

end WithBorelMeasure

end ReducedBasisAndCovolume

/-! ### 3. Mahler–Banaszczyk Dual Successive Minima Transference -/

section Transference

/-- Reversed covector index `n - 1 - i` on `Fin n` pairing `λ_i(L)` with `λ_{n - 1 - i}(L^∨)`. -/
def transferenceDualIdx {n : ℕ} (i : Fin n) : Fin n := ⟨n - 1 - i.1, by omega⟩

private theorem transferenceDualIdx_val {n : ℕ} (i : Fin n) :
    (transferenceDualIdx i : ℕ) = n - 1 - (i : ℕ) := rfl

/-- `transferenceDualIdx` is an involution on `Fin n`. -/
@[scoped simp] theorem transferenceDualIdx_involutive {n : ℕ} (i : Fin n) :
    transferenceDualIdx (transferenceDualIdx i) = i := by
  ext
  have hi : i.1 < n := i.isLt
  simp only [transferenceDualIdx_val]
  omega

/-- The involutive order-reversing bijection `i ↦ n - 1 - i` on `Fin n`. -/
def transferenceDualEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := transferenceDualIdx
  invFun := transferenceDualIdx
  left_inv := transferenceDualIdx_involutive
  right_inv := transferenceDualIdx_involutive

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Subspace Dimension-Counting Non-Orthogonality Lemma.** Let `v, w` be two `ℝ`-linearly
independent `n`-tuples in `E` and let `i : Fin n`. Because `span {v a | a ≤ i}` (dimension `i + 1`)
and `span {w b | b ≤ n - 1 - i}` (dimension `n - i`) have dimensions summing to `n + 1 > n`, some
`a ≤ i` and `b ≤ transferenceDualIdx i` satisfy `⟪w b, v a⟫ ≠ 0`. -/
theorem transference_exists_inner_ne_zero {v w : Fin (Module.finrank ℝ E) → E}
    (hv : LinearIndependent ℝ v) (hw : LinearIndependent ℝ w) (i : Fin (Module.finrank ℝ E)) :
    ∃ a b : Fin (Module.finrank ℝ E),
      a ≤ i ∧ b ≤ transferenceDualIdx i ∧ ⟪w b, v a⟫ ≠ 0 := by
  let n := Module.finrank ℝ E
  let j := transferenceDualIdx i
  have hi_le : i.1 + 1 ≤ n := Nat.succ_le_of_lt i.isLt
  have hj_le : j.1 + 1 ≤ n := Nat.succ_le_of_lt j.isLt
  let vInit : Fin (i.1 + 1) → E := v ∘ Fin.castLE hi_le
  let wInit : Fin (j.1 + 1) → E := w ∘ Fin.castLE hj_le
  have hvInit : LinearIndependent ℝ vInit := hv.comp _ (Fin.castLE_injective hi_le)
  have hwInit : LinearIndependent ℝ wInit := hw.comp _ (Fin.castLE_injective hj_le)
  set V : Submodule ℝ E := Submodule.span ℝ (Set.range vInit)
  set W : Submodule ℝ E := Submodule.span ℝ (Set.range wInit)
  have hV_dim : Module.finrank ℝ V = i.1 + 1 := by
    rw [finrank_span_eq_card hvInit, Fintype.card_fin]
  have hW_dim : Module.finrank ℝ W = j.1 + 1 := by
    rw [finrank_span_eq_card hwInit, Fintype.card_fin]
  by_contra! hall
  have hWV : W ≤ Vᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun y z _ _ hy hz ↦ by rw [inner_add_left, hy, hz, add_zero])
      (fun r y _ hy ↦ by rw [inner_smul_left, RCLike.conj_to_real, hy, mul_zero]) hx
    rintro _ ⟨a, rfl⟩
    rw [real_inner_comm]
    exact hall (Fin.castLE hi_le a) (Fin.castLE hj_le b)
      (Fin.le_def.mpr (Nat.lt_succ_iff.mp a.isLt))
      (Fin.le_def.mpr (Nat.lt_succ_iff.mp b.isLt))
  have hle : Module.finrank ℝ W ≤ Module.finrank ℝ ↥(Vᗮ) := Submodule.finrank_mono hWV
  have horth : Module.finrank ℝ V + Module.finrank ℝ ↥(Vᗮ) = n :=
    V.finrank_add_finrank_orthogonal
  have hj_val : j.1 = n - 1 - i.1 := rfl
  have hi_lt : i.1 < n := i.isLt
  omega

/-- **Mahler–Banaszczyk Covector Transference Lower Bound.** For every discrete full `ℤ`-lattice
`L ⊆ E` of rank `n = Module.finrank ℝ E` and every index `i : Fin n`,
`1 ≤ euclideanMinima L i * euclideanMinima (ZLattice.dual L) ⟨n - 1 - i.1, by omega⟩`. -/
theorem one_le_euclideanMinima_mul_dual (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin (Module.finrank ℝ E)) :
    1 ≤ euclideanMinima L i *
      euclideanMinima (ZLattice.dual L) ⟨Module.finrank ℝ E - 1 - i.1, by omega⟩ := by
  obtain ⟨v, hv, hvL⟩ := exists_linearIndependent_norm_eq_euclideanMinima L
  obtain ⟨w, hw, hwL⟩ := exists_linearIndependent_norm_eq_euclideanMinima (ZLattice.dual L)
  obtain ⟨a, b, hai, hbj, hne⟩ := transference_exists_inner_ne_zero hv hw i
  obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp (hwL b).1 (v a) (hvL a).1
  have hm_ne : m ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at hm
    exact hne hm
  have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm_ne
  calc (1 : ℝ) ≤ |(m : ℝ)| := hm_ge
    _ = |⟪w b, v a⟫| := by rw [hm]
    _ ≤ ‖w b‖ * ‖v a‖ := abs_real_inner_le_norm (w b) (v a)
    _ = euclideanMinima (ZLattice.dual L) b * euclideanMinima L a := by
        rw [(hwL b).2, (hvL a).2]
    _ ≤ euclideanMinima (ZLattice.dual L) (transferenceDualIdx i) * euclideanMinima L i :=
        mul_le_mul (monotone_euclideanMinima (ZLattice.dual L) hbj)
          (monotone_euclideanMinima L hai) (euclideanMinima_nonneg L a)
          (euclideanMinima_nonneg (ZLattice.dual L) (transferenceDualIdx i))
    _ = euclideanMinima L i *
          euclideanMinima (ZLattice.dual L) ⟨Module.finrank ℝ E - 1 - i.1, by omega⟩ :=
        mul_comm _ _

/-- Named-index form of Mahler–Banaszczyk covector transference using `transferenceDualIdx`. -/
theorem transference_one_le_mul_dual (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin (Module.finrank ℝ E)) :
    1 ≤ euclideanMinima L i * euclideanMinima (ZLattice.dual L) (transferenceDualIdx i) :=
  one_le_euclideanMinima_mul_dual L i

/-- Reciprocal lower bound `(euclideanMinima (ZLattice.dual L) (transferenceDualIdx i))⁻¹ ≤
euclideanMinima L i`. -/
theorem inv_euclideanMinima_dual_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin (Module.finrank ℝ E)) :
    (euclideanMinima (ZLattice.dual L) (transferenceDualIdx i))⁻¹ ≤ euclideanMinima L i := by
  rw [inv_le_iff_one_le_mul₀ (euclideanMinima_pos (ZLattice.dual L) (transferenceDualIdx i))]
  exact transference_one_le_mul_dual L i

private theorem prod_transference_eq_minimaProd_mul_dual (L : Submodule ℤ E) :
    (∏ i : Fin (Module.finrank ℝ E),
      euclideanMinima L i * euclideanMinima (ZLattice.dual L) (transferenceDualIdx i)) =
      minimaProd L * minimaProd (ZLattice.dual L) := by
  rw [Finset.prod_mul_distrib, minimaProd_def, minimaProd_def]
  congr 1
  exact Equiv.prod_comp (transferenceDualEquiv (Module.finrank ℝ E))
    (euclideanMinima (ZLattice.dual L))

/-- Product lower bound `1 ≤ minimaProd L * minimaProd (ZLattice.dual L)`. -/
theorem one_le_minimaProd_mul_dual (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    1 ≤ minimaProd L * minimaProd (ZLattice.dual L) := by
  rw [← prod_transference_eq_minimaProd_mul_dual L]
  calc (1 : ℝ) = ∏ _i : Fin (Module.finrank ℝ E), (1 : ℝ) := by simp
    _ ≤ ∏ i : Fin (Module.finrank ℝ E),
          euclideanMinima L i * euclideanMinima (ZLattice.dual L) (transferenceDualIdx i) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ transference_one_le_mul_dual L i

section WithBorelMeasure

variable [MeasurableSpace E] [BorelSpace E]

/-- **Dual Minima Product Upper Bound.** Applying Minkowski's second theorem to `L` and
`ZLattice.dual L` and cancelling `covolume L * covolume L^∨ = 1` gives
`minimaProd L * minimaProd (ZLattice.dual L) ≤ (2 ^ n / unitBallVolume E) ^ 2`. -/
theorem minimaProd_mul_dual_le_two_pow_div_unitBallVolume_sq (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    minimaProd L * minimaProd (ZLattice.dual L) ≤
      (2 ^ Module.finrank ℝ E / unitBallVolume E) ^ 2 := by
  have h1 := minimaProd_le_two_pow_div_unitBallVolume_mul_covolume L
  have h2 := minimaProd_le_two_pow_div_unitBallVolume_mul_covolume (ZLattice.dual L)
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L MeasureTheory.volume
  have hc_nonneg : 0 ≤ (2 ^ Module.finrank ℝ E / unitBallVolume E) * ZLattice.covolume L :=
    mul_nonneg (div_nonneg (by positivity) unitBallVolume_pos.le) hcov_pos.le
  calc minimaProd L * minimaProd (ZLattice.dual L)
      ≤ ((2 ^ Module.finrank ℝ E / unitBallVolume E) * ZLattice.covolume L) *
          ((2 ^ Module.finrank ℝ E / unitBallVolume E) * ZLattice.covolume (ZLattice.dual L)) :=
        mul_le_mul h1 h2 (minimaProd_nonneg _) hc_nonneg
    _ = (2 ^ Module.finrank ℝ E / unitBallVolume E) ^ 2 *
          (ZLattice.covolume L * (ZLattice.covolume L)⁻¹) := by
        rw [ZLattice.covolume_dual]
        ring
    _ = (2 ^ Module.finrank ℝ E / unitBallVolume E) ^ 2 := by
        rw [mul_inv_cancel₀ hcov_pos.ne', mul_one]

/-- **Individual Mahler Transference Upper Bound.** Each paired product satisfies
`euclideanMinima L i * euclideanMinima (ZLattice.dual L) (transferenceDualIdx i) ≤
(2 ^ n / unitBallVolume E) ^ 2`. -/
theorem transference_mul_dual_le_two_pow_div_unitBallVolume_sq (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (i : Fin (Module.finrank ℝ E)) :
    euclideanMinima L i * euclideanMinima (ZLattice.dual L) (transferenceDualIdx i) ≤
      (2 ^ Module.finrank ℝ E / unitBallVolume E) ^ 2 := by
  let f : Fin (Module.finrank ℝ E) → ℝ :=
    fun k ↦ euclideanMinima L k * euclideanMinima (ZLattice.dual L) (transferenceDualIdx k)
  have hrest : 1 ≤ ∏ k ∈ Finset.univ.erase i, f k := by
    calc (1 : ℝ) = ∏ _k ∈ Finset.univ.erase i, (1 : ℝ) := by simp
      _ ≤ ∏ k ∈ Finset.univ.erase i, f k :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun k _ ↦ transference_one_le_mul_dual L k
  have hfi_nonneg : 0 ≤ f i :=
    mul_nonneg (euclideanMinima_pos L i).le
      (euclideanMinima_pos (ZLattice.dual L) (transferenceDualIdx i)).le
  have hsingle : f i ≤ ∏ k : Fin (Module.finrank ℝ E), f k := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
    exact le_mul_of_one_le_right hfi_nonneg hrest
  dsimp [f] at hsingle
  rw [prod_transference_eq_minimaProd_mul_dual L] at hsingle
  exact hsingle.trans (minimaProd_mul_dual_le_two_pow_div_unitBallVolume_sq L)

/-- **Two-Sided Mahler–Banaszczyk Transference Theorem.** Two-sided bounds
`1 ≤ λ_i(L) * λ_{n - 1 - i}(L^∨) ≤ (2 ^ n / unitBallVolume E) ^ 2` for every discrete full `L`. -/
theorem transference_two_sided_bounds (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin (Module.finrank ℝ E)) :
    1 ≤ euclideanMinima L i *
        euclideanMinima (ZLattice.dual L) ⟨Module.finrank ℝ E - 1 - i.1, by omega⟩ ∧
      euclideanMinima L i *
          euclideanMinima (ZLattice.dual L) ⟨Module.finrank ℝ E - 1 - i.1, by omega⟩ ≤
        (2 ^ Module.finrank ℝ E / unitBallVolume E) ^ 2 :=
  ⟨one_le_euclideanMinima_mul_dual L i,
    transference_mul_dual_le_two_pow_div_unitBallVolume_sq L i⟩

/-- In a one-dimensional inner product space (`Module.finrank ℝ E = 1`), `λ_0(L) * λ_0(L^∨) = 1`
holds identically for every discrete full lattice `L`. -/
theorem transference_mul_dual_eq_one_of_finrank_eq_one (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hE : Module.finrank ℝ E = 1) (i : Fin (Module.finrank ℝ E)) :
    euclideanMinima L i *
      euclideanMinima (ZLattice.dual L) ⟨Module.finrank ℝ E - 1 - i.1, by omega⟩ = 1 := by
  obtain ⟨hlo, hhi⟩ := transference_two_sided_bounds L i
  have hvol : unitBallVolume E = 2 := unitBallVolume_eq_two_of_finrank_eq_one hE
  have h1 : (2 ^ Module.finrank ℝ E / unitBallVolume E) ^ 2 = 1 := by
    rw [hE, hvol]
    norm_num
  linarith

/-- **Logarithmic Arakelov Dual-Slope Transference.** Two-sided comparison between
`Real.log (euclideanMinima L i)` and `-Real.log (euclideanMinima (ZLattice.dual L) _)`. -/
theorem transference_log_two_sided_bounds (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin (Module.finrank ℝ E)) :
    -Real.log (euclideanMinima (ZLattice.dual L) (transferenceDualIdx i)) ≤
        Real.log (euclideanMinima L i) ∧
      Real.log (euclideanMinima L i) ≤
        -Real.log (euclideanMinima (ZLattice.dual L) (transferenceDualIdx i)) +
          2 * Real.log (2 ^ Module.finrank ℝ E / unitBallVolume E) := by
  have hp : 0 < euclideanMinima L i := euclideanMinima_pos L i
  have hd : 0 < euclideanMinima (ZLattice.dual L) (transferenceDualIdx i) :=
    euclideanMinima_pos (ZLattice.dual L) (transferenceDualIdx i)
  have hlo := transference_one_le_mul_dual L i
  have hhi := transference_mul_dual_le_two_pow_div_unitBallVolume_sq L i
  have hlo_log : 0 ≤ Real.log (euclideanMinima L i *
      euclideanMinima (ZLattice.dual L) (transferenceDualIdx i)) := by
    simpa using Real.log_le_log one_pos hlo
  have hhi_log : Real.log (euclideanMinima L i *
      euclideanMinima (ZLattice.dual L) (transferenceDualIdx i)) ≤
      Real.log ((2 ^ Module.finrank ℝ E / unitBallVolume E) ^ 2) :=
    Real.log_le_log (mul_pos hp hd) hhi
  rw [Real.log_mul hp.ne' hd.ne'] at hlo_log hhi_log
  rw [Real.log_pow, Nat.cast_ofNat] at hhi_log
  exact ⟨by linarith, by linarith⟩

end WithBorelMeasure

end Transference

/-! ### 4. Concrete `0`-Axiom Lattice Producers, Sharpness, and Anisotropic Skewness -/

section ConcreteProducers

universe u

section IntegralAndOrthonormal

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every nonzero vector `x` of an integral lattice `L` satisfies `1 ≤ ‖x‖`. -/
theorem minima_one_le_norm_of_mem_of_isIntegral {L : Submodule ℤ E} (hL : ZLattice.IsIntegral L)
    {x : E} (hxL : x ∈ L) (hx0 : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨m, hm⟩ := ZLattice.isIntegral_iff.mp hL x hxL x hxL
  rw [real_inner_self_eq_norm_sq] at hm
  have hm0 : (0 : ℤ) < m := Int.cast_pos.mp (hm ▸ sq_pos_of_pos (norm_pos_iff.mpr hx0))
  have hm1 : (1 : ℤ) ≤ m := hm0
  have hsq : (1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [one_pow, hm]
    exact_mod_cast hm1
  exact (sq_le_sq₀ zero_le_one (norm_nonneg x)).mp hsq

variable [FiniteDimensional ℝ E]

/-- Every Euclidean successive minimum of a discrete full integral lattice is at least `1`. -/
theorem one_le_euclideanMinima_of_isIntegral {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : ZLattice.IsIntegral L) (i : Fin (Module.finrank ℝ E)) :
    1 ≤ euclideanMinima L i := by
  have hE : 0 < Module.finrank ℝ E := i.pos
  obtain ⟨x, hxL, hx0, hxn⟩ :=
    (euclideanMinima_zero_le_iff L hE (euclideanMinima_nonneg L ⟨0, hE⟩)).mp le_rfl
  exact (minima_one_le_norm_of_mem_of_isIntegral hL hxL hx0).trans
    (hxn.trans (monotone_euclideanMinima L (Fin.mk_le_mk.mpr (Nat.zero_le i.1))))

/-- For any orthonormal basis `b` of `E`, every Euclidean successive minimum of its `ℤ`-span
`Submodule.span ℤ (Set.range b)` equals `1`. -/
@[scoped simp]
theorem euclideanMinima_span_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (i : Fin (Module.finrank ℝ E)) :
    euclideanMinima (Submodule.span ℤ (Set.range b)) i = 1 := by
  have hcard : Fintype.card ι = Module.finrank ℝ E :=
    (Module.finrank_eq_card_basis b.toBasis).symm
  let o : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E :=
    b.reindex (Fintype.equivFinOfCardEq hcard)
  have hrange : Set.range o = Set.range b := by
    ext x
    simp [o]
  have hle : euclideanMinima (Submodule.span ℤ (Set.range b)) i ≤ 1 := by
    have hi_le : i.1 + 1 ≤ Module.finrank ℝ E := Nat.succ_le_of_lt i.isLt
    let v : Fin (i.1 + 1) → E := o ∘ Fin.castLE hi_le
    have hv_li : LinearIndependent ℝ v :=
      o.toBasis.linearIndependent.comp _ (Fin.castLE_injective hi_le)
    refine euclideanMinima_le_of_linearIndependent zero_le_one hv_li (fun j ↦ ?_) fun j ↦ ?_
    · rw [← hrange]
      exact Submodule.subset_span ⟨Fin.castLE hi_le j, rfl⟩
    · simp [v, o.orthonormal.1]
  have hint : ZLattice.IsIntegral (Submodule.span ℤ (Set.range b)) :=
    (ZLattice.isUnimodular_span_orthonormalBasis b).isIntegral
  exact le_antisymm hle (one_le_euclideanMinima_of_isIntegral hint i)

/-- For any orthonormal basis `b` of `E`, `minimaProd (Submodule.span ℤ (Set.range b)) = 1`. -/
@[scoped simp]
theorem minimaProd_span_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    minimaProd (Submodule.span ℤ (Set.range b)) = 1 := by
  simp [minimaProd_def, euclideanMinima_span_orthonormalBasis]

end IntegralAndOrthonormal

/-- The real dimension of `EuclideanSpace ℝ (Fin n)` equals `n`. -/
theorem minima_finrank_euclideanSpace_fin (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
  rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, Fintype.card_fin]

/-- **Concrete Producer 1 (`ℤ^n`).** The standard orthonormal integer lattice in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def minimaStandardLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))

private theorem minimaStandardLattice_def (n : ℕ) :
    minimaStandardLattice n =
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) := rfl

/-- `minimaStandardLattice n` is self-dual. -/
theorem minimaStandardLattice_dual (n : ℕ) :
    ZLattice.dual (minimaStandardLattice n) = minimaStandardLattice n :=
  minimaStandardLattice_def n ▸ ZLattice.dual_span_orthonormalBasis _

/-- `minimaStandardLattice n` has covolume `1`. -/
theorem minimaStandardLattice_covolume (n : ℕ) :
    ZLattice.covolume (minimaStandardLattice n) = 1 :=
  minimaStandardLattice_def n ▸
    (ZLattice.isUnimodular_span_orthonormalBasis
      (EuclideanSpace.basisFun (Fin n) ℝ)).covolume_eq_one

/-- Every Euclidean successive minimum of `minimaStandardLattice n` equals `1`. -/
@[scoped simp]
theorem euclideanMinima_minimaStandardLattice (n : ℕ)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    euclideanMinima (minimaStandardLattice n) i = 1 :=
  minimaStandardLattice_def n ▸ euclideanMinima_span_orthonormalBasis _ i

/-- The minima product of `minimaStandardLattice n` equals `1`. -/
@[scoped simp]
theorem minimaProd_minimaStandardLattice (n : ℕ) :
    minimaProd (minimaStandardLattice n) = 1 :=
  minimaStandardLattice_def n ▸ minimaProd_span_orthonormalBasis _

/-- **Sharpness of Mahler–Banaszczyk Transference on `ℤ^n`.** Every paired product
`λ_i(ℤ^n) * λ_{n - 1 - i}((ℤ^n)^∨)` equals `1`. -/
theorem transference_sharp_minimaStandardLattice (n : ℕ)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    euclideanMinima (minimaStandardLattice n) i *
      euclideanMinima (ZLattice.dual (minimaStandardLattice n))
        ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 - i.1, by omega⟩ = 1 := by
  rw [minimaStandardLattice_dual, euclideanMinima_minimaStandardLattice,
    euclideanMinima_minimaStandardLattice, mul_one]

/-- The `k`-th weighted coordinate vector `α_k e_k` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def minimaDiagVec {n : ℕ} (α : Fin n → ℝ) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  α k • EuclideanSpace.basisFun (Fin n) ℝ k

private theorem norm_minimaDiagVec {n : ℕ} (α : Fin n → ℝ) (k : Fin n) :
    ‖minimaDiagVec α k‖ = |α k| := by
  rw [minimaDiagVec, norm_smul, Real.norm_eq_abs,
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 k, mul_one]

private theorem inner_minimaDiagVec {n : ℕ} (α β : Fin n → ℝ) (i j : Fin n) :
    ⟪minimaDiagVec α i, minimaDiagVec β j⟫ = if i = j then α i * β j else 0 := by
  rw [minimaDiagVec, minimaDiagVec, real_inner_smul_left, real_inner_smul_right,
    (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite]
  split_ifs
  · ring
  · ring

/-- **Concrete Producer 2 (`diag(α_0, …, α_{n-1}) ℤ^n`).** The anisotropic diagonal lattice in
`EuclideanSpace ℝ (Fin n)` generated over `ℤ` by `α_0 e_0, …, α_{n-1} e_{n-1}`. -/
noncomputable def minimaDiagLattice {n : ℕ} (α : Fin n → ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (minimaDiagVec α))

/-- For nonvanishing weights `α k ≠ 0`, `minimaDiagVec α` forms an `ℝ`-basis. -/
noncomputable def minimaDiagBasis {n : ℕ} {α : Fin n → ℝ} (hα : ∀ k, α k ≠ 0) :
    Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.unitsSMul fun k ↦ Units.mk0 (α k) (hα k)

private theorem minimaDiagBasis_apply {n : ℕ} {α : Fin n → ℝ} (hα : ∀ k, α k ≠ 0)
    (k : Fin n) : minimaDiagBasis hα k = minimaDiagVec α k := by
  rw [minimaDiagBasis, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
    OrthonormalBasis.coe_toBasis, minimaDiagVec]

private theorem minimaDiagLattice_eq_span_basis {n : ℕ} {α : Fin n → ℝ} (hα : ∀ k, α k ≠ 0) :
    minimaDiagLattice α = Submodule.span ℤ (Set.range (minimaDiagBasis hα)) := by
  change Submodule.span ℤ (Set.range (minimaDiagVec α)) = _
  congr 1
  ext x
  simp [minimaDiagBasis_apply]

private theorem minimaDiagLattice_discreteTopology {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ k, α k ≠ 0) : DiscreteTopology (minimaDiagLattice α) := by
  rw [minimaDiagLattice_eq_span_basis hα]
  infer_instance

private theorem minimaDiagLattice_isZLattice {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ k, α k ≠ 0) [DiscreteTopology (minimaDiagLattice α)] :
    IsZLattice ℝ (minimaDiagLattice α) := by
  refine ⟨?_⟩
  rw [minimaDiagLattice_eq_span_basis hα]
  exact IsZLattice.span_top

/-- **Dual of an Anisotropic Diagonal Lattice.** `dual (diag(α) ℤ^n) = diag(α⁻¹) ℤ^n`. -/
theorem minimaDiagLattice_dual {n : ℕ} {α : Fin n → ℝ} (hα : ∀ k, α k ≠ 0) :
    ZLattice.dual (minimaDiagLattice α) = minimaDiagLattice (fun k ↦ (α k)⁻¹) := by
  rw [minimaDiagLattice_eq_span_basis hα, ZLattice.dual_span_basis]
  change _ = Submodule.span ℤ (Set.range (minimaDiagVec (fun k ↦ (α k)⁻¹)))
  congr 1
  have hdual : LinearMap.BilinForm.dualBasis (innerₗ (EuclideanSpace ℝ (Fin n)))
      TauCeti.nondegenerate_inner (minimaDiagBasis hα) = minimaDiagVec (fun k ↦ (α k)⁻¹) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    rw [innerₗ_apply_apply, minimaDiagBasis_apply, inner_minimaDiagVec]
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (hα i)]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  rw [hdual]

/-- **Covolume of an Anisotropic Diagonal Lattice.** For `0 < α k`,
`ZLattice.covolume (minimaDiagLattice α) = ∏ k, α k`. -/
theorem minimaDiagLattice_covolume {n : ℕ} {α : Fin n → ℝ} (hα : ∀ k, 0 < α k) :
    ZLattice.covolume (minimaDiagLattice α) = ∏ k : Fin n, α k := by
  have hα_ne : ∀ k, α k ≠ 0 := fun k ↦ (hα k).ne'
  have hdisc : DiscreteTopology (minimaDiagLattice α) := minimaDiagLattice_discreteTopology hα_ne
  have hlat : IsZLattice ℝ (minimaDiagLattice α) := minimaDiagLattice_isZLattice hα_ne
  have hgram : Matrix.gram ℝ (minimaDiagBasis hα_ne) =
      Matrix.diagonal (fun k : Fin n ↦ (α k) ^ 2) := by
    ext i j
    rw [Matrix.gram_apply, minimaDiagBasis_apply, minimaDiagBasis_apply,
      inner_minimaDiagVec, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      ring
    · rfl
  have hsq : ZLattice.covolume (minimaDiagLattice α) ^ 2 = (∏ k : Fin n, α k) ^ 2 := by
    rw [minimaDiagLattice_eq_span_basis hα_ne, ZLattice.covolume_span_sq_eq_det_gram, hgram,
      Matrix.det_diagonal, Finset.prod_pow]
  exact (sq_eq_sq₀ (ZLattice.covolume_pos (minimaDiagLattice α) MeasureTheory.volume).le
    (Finset.prod_nonneg fun k _ ↦ (hα k).le)).mp hsq

/-- **Exact Successive Minima of an Anisotropic Diagonal Lattice.** If `0 < α_0 ≤ … ≤ α_{n-1}`,
then `euclideanMinima (minimaDiagLattice α) i = α ⟨i.1, …⟩` for all `i`. -/
theorem euclideanMinima_minimaDiagLattice {n : ℕ} {α : Fin n → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_mono : Monotone α)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    euclideanMinima (minimaDiagLattice α) i =
      α ⟨i.1, i.isLt.trans_eq (minima_finrank_euclideanSpace_fin n)⟩ := by
  have hα_ne : ∀ k, α k ≠ 0 := fun k ↦ (hα_pos k).ne'
  have hdisc : DiscreteTopology (minimaDiagLattice α) := minimaDiagLattice_discreteTopology hα_ne
  have hlat : IsZLattice ℝ (minimaDiagLattice α) := minimaDiagLattice_isZLattice hα_ne
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := minima_finrank_euclideanSpace_fin n
  set i' : Fin n := ⟨i.1, i.isLt.trans_eq hn⟩
  have hle : euclideanMinima (minimaDiagLattice α) i ≤ α i' := by
    have hi_le : i.1 + 1 ≤ n := Nat.succ_le_of_lt i'.isLt
    let v : Fin (i.1 + 1) → EuclideanSpace ℝ (Fin n) := minimaDiagBasis hα_ne ∘ Fin.castLE hi_le
    have hv_li : LinearIndependent ℝ v :=
      (minimaDiagBasis hα_ne).linearIndependent.comp _ (Fin.castLE_injective hi_le)
    refine euclideanMinima_le_of_linearIndependent (hα_pos i').le hv_li (fun j ↦ ?_) fun j ↦ ?_
    · rw [minimaDiagLattice_eq_span_basis hα_ne]
      exact Submodule.subset_span ⟨Fin.castLE hi_le j, rfl⟩
    · dsimp [v]
      rw [minimaDiagBasis_apply, norm_minimaDiagVec, abs_of_pos (hα_pos (Fin.castLE hi_le j))]
      exact hα_mono (Fin.le_def.mpr (Nat.lt_succ_iff.mp j.isLt))
  refine le_antisymm hle ?_
  set t := euclideanMinima (minimaDiagLattice α) i
  obtain ⟨v, hv_li, hvL⟩ :=
    (euclideanMinima_le_iff (minimaDiagLattice α) (euclideanMinima_nonneg _ i)).mp le_rfl
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let initBasis : Fin i.1 → EuclideanSpace ℝ (Fin n) := e ∘ Fin.castLE i'.isLt.le
  set U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range initBasis)
  have hU_dim : Module.finrank ℝ U ≤ i.1 :=
    (finrank_range_le_card initBasis).trans_eq (Fintype.card_fin i.1)
  obtain ⟨j, hjU⟩ : ∃ j : Fin (i.1 + 1), v j ∉ U := by
    by_contra! hall
    have hdim := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hall))
    rw [finrank_span_eq_card hv_li, Fintype.card_fin] at hdim
    omega
  have hvj_mem : v j ∈ Submodule.span ℤ (Set.range (minimaDiagBasis hα_ne)) :=
    minimaDiagLattice_eq_span_basis hα_ne ▸ (hvL j).1
  have hrepr := ((minimaDiagBasis hα_ne).mem_span_iff_repr_mem ℤ (v j)).mp hvj_mem
  obtain ⟨k, hki, hmk⟩ : ∃ k : Fin n, i.1 ≤ k.1 ∧
      (minimaDiagBasis hα_ne).repr (v j) k ≠ 0 := by
    by_contra! hzero
    apply hjU
    rw [← (minimaDiagBasis hα_ne).sum_repr (v j)]
    refine Submodule.sum_mem U fun k _ ↦ ?_
    by_cases hk : k.1 < i.1
    · rw [minimaDiagBasis_apply, minimaDiagVec, smul_smul]
      exact Submodule.smul_mem U _ (Submodule.subset_span ⟨⟨k.1, hk⟩, rfl⟩)
    · rw [hzero k (not_lt.mp hk), zero_smul]
      exact U.zero_mem
  obtain ⟨m, hm⟩ := hrepr k
  have hm_eq : (minimaDiagBasis hα_ne).repr (v j) k = (m : ℝ) := by simpa using hm.symm
  have hm_ne : m ≠ 0 := fun h0 ↦ hmk (by simp [hm_eq, h0])
  have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm_ne
  have hinner : ⟪e k, v j⟫ = (m : ℝ) * α k := by
    conv_lhs => rw [← (minimaDiagBasis hα_ne).sum_repr (v j)]
    rw [inner_sum]
    have hterm : ∀ r : Fin n,
        ⟪e k, ((minimaDiagBasis hα_ne).repr (v j) r) • minimaDiagBasis hα_ne r⟫ =
          if k = r then ((minimaDiagBasis hα_ne).repr (v j) k) * α k else 0 := by
      intro r
      rw [minimaDiagBasis_apply, minimaDiagVec, real_inner_smul_right,
        real_inner_smul_right, e.inner_eq_ite]
      split_ifs with hkr
      · subst hkr
        ring
      · ring
    simp_rw [hterm]
    simp [Finset.sum_ite_eq, hm_eq]
  have hcs : |(m : ℝ) * α k| ≤ ‖v j‖ := by
    rw [← hinner]
    simpa [e.orthonormal.1 k] using abs_real_inner_le_norm (e k) (v j)
  calc α i' ≤ α k := hα_mono (Fin.le_def.mpr hki)
    _ = 1 * |α k| := by rw [one_mul, abs_of_pos (hα_pos k)]
    _ ≤ |(m : ℝ)| * |α k| := by gcongr
    _ = |(m : ℝ) * α k| := (abs_mul (m : ℝ) (α k)).symm
    _ ≤ ‖v j‖ := hcs
    _ ≤ t := (hvL j).2

/-- For `0 < α_0 ≤ … ≤ α_{n-1}`, `minimaProd (minimaDiagLattice α) = ∏ k, α k`. -/
theorem minimaProd_minimaDiagLattice {n : ℕ} {α : Fin n → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_mono : Monotone α) :
    minimaProd (minimaDiagLattice α) = ∏ k : Fin n, α k := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := minima_finrank_euclideanSpace_fin n
  rw [minimaProd_def]
  refine Finset.prod_bij (fun i _ ↦ Fin.cast hn i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.cast_injective hn h)
    (fun k _ ↦ ⟨Fin.cast hn.symm k, Finset.mem_univ _, by simp⟩) fun i _ ↦ ?_
  exact euclideanMinima_minimaDiagLattice hα_pos hα_mono i

private theorem minimaDiagLattice_comap_revPerm {n : ℕ} (β : Fin n → ℝ) :
    ZLattice.comap ℝ (minimaDiagLattice β)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm).toLinearEquiv.toLinearMap =
      minimaDiagLattice (fun k ↦ β (Fin.revPerm k)) := by
  set e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm
  have himg : ∀ k : Fin n, e (minimaDiagVec (fun r ↦ β (Fin.revPerm r)) k) =
      minimaDiagVec β (Fin.revPerm k) := by
    intro k
    rw [minimaDiagVec, minimaDiagVec, map_smul, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_apply]
    congr 1
    simp [e]
  have hsymm : ∀ k : Fin n, e.symm (minimaDiagVec β k) =
      minimaDiagVec (fun r ↦ β (Fin.revPerm r)) (Fin.revPerm k) := by
    intro k
    apply e.injective
    rw [e.apply_symm_apply, himg]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
  apply le_antisymm
  · intro x hx
    rw [ZLattice.mem_comap] at hx
    have hmap := Submodule.mem_map_of_mem hx
      (f := e.symm.toLinearEquiv.toLinearMap.restrictScalars ℤ)
    have hle : (minimaDiagLattice β).map (e.symm.toLinearEquiv.toLinearMap.restrictScalars ℤ) ≤
        minimaDiagLattice (fun k ↦ β (Fin.revPerm k)) := by
      change (Submodule.span ℤ (Set.range (minimaDiagVec β))).map _ ≤
        Submodule.span ℤ (Set.range (minimaDiagVec _))
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      have hval : (e.symm.toLinearEquiv.toLinearMap.restrictScalars ℤ) (minimaDiagVec β k) =
          e.symm (minimaDiagVec β k) := rfl
      rw [hval, hsymm]
      exact Submodule.subset_span ⟨Fin.revPerm k, rfl⟩
    have hx' : e.symm (e x) ∈ minimaDiagLattice (fun k ↦ β (Fin.revPerm k)) := hle hmap
    simpa using hx'
  · change Submodule.span ℤ (Set.range (minimaDiagVec _)) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, ZLattice.mem_comap]
    have hval : e.toLinearEquiv.toLinearMap (minimaDiagVec (fun r ↦ β (Fin.revPerm r)) k) =
        e (minimaDiagVec (fun r ↦ β (Fin.revPerm r)) k) := rfl
    rw [hval, himg]
    exact Submodule.subset_span ⟨Fin.revPerm k, rfl⟩

/-- **Exact Dual Successive Minima of an Anisotropic Diagonal Lattice.** For
`0 < α_0 ≤ … ≤ α_{n-1}`, the `i`-th minimum of `(minimaDiagLattice α)^∨` is `(α_{n-1-i})⁻¹`. -/
theorem euclideanMinima_dual_minimaDiagLattice {n : ℕ} {α : Fin n → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_mono : Monotone α)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    euclideanMinima (ZLattice.dual (minimaDiagLattice α)) i =
      (α ⟨n - 1 - i.1, by
        have hi := i.isLt
        have hn := minima_finrank_euclideanSpace_fin n
        omega⟩)⁻¹ := by
  rw [minimaDiagLattice_dual fun k ↦ (hα_pos k).ne']
  set e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm
  rw [← euclideanMinima_comap_linearIsometryEquiv _ e (j := i) rfl,
    minimaDiagLattice_comap_revPerm]
  have hβ_pos : ∀ k : Fin n, 0 < (α (Fin.revPerm k))⁻¹ :=
    fun k ↦ inv_pos.mpr (hα_pos (Fin.revPerm k))
  have hβ_mono : Monotone (fun k : Fin n ↦ (α (Fin.revPerm k))⁻¹) := fun a b hab ↦ by
    have hrev : Fin.revPerm b ≤ Fin.revPerm a := by
      simp only [Fin.revPerm_apply, Fin.le_def, Fin.val_rev]
      have hb : b.1 < n := b.isLt
      have hab' : a.1 ≤ b.1 := hab
      omega
    exact inv_anti₀ (hα_pos (Fin.revPerm b)) (hα_mono hrev)
  rw [euclideanMinima_minimaDiagLattice hβ_pos hβ_mono i]
  congr 2
  ext
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hi := i.isLt
  have hn := minima_finrank_euclideanSpace_fin n
  omega

/-- **Sharpness of Mahler–Banaszczyk Transference Across Anisotropic Diagonal Lattices.** Every
paired product `λ_i(diag(α) ℤ^n) * λ_{n - 1 - i}((diag(α) ℤ^n)^∨)` equals `1`. -/
theorem transference_sharp_minimaDiagLattice {n : ℕ} {α : Fin n → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_mono : Monotone α)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    euclideanMinima (minimaDiagLattice α) i *
      euclideanMinima (ZLattice.dual (minimaDiagLattice α))
        ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 - i.1, by omega⟩ = 1 := by
  have hi : i.1 < n := i.isLt.trans_eq (minima_finrank_euclideanSpace_fin n)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := minima_finrank_euclideanSpace_fin n
  rw [euclideanMinima_minimaDiagLattice hα_pos hα_mono i,
    euclideanMinima_dual_minimaDiagLattice hα_pos hα_mono]
  have hidx : (⟨n - 1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 - i.1), by omega⟩ :
      Fin n) = ⟨i.1, hi⟩ := by
    ext
    dsimp
    omega
  rw [hidx]
  exact mul_inv_cancel₀ (hα_pos ⟨i.1, hi⟩).ne'

/-- **Unpaired Top-Index Product Equals Aspect Ratio.** For `0 < n` and `0 < α_0 ≤ … ≤ α_{n-1}`,
at the top index `lastIdx = ⟨finrank - 1, _⟩`, `λ_{n-1}(L) * λ_{n-1}(L^∨) = α_{n-1} / α_0`. -/
theorem transference_unpaired_top_minimaDiagLattice {n : ℕ} (hn_pos : 0 < n) {α : Fin n → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_mono : Monotone α) :
    let hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      hn_pos.trans_eq (minima_finrank_euclideanSpace_fin n).symm
    let lastIdx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1, Nat.sub_lt hdim one_pos⟩
    euclideanMinima (minimaDiagLattice α) lastIdx *
      euclideanMinima (ZLattice.dual (minimaDiagLattice α)) lastIdx =
      α ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩ / α ⟨0, hn_pos⟩ := by
  intro hdim lastIdx
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := minima_finrank_euclideanSpace_fin n
  rw [euclideanMinima_minimaDiagLattice hα_pos hα_mono lastIdx,
    euclideanMinima_dual_minimaDiagLattice hα_pos hα_mono lastIdx]
  have h1 : (⟨lastIdx.1, lastIdx.isLt.trans_eq hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩ :=
    Fin.ext (congrArg (fun d ↦ d - 1) hn)
  have h2 : (⟨n - 1 - lastIdx.1, by omega⟩ : Fin n) = ⟨0, hn_pos⟩ := by
    ext
    dsimp [lastIdx]
    omega
  rw [h1, h2, div_eq_mul_inv]

/-- **Unboundedness of Unpaired Top Minima (`λ_n(L) * λ_n(L^∨) → ∞`).** For `n ≥ 2` and any
`M : ℝ`, there exists a unit-covolume monotone positive profile `α` with paired transference `= 1`
at every index and unpaired top product `> M`. -/
theorem transference_exists_minimaDiagLattice_unpaired_top_gt {n : ℕ} (hn2 : 2 ≤ n) (M : ℝ) :
    ∃ α : Fin n → ℝ, (∀ k, 0 < α k) ∧ Monotone α ∧
      ZLattice.covolume (minimaDiagLattice α) = 1 ∧
      (∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        euclideanMinima (minimaDiagLattice α) i *
          euclideanMinima (ZLattice.dual (minimaDiagLattice α))
            ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 - i.1, by omega⟩ = 1) ∧
      M < euclideanMinima (minimaDiagLattice α)
            ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1,
              Nat.sub_lt ((Nat.zero_lt_two.trans_le hn2).trans_eq
                (minima_finrank_euclideanSpace_fin n).symm) one_pos⟩ *
          euclideanMinima (ZLattice.dual (minimaDiagLattice α))
            ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1,
              Nat.sub_lt ((Nat.zero_lt_two.trans_le hn2).trans_eq
                (minima_finrank_euclideanSpace_fin n).symm) one_pos⟩ := by
  set s : ℝ := max 1 (|M| + 1)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs_gt : |M| < s := lt_of_lt_of_le (lt_add_one |M|) (le_max_right _ _)
  have hs_pos : 0 < s := one_pos.trans_le hs1
  let α : Fin n → ℝ := fun k ↦ if k.1 = 0 then s⁻¹ else if k.1 = n - 1 then s else 1
  have hα_pos : ∀ k : Fin n, 0 < α k := fun k ↦ by
    dsimp [α]
    split_ifs
    · exact inv_pos.mpr hs_pos
    · exact hs_pos
    · exact one_pos
  have hinv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hα_mono : Monotone α := fun a b hab ↦ by
    have hab' : a.1 ≤ b.1 := hab
    have hb_lt : b.1 < n := b.isLt
    dsimp [α]
    split_ifs
    · exact le_rfl
    · exact hinv_le.trans hs1
    · exact hinv_le
    · omega
    · exact le_rfl
    · omega
    · omega
    · exact hs1
    · exact le_rfl
  refine ⟨α, hα_pos, hα_mono, ?_,
    fun i ↦ transference_sharp_minimaDiagLattice hα_pos hα_mono i, ?_⟩
  · rw [minimaDiagLattice_covolume hα_pos]
    have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    rw [← Finset.mul_prod_erase Finset.univ α (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
      ← Finset.mul_prod_erase (Finset.univ.erase ⟨0, by omega⟩) α
        (Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩)]
    have hrest : ∀ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨n - 1, by omega⟩,
        α k = 1 := fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      have hk0 : k.1 ≠ 0 := fun h ↦ hk.2.1 (Fin.ext h)
      have hkn : k.1 ≠ n - 1 := fun h ↦ hk.1 (Fin.ext h)
      simp [α, hk0, hkn]
    rw [Finset.prod_eq_one hrest, mul_one]
    have hα0 : α ⟨0, by omega⟩ = s⁻¹ := by simp [α]
    have hαn : α ⟨n - 1, by omega⟩ = s := by
      have hne : n - 1 ≠ 0 := by omega
      simp [α, hne]
    rw [hα0, hαn, inv_mul_cancel₀ hs_pos.ne']
  · have hn_pos : 0 < n := by omega
    rw [transference_unpaired_top_minimaDiagLattice hn_pos hα_pos hα_mono]
    have hα0 : α ⟨0, hn_pos⟩ = s⁻¹ := by simp [α]
    have hαn : α ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩ = s := by
      have hne : n - 1 ≠ 0 := by omega
      simp [α, hne]
    rw [hα0, hαn, div_inv_eq_mul]
    have hss : s ≤ s * s := by simpa using mul_le_mul_of_nonneg_left hs1 hs_pos.le
    exact (le_abs_self M).trans_lt (hs_gt.trans_le hss)

/-- **Metric Non-Isomorphism of Skewed Anisotropic Diagonal Lattices and `ℤ^n`.** When
`α_0 < α_{n-1}`, no linear isometry equivalence of `EuclideanSpace ℝ (Fin n)` maps
`minimaDiagLattice α` onto `minimaStandardLattice n`. -/
theorem minima_not_isometric_minimaDiagLattice_standard {n : ℕ} (hn_pos : 0 < n) {α : Fin n → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_mono : Monotone α)
    (hskew : α ⟨0, hn_pos⟩ < α ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩)
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ZLattice.comap ℝ (minimaDiagLattice α) e.toLinearEquiv.toLinearMap ≠
      minimaStandardLattice n := fun heq ↦ by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := minima_finrank_euclideanSpace_fin n
  have hdim_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := hn_pos.trans_eq hn.symm
  let idx0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨0, hdim_pos⟩
  let idxN : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1, Nat.sub_lt hdim_pos one_pos⟩
  have hm0 : euclideanMinima (minimaDiagLattice α) idx0 = 1 := by
    rw [← euclideanMinima_comap_linearIsometryEquiv _ e (j := idx0) rfl, heq,
      euclideanMinima_minimaStandardLattice]
  have hmN : euclideanMinima (minimaDiagLattice α) idxN = 1 := by
    rw [← euclideanMinima_comap_linearIsometryEquiv _ e (j := idxN) rfl, heq,
      euclideanMinima_minimaStandardLattice]
  rw [euclideanMinima_minimaDiagLattice hα_pos hα_mono idx0] at hm0
  rw [euclideanMinima_minimaDiagLattice hα_pos hα_mono idxN] at hmN
  have hkN : (⟨idxN.1, idxN.isLt.trans_eq hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩ :=
    Fin.ext (congrArg (fun d ↦ d - 1) hn)
  rw [hkN] at hmN
  linarith

/-- Concrete planar anisotropic diagonal weights `(1/2, 2)` of unit covolume `1`. -/
noncomputable def minimaSkewedPlanarWeights : Fin 2 → ℝ := ![1 / 2, 2]

/-- **Concrete `0`-Axiom Separation on `EuclideanSpace ℝ (Fin 2)`.** `diag(1/2, 2) ℤ²` and `ℤ²`
both have unit covolume `1` and satisfy exact Mahler–Banaszczyk equality `= 1` at all paired
indices, yet are non-isometric Euclidean lattices. -/
theorem minimaSkewedPlanarLattice_separation :
    ZLattice.covolume (minimaDiagLattice minimaSkewedPlanarWeights) = 1 ∧
      ZLattice.covolume (minimaStandardLattice 2) = 1 ∧
      (∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
        euclideanMinima (minimaDiagLattice minimaSkewedPlanarWeights) i *
          euclideanMinima (ZLattice.dual (minimaDiagLattice minimaSkewedPlanarWeights))
            ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 - i.1, by omega⟩ = 1) ∧
      (∀ e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        ZLattice.comap ℝ (minimaDiagLattice minimaSkewedPlanarWeights)
          e.toLinearEquiv.toLinearMap ≠ minimaStandardLattice 2) := by
  have hpos : ∀ k : Fin 2, 0 < minimaSkewedPlanarWeights k := fun k ↦ by
    fin_cases k
    · norm_num [minimaSkewedPlanarWeights]
    · norm_num [minimaSkewedPlanarWeights]
  have hmono : Monotone minimaSkewedPlanarWeights := fun a b hab ↦ by
    fin_cases a
    · fin_cases b
      · norm_num [minimaSkewedPlanarWeights]
      · norm_num [minimaSkewedPlanarWeights]
    · fin_cases b
      · exact absurd hab (by decide)
      · norm_num [minimaSkewedPlanarWeights]
  have hskew : minimaSkewedPlanarWeights ⟨0, by decide⟩ <
      minimaSkewedPlanarWeights ⟨1, by decide⟩ := by norm_num [minimaSkewedPlanarWeights]
  refine ⟨?_, minimaStandardLattice_covolume 2,
    fun i ↦ transference_sharp_minimaDiagLattice hpos hmono i,
    minima_not_isometric_minimaDiagLattice_standard two_pos hpos hmono hskew⟩
  rw [minimaDiagLattice_covolume hpos, Fin.prod_univ_two]
  norm_num [minimaSkewedPlanarWeights]

end ConcreteProducers

end AlgebraicGeometry.Arakelov.CovectorVolume

end
