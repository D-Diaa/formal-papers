module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

import PaperLib.AlgebraicTopology.PersistentHomology.EulerCharacteristicTransform.CurveVariation

/-!
# One-Dimensional Cellular Parametrizations and Regular Sublevel ECT Formula

Formalizes directional sublevel sets (`sublevelSet`), the directional Euler characteristic
transform (`eulerCharacteristicTransform`) on Euclidean spaces via `TauCeti.eulerChar`, finite
one-dimensional CW complex schemas (`CWSchema1D`) and $C^r$ constant-speed cellular
parametrizations (`CWParam1D`), and the almost-everywhere regular-threshold sublevel Euler
characteristic formula (`CWParam1D.eulerCharacteristicTransform_ae_eq`).

## Main declarations

- `PaperLib.AlgebraicTopology.sublevelSet`, `PaperLib.AlgebraicTopology.sublevelSet_def`
- `PaperLib.AlgebraicTopology.eulerCharacteristicTransform`,
  `PaperLib.AlgebraicTopology.eulerCharacteristicTransform_def`,
  `PaperLib.AlgebraicTopology.eulerCharacteristicTransform_eq_eulerChar`,
  `PaperLib.AlgebraicTopology.eulerCharacteristicTransform_eq_eulerChar_of_subset`
- `PaperLib.AlgebraicTopology.CWSchema1D`, `PaperLib.AlgebraicTopology.CWSchema1D.eulerChar`
- `PaperLib.AlgebraicTopology.CWParam1D`, `PaperLib.AlgebraicTopology.CWParam1D.image`,
  `PaperLib.AlgebraicTopology.CWParam1D.HasCurvatureBound`,
  `PaperLib.AlgebraicTopology.CWParam1D.dist`
- `PaperLib.AlgebraicTopology.CWParam1D.finiteCWType_image`,
  `PaperLib.AlgebraicTopology.CWParam1D.eulerChar_image`,
  `PaperLib.AlgebraicTopology.CWParam1D.eulerCharacteristicTransform_ae_eq`
-/

public section

open Filter MeasureTheory Set Topology Topology.RelCWComplex
open scoped ENNReal NNReal Topology

namespace PaperLib.AlgebraicTopology

/-! ### 1. Directional Sublevel Sets and Euler Characteristic Transform -/

/-- The directional sublevel set `X ∩ {x | ⟪x, v⟫ ≤ t}` of a subset `X ⊆ ℝ^d` along direction `v`
at height threshold `t`. -/
@[expose]
def sublevelSet {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  X ∩ {x | inner ℝ x v ≤ t}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    sublevelSet X v t = X ∩ {x | inner ℝ x v ≤ t} :=
  rfl

/-- The Euler characteristic transform `ECT_X(v, t) = χ(X ∩ {x | ⟪x, v⟫ ≤ t})` of `X ⊆ ℝ^d`,
defined via `TauCeti.eulerChar` whenever the sublevel subspace has finite CW type (and `0`
otherwise). -/
@[expose]
noncomputable def eulerCharacteristicTransform {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℤ := by
  classical
  exact if h : TauCeti.FiniteCWType ↥(sublevelSet X v t) then @TauCeti.eulerChar _ _ h else 0

/-- Definitional unfolding of `eulerCharacteristicTransform`. -/
theorem eulerCharacteristicTransform_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    eulerCharacteristicTransform X v t =
      @dite ℤ (TauCeti.FiniteCWType ↥(sublevelSet X v t)) (Classical.propDecidable _)
        (fun h ↦ @TauCeti.eulerChar _ _ h) (fun _ ↦ 0) := by
  classical
  rfl

/-- On any sublevel set of finite CW type, `eulerCharacteristicTransform X v t` equals the
topological Euler characteristic `TauCeti.eulerChar ↥(sublevelSet X v t)`. -/
@[simp]
theorem eulerCharacteristicTransform_eq_eulerChar {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) [h : TauCeti.FiniteCWType ↥(sublevelSet X v t)] :
    eulerCharacteristicTransform X v t = TauCeti.eulerChar ↥(sublevelSet X v t) := by
  classical
  simp only [eulerCharacteristicTransform, h, ↓reduceDIte]

/-- For thresholds `t` above `X` in direction `v` (`X ⊆ {x | ⟪x, v⟫ ≤ t}`), if `↥X` has finite CW
type then `eulerCharacteristicTransform X v t = TauCeti.eulerChar ↥X`. -/
theorem eulerCharacteristicTransform_eq_eulerChar_of_subset {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hsub : X ⊆ {x | inner ℝ x v ≤ t}) [hX : TauCeti.FiniteCWType ↥X] :
    eulerCharacteristicTransform X v t = TauCeti.eulerChar ↥X := by
  have heq : sublevelSet X v t = X := inter_eq_left.mpr hsub
  let e : ↥(sublevelSet X v t) ≃ₜ ↥X := Homeomorph.setCongr heq
  have : TauCeti.FiniteCWType ↥(sublevelSet X v t) := e.finiteCWType
  rw [eulerCharacteristicTransform_eq_eulerChar, e.eulerChar_eq]

/-! ### 2. Finite One-Dimensional CW Schemas and Constant-Speed Cellular Parametrizations -/

/-- Combinatorial incidence schema of a finite one-dimensional CW complex with zero-cells `V`
and oriented one-cells `Λ`. -/
@[ext]
structure CWSchema1D (V : Type*) (Λ : Type*) where
  /-- Initial vertex of each one-cell. -/
  src : Λ → V
  /-- Terminal vertex of each one-cell. -/
  dst : Λ → V

/-- Combinatorial Euler characteristic `#V - #Λ` of a finite one-dimensional CW schema. -/
@[expose]
def CWSchema1D.eulerChar {V Λ : Type*} [Fintype V] [Fintype Λ]
    (_Z : CWSchema1D V Λ) : ℤ :=
  (Fintype.card V : ℤ) - (Fintype.card Λ : ℤ)

/-- Definitional unfolding of `CWSchema1D.eulerChar`. -/
theorem CWSchema1D.eulerChar_def {V Λ : Type*} [Fintype V] [Fintype Λ]
    (Z : CWSchema1D V Λ) :
    Z.eulerChar = (Fintype.card V : ℤ) - (Fintype.card Λ : ℤ) :=
  rfl

/-- A $C^r$ cellular parametrization of a one-dimensional CW schema `Z` in `ℝ^d` whose one-cells
are regular curves parameterized at constant speed on `[0, 1]`. -/
structure CWParam1D {V Λ : Type*} (Z : CWSchema1D V Λ) (d : ℕ) (r : WithTop ℕ∞) where
  /-- Positions of the zero-cells in `ℝ^d`. -/
  vertex : V → EuclideanSpace ℝ (Fin d)
  /-- Zero-cells map injectively into `ℝ^d`. -/
  vertex_inj : Function.Injective vertex
  /-- Characteristic curve of each one-cell on `[0, 1]`. -/
  edge : Λ → ℝ → EuclideanSpace ℝ (Fin d)
  /-- Each one-cell parametrization is $C^r$ on `[0, 1]`. -/
  edge_contDiff : ∀ l, ContDiffOn ℝ r (edge l) (Icc 0 1)
  /-- Initial endpoint of each one-cell attaches to `vertex (Z.src l)`. -/
  edge_zero : ∀ l, edge l 0 = vertex (Z.src l)
  /-- Terminal endpoint of each one-cell attaches to `vertex (Z.dst l)`. -/
  edge_one : ∀ l, edge l 1 = vertex (Z.dst l)
  /-- Open one-cells are embedded in `ℝ^d`. -/
  edge_injOn : ∀ l, InjOn (edge l) (Ioo 0 1)
  /-- Open one-cells are disjoint from the zero-skeleton. -/
  edge_disjoint_vertex : ∀ l u, u ∈ Ioo 0 1 → edge l u ∉ Set.range vertex
  /-- Distinct open one-cells are pairwise disjoint. -/
  edge_pairwiseDisjoint : Pairwise fun l₁ l₂ ↦ Disjoint (edge l₁ '' Ioo 0 1) (edge l₂ '' Ioo 0 1)
  /-- Arc length (constant speed) of each one-cell on `[0, 1]`. -/
  edgeSpeed : Λ → ℝ
  /-- Each one-cell has strictly positive speed/length. -/
  edgeSpeed_pos : ∀ l, 0 < edgeSpeed l
  /-- Constant-speed condition `‖γ_l'(u)‖ = edgeSpeed l` on `[0, 1]`. -/
  edge_speed_eq : ∀ l, ∀ u ∈ Icc 0 1, ‖derivWithin (edge l) (Icc 0 1) u‖ = edgeSpeed l

/-- The embedded subset `X ⊆ ℝ^d` traced out by a cellular parametrization `ϕ`. -/
@[expose]
def CWParam1D.image {V Λ : Type*} {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞}
    (ϕ : CWParam1D Z d r) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range ϕ.vertex ∪ ⋃ l, ϕ.edge l '' Icc 0 1

/-- Definitional unfolding of `CWParam1D.image`. -/
theorem CWParam1D.image_def {V Λ : Type*} {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞}
    (ϕ : CWParam1D Z d r) :
    ϕ.image = Set.range ϕ.vertex ∪ ⋃ l, ϕ.edge l '' Icc 0 1 :=
  rfl

/-- Extrinsic curvature bound `M ≥ 0` for a constant-speed cellular parametrization: on each
one-cell `l`, the second derivative satisfies `‖γ_l''(u)‖ ≤ (edgeSpeed l)^2 * M`. -/
@[expose]
def CWParam1D.HasCurvatureBound {V Λ : Type*} {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞}
    (ϕ : CWParam1D Z d r) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ l, ∀ u ∈ Icc (0 : ℝ) 1,
    ‖derivWithin (derivWithin (ϕ.edge l) (Icc 0 1)) (Icc 0 1) u‖ ≤ (ϕ.edgeSpeed l) ^ 2 * M

/-- Equivalence characterization of `CWParam1D.HasCurvatureBound`. -/
theorem CWParam1D.hasCurvatureBound_iff {V Λ : Type*} {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞}
    (ϕ : CWParam1D Z d r) (M : ℝ) :
    ϕ.HasCurvatureBound M ↔
      0 ≤ M ∧ ∀ l, ∀ u ∈ Icc (0 : ℝ) 1,
        ‖derivWithin (derivWithin (ϕ.edge l) (Icc 0 1)) (Icc 0 1) u‖ ≤ (ϕ.edgeSpeed l) ^ 2 * M :=
  Iff.rfl

/-- Pointwise plus arc-length discrepancy between two compatible cellular parametrizations `ϕX`
and `ϕY` of `Z`. -/
@[expose]
noncomputable def CWParam1D.dist {V Λ : Type*}
    {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞} (ϕX ϕY : CWParam1D Z d r) : ℝ :=
  max
    (max (⨆ v : V, ‖ϕX.vertex v - ϕY.vertex v‖)
      (⨆ l : Λ, ⨆ u ∈ Icc (0 : ℝ) 1, ‖ϕX.edge l u - ϕY.edge l u‖))
    (⨆ l : Λ, |ϕX.edgeSpeed l - ϕY.edgeSpeed l|)

/-- Definitional unfolding of `CWParam1D.dist`. -/
theorem CWParam1D.dist_def {V Λ : Type*}
    {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞} (ϕX ϕY : CWParam1D Z d r) :
    ϕX.dist ϕY =
      max
        (max (⨆ v : V, ‖ϕX.vertex v - ϕY.vertex v‖)
          (⨆ l : Λ, ⨆ u ∈ Icc (0 : ℝ) 1, ‖ϕX.edge l u - ϕY.edge l u‖))
        (⨆ l : Λ, |ϕX.edgeSpeed l - ϕY.edgeSpeed l|) :=
  rfl

section CWDecomposition

private noncomputable def affineToIcc (a b : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  ((b - a) * x 0 + (a + b)) / 2

private noncomputable def affineFromIcc (a b t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (2 * t - (a + b)) / (b - a)

private lemma affineToIcc_mem_Ioo_iff {a b : ℝ} (hab : a < b) (x : Fin 1 → ℝ) :
    affineToIcc a b x ∈ Ioo a b ↔ x ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
  have _hba : 0 < b - a := sub_pos.mpr hab
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
  simp only [Fin.forall_fin_one, Real.norm_eq_abs, abs_lt, affineToIcc, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

private lemma affineToIcc_mem_Icc_iff {a b : ℝ} (hab : a < b) (x : Fin 1 → ℝ) :
    affineToIcc a b x ∈ Icc a b ↔ x ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 := by
  have _hba : 0 < b - a := sub_pos.mpr hab
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Fin.forall_fin_one, Real.norm_eq_abs, abs_le, affineToIcc, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

private lemma affineToIcc_mem_sphere_iff {a b : ℝ} (hab : a < b) (x : Fin 1 → ℝ) :
    affineToIcc a b x ∈ ({a, b} : Set ℝ) ↔ x ∈ Metric.sphere (0 : Fin 1 → ℝ) 1 := by
  have _hba : 0 < b - a := sub_pos.mpr hab
  rw [Metric.mem_sphere, dist_zero_right]
  have hnorm : ‖x‖ = |x 0| := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i
      fin_cases i
      exact le_rfl
    · simpa using norm_le_pi_norm x 0
  rw [hnorm, abs_eq zero_le_one, mem_insert_iff, mem_singleton_iff]
  simp only [affineToIcc]
  constructor
  · rintro (h | h)
    · right; nlinarith
    · left; nlinarith
  · rintro (h | h)
    · right; nlinarith
    · left; nlinarith

private lemma affineFromIcc_left_inv {a b : ℝ} (hab : a < b) (x : Fin 1 → ℝ) :
    affineFromIcc a b (affineToIcc a b x) = x := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  ext i
  fin_cases i
  change (2 * (((b - a) * x 0 + (a + b)) / 2) - (a + b)) / (b - a) = x 0
  field_simp [hba]
  ring

private lemma affineToIcc_right_inv {a b t : ℝ} (hab : a < b) :
    affineToIcc a b (affineFromIcc a b t) = t := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [affineToIcc, affineFromIcc]
  field_simp [hba]
  ring

private lemma image_affineToIcc_ball {a b : ℝ} (hab : a < b) :
    affineToIcc a b '' Metric.ball (0 : Fin 1 → ℝ) 1 = Ioo a b := by
  ext t
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (affineToIcc_mem_Ioo_iff hab x).mpr hx
  · intro ht
    refine ⟨affineFromIcc a b t, (affineToIcc_mem_Ioo_iff hab _).mp ?_,
      affineToIcc_right_inv hab⟩
    rwa [affineToIcc_right_inv hab]

private lemma image_affineToIcc_closedBall {a b : ℝ} (hab : a < b) :
    affineToIcc a b '' Metric.closedBall (0 : Fin 1 → ℝ) 1 = Icc a b := by
  ext t
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (affineToIcc_mem_Icc_iff hab x).mpr hx
  · intro ht
    refine ⟨affineFromIcc a b t, (affineToIcc_mem_Icc_iff hab _).mp ?_,
      affineToIcc_right_inv hab⟩
    rwa [affineToIcc_right_inv hab]

private noncomputable def zeroCellPartialEquiv {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) : PartialEquiv (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin d)) where
  toFun := fun _ ↦ y
  invFun := fun _ ↦ 0
  source := Metric.ball (0 : Fin 0 → ℝ) 1
  target := {y}
  map_source' := fun _ _ ↦ mem_singleton _
  map_target' := fun _ _ ↦ Metric.mem_ball_self zero_lt_one
  left_inv' := fun x _ ↦ Subsingleton.elim 0 x
  right_inv' := fun _ hy ↦ hy.symm

private noncomputable def oneCellPartialEquiv {d : ℕ} (a b : ℝ) (hab : a < b)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (hγ_inj : InjOn γ (Ioo a b)) :
    PartialEquiv (Fin 1 → ℝ) (EuclideanSpace ℝ (Fin d)) where
  toFun := γ ∘ affineToIcc a b
  invFun := affineFromIcc a b ∘ Function.invFunOn γ (Ioo a b)
  source := Metric.ball (0 : Fin 1 → ℝ) 1
  target := γ '' Ioo a b
  map_source' x hx := ⟨affineToIcc a b x, (affineToIcc_mem_Ioo_iff hab x).mpr hx, rfl⟩
  map_target' y hy := by
    obtain ⟨t, ht, rfl⟩ := hy
    simp only [Function.comp_apply]
    rw [← affineToIcc_mem_Ioo_iff hab, affineToIcc_right_inv hab, hγ_inj.leftInvOn_invFunOn ht]
    exact ht
  left_inv' x hx := by
    have ht : affineToIcc a b x ∈ Ioo a b := (affineToIcc_mem_Ioo_iff hab x).mpr hx
    simp only [Function.comp_apply]
    rw [hγ_inj.leftInvOn_invFunOn ht, affineFromIcc_left_inv hab]
  right_inv' y hy := by
    obtain ⟨t, ht, rfl⟩ := hy
    simp only [Function.comp_apply]
    rw [hγ_inj.leftInvOn_invFunOn ht, affineToIcc_right_inv hab]

private lemma continuousOn_symm_oneCellPartialEquiv {d : ℕ} {a b : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_inj : InjOn γ (Ioo a b))
    (hγ_ends : ∀ u ∈ Ioo a b, γ u ≠ γ a ∧ γ u ≠ γ b) :
    ContinuousOn (oneCellPartialEquiv a b hab γ hγ_inj).symm
      (oneCellPartialEquiv a b hab γ hγ_inj).target := by
  have hinv_cont : ContinuousOn (Function.invFunOn γ (Ioo a b)) (γ '' Ioo a b) := by
    rw [continuousOn_iff_isClosed]
    intro K hK
    let F' : Set ℝ := K ∩ Icc a b
    have hF'_comp : IsCompact F' := isCompact_Icc.of_isClosed_subset
      (hK.inter isClosed_Icc) inter_subset_right
    have himg_closed : IsClosed (γ '' F') :=
      (hF'_comp.image_of_continuousOn (hγ_cont.mono inter_subset_right)).isClosed
    refine ⟨γ '' F', himg_closed, ?_⟩
    ext y
    simp only [mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨hyK, hy_mem⟩
      obtain ⟨t, ht, rfl⟩ := hy_mem
      rw [hγ_inj.leftInvOn_invFunOn ht] at hyK
      exact ⟨⟨t, ⟨hyK, Ioo_subset_Icc_self ht⟩, rfl⟩, ⟨t, ht, rfl⟩⟩
    · rintro ⟨⟨s, ⟨hsK, hs_icc⟩, hsy⟩, ⟨t, ht, rfl⟩⟩
      have hst : s = t := by
        rcases eq_or_lt_of_le hs_icc.1 with rfl | hsa
        · exact absurd hsy.symm (hγ_ends t ht).1
        · rcases eq_or_lt_of_le hs_icc.2 with rfl | hsb
          · exact absurd hsy.symm (hγ_ends t ht).2
          · exact hγ_inj ⟨hsa, hsb⟩ ht hsy
      subst hst
      refine ⟨?_, ⟨s, ht, rfl⟩⟩
      rwa [hγ_inj.leftInvOn_invFunOn ht]
  have haff_cont : Continuous (affineFromIcc a b) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    unfold affineFromIcc
    fun_prop
  exact haff_cont.comp_continuousOn hinv_cont

private theorem finiteCWType_and_eulerChar_of_oneDimDecomp
    {d : ℕ} {ι₀ ι₁ : Type} [Fintype ι₀] [Fintype ι₁]
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (v₀ : ι₀ → EuclideanSpace ℝ (Fin d)) (hv₀ : Function.Injective v₀)
    (a b : ι₁ → ℝ) (hab : ∀ i, a i < b i)
    (γ : ι₁ → ℝ → EuclideanSpace ℝ (Fin d))
    (hγ_cont : ∀ i, ContinuousOn (γ i) (Icc (a i) (b i)))
    (hγ_a : ∀ i, γ i (a i) ∈ Set.range v₀)
    (hγ_b : ∀ i, γ i (b i) ∈ Set.range v₀)
    (hγ_inj : ∀ i, InjOn (γ i) (Ioo (a i) (b i)))
    (hγ_disj_v : ∀ i u, u ∈ Ioo (a i) (b i) → γ i u ∉ Set.range v₀)
    (hγ_disj : Pairwise fun i j ↦ Disjoint (γ i '' Ioo (a i) (b i)) (γ j '' Ioo (a j) (b j)))
    (hS : S = Set.range v₀ ∪ ⋃ i, γ i '' Icc (a i) (b i)) :
    ∃ _ : TauCeti.FiniteCWType ↥S,
      TauCeti.eulerChar ↥S = (Fintype.card ι₀ : ℤ) - (Fintype.card ι₁ : ℤ) := by
  classical
  let cellTy : ℕ → Type
    | 0 => ι₀
    | 1 => ι₁
    | _ + 2 => Empty
  let mapFn : (n : ℕ) → cellTy n → PartialEquiv (Fin n → ℝ) (EuclideanSpace ℝ (Fin d))
    | 0, v => zeroCellPartialEquiv (v₀ v)
    | 1, i => oneCellPartialEquiv (a i) (b i) (hab i) (γ i) (hγ_inj i)
    | _ + 2, e => Empty.elim e
  have hclosed_zero (v : ι₀) : mapFn 0 v '' Metric.closedBall (0 : Fin 0 → ℝ) 1 = {v₀ v} := by
    ext y
    simp only [mapFn, zeroCellPartialEquiv, mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, Metric.mem_closedBall_self zero_le_one, h.symm⟩⟩
  have hopen_one (i : ι₁) :
      mapFn 1 i '' Metric.ball (0 : Fin 1 → ℝ) 1 = γ i '' Ioo (a i) (b i) := by
    change (γ i ∘ affineToIcc (a i) (b i)) '' Metric.ball (0 : Fin 1 → ℝ) 1 = _
    rw [image_comp, image_affineToIcc_ball (hab i)]
  have hclosed_one (i : ι₁) :
      mapFn 1 i '' Metric.closedBall (0 : Fin 1 → ℝ) 1 = γ i '' Icc (a i) (b i) := by
    change (γ i ∘ affineToIcc (a i) (b i)) '' Metric.closedBall (0 : Fin 1 → ℝ) 1 = _
    rw [image_comp, image_affineToIcc_closedBall (hab i)]
  let h_cw : CWComplex S :=
    { cell := cellTy
      map := mapFn
      source_eq := fun n i ↦ by
        rcases n with _ | _ | n
        · rfl
        · rfl
        · exact Empty.elim i
      continuousOn := fun n i ↦ by
        rcases n with _ | _ | n
        · exact continuousOn_const
        · have haff : Continuous (affineToIcc (a i) (b i)) := by
            unfold affineToIcc
            fun_prop
          refine (hγ_cont i).comp haff.continuousOn fun x hx ↦ ?_
          exact (affineToIcc_mem_Icc_iff (hab i) x).mpr hx
        · exact Empty.elim i
      continuousOn_symm := fun n i ↦ by
        rcases n with _ | _ | n
        · exact continuousOn_const
        · refine continuousOn_symm_oneCellPartialEquiv (hab i) (hγ_cont i) (hγ_inj i) ?_
          intro u hu
          exact ⟨fun heq ↦ hγ_disj_v i u hu (heq ▸ hγ_a i),
            fun heq ↦ hγ_disj_v i u hu (heq ▸ hγ_b i)⟩
        · exact Empty.elim i
      pairwiseDisjoint' := by
        intro p _ q _ hne
        rcases p with ⟨n, i⟩
        rcases q with ⟨m, j⟩
        rcases n with _ | _ | n
        · rcases m with _ | _ | m
          · have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
            refine Set.disjoint_left.mpr fun y ⟨x₁, _, hy₁⟩ ⟨x₂, _, hy₂⟩ ↦ ?_
            exact hv₀.ne hij (hy₁.trans hy₂.symm)
          · change Disjoint (mapFn 0 i '' Metric.ball 0 1) (mapFn 1 j '' Metric.ball 0 1)
            rw [hopen_one j]
            refine Set.disjoint_left.mpr ?_
            rintro y ⟨x₁, _, rfl⟩ ⟨u, hu, heq⟩
            exact hγ_disj_v j u hu ⟨i, heq.symm⟩
          · exact Empty.elim j
        · rcases m with _ | _ | m
          · change Disjoint (mapFn 1 i '' Metric.ball 0 1) (mapFn 0 j '' Metric.ball 0 1)
            rw [hopen_one i]
            refine Set.disjoint_left.mpr ?_
            rintro y ⟨u, hu, heq⟩ ⟨x₂, _, rfl⟩
            exact hγ_disj_v i u hu ⟨j, heq.symm⟩
          · have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
            change Disjoint (mapFn 1 i '' Metric.ball 0 1) (mapFn 1 j '' Metric.ball 0 1)
            rw [hopen_one i, hopen_one j]
            exact hγ_disj hij
          · exact Empty.elim j
        · exact Empty.elim i
      mapsTo' := fun n i ↦ by
        rcases n with _ | _ | n
        · refine ⟨fun _ ↦ ∅, ?_⟩
          intro x hx
          rw [Metric.mem_sphere, dist_zero_right] at hx
          have hx0 : x = 0 := Subsingleton.elim x 0
          rw [hx0, norm_zero] at hx
          exact absurd hx zero_ne_one
        · obtain ⟨va, hva⟩ := hγ_a i
          obtain ⟨vb, hvb⟩ := hγ_b i
          refine ⟨fun m ↦ match m with | 0 => {va, vb} | _ + 1 => ∅, ?_⟩
          intro x hx
          have hmem := (affineToIcc_mem_sphere_iff (hab i) x).mpr hx
          simp only [mem_iUnion, exists_prop]
          rcases hmem with ha_eq | hb_eq
          · refine ⟨0, zero_lt_one, va, by simp, ?_⟩
            rw [hclosed_zero, mem_singleton_iff]
            change γ i (affineToIcc (a i) (b i) x) = v₀ va
            rw [ha_eq, hva]
          · refine ⟨0, zero_lt_one, vb, by simp, ?_⟩
            rw [hclosed_zero, mem_singleton_iff]
            change γ i (affineToIcc (a i) (b i) x) = v₀ vb
            rw [hb_eq, hvb]
        · exact Empty.elim i
      closed' := fun A hAC hA ↦ by
        have hunion : A = (⋃ v : ι₀, A ∩ {v₀ v}) ∪ (⋃ i : ι₁, A ∩ γ i '' Icc (a i) (b i)) := by
          ext y
          simp only [mem_union, mem_iUnion, mem_inter_iff]
          constructor
          · intro hy
            have hyS : y ∈ Set.range v₀ ∪ ⋃ i, γ i '' Icc (a i) (b i) := hS ▸ hAC hy
            rcases hyS with ⟨v, rfl⟩ | ⟨_, ⟨i, rfl⟩, hyi⟩
            · exact Or.inl ⟨v, hy, rfl⟩
            · exact Or.inr ⟨i, hy, hyi⟩
          · rintro (⟨_, hy, _⟩ | ⟨_, hy, _⟩) <;> exact hy
        rw [hunion]
        refine IsClosed.union (isClosed_iUnion_of_finite fun v ↦ ?_)
          (isClosed_iUnion_of_finite fun i ↦ ?_)
        · rw [← hclosed_zero v]
          exact hA 0 v
        · rw [← hclosed_one i]
          exact hA 1 i
      union' := by
        ext y
        rw [hS]
        simp only [mem_iUnion, mem_union, mem_range]
        constructor
        · rintro ⟨n, j, hy⟩
          rcases n with _ | _ | n
          · rw [hclosed_zero, mem_singleton_iff] at hy
            exact Or.inl ⟨j, hy.symm⟩
          · rw [hclosed_one] at hy
            exact Or.inr ⟨j, hy⟩
          · exact Empty.elim j
        · rintro (⟨v, rfl⟩ | ⟨i, hy⟩)
          · refine ⟨0, v, ?_⟩
            rw [hclosed_zero, mem_singleton_iff]
          · refine ⟨1, i, ?_⟩
            rw [hclosed_one]
            exact hy }
  have hfin : RelCWComplex.Finite S :=
    { eventually_isEmpty_cell := Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        dsimp [Topology.CWComplex.cell, Topology.RelCWComplex.cell, h_cw, cellTy]
        infer_instance⟩
      finite_cell := fun n ↦ by
        rcases n with _ | _ | n
        · dsimp [Topology.CWComplex.cell, Topology.RelCWComplex.cell, h_cw, cellTy]
          infer_instance
        · dsimp [Topology.CWComplex.cell, Topology.RelCWComplex.cell, h_cw, cellTy]
          infer_instance
        · dsimp [Topology.CWComplex.cell, Topology.RelCWComplex.cell, h_cw, cellTy]
          infer_instance }
  refine ⟨TauCeti.FiniteCWType.of_cwComplex S, ?_⟩
  rw [TauCeti.eulerChar_cwComplex S,
    TauCeti.cwEulerChar_eq_sum_range S (N := 2) fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      dsimp [Topology.CWComplex.cell, Topology.RelCWComplex.cell, h_cw, cellTy]
      infer_instance,
    Finset.sum_range_succ, Finset.sum_range_one]
  dsimp [Topology.CWComplex.cell, Topology.RelCWComplex.cell, h_cw, cellTy]
  simp only [one_mul, neg_mul, Nat.card_eq_fintype_card]
  ring

end CWDecomposition

/-- The embedded image `ϕ.image ⊆ ℝ^d` of a cellular parametrization `ϕ` has finite CW type. -/
theorem CWParam1D.finiteCWType_image {V Λ : Type} [_root_.Finite V] [_root_.Finite Λ]
    {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞} (ϕ : CWParam1D Z d r) :
    TauCeti.FiniteCWType ↥ϕ.image := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype Λ := Fintype.ofFinite Λ
  exact (finiteCWType_and_eulerChar_of_oneDimDecomp ϕ.image ϕ.vertex ϕ.vertex_inj
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) ϕ.edge
    (fun l ↦ (ϕ.edge_contDiff l).continuousOn)
    (fun l ↦ ⟨Z.src l, (ϕ.edge_zero l).symm⟩)
    (fun l ↦ ⟨Z.dst l, (ϕ.edge_one l).symm⟩)
    ϕ.edge_injOn ϕ.edge_disjoint_vertex ϕ.edge_pairwiseDisjoint rfl).choose

/-- The topological Euler characteristic `TauCeti.eulerChar ↥ϕ.image` equals `Z.eulerChar`. -/
theorem CWParam1D.eulerChar_image {V Λ : Type} [Fintype V] [Fintype Λ]
    {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞} (ϕ : CWParam1D Z d r) :
    @TauCeti.eulerChar ↥ϕ.image _ ϕ.finiteCWType_image = Z.eulerChar :=
  (finiteCWType_and_eulerChar_of_oneDimDecomp ϕ.image ϕ.vertex ϕ.vertex_inj
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) ϕ.edge
    (fun l ↦ (ϕ.edge_contDiff l).continuousOn)
    (fun l ↦ ⟨Z.src l, (ϕ.edge_zero l).symm⟩)
    (fun l ↦ ⟨Z.dst l, (ϕ.edge_one l).symm⟩)
    ϕ.edge_injOn ϕ.edge_disjoint_vertex ϕ.edge_pairwiseDisjoint rfl).choose_spec

/-- Explicit regular-threshold sublevel formula for `ECT_{ϕ.image}(v, t)` (holding for Lebesgue
almost every `t ∈ ℝ`):
`2 * ECT(v, t) = 2 * #{w ∈ V | ⟪ϕ.vertex w, v⟫ ≤ t} + ∑_{l ∈ Λ} (N_l(t) - 1_{src} - 1_{dst})`. -/
theorem CWParam1D.eulerCharacteristicTransform_ae_eq {V Λ : Type} [Fintype V] [Fintype Λ]
    {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞} (hr : 1 ≤ r)
    (ϕ : CWParam1D Z d r) (v : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ t : ℝ,
      (2 : ℝ) * (eulerCharacteristicTransform ϕ.image v t : ℝ) =
        (2 : ℝ) * ((Finset.univ.filter fun w : V ↦ inner ℝ (ϕ.vertex w) v ≤ t).card : ℝ) +
          ∑ l : Λ,
            (((Icc (0 : ℝ) 1 ∩ (fun u ↦ inner ℝ (ϕ.edge l u) v) ⁻¹' {t}).ncard : ℝ) -
              (if inner ℝ (ϕ.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
              (if inner ℝ (ϕ.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)) := by
  classical
  let f (l : Λ) (u : ℝ) : ℝ := inner ℝ (ϕ.edge l u) v
  have hf_c1 : ∀ l, ContDiffOn ℝ 1 (f l) (Icc 0 1) := by
    intro l
    have h1 : ContDiffOn ℝ 1 (fun u ↦ inner ℝ v (ϕ.edge l u)) (Icc 0 1) :=
      ((innerSL ℝ v).contDiff.of_le le_top).comp_contDiffOn ((ϕ.edge_contDiff l).of_le hr)
    simpa only [f, real_inner_comm] using h1
  have hv_null : volume (Set.range fun w : V ↦ inner ℝ (ϕ.vertex w) v) = 0 :=
    (Set.finite_range _).measure_zero volume
  have hae_v : ∀ᵐ t : ℝ, ∀ w : V, inner ℝ (ϕ.vertex w) v ≠ t := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hv_null] with t ht w hw
    exact ht ⟨w, hw⟩
  have hae_e : ∀ᵐ t : ℝ, ∀ l : Λ, IsRegularSublevelVal (f l) 0 1 t :=
    ae_all_iff.mpr fun l ↦ IsRegularSublevelVal.eventually_ae zero_lt_one (hf_c1 l)
  filter_upwards [hae_v, hae_e] with t htv hte
  have hdecomp := fun l ↦ (hte l).exists_disjoint_Icc_decomposition
  choose k l_start r_end hk_bounds hk_disj hk_cov hk_ioo hk_l hk_r hk_cnt using hdecomp
  have hfin_roots : ∀ l : Λ, {u ∈ Icc (0 : ℝ) 1 | f l u = t}.Finite :=
    fun l ↦ (hte l).finite_levelSet
  have : ∀ l : Λ, Fintype {u ∈ Icc (0 : ℝ) 1 | f l u = t} :=
    fun l ↦ (hfin_roots l).fintype
  let ι₀ := {w : V // inner ℝ (ϕ.vertex w) v ≤ t} ⊕
    Σ l : Λ, {u ∈ Icc (0 : ℝ) 1 | f l u = t}
  let ι₁ := Σ l : Λ, Fin (k l)
  let v₀ : ι₀ → EuclideanSpace ℝ (Fin d)
    | Sum.inl w => ϕ.vertex w.1
    | Sum.inr ⟨l, u⟩ => ϕ.edge l u.1
  have hu_ioo : ∀ (l : Λ) (u : {u ∈ Icc (0 : ℝ) 1 | f l u = t}), u.1 ∈ Ioo (0 : ℝ) 1 := by
    intro l u
    refine ⟨lt_of_le_of_ne u.2.1.1 fun h0 ↦ htv (Z.src l) ?_,
      lt_of_le_of_ne u.2.1.2 fun h1 ↦ htv (Z.dst l) ?_⟩
    · have : f l 0 = t := h0 ▸ u.2.2
      simpa [f, ϕ.edge_zero l] using this
    · have : f l 1 = t := h1.symm ▸ u.2.2
      simpa [f, ϕ.edge_one l] using this
  have hv₀_inj : Function.Injective v₀ := by
    rintro (w₁ | ⟨l₁, u₁⟩) (w₂ | ⟨l₂, u₂⟩) heq
    · exact congrArg Sum.inl (Subtype.ext (ϕ.vertex_inj heq))
    · exact absurd ⟨w₁.1, heq⟩ (ϕ.edge_disjoint_vertex l₂ u₂.1 (hu_ioo l₂ u₂))
    · exact absurd ⟨w₂.1, heq.symm⟩ (ϕ.edge_disjoint_vertex l₁ u₁.1 (hu_ioo l₁ u₁))
    · have hl : l₁ = l₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (ϕ.edge_pairwiseDisjoint hne)
          ⟨u₁.1, hu_ioo l₁ u₁, rfl⟩ ⟨u₂.1, hu_ioo l₂ u₂, heq.symm⟩
      subst hl
      have hu : u₁ = u₂ := Subtype.ext (ϕ.edge_injOn l₁ (hu_ioo l₁ u₁) (hu_ioo l₁ u₂) heq)
      rw [hu]
  have hγ_a : ∀ j : ι₁, ϕ.edge j.1 (l_start j.1 j.2) ∈ Set.range v₀ := by
    rintro ⟨l, i⟩
    rcases hk_l l i with ⟨h0, hf0⟩ | ⟨hu, hfu⟩
    · rw [h0, ϕ.edge_zero l]
      refine ⟨Sum.inl ⟨Z.src l, ?_⟩, rfl⟩
      simpa [f, ϕ.edge_zero l] using hf0.le
    · refine ⟨Sum.inr ⟨l, ⟨l_start l i, Ioo_subset_Icc_self hu, hfu⟩⟩, rfl⟩
  have hγ_b : ∀ j : ι₁, ϕ.edge j.1 (r_end j.1 j.2) ∈ Set.range v₀ := by
    rintro ⟨l, i⟩
    rcases hk_r l i with ⟨h1, hf1⟩ | ⟨hu, hfu⟩
    · rw [h1, ϕ.edge_one l]
      refine ⟨Sum.inl ⟨Z.dst l, ?_⟩, rfl⟩
      simpa [f, ϕ.edge_one l] using hf1.le
    · refine ⟨Sum.inr ⟨l, ⟨r_end l i, Ioo_subset_Icc_self hu, hfu⟩⟩, rfl⟩
  have hsub_cov : sublevelSet ϕ.image v t =
      Set.range v₀ ∪ ⋃ j : ι₁, ϕ.edge j.1 '' Icc (l_start j.1 j.2) (r_end j.1 j.2) := by
    ext y
    simp only [sublevelSet, CWParam1D.image, mem_inter_iff, mem_union, mem_ofPred_eq, mem_iUnion,
      mem_image, mem_range]
    constructor
    · rintro ⟨⟨w, rfl⟩ | ⟨l, u, hu_icc, rfl⟩, hyt⟩
      · exact Or.inl ⟨Sum.inl ⟨w, hyt⟩, rfl⟩
      · have hmem : u ∈ ⋃ i : Fin (k l), Icc (l_start l i) (r_end l i) := by
          rw [← hk_cov l]
          exact ⟨hu_icc, hyt⟩
        obtain ⟨i, hui⟩ := mem_iUnion.mp hmem
        exact Or.inr ⟨⟨l, i⟩, u, hui, rfl⟩
    · rintro (⟨w | ⟨l, u⟩, rfl⟩ | ⟨⟨l, i⟩, u, hui, rfl⟩)
      · exact ⟨Or.inl ⟨w.1, rfl⟩, w.2⟩
      · exact ⟨Or.inr ⟨l, u.1, u.2.1, rfl⟩, u.2.2.le⟩
      · have hu_sub : u ∈ {u ∈ Icc (0 : ℝ) 1 | f l u ≤ t} := by
          rw [hk_cov l]
          exact mem_iUnion.mpr ⟨i, hui⟩
        exact ⟨Or.inr ⟨l, u, hu_sub.1, rfl⟩, hu_sub.2⟩
  have hcw := finiteCWType_and_eulerChar_of_oneDimDecomp (sublevelSet ϕ.image v t)
    v₀ hv₀_inj (fun j : ι₁ ↦ l_start j.1 j.2) (fun j : ι₁ ↦ r_end j.1 j.2)
    (fun j : ι₁ ↦ (hk_bounds j.1 j.2).2.1) (fun j : ι₁ ↦ ϕ.edge j.1)
    (fun j : ι₁ ↦ ((ϕ.edge_contDiff j.1).of_le hr).continuousOn.mono
      (Icc_subset_Icc (hk_bounds j.1 j.2).1 (hk_bounds j.1 j.2).2.2))
    hγ_a hγ_b
    (fun j : ι₁ ↦ (ϕ.edge_injOn j.1).mono
      (Ioo_subset_Ioo (hk_bounds j.1 j.2).1 (hk_bounds j.1 j.2).2.2))
    (fun (j : ι₁) u hu ↦ by
      have hu01 : u ∈ Ioo (0 : ℝ) 1 :=
        Ioo_subset_Ioo (hk_bounds j.1 j.2).1 (hk_bounds j.1 j.2).2.2 hu
      rintro (⟨w | ⟨l', u'⟩, heq⟩)
      · exact ϕ.edge_disjoint_vertex j.1 u hu01 ⟨w.1, heq⟩
      · have hl : j.1 = l' := by
          by_contra hne
          exact Set.disjoint_left.mp (ϕ.edge_pairwiseDisjoint hne)
            ⟨u, hu01, rfl⟩ ⟨u'.1, hu_ioo l' u', heq⟩
        have hu_eq : u'.1 = u :=
          ϕ.edge_injOn j.1 (hl ▸ hu_ioo l' u') hu01 (by subst hl; exact heq)
        have hlt := hk_ioo j.1 j.2 u hu
        rw [hl, ← hu_eq] at hlt
        linarith [u'.2.2])
    (fun (j₁ j₂ : ι₁) hne ↦ by
      by_cases hl : j₁.1 = j₂.1
      · obtain ⟨l, i₁⟩ := j₁
        obtain ⟨l', i₂⟩ := j₂
        dsimp only at hl
        subst hl
        have hi : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
        refine Set.disjoint_left.mpr fun y ⟨u₁, hu₁, heq₁⟩ ⟨u₂, hu₂, heq₂⟩ ↦ ?_
        have hu01₁ := Ioo_subset_Ioo (hk_bounds l i₁).1 (hk_bounds l i₁).2.2 hu₁
        have hu01₂ := Ioo_subset_Ioo (hk_bounds l i₂).1 (hk_bounds l i₂).2.2 hu₂
        have hueq : u₁ = u₂ := ϕ.edge_injOn l hu01₁ hu01₂ (heq₁.trans heq₂.symm)
        exact Set.disjoint_left.mp (hk_disj l hi) (Ioo_subset_Icc_self hu₁)
          (hueq ▸ Ioo_subset_Icc_self hu₂)
      · exact (ϕ.edge_pairwiseDisjoint hl).mono
          (image_mono (Ioo_subset_Ioo (hk_bounds j₁.1 j₁.2).1 (hk_bounds j₁.1 j₁.2).2.2))
          (image_mono (Ioo_subset_Ioo (hk_bounds j₂.1 j₂.2).1 (hk_bounds j₂.1 j₂.2).2.2)))
    hsub_cov
  have : TauCeti.FiniteCWType ↥(sublevelSet ϕ.image v t) := hcw.choose
  rw [eulerCharacteristicTransform_eq_eulerChar, hcw.choose_spec]
  have hcard0 : (Fintype.card ι₀ : ℝ) =
      ((Finset.univ.filter fun w : V ↦ inner ℝ (ϕ.vertex w) v ≤ t).card : ℝ) +
        ∑ l : Λ, ((Icc (0 : ℝ) 1 ∩ f l ⁻¹' {t}).ncard : ℝ) := by
    dsimp only [ι₀]
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_subtype, Nat.cast_add, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Nat.card_eq_fintype_card, Set.ncard_def]
    rfl
  have hcard1 : (Fintype.card ι₁ : ℝ) = ∑ l : Λ, (k l : ℝ) := by
    dsimp only [ι₁]
    rw [Fintype.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp
  push_cast
  rw [hcard0, hcard1]
  have hsum : (2 : ℝ) * ∑ l : Λ, ((Icc (0 : ℝ) 1 ∩ f l ⁻¹' {t}).ncard : ℝ) -
      (2 : ℝ) * ∑ l : Λ, (k l : ℝ) =
      ∑ l : Λ, (((Icc (0 : ℝ) 1 ∩ f l ⁻¹' {t}).ncard : ℝ) -
        (if inner ℝ (ϕ.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
        (if inner ℝ (ϕ.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hk_real : (2 : ℝ) * (k l : ℝ) =
        ((Icc (0 : ℝ) 1 ∩ f l ⁻¹' {t}).ncard : ℝ) +
          (if f l 0 ≤ t then (1 : ℝ) else 0) +
          (if f l 1 ≤ t then (1 : ℝ) else 0) := by
      exact_mod_cast hk_cnt l
    have hf0_eq : f l 0 = inner ℝ (ϕ.vertex (Z.src l)) v := by simp [f, ϕ.edge_zero l]
    have hf1_eq : f l 1 = inner ℝ (ϕ.vertex (Z.dst l)) v := by simp [f, ϕ.edge_one l]
    rw [hf0_eq, hf1_eq] at hk_real
    linarith
  linarith

end PaperLib.AlgebraicTopology
