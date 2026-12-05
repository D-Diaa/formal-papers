module

public import PaperLib.Combinatorics.PolygonalComplex.Cover
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Weighted Cochain Norms, Cheeger Constants, and Cosystoles on Polygonal Complexes

Weighted cochain metrics and norms, local-to-global filling bounds, cocycle stability rates,
$0$- and $1$-dimensional Cheeger constants, coboundary expansion constants, $1$-cosystoles,
connected permutation cosystoles, universal $\mathrm{Sym}$-to-$\mathbb{F}_2$ comparisons, and
concrete cohomology/cosystole witnesses on finite `TauCeti.PolygonalComplex`es.

## Main declarations

- Probability distributions & cell symmetries: `FiniteProbDist`, `FiniteProbDist.IsPositive`,
  `FiniteProbDist.uniform`, `FiniteProbDist.equiv`, `FiniteProbDist.prodFin`, `IsRevSymmetric`,
  `guardedInf`.
- Cochain metrics, norms & subspace distances: `cochain0Dist`, `cochain0Norm`, `distToConst0`,
  `cochain1Dist`, `cochain1Norm`, `coboundary1Norm`, `distToCocycle`, `distToCoboundary`,
  `distToCoboundary_eq_sInf_gaugeAct`, `exists_isCocycle1_cochain1Dist_eq_distToCocycle`,
  `exists_isCoboundary1_cochain1Dist_eq_distToCoboundary`, `distToCocycle_eq_zero_iff_isCocycle1`,
  `distToCoboundary_eq_zero_iff_isCoboundary1`.
- Local-to-global filling bounds & cocycle stability rates: `expected_evalPath_le_coboundary1Norm`,
  `distToCoboundary_le_of_tree_faceFilling`, `distToCocycle_le_of_tree_faceFilling`,
  `IsCocycleStabilityRate`.
- Expansion constants & cosystoles: `setProbMass`, `cutBoundaryWeight`, `cheeger0`,
  `cheeger0Uniform`, `cheeger1`, `coboundaryCheeger1`, `cosystole1`,
  `cosystole1_eq_sInf_cochain1Norm`, `permConnectedCosystole1`, `permConnectedCosystole1Sym`,
  `sheetIndicator`, `perm_cochain1Norm_eq_avg_sheetIndicator`,
  `half_mul_le_permConnectedCosystole1_of_cheeger0`,
  `half_mul_le_permConnectedCosystole1Sym_of_cheeger0`.
- Fundamental relations & $\mathrm{Sym}$-to-$\mathbb{F}_2$ comparisons:
  `isCocycleStabilityRate_of_le_cheeger1`, `inv_le_cheeger1_of_isCocycleStabilityRate`,
  `exists_linear_isCocycleStabilityRate_iff_cheeger1_pos`,
  `coboundaryCheeger1_eq_cheeger1_of_forall_isCocycle1_imp_isCoboundary1`,
  `coboundaryCheeger1_eq_cheeger1_of_isSimplyConnected`,
  `cheeger1_zmod2Weight_eq_permDistErrWeight_two`,
  `coboundaryCheeger1_zmod2Weight_eq_permDistErrWeight_two`,
  `iInf_perm_coboundaryCheeger1_le_zmod2Weight`, `iInf_perm_cheeger1_le_zmod2Weight`,
  `cosystole1_zmod2Weight_eq_permDistErrWeight_two`,
  `permConnectedCosystole1_two_eq_cosystole1_zmod2Weight`,
  `permConnectedCosystole1Sym_le_cosystole1_zmod2Weight`.
- Concrete `[Nontrivial]` witnesses: `instFintypeDigonVertex`, `digonComplex_coboundaryCheeger1_eq`,
  `circleComplex_cosystole1_zmod2Weight_pos`, `circleComplex_permConnectedCosystole1_two_pos`.
-/

@[expose] public section

open Finset

universe u v w z

namespace TauCeti.PolygonalComplex

/-! ### 1. Probability Distributions on Finite Cell Types and Guarded Infima -/

/-- A normalized probability distribution on a finite type `X`: nonnegative real weights summing
to `1`. -/
structure FiniteProbDist (X : Type*) [Fintype X] where
  /-- Probability mass at `x : X`. -/
  toFun : X → ℝ
  /-- Nonnegativity of probability masses. -/
  nonneg' : ∀ x : X, 0 ≤ toFun x
  /-- Normalization to total mass `1`. -/
  sum_eq_one' : ∑ x : X, toFun x = 1

namespace FiniteProbDist

section Basic

variable {X : Type*} [Fintype X]

/-- `FunLike` instance for `FiniteProbDist X`. -/
instance instFunLike : FunLike (FiniteProbDist X) X ℝ where
  coe := toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[ext] theorem ext {μ ν : FiniteProbDist X} (h : ∀ x, μ x = ν x) : μ = ν :=
  DFunLike.ext μ ν h

theorem nonneg (μ : FiniteProbDist X) (x : X) : 0 ≤ μ x := μ.nonneg' x

@[simp] theorem sum_eq_one (μ : FiniteProbDist X) : ∑ x : X, μ x = 1 := μ.sum_eq_one'

theorem nonempty_of_dist (μ : FiniteProbDist X) : Nonempty X := by
  by_contra h
  have hempty : (Finset.univ : Finset X) = ∅ := Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
  have h1 := μ.sum_eq_one
  rw [hempty, Finset.sum_empty] at h1
  exact zero_ne_one h1

theorem le_one (μ : FiniteProbDist X) (x : X) : μ x ≤ 1 := by
  rw [← μ.sum_eq_one]
  exact Finset.single_le_sum (fun y _ ↦ μ.nonneg y) (Finset.mem_univ x)

/-- A probability distribution is strictly positive (fully supported) if `0 < μ x` for all `x`. -/
def IsPositive (μ : FiniteProbDist X) : Prop := ∀ x : X, 0 < μ x

theorem isPositive_def (μ : FiniteProbDist X) : μ.IsPositive ↔ ∀ x : X, 0 < μ x := Iff.rfl

/-- Uniform probability distribution on a nonempty finite type `Y`. -/
noncomputable def uniform (Y : Type*) [Fintype Y] [Nonempty Y] : FiniteProbDist Y where
  toFun _ := (Fintype.card Y : ℝ)⁻¹
  nonneg' _ := by positivity
  sum_eq_one' := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne'

theorem uniform_def (Y : Type*) [Fintype Y] [Nonempty Y] (y : Y) :
    uniform Y y = (Fintype.card Y : ℝ)⁻¹ := rfl

@[simp] theorem uniform_apply [Nonempty X] (x : X) : uniform X x = (Fintype.card X : ℝ)⁻¹ := rfl

theorem isPositive_uniform [Nonempty X] : (uniform X).IsPositive := fun _ ↦
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- Pushforward of a `FiniteProbDist` along a bijection `e : X ≃ Y`. -/
noncomputable def equiv {Y : Type*} [Fintype Y] (e : X ≃ Y) (μ : FiniteProbDist X) :
    FiniteProbDist Y where
  toFun y := μ (e.symm y)
  nonneg' y := μ.nonneg (e.symm y)
  sum_eq_one' := (Equiv.sum_comp e.symm (fun x ↦ μ x)).trans μ.sum_eq_one

@[simp] theorem equiv_apply {Y : Type*} [Fintype Y] (e : X ≃ Y) (μ : FiniteProbDist X) (y : Y) :
    μ.equiv e y = μ (e.symm y) := rfl

theorem isPositive_equiv {Y : Type*} [Fintype Y] (e : X ≃ Y) {μ : FiniteProbDist X}
    (hμ : μ.IsPositive) : (μ.equiv e).IsPositive := fun y ↦ hμ (e.symm y)

/-- Uniform lift of `μ : FiniteProbDist X` to `X × Fin n` (`[NeZero n]`): assigns mass `μ x / n` to
each `(x, i)`. -/
noncomputable def prodFin (n : ℕ) [NeZero n] (μ : FiniteProbDist X) :
    FiniteProbDist (X × Fin n) where
  toFun xi := μ xi.1 / n
  nonneg' xi := div_nonneg (μ.nonneg xi.1) (Nat.cast_nonneg n)
  sum_eq_one' := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn, μ.sum_eq_one]

@[simp] theorem prodFin_apply (n : ℕ) [NeZero n] (μ : FiniteProbDist X) (x : X) (i : Fin n) :
    μ.prodFin n (x, i) = μ x / n := rfl

end Basic

end FiniteProbDist

/-- Reversal symmetry of a dart probability distribution `μ₁` on `C.graph.E`:
`μ₁ (C.graph.rev e) = μ₁ e` for all `e`. -/
def IsRevSymmetric {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    (μ₁ : FiniteProbDist C.graph.E) : Prop := ∀ e : C.graph.E, μ₁ (C.graph.rev e) = μ₁ e

theorem isRevSymmetric_def {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    (μ₁ : FiniteProbDist C.graph.E) :
    IsRevSymmetric μ₁ ↔ ∀ e : C.graph.E, μ₁ (C.graph.rev e) = μ₁ e := Iff.rfl

theorem isRevSymmetric_uniform (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    [Nonempty C.graph.E] : IsRevSymmetric (FiniteProbDist.uniform C.graph.E) := fun _ ↦ rfl

/-- Guarded real infimum `if S.Nonempty then sInf S else 0`, ensuring totalized `sInf ∅` is never
exposed unguarded. -/
noncomputable def guardedInf (S : Set ℝ) : ℝ := by classical exact if S.Nonempty then sInf S else 0

theorem guardedInf_nonneg {S : Set ℝ} (h0 : ∀ r ∈ S, 0 ≤ r) : 0 ≤ guardedInf S := by
  classical unfold guardedInf; split_ifs with hne; exacts [le_csInf hne h0, le_rfl]

theorem guardedInf_eq_sInf {S : Set ℝ} (hne : S.Nonempty) : guardedInf S = sInf S := by
  classical unfold guardedInf; simp [hne]

theorem guardedInf_eq_zero {S : Set ℝ} (he : ¬ S.Nonempty) : guardedInf S = 0 := by
  classical unfold guardedInf; simp [he]

theorem guardedInf_le {S : Set ℝ} (hbdd : BddBelow S) {r : ℝ} (hr : r ∈ S) :
    guardedInf S ≤ r := (guardedInf_eq_sInf ⟨r, hr⟩).trans_le (csInf_le hbdd hr)

theorem le_guardedInf {S : Set ℝ} (hne : S.Nonempty) {c : ℝ}
    (hc : ∀ r ∈ S, c ≤ r) : c ≤ guardedInf S :=
  (le_csInf hne hc).trans_eq (guardedInf_eq_sInf hne).symm

/-! ### 2. Weighted Cochain Metrics, Norms, and Subspace Distances -/

section CochainNorms

variable {C : PolygonalComplex.{u, v, w}} {G : Type z} [Group G]

/-- Expected $0$-cochain distance `𝔼_{x ∼ μ₀}[w (β₁ x * (β₂ x)⁻¹)]`. -/
noncomputable def cochain0Dist [Fintype C.graph.V] (w : BiInvariantWeight G)
    (μ₀ : FiniteProbDist C.graph.V) (β₁ β₂ : Cochain0 C G) : ℝ :=
  ∑ x : C.graph.V, μ₀ x * w (β₁ x * (β₂ x)⁻¹)

theorem cochain0Dist_def [Fintype C.graph.V] (w : BiInvariantWeight G)
    (μ₀ : FiniteProbDist C.graph.V) (β₁ β₂ : Cochain0 C G) :
    cochain0Dist w μ₀ β₁ β₂ = ∑ x : C.graph.V, μ₀ x * w (β₁ x * (β₂ x)⁻¹) := rfl

/-- Expected $0$-cochain norm `𝔼_{x ∼ μ₀}[w (β x)]`. -/
noncomputable def cochain0Norm [Fintype C.graph.V] (w : BiInvariantWeight G)
    (μ₀ : FiniteProbDist C.graph.V) (β : Cochain0 C G) : ℝ :=
  ∑ x : C.graph.V, μ₀ x * w (β x)

theorem cochain0Norm_def [Fintype C.graph.V] (w : BiInvariantWeight G)
    (μ₀ : FiniteProbDist C.graph.V) (β : Cochain0 C G) :
    cochain0Norm w μ₀ β = ∑ x : C.graph.V, μ₀ x * w (β x) := rfl

@[simp] theorem cochain0Dist_one_right [Fintype C.graph.V] (w : BiInvariantWeight G)
    (μ₀ : FiniteProbDist C.graph.V) (β : Cochain0 C G) :
    cochain0Dist w μ₀ β 1 = cochain0Norm w μ₀ β := by simp [cochain0Dist_def, cochain0Norm_def]

@[simp] theorem cochain0Norm_one [Fintype C.graph.V] (w : BiInvariantWeight G)
    (μ₀ : FiniteProbDist C.graph.V) : cochain0Norm w μ₀ (1 : Cochain0 C G) = 0 := by
  simp [cochain0Norm_def]

theorem cochain0Dist_nonneg [Fintype C.graph.V] (w : BiInvariantWeight G)
    (μ₀ : FiniteProbDist C.graph.V) (β₁ β₂ : Cochain0 C G) : 0 ≤ cochain0Dist w μ₀ β₁ β₂ :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (μ₀.nonneg x) (w.nonneg _)

theorem cochain0Norm_nonneg [Fintype C.graph.V] (w : BiInvariantWeight G)
    (μ₀ : FiniteProbDist C.graph.V) (β : Cochain0 C G) : 0 ≤ cochain0Norm w μ₀ β :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (μ₀.nonneg x) (w.nonneg _)

/-- Distance of a $0$-cochain `β` from constant $0$-cochains (`Z⁰(C, G)` when `C` is connected). -/
noncomputable def distToConst0 [Fintype C.graph.V] (w : BiInvariantWeight G)
    (μ₀ : FiniteProbDist C.graph.V) (β : Cochain0 C G) : ℝ :=
  sInf (Set.range fun g : G ↦ cochain0Dist w μ₀ β (fun _ ↦ g))

theorem distToConst0_def [Fintype C.graph.V] (w : BiInvariantWeight G)
    (μ₀ : FiniteProbDist C.graph.V) (β : Cochain0 C G) :
    distToConst0 w μ₀ β = sInf (Set.range fun g : G ↦ cochain0Dist w μ₀ β (fun _ ↦ g)) := rfl

theorem distToConst0_nonneg [Fintype C.graph.V] (w : BiInvariantWeight G)
    (μ₀ : FiniteProbDist C.graph.V) (β : Cochain0 C G) : 0 ≤ distToConst0 w μ₀ β :=
  Real.sInf_nonneg (by rintro _ ⟨g, rfl⟩; exact cochain0Dist_nonneg w μ₀ β _)

/-- Expected $1$-cochain distance `𝔼_{e ∼ μ₁}[w (α₁ e * (α₂ e)⁻¹)]`. -/
noncomputable def cochain1Dist [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α₁ α₂ : Cochain1 C G) : ℝ :=
  ∑ e : C.graph.E, μ₁ e * w (α₁ e * (α₂ e)⁻¹)

theorem cochain1Dist_def [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α₁ α₂ : Cochain1 C G) :
    cochain1Dist w μ₁ α₁ α₂ = ∑ e : C.graph.E, μ₁ e * w (α₁ e * (α₂ e)⁻¹) := rfl

/-- Expected $1$-cochain norm `‖α‖_{μ₁} = 𝔼_{e ∼ μ₁}[w (α e)]`. -/
noncomputable def cochain1Norm [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) : ℝ := ∑ e : C.graph.E, μ₁ e * w (α e)

theorem cochain1Norm_def [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    cochain1Norm w μ₁ α = ∑ e : C.graph.E, μ₁ e * w (α e) := rfl

@[simp] theorem cochain1Dist_self [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    cochain1Dist w μ₁ α α = 0 := by simp [cochain1Dist_def]

@[simp] theorem cochain1Dist_one_right [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    cochain1Dist w μ₁ α 1 = cochain1Norm w μ₁ α := by simp [cochain1Dist_def, cochain1Norm_def]

@[simp] theorem cochain1Norm_one [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) : cochain1Norm w μ₁ (1 : Cochain1 C G) = 0 := by
  simp [cochain1Norm_def]

theorem cochain1Dist_comm [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α₁ α₂ : Cochain1 C G) :
    cochain1Dist w μ₁ α₁ α₂ = cochain1Dist w μ₁ α₂ α₁ :=
  Finset.sum_congr rfl fun e _ ↦ congrArg (μ₁ e * ·)
    (by simpa [mul_inv_rev] using (w.map_inv (α₁ e * (α₂ e)⁻¹)).symm)

theorem cochain1Dist_nonneg [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α₁ α₂ : Cochain1 C G) : 0 ≤ cochain1Dist w μ₁ α₁ α₂ :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (μ₁.nonneg e) (w.nonneg _)

theorem cochain1Norm_nonneg [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) : 0 ≤ cochain1Norm w μ₁ α :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (μ₁.nonneg e) (w.nonneg _)

theorem cochain1Dist_triangle [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α₁ α₂ α₃ : Cochain1 C G) :
    cochain1Dist w μ₁ α₁ α₃ ≤ cochain1Dist w μ₁ α₁ α₂ + cochain1Dist w μ₁ α₂ α₃ := by
  rw [cochain1Dist_def, cochain1Dist_def, cochain1Dist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (w.map_mul_inv_le_add (α₁ e) (α₂ e) (α₃ e)) (μ₁.nonneg e)

/-- Gauge invariance of `cochain1Dist`: acting simultaneously by `β` on both $1$-cochains preserves
their distance. -/
@[simp] theorem cochain1Dist_gaugeAct [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (β : C.graph.V → G) (α₁ α₂ : Cochain1 C G) :
    cochain1Dist w μ₁ (Cochain1.gaugeAct β α₁) (Cochain1.gaugeAct β α₂) =
      cochain1Dist w μ₁ α₁ α₂ :=
  Finset.sum_congr rfl fun e _ ↦ congrArg (μ₁ e * ·) (by
    rw [show Cochain1.gaugeAct β α₁ e * (Cochain1.gaugeAct β α₂ e)⁻¹ =
      β (C.graph.src e) * (α₁ e * (α₂ e)⁻¹) * (β (C.graph.src e))⁻¹ by
      simp only [Cochain1.gaugeAct_apply]; group, w.map_conj])

/-- Distance from `α` to `coboundary0 β⁻¹` equals the norm of `gaugeAct β α`. -/
theorem cochain1Dist_coboundary0_inv [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) (β : C.graph.V → G) :
    cochain1Dist w μ₁ α (coboundary0 β⁻¹) = cochain1Norm w μ₁ (Cochain1.gaugeAct β α) := by
  rw [← cochain1Dist_gaugeAct w μ₁ β α (coboundary0 β⁻¹), coboundary0_eq_gaugeAct_one,
    ← Cochain1.gaugeAct_mul, mul_inv_cancel, Cochain1.gaugeAct_one_left, cochain1Dist_one_right]

theorem cochain1Norm_eq_zero_iff [Fintype C.graph.E] (w : BiInvariantWeight G)
    (hw : w.IsFaithful) {μ₁ : FiniteProbDist C.graph.E} (hμ₁ : μ₁.IsPositive)
    (α : Cochain1 C G) : cochain1Norm w μ₁ α = 0 ↔ α = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ cochain1Norm_one w μ₁⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ ↦ mul_nonneg (μ₁.nonneg e) (w.nonneg (α e)))).mp h0
  ext e; exact hw (α e) ((mul_eq_zero.mp (hall e (Finset.mem_univ e))).resolve_left (hμ₁ e).ne')

theorem cochain1Dist_eq_zero_iff [Fintype C.graph.E] (w : BiInvariantWeight G)
    (hw : w.IsFaithful) {μ₁ : FiniteProbDist C.graph.E} (hμ₁ : μ₁.IsPositive)
    (α₁ α₂ : Cochain1 C G) : cochain1Dist w μ₁ α₁ α₂ = 0 ↔ α₁ = α₂ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ cochain1Dist_self w μ₁ α₁⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ ↦ mul_nonneg (μ₁.nonneg e) (w.nonneg _))).mp h0
  ext e; exact mul_inv_eq_one.mp
    (hw _ ((mul_eq_zero.mp (hall e (Finset.mem_univ e))).resolve_left (hμ₁ e).ne'))

/-- Expected $2$-cochain / coboundary defect norm `‖δα‖_{μ₂} = 𝔼_{f ∼ μ₂}[w (coboundary1 α f)]`. -/
noncomputable def coboundary1Norm [Fintype C.Face] (w : BiInvariantWeight G)
    (μ₂ : FiniteProbDist C.Face) (α : Cochain1 C G) : ℝ := ∑ f : C.Face, μ₂ f * w (coboundary1 α f)

theorem coboundary1Norm_def [Fintype C.Face] (w : BiInvariantWeight G)
    (μ₂ : FiniteProbDist C.Face) (α : Cochain1 C G) :
    coboundary1Norm w μ₂ α = ∑ f : C.Face, μ₂ f * w (coboundary1 α f) := rfl

theorem coboundary1Norm_nonneg [Fintype C.Face] (w : BiInvariantWeight G)
    (μ₂ : FiniteProbDist C.Face) (α : Cochain1 C G) : 0 ≤ coboundary1Norm w μ₂ α :=
  Finset.sum_nonneg fun f _ ↦ mul_nonneg (μ₂.nonneg f) (w.nonneg _)

@[simp] theorem coboundary1Norm_one [Fintype C.Face] (w : BiInvariantWeight G)
    (μ₂ : FiniteProbDist C.Face) : coboundary1Norm w μ₂ (1 : Cochain1 C G) = 0 := by
  simp [coboundary1Norm_def]

/-- Gauge invariance of `coboundary1Norm`: `‖δ(β · α)‖_{μ₂} = ‖δα‖_{μ₂}`. -/
@[simp] theorem coboundary1Norm_gaugeAct [Fintype C.Face] (w : BiInvariantWeight G)
    (μ₂ : FiniteProbDist C.Face) (β : C.graph.V → G) (α : Cochain1 C G) :
    coboundary1Norm w μ₂ (Cochain1.gaugeAct β α) = coboundary1Norm w μ₂ α := by
  simp [coboundary1Norm_def]

@[simp] theorem coboundary1Norm_coboundary0 [Fintype C.Face] (w : BiInvariantWeight G)
    (μ₂ : FiniteProbDist C.Face) (β : C.graph.V → G) :
    coboundary1Norm w μ₂ (coboundary0 β) = 0 := by simp [coboundary1Norm_def]

theorem coboundary1Norm_eq_zero_of_isCocycle1 [Fintype C.Face] (w : BiInvariantWeight G)
    (μ₂ : FiniteProbDist C.Face) {α : Cochain1 C G} (hα : IsCocycle1 α) :
    coboundary1Norm w μ₂ α = 0 :=
  Finset.sum_eq_zero fun f _ ↦ by rw [hα f, w.map_one, mul_zero]

theorem coboundary1Norm_eq_zero_iff_isCocycle1 [Fintype C.Face] (w : BiInvariantWeight G)
    (hw : w.IsFaithful) {μ₂ : FiniteProbDist C.Face} (hμ₂ : μ₂.IsPositive)
    (α : Cochain1 C G) : coboundary1Norm w μ₂ α = 0 ↔ IsCocycle1 α := by
  refine ⟨fun h0 f ↦ ?_, coboundary1Norm_eq_zero_of_isCocycle1 w μ₂⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun g _ ↦ mul_nonneg (μ₂.nonneg g) (w.nonneg _))).mp h0
  exact hw _ ((mul_eq_zero.mp (hall f (Finset.mem_univ f))).resolve_left (hμ₂ f).ne')

/-- Distance of `α` from the set of $1$-cocycles `Z¹(C, G)`. -/
noncomputable def distToCocycle [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) : ℝ :=
  sInf {r : ℝ | ∃ ω : Cochain1 C G, IsCocycle1 ω ∧ r = cochain1Dist w μ₁ α ω}

theorem distToCocycle_def [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    distToCocycle w μ₁ α =
      sInf {r : ℝ | ∃ ω : Cochain1 C G, IsCocycle1 ω ∧ r = cochain1Dist w μ₁ α ω} := rfl

/-- Distance of `α` from the set of $1$-coboundaries `B¹(C, G)`. -/
noncomputable def distToCoboundary [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) : ℝ :=
  sInf {r : ℝ | ∃ ω : Cochain1 C G, IsCoboundary1 ω ∧ r = cochain1Dist w μ₁ α ω}

theorem distToCoboundary_def [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    distToCoboundary w μ₁ α =
      sInf {r : ℝ | ∃ ω : Cochain1 C G, IsCoboundary1 ω ∧ r = cochain1Dist w μ₁ α ω} := rfl

private theorem distToCocycle_set_nonempty [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    {r : ℝ | ∃ ω : Cochain1 C G, IsCocycle1 ω ∧ r = cochain1Dist w μ₁ α ω}.Nonempty :=
  ⟨cochain1Norm w μ₁ α, 1, isCocycle1_one, (cochain1Dist_one_right w μ₁ α).symm⟩

private theorem distToCocycle_set_bddBelow [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    BddBelow {r : ℝ | ∃ ω : Cochain1 C G, IsCocycle1 ω ∧ r = cochain1Dist w μ₁ α ω} :=
  ⟨0, by rintro _ ⟨ω, _, rfl⟩; exact cochain1Dist_nonneg w μ₁ α ω⟩

private theorem distToCoboundary_set_nonempty [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    {r : ℝ | ∃ ω : Cochain1 C G, IsCoboundary1 ω ∧ r = cochain1Dist w μ₁ α ω}.Nonempty :=
  ⟨cochain1Norm w μ₁ α, 1, isCoboundary1_one, (cochain1Dist_one_right w μ₁ α).symm⟩

private theorem distToCoboundary_set_bddBelow [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    BddBelow {r : ℝ | ∃ ω : Cochain1 C G, IsCoboundary1 ω ∧ r = cochain1Dist w μ₁ α ω} :=
  ⟨0, by rintro _ ⟨ω, _, rfl⟩; exact cochain1Dist_nonneg w μ₁ α ω⟩

theorem distToCocycle_nonneg [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) : 0 ≤ distToCocycle w μ₁ α :=
  le_csInf (distToCocycle_set_nonempty w μ₁ α) fun _ ⟨ω, _, h⟩ ↦ h ▸ cochain1Dist_nonneg w μ₁ α ω

theorem distToCoboundary_nonneg [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) : 0 ≤ distToCoboundary w μ₁ α :=
  le_csInf (distToCoboundary_set_nonempty w μ₁ α) fun _ ⟨ω, _, h⟩ ↦
    h ▸ cochain1Dist_nonneg w μ₁ α ω

theorem distToCocycle_le_of_isCocycle1 [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) {ω : Cochain1 C G} (hω : IsCocycle1 ω) :
    distToCocycle w μ₁ α ≤ cochain1Dist w μ₁ α ω :=
  csInf_le (distToCocycle_set_bddBelow w μ₁ α) ⟨ω, hω, rfl⟩

theorem distToCoboundary_le_of_isCoboundary1 [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) {ω : Cochain1 C G} (hω : IsCoboundary1 ω) :
    distToCoboundary w μ₁ α ≤ cochain1Dist w μ₁ α ω :=
  csInf_le (distToCoboundary_set_bddBelow w μ₁ α) ⟨ω, hω, rfl⟩

theorem distToCoboundary_le_cochain1Norm [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    distToCoboundary w μ₁ α ≤ cochain1Norm w μ₁ α := by
  simpa using distToCoboundary_le_of_isCoboundary1 w μ₁ α isCoboundary1_one

theorem distToCocycle_le_distToCoboundary [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    distToCocycle w μ₁ α ≤ distToCoboundary w μ₁ α :=
  csInf_le_csInf (distToCocycle_set_bddBelow w μ₁ α) (distToCoboundary_set_nonempty w μ₁ α)
    fun _ ⟨ω, hω, hr⟩ ↦ ⟨ω, hω.isCocycle1, hr⟩

theorem distToCocycle_eq_zero_of_isCocycle1 [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) {α : Cochain1 C G} (hα : IsCocycle1 α) :
    distToCocycle w μ₁ α = 0 :=
  le_antisymm (by simpa using distToCocycle_le_of_isCocycle1 w μ₁ α hα)
    (distToCocycle_nonneg w μ₁ α)

theorem distToCoboundary_eq_zero_of_isCoboundary1 [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) {α : Cochain1 C G} (hα : IsCoboundary1 α) :
    distToCoboundary w μ₁ α = 0 :=
  le_antisymm (by simpa using distToCoboundary_le_of_isCoboundary1 w μ₁ α hα)
    (distToCoboundary_nonneg w μ₁ α)

/-- Gauge-orbit formula for `distToCoboundary`: `d(α, B¹(C, G)) = inf_{β : V → G} ‖β · α‖_{μ₁}`. -/
theorem distToCoboundary_eq_sInf_gaugeAct [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    distToCoboundary w μ₁ α =
      sInf (Set.range fun β : C.graph.V → G ↦ cochain1Norm w μ₁ (Cochain1.gaugeAct β α)) := by
  refine congrArg sInf (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨ω, ⟨β, rfl⟩, rfl⟩
    exact ⟨β⁻¹, by simpa using (cochain1Dist_coboundary0_inv w μ₁ α β⁻¹).symm⟩
  · rintro ⟨β, rfl⟩
    exact ⟨coboundary0 β⁻¹, isCoboundary1_coboundary0 β⁻¹,
      (cochain1Dist_coboundary0_inv w μ₁ α β).symm⟩

theorem distToCoboundary_le_gaugeAct [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) (β : C.graph.V → G) :
    distToCoboundary w μ₁ α ≤ cochain1Norm w μ₁ (Cochain1.gaugeAct β α) := by
  rw [distToCoboundary_eq_sInf_gaugeAct]
  exact csInf_le ⟨0, by rintro _ ⟨γ, rfl⟩; exact cochain1Norm_nonneg w μ₁ _⟩ ⟨β, rfl⟩

@[simp] theorem distToCocycle_gaugeAct [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (β : C.graph.V → G) (α : Cochain1 C G) :
    distToCocycle w μ₁ (Cochain1.gaugeAct β α) = distToCocycle w μ₁ α := by
  refine congrArg sInf (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨Cochain1.gaugeAct β⁻¹ ω, hω.gaugeAct β⁻¹, ?_⟩
    rw [← cochain1Dist_gaugeAct w μ₁ β α (Cochain1.gaugeAct β⁻¹ ω), ← Cochain1.gaugeAct_mul,
      mul_inv_cancel, Cochain1.gaugeAct_one_left]
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨Cochain1.gaugeAct β ω, hω.gaugeAct β, (cochain1Dist_gaugeAct w μ₁ β α ω).symm⟩

@[simp] theorem distToCoboundary_gaugeAct [Fintype C.graph.E] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (β : C.graph.V → G) (α : Cochain1 C G) :
    distToCoboundary w μ₁ (Cochain1.gaugeAct β α) = distToCoboundary w μ₁ α := by
  rw [distToCoboundary_eq_sInf_gaugeAct, distToCoboundary_eq_sInf_gaugeAct]
  refine congrArg sInf (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨γ, rfl⟩
    exact ⟨γ * β, by change cochain1Norm w μ₁ (Cochain1.gaugeAct (γ * β) α) = _;
                     rw [Cochain1.gaugeAct_mul]⟩
  · rintro ⟨γ, rfl⟩
    refine ⟨γ * β⁻¹, ?_⟩
    change cochain1Norm w μ₁ (Cochain1.gaugeAct (γ * β⁻¹) (Cochain1.gaugeAct β α)) = _
    rw [← Cochain1.gaugeAct_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- Attainment of `distToCocycle` when the coefficient group `G` is finite. -/
theorem exists_isCocycle1_cochain1Dist_eq_distToCocycle [Fintype C.graph.E] [Finite G]
    (w : BiInvariantWeight G) (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    ∃ ω : Cochain1 C G, IsCocycle1 ω ∧ cochain1Dist w μ₁ α ω = distToCocycle w μ₁ α := by
  have : Finite (Cochain1 C G) :=
    Finite.of_injective (DFunLike.coe : Cochain1 C G → _) DFunLike.coe_injective
  have hfin : {r : ℝ | ∃ ω : Cochain1 C G, IsCocycle1 ω ∧ r = cochain1Dist w μ₁ α ω}.Finite :=
    (Set.finite_univ.image fun ω : Cochain1 C G ↦ cochain1Dist w μ₁ α ω).subset
      fun _ ⟨ω, _, hr⟩ ↦ ⟨ω, trivial, hr.symm⟩
  obtain ⟨ω, hω, hEq⟩ := (distToCocycle_set_nonempty w μ₁ α).csInf_mem hfin
  exact ⟨ω, hω, hEq.symm⟩

/-- Attainment of `distToCoboundary` when the coefficient group `G` is finite. -/
theorem exists_isCoboundary1_cochain1Dist_eq_distToCoboundary [Fintype C.graph.E] [Finite G]
    (w : BiInvariantWeight G) (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    ∃ ω : Cochain1 C G, IsCoboundary1 ω ∧ cochain1Dist w μ₁ α ω = distToCoboundary w μ₁ α := by
  have : Finite (Cochain1 C G) :=
    Finite.of_injective (DFunLike.coe : Cochain1 C G → _) DFunLike.coe_injective
  have hfin : {r : ℝ | ∃ ω : Cochain1 C G, IsCoboundary1 ω ∧ r = cochain1Dist w μ₁ α ω}.Finite :=
    (Set.finite_univ.image fun ω : Cochain1 C G ↦ cochain1Dist w μ₁ α ω).subset
      fun _ ⟨ω, _, hr⟩ ↦ ⟨ω, trivial, hr.symm⟩
  obtain ⟨ω, hω, hEq⟩ := (distToCoboundary_set_nonempty w μ₁ α).csInf_mem hfin
  exact ⟨ω, hω, hEq.symm⟩

theorem distToCocycle_eq_zero_iff_isCocycle1 [Fintype C.graph.E] [Finite G]
    (w : BiInvariantWeight G) (hw : w.IsFaithful) {μ₁ : FiniteProbDist C.graph.E}
    (hμ₁ : μ₁.IsPositive) (α : Cochain1 C G) : distToCocycle w μ₁ α = 0 ↔ IsCocycle1 α := by
  refine ⟨fun h0 ↦ ?_, distToCocycle_eq_zero_of_isCocycle1 w μ₁⟩
  obtain ⟨ω, hω, hEq⟩ := exists_isCocycle1_cochain1Dist_eq_distToCocycle w μ₁ α
  exact ((cochain1Dist_eq_zero_iff w hw hμ₁ α ω).mp (hEq.trans h0)) ▸ hω

theorem distToCoboundary_eq_zero_iff_isCoboundary1 [Fintype C.graph.E] [Finite G]
    (w : BiInvariantWeight G) (hw : w.IsFaithful) {μ₁ : FiniteProbDist C.graph.E}
    (hμ₁ : μ₁.IsPositive) (α : Cochain1 C G) : distToCoboundary w μ₁ α = 0 ↔ IsCoboundary1 α := by
  refine ⟨fun h0 ↦ ?_, distToCoboundary_eq_zero_of_isCoboundary1 w μ₁⟩
  obtain ⟨ω, hω, hEq⟩ := exists_isCoboundary1_cochain1Dist_eq_distToCoboundary w μ₁ α
  exact ((cochain1Dist_eq_zero_iff w hw hμ₁ α ω).mp (hEq.trans h0)) ▸ hω

end CochainNorms

/-! ### 3. Local-to-Global Filling Bounds (Chapman–Lubotzky Lemma 3.1 / Claim 3.4) -/

section LocalToGlobalFilling

variable {C : PolygonalComplex.{u, v, w}} {G : Type z} [Group G]

private theorem list_sum_map_eq_sum_count {X : Type*} [Fintype X] [DecidableEq X]
    (L : List X) (g : X → ℝ) :
    (L.map g).sum = ∑ x : X, (L.count x : ℝ) * g x := by
  induction L with
  | nil => simp
  | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have h1 : ∀ x : X, ((a :: L).count x : ℝ) * g x =
          (if x = a then g a else 0) + (L.count x : ℝ) * g x := fun x ↦ by
        by_cases hxa : x = a
        · subst hxa; simp [List.count_cons_self, add_mul, add_comm]
        · rw [List.count_cons_of_ne (Ne.symm hxa)]; simp [hxa]
      simp_rw [h1, Finset.sum_add_distrib]; simp

/-- Expected closed-path filling bound: if a finite probability family `(ν, p_i)` of closed paths
admits `FaceFilling`s `L i` whose expected face multiplicity is at most `K * μ₂ f` for every face
`f`, then the expected loop defect is at most `K * coboundary1Norm w μ₂ α`. -/
theorem expected_evalPath_le_coboundary1Norm [Fintype C.Face]
    {ι : Type*} [Fintype ι] (w : BiInvariantWeight G) (μ₂ : FiniteProbDist C.Face)
    (ν : FiniteProbDist ι) (v : ι → C.graph.V)
    (p : ∀ i : ι, C.graph.Path (v i) (v i)) (L : ι → List C.Face)
    (hFill : ∀ i : ι, FaceFilling C (p i) (L i)) {K : ℝ}
    (hMult : ∀ f : C.Face,
      (by classical exact ∑ i : ι, ν i * ((L i).count f : ℝ)) ≤ K * μ₂ f)
    (α : Cochain1 C G) :
    ∑ i : ι, ν i * w (evalPath α (p i)) ≤ K * coboundary1Norm w μ₂ α := by
  classical
  calc ∑ i : ι, ν i * w (evalPath α (p i))
      ≤ ∑ i : ι, ν i * ((L i).map fun f ↦ w (coboundary1 α f)).sum :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (w.evalPath_le_sum_coboundary1 α (hFill i)) (ν.nonneg i)
    _ = ∑ i : ι, ∑ f : C.Face, ν i * ((L i).count f : ℝ) * w (coboundary1 α f) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [list_sum_map_eq_sum_count (L i), Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ ↦ by ring
    _ = ∑ f : C.Face, (∑ i : ι, ν i * ((L i).count f : ℝ)) * w (coboundary1 α f) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ f : C.Face, (K * μ₂ f) * w (coboundary1 α f) :=
        Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_right (hMult f) (w.nonneg _)
    _ = K * coboundary1Norm w μ₂ α := by
        rw [coboundary1Norm_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ ↦ by ring

/-- Local-to-global spanning-tree coboundary filling bound: given a random family `(ν, v₀ i, T i)`
of basepoints and spanning trees together with `FaceFilling`s `L i e` of the fundamental
`T i`-loops whose `(ν, μ₁)`-expected multiplicity on each face `f` is bounded by `K * μ₂ f`, every
$1$-cochain `α` satisfies `distToCoboundary w μ₁ α ≤ K * coboundary1Norm w μ₂ α`. -/
theorem distToCoboundary_le_of_tree_faceFilling [Fintype C.graph.E] [Fintype C.Face]
    {ι : Type*} [Fintype ι] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face)
    (ν : FiniteProbDist ι) (v₀ : ι → C.graph.V) (T : ι → C.graph.SpanningTree)
    (L : ι → C.graph.E → List C.Face)
    (hFill : ∀ (i : ι) (e : C.graph.E), FaceFilling C
      ((((T i).path (v₀ i) (C.graph.src e)).cons (C.graph.dart e)).comp
        ((T i).path (v₀ i) (C.graph.tgt e)).reverse) (L i e))
    {K : ℝ}
    (hMult : ∀ f : C.Face,
      (by classical exact ∑ i : ι, ∑ e : C.graph.E, ν i * μ₁ e * ((L i e).count f : ℝ)) ≤
        K * μ₂ f)
    (α : Cochain1 C G) :
    distToCoboundary w μ₁ α ≤ K * coboundary1Norm w μ₂ α := by
  classical
  have havg : distToCoboundary w μ₁ α ≤
      ∑ i : ι, ν i * cochain1Norm w μ₁ (Cochain1.gaugeAct (treeGauge (T i) (v₀ i) α) α) := by
    calc distToCoboundary w μ₁ α
        = (∑ i : ι, ν i) * distToCoboundary w μ₁ α := by rw [ν.sum_eq_one, one_mul]
      _ = ∑ i : ι, ν i * distToCoboundary w μ₁ α := Finset.sum_mul _ _ _
      _ ≤ ∑ i : ι, ν i * cochain1Norm w μ₁ (Cochain1.gaugeAct (treeGauge (T i) (v₀ i) α) α) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (distToCoboundary_le_gaugeAct w μ₁ α _) (ν.nonneg i)
  refine havg.trans ?_
  have hloop : ∀ (i : ι) (e : C.graph.E),
      Cochain1.gaugeAct (treeGauge (T i) (v₀ i) α) α e =
        evalPath α ((((T i).path (v₀ i) (C.graph.src e)).cons (C.graph.dart e)).comp
          ((T i).path (v₀ i) (C.graph.tgt e)).reverse) := fun i e ↦ by
    rw [evalPath_comp, evalPath_cons, evalPath_reverse, SerreGraph.dart_val,
      Cochain1.gaugeAct_apply, treeGauge_apply, treeGauge_apply]
  let νE : FiniteProbDist (ι × C.graph.E) :=
    { toFun ie := ν ie.1 * μ₁ ie.2
      nonneg' ie := mul_nonneg (ν.nonneg ie.1) (μ₁.nonneg ie.2)
      sum_eq_one' := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, μ₁.sum_eq_one, mul_one, ν.sum_eq_one] }
  have hνE : ∀ (i : ι) (e : C.graph.E), νE (i, e) = ν i * μ₁ e := fun _ _ ↦ rfl
  have hsum_eq : ∑ i : ι, ν i * cochain1Norm w μ₁ (Cochain1.gaugeAct (treeGauge (T i) (v₀ i) α) α) =
      ∑ ie : ι × C.graph.E, νE ie * w (evalPath α
        ((((T ie.1).path (v₀ ie.1) (C.graph.src ie.2)).cons (C.graph.dart ie.2)).comp
          ((T ie.1).path (v₀ ie.1) (C.graph.tgt ie.2)).reverse)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cochain1Norm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hloop i e, hνE i e, mul_assoc]
  rw [hsum_eq]
  refine expected_evalPath_le_coboundary1Norm w μ₂ νE (fun ie ↦ v₀ ie.1)
    (fun ie ↦ ((((T ie.1).path (v₀ ie.1) (C.graph.src ie.2)).cons (C.graph.dart ie.2)).comp
      ((T ie.1).path (v₀ ie.1) (C.graph.tgt ie.2)).reverse))
    (fun ie ↦ L ie.1 ie.2) (fun ie ↦ hFill ie.1 ie.2) (fun f ↦ ?_) α
  simpa [Fintype.sum_prod_type, hνE] using hMult f

/-- Consequence for cocycle distance: under the hypotheses of
`distToCoboundary_le_of_tree_faceFilling`, `distToCocycle w μ₁ α ≤ K * coboundary1Norm w μ₂ α`. -/
theorem distToCocycle_le_of_tree_faceFilling [Fintype C.graph.E] [Fintype C.Face]
    {ι : Type*} [Fintype ι] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face)
    (ν : FiniteProbDist ι) (v₀ : ι → C.graph.V) (T : ι → C.graph.SpanningTree)
    (L : ι → C.graph.E → List C.Face)
    (hFill : ∀ (i : ι) (e : C.graph.E), FaceFilling C
      ((((T i).path (v₀ i) (C.graph.src e)).cons (C.graph.dart e)).comp
        ((T i).path (v₀ i) (C.graph.tgt e)).reverse) (L i e))
    {K : ℝ}
    (hMult : ∀ f : C.Face,
      (by classical exact ∑ i : ι, ∑ e : C.graph.E, ν i * μ₁ e * ((L i e).count f : ℝ)) ≤
        K * μ₂ f)
    (α : Cochain1 C G) :
    distToCocycle w μ₁ α ≤ K * coboundary1Norm w μ₂ α :=
  (distToCocycle_le_distToCoboundary w μ₁ α).trans
    (distToCoboundary_le_of_tree_faceFilling w μ₁ μ₂ ν v₀ T L hFill hMult α)

end LocalToGlobalFilling

/-! ### 4. Cocycle Stability Rates, Cheeger Constants, and Cosystoles -/

section CheegerAndCosystoles

/-- Predicate stating that `ρ : ℝ → ℝ` is a $1$-cocycle stability rate for `(C, w, μ₁, μ₂)`:
`∀ α, distToCocycle w μ₁ α ≤ ρ (coboundary1Norm w μ₂ α)`. -/
def IsCocycleStabilityRate (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E] [Fintype C.Face]
    {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) (ρ : ℝ → ℝ) : Prop :=
  ∀ α : Cochain1 C G, distToCocycle w μ₁ α ≤ ρ (coboundary1Norm w μ₂ α)

theorem isCocycleStabilityRate_def (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    [Fintype C.Face] {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) (ρ : ℝ → ℝ) :
    IsCocycleStabilityRate C w μ₁ μ₂ ρ ↔
      ∀ α : Cochain1 C G, distToCocycle w μ₁ α ≤ ρ (coboundary1Norm w μ₂ α) := Iff.rfl

/-- Cut boundary dart weight `μ₁({e | (src e ∈ A) ≠ (tgt e ∈ A)})` for `A : Set C.graph.V`
(decidable-eq independent). -/
noncomputable def cutBoundaryWeight (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    (μ₁ : FiniteProbDist C.graph.E) (A : Set C.graph.V) : ℝ := by
  classical
  exact ∑ e ∈ Finset.univ.filter (fun e : C.graph.E ↦ (C.graph.src e ∈ A) ≠ (C.graph.tgt e ∈ A)),
    μ₁ e

/-- Vertex subset mass `μ₀(A)` for `A : Set X` (decidable-eq independent). -/
noncomputable def setProbMass {X : Type*} [Fintype X] (μ : FiniteProbDist X) (A : Set X) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (· ∈ A), μ x

theorem setProbMass_coe_finset {X : Type*} [Fintype X]
    (μ : FiniteProbDist X) (A : Finset X) :
    setProbMass μ (A : Set X) = ∑ x ∈ A, μ x := by
  classical
  unfold setProbMass
  congr 1; ext x; simp

theorem cutBoundaryWeight_coe_finset (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    [DecidableEq C.graph.V] (μ₁ : FiniteProbDist C.graph.E) (A : Finset C.graph.V) :
    C.cutBoundaryWeight μ₁ (A : Set C.graph.V) =
      ∑ e ∈ Finset.univ.filter (fun e : C.graph.E ↦ (C.graph.src e ∈ A) ≠ (C.graph.tgt e ∈ A)),
        μ₁ e := by
  unfold cutBoundaryWeight
  congr 1; ext e; simp

theorem cutBoundaryWeight_nonneg (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    (μ₁ : FiniteProbDist C.graph.E) (A : Set C.graph.V) :
    0 ≤ C.cutBoundaryWeight μ₁ A := by
  classical
  exact Finset.sum_nonneg fun e _ ↦ μ₁.nonneg e

/-- $0$-dimensional edge Cheeger constant $h_0(C, \mathbb{F}_2)$: infimum over `A : Set C.graph.V`
with `0 < min (μ₀(A), 1 - μ₀(A))` of `cutBoundaryWeight μ₁ A / min (μ₀(A), 1 - μ₀(A))`, guarded
by `0` when no such cut exists. -/
noncomputable def cheeger0 (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.V] [Fintype C.graph.E]
    (μ₀ : FiniteProbDist C.graph.V) (μ₁ : FiniteProbDist C.graph.E) : ℝ :=
  guardedInf {r : ℝ | ∃ A : Set C.graph.V,
    0 < min (setProbMass μ₀ A) (1 - setProbMass μ₀ A) ∧
    r = C.cutBoundaryWeight μ₁ A / min (setProbMass μ₀ A) (1 - setProbMass μ₀ A)}

/-- Uniform $0$-dimensional Cheeger constant on a nonempty finite polygonal complex. -/
noncomputable def cheeger0Uniform (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.V]
    [Fintype C.graph.E] [Nonempty C.graph.V] [Nonempty C.graph.E] : ℝ :=
  cheeger0 C (FiniteProbDist.uniform C.graph.V) (FiniteProbDist.uniform C.graph.E)

theorem cheeger0_nonneg (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.V] [Fintype C.graph.E]
    (μ₀ : FiniteProbDist C.graph.V) (μ₁ : FiniteProbDist C.graph.E) :
    0 ≤ cheeger0 C μ₀ μ₁ :=
  guardedInf_nonneg fun _ ⟨A, hmin, hr⟩ ↦
    hr ▸ div_nonneg (C.cutBoundaryWeight_nonneg μ₁ A) hmin.le

theorem cheeger0_mul_min_le_cutBoundaryWeight (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.V]
    [Fintype C.graph.E] (μ₀ : FiniteProbDist C.graph.V) (μ₁ : FiniteProbDist C.graph.E)
    (A : Set C.graph.V) :
    cheeger0 C μ₀ μ₁ * min (setProbMass μ₀ A) (1 - setProbMass μ₀ A) ≤
      C.cutBoundaryWeight μ₁ A := by
  have hsum_le : setProbMass μ₀ A ≤ 1 := by
    classical
    unfold setProbMass
    rw [← μ₀.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg μ₀.nonneg
  have hmin_nonneg : 0 ≤ min (setProbMass μ₀ A) (1 - setProbMass μ₀ A) :=
    le_min (by classical exact Finset.sum_nonneg fun x _ ↦ μ₀.nonneg x) (sub_nonneg.mpr hsum_le)
  by_cases hpos : 0 < min (setProbMass μ₀ A) (1 - setProbMass μ₀ A)
  · refine (le_div_iff₀ hpos).mp (guardedInf_le ?_ ⟨A, hpos, rfl⟩)
    exact ⟨0, fun _ ⟨B, hm, hr⟩ ↦ hr ▸ div_nonneg (C.cutBoundaryWeight_nonneg μ₁ B) hm.le⟩
  · rw [le_antisymm (not_lt.mp hpos) hmin_nonneg, mul_zero]
    exact C.cutBoundaryWeight_nonneg μ₁ A

/-- $1$-dimensional cocycle Cheeger constant $h_1(C, G)$, guarded cleanly by `0` when all
$1$-cochains have zero distance to `Z¹`. -/
noncomputable def cheeger1 (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E] [Fintype C.Face]
    {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) : ℝ :=
  guardedInf {r : ℝ | ∃ α : Cochain1 C G,
    distToCocycle w μ₁ α ≠ 0 ∧ r = coboundary1Norm w μ₂ α / distToCocycle w μ₁ α}

/-- $1$-dimensional coboundary Cheeger constant $h_1^B(C, G)$, guarded cleanly by `0` when empty. -/
noncomputable def coboundaryCheeger1 (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    [Fintype C.Face] {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) : ℝ :=
  guardedInf {r : ℝ | ∃ α : Cochain1 C G,
    distToCoboundary w μ₁ α ≠ 0 ∧ r = coboundary1Norm w μ₂ α / distToCoboundary w μ₁ α}

/-- $1$-dimensional cosystole $\mathrm{CoSyst}_1(C, G)$, guarded cleanly by `0` when
`Z¹(C, G) = B¹(C, G)`. -/
noncomputable def cosystole1 (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    {G : Type z} [Group G] (w : BiInvariantWeight G) (μ₁ : FiniteProbDist C.graph.E) : ℝ :=
  guardedInf {r : ℝ | ∃ α : Cochain1 C G,
    IsCocycle1 α ∧ ¬ IsCoboundary1 α ∧ r = distToCoboundary w μ₁ α}

/-- Gauge invariance of `Z¹ \ B¹` identifies `cosystole1` with the guarded infimum of `cochain1Norm`
over `Z¹(C, G) \ B¹(C, G)`. -/
theorem cosystole1_eq_sInf_cochain1Norm (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    {G : Type z} [Group G] (w : BiInvariantWeight G) (μ₁ : FiniteProbDist C.graph.E) :
    cosystole1 C w μ₁ = guardedInf {r : ℝ | ∃ α : Cochain1 C G,
      IsCocycle1 α ∧ ¬ IsCoboundary1 α ∧ r = cochain1Norm w μ₁ α} := by
  let S : Set ℝ := {r : ℝ | ∃ α : Cochain1 C G,
    IsCocycle1 α ∧ ¬ IsCoboundary1 α ∧ r = distToCoboundary w μ₁ α}
  let T : Set ℝ := {r : ℝ | ∃ α : Cochain1 C G,
    IsCocycle1 α ∧ ¬ IsCoboundary1 α ∧ r = cochain1Norm w μ₁ α}
  change guardedInf S = guardedInf T
  by_cases hS : S.Nonempty
  · obtain ⟨_, α₀, h1₀, h2₀, _⟩ := hS
    have hS' : S.Nonempty := ⟨_, α₀, h1₀, h2₀, rfl⟩
    have hT : T.Nonempty := ⟨_, α₀, h1₀, h2₀, rfl⟩
    have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨α, _, _, rfl⟩; exact distToCoboundary_nonneg w μ₁ α⟩
    have hTbdd : BddBelow T := ⟨0, by rintro _ ⟨α, _, _, rfl⟩; exact cochain1Norm_nonneg w μ₁ α⟩
    refine le_antisymm (le_guardedInf hT ?_) (le_guardedInf hS' ?_)
    · rintro _ ⟨α, h1, h2, rfl⟩
      exact (guardedInf_le hSbdd ⟨α, h1, h2, rfl⟩).trans (distToCoboundary_le_cochain1Norm w μ₁ α)
    · rintro _ ⟨α, h1, h2, rfl⟩
      rw [distToCoboundary_eq_sInf_gaugeAct]
      refine le_csInf ⟨_, 1, rfl⟩ ?_
      rintro _ ⟨β, rfl⟩
      exact guardedInf_le hTbdd ⟨Cochain1.gaugeAct β α, h1.gaugeAct β,
        fun hcb ↦ h2 ((isCoboundary1_gaugeAct_iff β α).mp hcb), rfl⟩
  · have hT : ¬ T.Nonempty := fun ⟨_, α₀, h1₀, h2₀, _⟩ ↦ hS ⟨_, α₀, h1₀, h2₀, rfl⟩
    rw [guardedInf_eq_zero hS, guardedInf_eq_zero hT]

/-- Connected $n$-sheeted permutation $1$-cosystole
$\mathrm{CoSyst}_1^{\mathrm{conn}}(C, \mathrm{Sym}(n))$. -/
noncomputable def permConnectedCosystole1 (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    (n : ℕ) [NeZero n] (μ₁ : FiniteProbDist C.graph.E) : ℝ :=
  guardedInf {r : ℝ | ∃ (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α),
    (C.permCover α hα).IsPathConnected ∧ ¬ IsCoboundary1 α ∧
    r = cochain1Norm (permDistErrWeight n) μ₁ α}

/-- Collective connected permutation $1$-cosystole $\mathrm{CoSyst}_1(C, \mathrm{Sym})$ across all
degrees `n ≥ 2`. -/
noncomputable def permConnectedCosystole1Sym (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    (μ₁ : FiniteProbDist C.graph.E) : ℝ :=
  guardedInf {r : ℝ | ∃ (n : ℕ) (_ : NeZero n)
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α),
    2 ≤ n ∧ (C.permCover α hα).IsPathConnected ∧ ¬ IsCoboundary1 α ∧
    r = cochain1Norm (permDistErrWeight n) μ₁ α}

theorem cheeger1_nonneg (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E] [Fintype C.Face]
    {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    0 ≤ cheeger1 C w μ₁ μ₂ :=
  guardedInf_nonneg fun _ ⟨α, _, hr⟩ ↦
    hr ▸ div_nonneg (coboundary1Norm_nonneg w μ₂ α) (distToCocycle_nonneg w μ₁ α)

theorem coboundaryCheeger1_nonneg (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    [Fintype C.Face] {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    0 ≤ coboundaryCheeger1 C w μ₁ μ₂ :=
  guardedInf_nonneg fun _ ⟨α, _, hr⟩ ↦
    hr ▸ div_nonneg (coboundary1Norm_nonneg w μ₂ α) (distToCoboundary_nonneg w μ₁ α)

theorem cosystole1_nonneg (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    {G : Type z} [Group G] (w : BiInvariantWeight G) (μ₁ : FiniteProbDist C.graph.E) :
    0 ≤ cosystole1 C w μ₁ :=
  guardedInf_nonneg fun _ ⟨α, _, _, hr⟩ ↦ hr ▸ distToCoboundary_nonneg w μ₁ α

theorem cheeger1_mul_distToCocycle_le {C : PolygonalComplex.{u, v, w}}
    [Fintype C.graph.E] [Fintype C.Face] {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) (α : Cochain1 C G) :
    cheeger1 C w μ₁ μ₂ * distToCocycle w μ₁ α ≤ coboundary1Norm w μ₂ α := by
  by_cases h0 : distToCocycle w μ₁ α = 0
  · rw [h0, mul_zero]; exact coboundary1Norm_nonneg w μ₂ α
  · refine (le_div_iff₀ (lt_of_le_of_ne (distToCocycle_nonneg w μ₁ α) (Ne.symm h0))).mp
      (guardedInf_le ?_ ⟨α, h0, rfl⟩)
    exact ⟨0, fun _ ⟨ω, _, hr⟩ ↦
      hr ▸ div_nonneg (coboundary1Norm_nonneg w μ₂ ω) (distToCocycle_nonneg w μ₁ ω)⟩

theorem le_cheeger1_of_forall {C : PolygonalComplex.{u, v, w}}
    [Fintype C.graph.E] [Fintype C.Face] {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face)
    (h_ex : ∃ α : Cochain1 C G, distToCocycle w μ₁ α ≠ 0) {c : ℝ}
    (hc : ∀ α : Cochain1 C G, c * distToCocycle w μ₁ α ≤ coboundary1Norm w μ₂ α) :
    c ≤ cheeger1 C w μ₁ μ₂ := by
  obtain ⟨α₀, hα₀⟩ := h_ex
  refine le_guardedInf ?_ fun _ ⟨ω, hω, hEq⟩ ↦ hEq ▸
    (le_div_iff₀ (lt_of_le_of_ne (distToCocycle_nonneg w μ₁ ω) (Ne.symm hω))).mpr (hc ω)
  exact ⟨_, α₀, hα₀, rfl⟩

theorem le_coboundaryCheeger1_of_forall {C : PolygonalComplex.{u, v, w}}
    [Fintype C.graph.E] [Fintype C.Face] {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face)
    (h_ex : ∃ α : Cochain1 C G, distToCoboundary w μ₁ α ≠ 0) {c : ℝ}
    (hc : ∀ α : Cochain1 C G, c * distToCoboundary w μ₁ α ≤ coboundary1Norm w μ₂ α) :
    c ≤ coboundaryCheeger1 C w μ₁ μ₂ := by
  obtain ⟨α₀, hα₀⟩ := h_ex
  refine le_guardedInf ?_ fun _ ⟨ω, hω, hEq⟩ ↦ hEq ▸
    (le_div_iff₀ (lt_of_le_of_ne (distToCoboundary_nonneg w μ₁ ω) (Ne.symm hω))).mpr (hc ω)
  exact ⟨_, α₀, hα₀, rfl⟩

end CheegerAndCosystoles

/-! ### 5. Fundamental Relations: Linear Stability, $H^1 = 0$, and Permutations vs $\mathbb{F}_2$ -/

section FundamentalRelations

/-- Positive cocycle Cheeger constant implies linear cocycle stability: if `0 < c ≤ cheeger1`, then
`ρ(ε) = ε / c` is a cocycle stability rate. -/
theorem isCocycleStabilityRate_of_le_cheeger1 (C : PolygonalComplex.{u, v, w})
    [Fintype C.graph.E] [Fintype C.Face] {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) {c : ℝ} (hc : 0 < c)
    (hle : c ≤ cheeger1 C w μ₁ μ₂) :
    IsCocycleStabilityRate C w μ₁ μ₂ (fun ε ↦ ε / c) := fun α ↦ by
  refine (le_div_iff₀ hc).mpr ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hle (distToCocycle_nonneg w μ₁ α)).trans
    (cheeger1_mul_distToCocycle_le w μ₁ μ₂ α)

/-- Converse: if `ρ(ε) = K * ε` (`0 < K`) is a linear cocycle stability rate and there exists a
$1$-cochain with `distToCocycle w μ₁ α ≠ 0`, then `K⁻¹ ≤ cheeger1 C w μ₁ μ₂`. -/
theorem inv_le_cheeger1_of_isCocycleStabilityRate (C : PolygonalComplex.{u, v, w})
    [Fintype C.graph.E] [Fintype C.Face] {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) {K : ℝ} (hK : 0 < K)
    (hrate : IsCocycleStabilityRate C w μ₁ μ₂ (fun ε ↦ K * ε))
    (h_ex : ∃ α : Cochain1 C G, distToCocycle w μ₁ α ≠ 0) :
    K⁻¹ ≤ cheeger1 C w μ₁ μ₂ := by
  refine le_cheeger1_of_forall w μ₁ μ₂ h_ex fun α ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (hrate α) (inv_nonneg.mpr hK.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul] at h1

/-- Equivalence between positive cocycle Cheeger constant and existence of a linear cocycle
stability rate (when a non-cocycle distance witness exists). -/
theorem exists_linear_isCocycleStabilityRate_iff_cheeger1_pos (C : PolygonalComplex.{u, v, w})
    [Fintype C.graph.E] [Fintype C.Face] {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face)
    (h_ex : ∃ α : Cochain1 C G, distToCocycle w μ₁ α ≠ 0) :
    (∃ K : ℝ, 0 < K ∧ IsCocycleStabilityRate C w μ₁ μ₂ (fun ε ↦ K * ε)) ↔
      0 < cheeger1 C w μ₁ μ₂ := by
  refine ⟨fun ⟨K, hK, hrate⟩ ↦ lt_of_lt_of_le (inv_pos.mpr hK)
      (inv_le_cheeger1_of_isCocycleStabilityRate C w μ₁ μ₂ hK hrate h_ex), fun hpos ↦ ?_⟩
  refine ⟨(cheeger1 C w μ₁ μ₂)⁻¹, inv_pos.mpr hpos, fun α ↦ ?_⟩
  simpa [div_eq_inv_mul] using isCocycleStabilityRate_of_le_cheeger1 C w μ₁ μ₂ hpos le_rfl α

/-- When `H¹(C, G) = 0` (`∀ α, IsCocycle1 α → IsCoboundary1 α`), `distToCoboundary = distToCocycle`
identically. -/
theorem distToCoboundary_eq_distToCocycle_of_forall_isCocycle1_imp_isCoboundary1
    (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E] {G : Type z} [Group G]
    (hH1 : ∀ α : Cochain1 C G, IsCocycle1 α → IsCoboundary1 α)
    (w : BiInvariantWeight G) (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    distToCoboundary w μ₁ α = distToCocycle w μ₁ α :=
  congrArg sInf (Set.ext fun _ ↦
    ⟨fun ⟨ω, hω, hr⟩ ↦ ⟨ω, hω.isCocycle1, hr⟩, fun ⟨ω, hω, hr⟩ ↦ ⟨ω, hH1 ω hω, hr⟩⟩)

/-- When `H¹(C, G) = 0` (`∀ α, IsCocycle1 α → IsCoboundary1 α`), `coboundaryCheeger1 = cheeger1`. -/
theorem coboundaryCheeger1_eq_cheeger1_of_forall_isCocycle1_imp_isCoboundary1
    (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E] [Fintype C.Face] {G : Type z} [Group G]
    (hH1 : ∀ α : Cochain1 C G, IsCocycle1 α → IsCoboundary1 α)
    (w : BiInvariantWeight G) (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    coboundaryCheeger1 C w μ₁ μ₂ = cheeger1 C w μ₁ μ₂ := by
  unfold coboundaryCheeger1
  simp_rw [distToCoboundary_eq_distToCocycle_of_forall_isCocycle1_imp_isCoboundary1 C hH1 w μ₁]; rfl

/-- On a simply connected finite polygonal complex, `coboundaryCheeger1 = cheeger1` for every
coefficient group `G` and bi-invariant weight `w`. -/
theorem coboundaryCheeger1_eq_cheeger1_of_isSimplyConnected
    (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E] [Fintype C.Face]
    (hsc : C.IsSimplyConnected) {G : Type z} [Group G]
    (w : BiInvariantWeight G) (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    coboundaryCheeger1 C w μ₁ μ₂ = cheeger1 C w μ₁ μ₂ :=
  coboundaryCheeger1_eq_cheeger1_of_forall_isCocycle1_imp_isCoboundary1 C
    (fun α ↦ (isCocycle1_iff_isCoboundary1_of_isSimplyConnected hsc α).mp) w μ₁ μ₂

theorem cochain1Dist_mapEquiv {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (wG : BiInvariantWeight G) (wH : BiInvariantWeight H) (he : ∀ x, wH (e x) = wG x)
    (μ₁ : FiniteProbDist C.graph.E) (α₁ α₂ : Cochain1 C G) :
    cochain1Dist wH μ₁ (Cochain1.mapEquiv e α₁) (Cochain1.mapEquiv e α₂) =
      cochain1Dist wG μ₁ α₁ α₂ :=
  Finset.sum_congr rfl fun d _ ↦ congrArg (μ₁ d * ·) (by
    rw [show Cochain1.mapEquiv e α₁ d * (Cochain1.mapEquiv e α₂ d)⁻¹ = e (α₁ d * (α₂ d)⁻¹) by simp,
      he])

theorem coboundary1Norm_mapEquiv {C : PolygonalComplex.{u, v, w}} [Fintype C.Face]
    {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (wG : BiInvariantWeight G) (wH : BiInvariantWeight H) (he : ∀ x, wH (e x) = wG x)
    (μ₂ : FiniteProbDist C.Face) (α : Cochain1 C G) :
    coboundary1Norm wH μ₂ (Cochain1.mapEquiv e α) = coboundary1Norm wG μ₂ α :=
  Finset.sum_congr rfl fun f _ ↦ congrArg (μ₂ f * ·) (by
    rw [show coboundary1 (Cochain1.mapEquiv e α) f = e (coboundary1 α f) from
      coboundary1_map e.toMonoidHom α f, he])

theorem distToCocycle_mapEquiv {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (wG : BiInvariantWeight G) (wH : BiInvariantWeight H) (he : ∀ x, wH (e x) = wG x)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    distToCocycle wH μ₁ (Cochain1.mapEquiv e α) = distToCocycle wG μ₁ α := by
  refine congrArg sInf (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨Cochain1.mapEquiv e.symm ω, (isCocycle1_mapEquiv_iff e.symm ω).mpr hω, ?_⟩
    have h1 := cochain1Dist_mapEquiv e wG wH he μ₁ α ((Cochain1.mapEquiv e).symm ω)
    rwa [(Cochain1.mapEquiv e).apply_symm_apply] at h1
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨Cochain1.mapEquiv e ω, (isCocycle1_mapEquiv_iff e ω).mpr hω,
      (cochain1Dist_mapEquiv e wG wH he μ₁ α ω).symm⟩

theorem distToCoboundary_mapEquiv {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (wG : BiInvariantWeight G) (wH : BiInvariantWeight H) (he : ∀ x, wH (e x) = wG x)
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C G) :
    distToCoboundary wH μ₁ (Cochain1.mapEquiv e α) = distToCoboundary wG μ₁ α := by
  refine congrArg sInf (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨Cochain1.mapEquiv e.symm ω, (isCoboundary1_mapEquiv_iff e.symm ω).mpr hω, ?_⟩
    have h1 := cochain1Dist_mapEquiv e wG wH he μ₁ α ((Cochain1.mapEquiv e).symm ω)
    rwa [(Cochain1.mapEquiv e).apply_symm_apply] at h1
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨Cochain1.mapEquiv e ω, (isCoboundary1_mapEquiv_iff e ω).mpr hω,
      (cochain1Dist_mapEquiv e wG wH he μ₁ α ω).symm⟩

theorem cheeger1_eq_of_mulEquiv (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    [Fintype C.Face] {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (wG : BiInvariantWeight G) (wH : BiInvariantWeight H) (he : ∀ x, wH (e x) = wG x)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    cheeger1 C wH μ₁ μ₂ = cheeger1 C wG μ₁ μ₂ := by
  have he' : ∀ y, wG (e.symm y) = wH y := fun y ↦ by simpa using (he (e.symm y)).symm
  refine congrArg guardedInf (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨α, h0, rfl⟩
    exact ⟨Cochain1.mapEquiv e.symm α, by rwa [distToCocycle_mapEquiv e.symm wH wG he' μ₁ α],
      by rw [coboundary1Norm_mapEquiv e.symm wH wG he' μ₂ α,
             distToCocycle_mapEquiv e.symm wH wG he' μ₁ α]⟩
  · rintro ⟨α, h0, rfl⟩
    exact ⟨Cochain1.mapEquiv e α, by rwa [distToCocycle_mapEquiv e wG wH he μ₁ α],
      by rw [coboundary1Norm_mapEquiv e wG wH he μ₂ α, distToCocycle_mapEquiv e wG wH he μ₁ α]⟩

theorem coboundaryCheeger1_eq_of_mulEquiv (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    [Fintype C.Face] {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (wG : BiInvariantWeight G) (wH : BiInvariantWeight H) (he : ∀ x, wH (e x) = wG x)
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    coboundaryCheeger1 C wH μ₁ μ₂ = coboundaryCheeger1 C wG μ₁ μ₂ := by
  have he' : ∀ y, wG (e.symm y) = wH y := fun y ↦ by simpa using (he (e.symm y)).symm
  refine congrArg guardedInf (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨α, h0, rfl⟩
    exact ⟨Cochain1.mapEquiv e.symm α, by rwa [distToCoboundary_mapEquiv e.symm wH wG he' μ₁ α],
      by rw [coboundary1Norm_mapEquiv e.symm wH wG he' μ₂ α,
             distToCoboundary_mapEquiv e.symm wH wG he' μ₁ α]⟩
  · rintro ⟨α, h0, rfl⟩
    exact ⟨Cochain1.mapEquiv e α, by rwa [distToCoboundary_mapEquiv e wG wH he μ₁ α],
      by rw [coboundary1Norm_mapEquiv e wG wH he μ₂ α, distToCoboundary_mapEquiv e wG wH he μ₁ α]⟩

theorem cosystole1_eq_of_mulEquiv (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (wG : BiInvariantWeight G) (wH : BiInvariantWeight H) (he : ∀ x, wH (e x) = wG x)
    (μ₁ : FiniteProbDist C.graph.E) :
    cosystole1 C wH μ₁ = cosystole1 C wG μ₁ := by
  have he' : ∀ y, wG (e.symm y) = wH y := fun y ↦ by simpa using (he (e.symm y)).symm
  refine congrArg guardedInf (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨α, h1, h2, rfl⟩
    exact ⟨Cochain1.mapEquiv e.symm α, (isCocycle1_mapEquiv_iff e.symm α).mpr h1,
      fun hcb ↦ h2 ((isCoboundary1_mapEquiv_iff e.symm α).mp hcb),
      (distToCoboundary_mapEquiv e.symm wH wG he' μ₁ α).symm⟩
  · rintro ⟨α, h1, h2, rfl⟩
    exact ⟨Cochain1.mapEquiv e α, (isCocycle1_mapEquiv_iff e α).mpr h1,
      fun hcb ↦ h2 ((isCoboundary1_mapEquiv_iff e α).mp hcb),
      (distToCoboundary_mapEquiv e wG wH he μ₁ α).symm⟩

/-- Exact equality $h_1(C, \mathbb{F}_2) = h_1(C, \mathrm{Sym}(2))$ via `zmod2ToPerm2MulEquiv`. -/
theorem cheeger1_zmod2Weight_eq_permDistErrWeight_two (C : PolygonalComplex.{u, v, w})
    [Fintype C.graph.E] [Fintype C.Face]
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    cheeger1 C zmod2Weight μ₁ μ₂ = cheeger1 C (permDistErrWeight 2) μ₁ μ₂ :=
  (cheeger1_eq_of_mulEquiv C zmod2ToPerm2MulEquiv zmod2Weight (permDistErrWeight 2)
    permDistErrWeight_two_zmod2ToPerm2MulEquiv μ₁ μ₂).symm

/-- Exact equality $h_1^B(C, \mathbb{F}_2) = h_1^B(C, \mathrm{Sym}(2))$ via
`zmod2ToPerm2MulEquiv`. -/
theorem coboundaryCheeger1_zmod2Weight_eq_permDistErrWeight_two (C : PolygonalComplex.{u, v, w})
    [Fintype C.graph.E] [Fintype C.Face]
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    coboundaryCheeger1 C zmod2Weight μ₁ μ₂ =
      coboundaryCheeger1 C (permDistErrWeight 2) μ₁ μ₂ :=
  (coboundaryCheeger1_eq_of_mulEquiv C zmod2ToPerm2MulEquiv zmod2Weight (permDistErrWeight 2)
    permDistErrWeight_two_zmod2ToPerm2MulEquiv μ₁ μ₂).symm

/-- Universal $\mathrm{Sym}$-to-$\mathbb{F}_2$ coboundary Cheeger comparison:
$\inf_{n \ge 2} h_1^B(C, \mathrm{Sym}(n)) \le h_1^B(C, \mathbb{F}_2)$. -/
theorem iInf_perm_coboundaryCheeger1_le_zmod2Weight (C : PolygonalComplex.{u, v, w})
    [Fintype C.graph.E] [Fintype C.Face]
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    (⨅ n : {k : ℕ // 2 ≤ k},
      have : NeZero n.1 := ⟨by omega⟩
      coboundaryCheeger1 C (permDistErrWeight n.1) μ₁ μ₂) ≤
      coboundaryCheeger1 C zmod2Weight μ₁ μ₂ := by
  rw [coboundaryCheeger1_zmod2Weight_eq_permDistErrWeight_two]
  refine ciInf_le ⟨0, ?_⟩ (⟨2, le_rfl⟩ : {k : ℕ // 2 ≤ k})
  rintro _ ⟨n, rfl⟩
  exact coboundaryCheeger1_nonneg C _ μ₁ μ₂

/-- Universal $\mathrm{Sym}$-to-$\mathbb{F}_2$ cocycle Cheeger comparison:
$\inf_{n \ge 2} h_1(C, \mathrm{Sym}(n)) \le h_1(C, \mathbb{F}_2)$. -/
theorem iInf_perm_cheeger1_le_zmod2Weight (C : PolygonalComplex.{u, v, w})
    [Fintype C.graph.E] [Fintype C.Face]
    (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    (⨅ n : {k : ℕ // 2 ≤ k},
      have : NeZero n.1 := ⟨by omega⟩
      cheeger1 C (permDistErrWeight n.1) μ₁ μ₂) ≤
      cheeger1 C zmod2Weight μ₁ μ₂ := by
  rw [cheeger1_zmod2Weight_eq_permDistErrWeight_two]
  refine ciInf_le ⟨0, ?_⟩ (⟨2, le_rfl⟩ : {k : ℕ // 2 ≤ k})
  rintro _ ⟨n, rfl⟩
  exact cheeger1_nonneg C _ μ₁ μ₂

/-- Exact equality $\mathrm{CoSyst}_1(C, \mathbb{F}_2) = \mathrm{CoSyst}_1(C, \mathrm{Sym}(2))$. -/
theorem cosystole1_zmod2Weight_eq_permDistErrWeight_two (C : PolygonalComplex.{u, v, w})
    [Fintype C.graph.E] (μ₁ : FiniteProbDist C.graph.E) :
    cosystole1 C zmod2Weight μ₁ = cosystole1 C (permDistErrWeight 2) μ₁ :=
  (cosystole1_eq_of_mulEquiv C zmod2ToPerm2MulEquiv zmod2Weight (permDistErrWeight 2)
    permDistErrWeight_two_zmod2ToPerm2MulEquiv μ₁).symm

/-- On a path-connected complex `C`, every non-coboundary $1$-cocycle into `Equiv.Perm (Fin 2)` has
a path-connected $2$-sheeted cover. -/
theorem permCover_two_isPathConnected_of_not_isCoboundary1
    {C : PolygonalComplex.{u, v, w}} (hconn : C.IsPathConnected)
    {α : Cochain1 C (Equiv.Perm (Fin 2))} (hα : IsCocycle1 α) (hnot : ¬ IsCoboundary1 α) :
    (C.permCover α hα).IsPathConnected := by
  obtain ⟨v₀⟩ := hconn.1
  refine (C.permCover_isPathConnected_iff hconn α hα v₀).mpr ?_
  have hex : ∃ γ : C.FundamentalGroup v₀, hα.fundamentalGroupHom v₀ γ ≠ 1 := by
    by_contra hall
    exact hnot ((hα.isCoboundary1_iff_fundamentalGroupHom_eq_one hconn v₀).mpr
      (fun γ ↦ not_ne_iff.mp fun hγ ↦ hall ⟨γ, hγ⟩))
  obtain ⟨γ, hγ⟩ := hex
  have hswap : hα.fundamentalGroupHom v₀ γ = Equiv.swap 0 1 := by
    have : ∀ σ : Equiv.Perm (Fin 2), σ ≠ 1 → σ = Equiv.swap 0 1 := by decide
    exact this _ hγ
  intro i j
  by_cases hij : i = j
  · subst hij; exact ⟨1, by simp⟩
  · refine ⟨γ, ?_⟩
    rw [hswap]
    have hsw : ∀ a b : Fin 2, a ≠ b → Equiv.swap 0 1 a = b := by decide
    exact hsw i j hij

/-- On a path-connected complex `C`, $\mathrm{CoSyst}_1^{\mathrm{conn}}(C, \mathrm{Sym}(2)) =
\mathrm{CoSyst}_1(C, \mathbb{F}_2)$. -/
theorem permConnectedCosystole1_two_eq_cosystole1_zmod2Weight
    (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E] (hconn : C.IsPathConnected)
    (μ₁ : FiniteProbDist C.graph.E) :
    permConnectedCosystole1 C 2 μ₁ = cosystole1 C zmod2Weight μ₁ := by
  rw [cosystole1_zmod2Weight_eq_permDistErrWeight_two, cosystole1_eq_sInf_cochain1Norm]
  unfold permConnectedCosystole1
  exact congrArg guardedInf (Set.ext fun _ ↦
    ⟨fun ⟨α, hα, _, hnot, hr⟩ ↦ ⟨α, hα, hnot, hr⟩,
     fun ⟨α, hα, hnot, hr⟩ ↦ ⟨α, hα,
       permCover_two_isPathConnected_of_not_isCoboundary1 hconn hα hnot, hnot, hr⟩⟩)

/-- Universal $\mathrm{Sym}$-to-$\mathbb{F}_2$ cosystole comparison: on a path-connected complex `C`
having at least one non-coboundary $\mathbb{F}_2$ $1$-cocycle,
$\mathrm{CoSyst}_1(C, \mathrm{Sym}) \le \mathrm{CoSyst}_1(C, \mathbb{F}_2)$. -/
theorem permConnectedCosystole1Sym_le_cosystole1_zmod2Weight
    (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E] (hconn : C.IsPathConnected)
    (μ₁ : FiniteProbDist C.graph.E)
    (h_ex : ∃ α : Cochain1 C (Multiplicative (ZMod 2)), IsCocycle1 α ∧ ¬ IsCoboundary1 α) :
    permConnectedCosystole1Sym C μ₁ ≤ cosystole1 C zmod2Weight μ₁ := by
  rw [← permConnectedCosystole1_two_eq_cosystole1_zmod2Weight C hconn μ₁]
  obtain ⟨α₀, hα₀, hnot₀⟩ := h_ex
  let α₂ := Cochain1.mapEquiv zmod2ToPerm2MulEquiv α₀
  have hα₂ : IsCocycle1 α₂ := (isCocycle1_mapEquiv_iff zmod2ToPerm2MulEquiv α₀).mpr hα₀
  have hnot₂ : ¬ IsCoboundary1 α₂ := fun hcb ↦
    hnot₀ ((isCoboundary1_mapEquiv_iff zmod2ToPerm2MulEquiv α₀).mp hcb)
  have hconn₂ := permCover_two_isPathConnected_of_not_isCoboundary1 hconn hα₂ hnot₂
  refine le_guardedInf ?_ ?_
  · exact ⟨_, α₂, hα₂, hconn₂, hnot₂, rfl⟩
  · rintro _ ⟨α, hα, hc, hn, rfl⟩
    refine guardedInf_le ⟨0, ?_⟩ ⟨2, inferInstance, α, hα, le_rfl, hc, hn, rfl⟩
    rintro _ ⟨n, _, ω, _, _, _, _, rfl⟩
    exact cochain1Norm_nonneg _ μ₁ ω

end FundamentalRelations

/-! ### 6. Edge Expansion of Coverings Implies Large Cosystoles (Fact 4.4 & Proposition 4.5) -/

section EdgeExpansionCosystole

/-- `Fintype` instance on `(C.permCover α hα).graph.V` via `permCoverVertEquiv`. -/
noncomputable instance instFintypePermCoverV (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.V]
    {n : ℕ} (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) :
    Fintype (C.permCover α hα).graph.V :=
  Fintype.ofEquiv (C.graph.V × Fin n) (C.permCoverVertEquiv α hα).symm

/-- `Fintype` instance on `(C.permCover α hα).graph.E` via `permCoverDartEquiv`. -/
noncomputable instance instFintypePermCoverE (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    {n : ℕ} (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) :
    Fintype (C.permCover α hα).graph.E :=
  Fintype.ofEquiv (C.graph.E × Fin n) (C.permCoverDartEquiv α hα).symm

/-- Uniformly lifted vertex distribution `(μ₀.prodFin n).equiv (permCoverVertEquiv).symm` on
`C.permCover α hα`. -/
noncomputable def coverVertDist (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.V]
    {n : ℕ} [NeZero n] (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (μ₀ : FiniteProbDist C.graph.V) : FiniteProbDist (C.permCover α hα).graph.V :=
  (μ₀.prodFin n).equiv (C.permCoverVertEquiv α hα).symm

/-- Uniformly lifted dart distribution `(μ₁.prodFin n).equiv (permCoverDartEquiv).symm` on
`C.permCover α hα`. -/
noncomputable def coverDartDist (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    {n : ℕ} [NeZero n] (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (μ₁ : FiniteProbDist C.graph.E) : FiniteProbDist (C.permCover α hα).graph.E :=
  (μ₁.prodFin n).equiv (C.permCoverDartEquiv α hα).symm

@[simp] theorem coverVertDist_coverVert (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.V]
    {n : ℕ} [NeZero n] (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (μ₀ : FiniteProbDist C.graph.V) (x : C.graph.V) (i : Fin n) :
    C.coverVertDist α hα μ₀ (C.coverVert α hα x i) = μ₀ x / n := by
  change (μ₀.prodFin n) ((C.permCoverVertEquiv α hα) (C.coverVert α hα x i)) = _
  rw [permCoverVertEquiv_coverVert, FiniteProbDist.prodFin_apply]

@[simp] theorem coverDartDist_coverDart (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    {n : ℕ} [NeZero n] (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (μ₁ : FiniteProbDist C.graph.E) (e : C.graph.E) (i : Fin n) :
    C.coverDartDist α hα μ₁ (C.coverDart α hα e i) = μ₁ e / n := by
  change (μ₁.prodFin n) ((C.permCoverDartEquiv α hα) (C.coverDart α hα e i)) = _
  rw [permCoverDartEquiv_coverDart, FiniteProbDist.prodFin_apply]

/-- The `i`-th sheet (`Level(i)`) of `C.permCover α hα` as a subset of vertices. -/
def coverSheetSet (C : PolygonalComplex.{u, v, w}) {n : ℕ}
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) (i : Fin n) :
    Set (C.permCover α hα).graph.V :=
  {y | (C.permCoverVertEquiv α hα y).2 = i}

@[simp] theorem mem_coverSheetSet_iff (C : PolygonalComplex.{u, v, w}) {n : ℕ}
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) (i : Fin n)
    (y : (C.permCover α hα).graph.V) :
    y ∈ C.coverSheetSet α hα i ↔ (C.permCoverVertEquiv α hα y).2 = i := Iff.rfl

theorem setProbMass_coverSheetSet (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.V]
    {n : ℕ} [NeZero n] (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (μ₀ : FiniteProbDist C.graph.V) (i : Fin n) :
    setProbMass (C.coverVertDist α hα μ₀) (C.coverSheetSet α hα i) = (n : ℝ)⁻¹ := by
  classical
  unfold setProbMass
  rw [Finset.sum_filter, ← Equiv.sum_comp (C.permCoverVertEquiv α hα).symm, Fintype.sum_prod_type]
  have hv : ∀ (x : C.graph.V) (k : Fin n),
      (C.permCoverVertEquiv α hα).symm (x, k) = C.coverVert α hα x k := fun _ _ ↦ rfl
  have hrow : ∀ x : C.graph.V,
      (∑ k : Fin n,
        if ((C.permCoverVertEquiv α hα).symm (x, k)) ∈ C.coverSheetSet α hα i then
          C.coverVertDist α hα μ₀ ((C.permCoverVertEquiv α hα).symm (x, k)) else 0) =
        μ₀ x / n := fun x ↦ by
    simp_rw [hv x, mem_coverSheetSet_iff, permCoverVertEquiv_coverVert, coverVertDist_coverVert]
    simp
  simp_rw [hrow, div_eq_mul_inv, ← Finset.sum_mul, μ₀.sum_eq_one, one_mul]

/-- Indicator $0$-cochain `sheetIndicator` of the `i`-th sheet of `C.permCover α hα` with values in
`Multiplicative (ZMod 2)`. -/
noncomputable def sheetIndicator (C : PolygonalComplex.{u, v, w}) {n : ℕ}
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) (i : Fin n) :
    Cochain0 (C.permCover α hα) (Multiplicative (ZMod 2)) :=
  fun y ↦ if (C.permCoverVertEquiv α hα y).2 = i then Multiplicative.ofAdd (1 : ZMod 2) else 1

/-- The permutation norm `‖α‖_{μ₁}` equals the sheet-averaged level-crossing probability
`(n : ℝ)⁻¹ * ∑ i : Fin n, ∑ e, μ₁ e * [(α e)⁻¹ i ≠ i]`. -/
theorem perm_cochain1Norm_eq_avg_sheetIndicator (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    {n : ℕ} [NeZero n] (α : Cochain1 C (Equiv.Perm (Fin n)))
    (μ₁ : FiniteProbDist C.graph.E) :
    cochain1Norm (permDistErrWeight n) μ₁ α =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ e : C.graph.E,
        μ₁ e * (if (α e)⁻¹ i ≠ i then (1 : ℝ) else 0) := by
  rw [cochain1Norm_def, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hrhs : (∑ i : Fin n, (n : ℝ)⁻¹ * (μ₁ e * (if (α e)⁻¹ i ≠ i then (1 : ℝ) else 0))) =
      μ₁ e * ((n : ℝ)⁻¹ * ∑ i : Fin n, (if (α e)⁻¹ i ≠ i then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrhs]
  refine congrArg (μ₁ e * ·) ?_
  rw [permDistErrWeight_apply, Equiv.Perm.distErr_eq_movedNorm_div, mul_one,
    Equiv.Perm.movedNorm_apply, div_eq_inv_mul]
  congr 1
  have hsupp : ((α e)⁻¹).support = Finset.univ.filter (fun i : Fin n ↦ (α e)⁻¹ i ≠ i) := by
    ext i; simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hsupp, ← Finset.sum_boole]

private theorem cutBoundaryWeight_coverSheetSet (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    {n : ℕ} [NeZero n] (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    {μ₁ : FiniteProbDist C.graph.E} (hμ₁ : IsRevSymmetric μ₁) (i : Fin n) :
    (C.permCover α hα).cutBoundaryWeight (C.coverDartDist α hα μ₁) (C.coverSheetSet α hα i) =
      2 * (n : ℝ)⁻¹ * ∑ e : C.graph.E, μ₁ e * (if (α e)⁻¹ i ≠ i then (1 : ℝ) else 0) := by
  classical
  unfold cutBoundaryWeight
  rw [Finset.sum_filter, ← Equiv.sum_comp (C.permCoverDartEquiv α hα).symm, Fintype.sum_prod_type]
  have hd : ∀ (e : C.graph.E) (k : Fin n),
      (C.permCoverDartEquiv α hα).symm (e, k) = C.coverDart α hα e k := fun _ _ ↦ rfl
  simp_rw [hd, C.permCover_src, C.permCover_tgt, C.mem_coverSheetSet_iff,
    C.permCoverVertEquiv_coverVert, C.coverDartDist_coverDart]
  have hinner : ∀ e : C.graph.E,
      (∑ k : Fin n, if (k = i) ≠ ((α e)⁻¹ k = i) then μ₁ e / n else 0) =
        (if (α e)⁻¹ i ≠ i then μ₁ e / n else 0) +
          (if α e i ≠ i then μ₁ e / n else 0) := fun e ↦ by
    let σ : Equiv.Perm (Fin n) := α e
    change (∑ k : Fin n, if (k = i) ≠ (σ⁻¹ k = i) then μ₁ e / n else 0) =
      (if σ⁻¹ i ≠ i then μ₁ e / n else 0) + (if σ i ≠ i then μ₁ e / n else 0)
    by_cases hfix : σ⁻¹ i = i
    · have hfix' : σ i = i := by simpa using (congrArg σ hfix).symm
      have hr : (if σ⁻¹ i ≠ i then μ₁ e / n else 0) + (if σ i ≠ i then μ₁ e / n else 0) = 0 := by
        rw [ite_eq_right_iff.mpr fun h ↦ (h hfix).elim,
          ite_eq_right_iff.mpr fun h ↦ (h hfix').elim, add_zero]
      rw [hr]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk_eq : ((k = i) = (σ⁻¹ k = i)) :=
        propext ⟨fun hk ↦ hk ▸ hfix, fun hk ↦ by simpa [hfix'] using congrArg σ hk⟩
      simp [hk_eq]
    · have hfix' : σ i ≠ i := fun hc ↦ hfix (by simpa using (congrArg σ.symm hc).symm)
      have hne_idx : i ≠ σ i := Ne.symm hfix'
      have hr : (if σ⁻¹ i ≠ i then μ₁ e / n else 0) + (if σ i ≠ i then μ₁ e / n else 0) =
          μ₁ e / n + μ₁ e / n := by
        rw [ite_eq_left_iff.mpr fun h ↦ (h hfix).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hfix').elim]
      rw [hr]
      have hpair : (Finset.univ.filter fun k : Fin n ↦ (k = i) ≠ (σ⁻¹ k = i)) =
          ({i, σ i} : Finset (Fin n)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hk ↦ ?_, ?_⟩
        · by_cases hki : k = i
          · exact Or.inl hki
          · exact Or.inr (by have hk2 : σ⁻¹ k = i := by tauto
                             simpa using congrArg σ hk2)
        · rintro (rfl | rfl)
          · exact fun hEq ↦ hfix (hEq.mp rfl)
          · exact fun hEq ↦ hfix' (hEq.mpr (by simp))
      rw [← Finset.sum_filter, hpair, Finset.sum_pair hne_idx]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hrev_sum : (∑ e : C.graph.E, if α e i ≠ i then μ₁ e / n else 0) =
      ∑ e : C.graph.E, if (α e)⁻¹ i ≠ i then μ₁ e / n else 0 := by
    let revEquiv : C.graph.E ≃ C.graph.E :=
      ⟨C.graph.rev, C.graph.rev, C.graph.rev_rev, C.graph.rev_rev⟩
    rw [← Equiv.sum_comp revEquiv]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change (if α (C.graph.rev e) i ≠ i then μ₁ (C.graph.rev e) / n else 0) = _
    rw [α.map_rev, hμ₁ e]
  rw [hrev_sum, ← two_mul]
  have hfactor : ∀ e : C.graph.E,
      (if (α e)⁻¹ i ≠ i then μ₁ e / (n : ℝ) else 0) =
        (n : ℝ)⁻¹ * (μ₁ e * (if (α e)⁻¹ i ≠ i then 1 else 0)) := fun e ↦ by
    split_ifs <;> ring
  simp_rw [hfactor, ← Finset.mul_sum]
  ring

/-- Edge expansion of a covering complex bounds the permutation cocycle norm below by `γ / 2`. -/
theorem half_mul_le_cochain1Norm_of_cheeger0_permCover (C : PolygonalComplex.{u, v, w})
    [Fintype C.graph.V] [Fintype C.graph.E] {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (μ₀ : FiniteProbDist C.graph.V) {μ₁ : FiniteProbDist C.graph.E} (hμ₁ : IsRevSymmetric μ₁)
    {α : Cochain1 C (Equiv.Perm (Fin n))} (hα : IsCocycle1 α) {γ : ℝ}
    (hγ : γ ≤ cheeger0 (C.permCover α hα) (C.coverVertDist α hα μ₀) (C.coverDartDist α hα μ₁)) :
    γ / 2 ≤ cochain1Norm (permDistErrWeight n) μ₁ α := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_two : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmin_eq : ∀ i : Fin n,
      min (setProbMass (C.coverVertDist α hα μ₀) (C.coverSheetSet α hα i))
        (1 - setProbMass (C.coverVertDist α hα μ₀) (C.coverSheetSet α hα i)) = (n : ℝ)⁻¹ :=
    fun i ↦ by
      rw [setProbMass_coverSheetSet C α hα μ₀ i, min_eq_left_iff]
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) hn_two]
  have hi_bound : ∀ i : Fin n,
      γ * (n : ℝ)⁻¹ ≤ 2 * (n : ℝ)⁻¹ *
        ∑ e : C.graph.E, μ₁ e * (if (α e)⁻¹ i ≠ i then (1 : ℝ) else 0) := fun i ↦ by
    calc γ * (n : ℝ)⁻¹
        ≤ cheeger0 (C.permCover α hα) (C.coverVertDist α hα μ₀) (C.coverDartDist α hα μ₁) *
            min (setProbMass (C.coverVertDist α hα μ₀) (C.coverSheetSet α hα i))
              (1 - setProbMass (C.coverVertDist α hα μ₀) (C.coverSheetSet α hα i)) := by
          rw [hmin_eq i]; exact mul_le_mul_of_nonneg_right hγ (inv_nonneg.mpr hn_pos.le)
      _ ≤ _ := by
          rw [← cutBoundaryWeight_coverSheetSet C α hα hμ₁ i]
          exact cheeger0_mul_min_le_cutBoundaryWeight (C.permCover α hα)
            (C.coverVertDist α hα μ₀) (C.coverDartDist α hα μ₁) (C.coverSheetSet α hα i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi_bound i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hmul : (n : ℝ) * (γ * (n : ℝ)⁻¹) = γ := by
    rw [← mul_assoc, mul_comm (n : ℝ) γ, mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one]
  rw [hmul] at hsum
  rw [perm_cochain1Norm_eq_avg_sheetIndicator C α μ₁]
  linarith

/-- Fixed-degree covering expansion bound: edge expansion `≥ γ` of connected `n`-sheeted
covers implies `γ / 2 ≤ permConnectedCosystole1 C n μ₁`. -/
theorem half_mul_le_permConnectedCosystole1_of_cheeger0 (C : PolygonalComplex.{u, v, w})
    [Fintype C.graph.V] [Fintype C.graph.E] {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (μ₀ : FiniteProbDist C.graph.V) {μ₁ : FiniteProbDist C.graph.E} (hμ₁ : IsRevSymmetric μ₁)
    (h_ex : ∃ (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α),
      (C.permCover α hα).IsPathConnected ∧ ¬ IsCoboundary1 α)
    {γ : ℝ}
    (hγ : ∀ (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α),
      (C.permCover α hα).IsPathConnected → ¬ IsCoboundary1 α →
      γ ≤ cheeger0 (C.permCover α hα) (C.coverVertDist α hα μ₀) (C.coverDartDist α hα μ₁)) :
    γ / 2 ≤ permConnectedCosystole1 C n μ₁ := by
  obtain ⟨α₀, hα₀, hc₀, hn₀⟩ := h_ex
  refine le_guardedInf ?_ fun _ ⟨α, hα, hc, hn', hEq⟩ ↦
    hEq ▸ half_mul_le_cochain1Norm_of_cheeger0_permCover C hn μ₀ hμ₁ hα (hγ α hα hc hn')
  exact ⟨_, α₀, hα₀, hc₀, hn₀, rfl⟩

/-- Collective covering expansion bound across all sheet numbers `n ≥ 2`: if every connected
finite permutation covering of `C` has $0$-Cheeger constant at least `γ`, then
`γ / 2 ≤ permConnectedCosystole1Sym C μ₁`. -/
theorem half_mul_le_permConnectedCosystole1Sym_of_cheeger0 (C : PolygonalComplex.{u, v, w})
    [Fintype C.graph.V] [Fintype C.graph.E]
    (μ₀ : FiniteProbDist C.graph.V) {μ₁ : FiniteProbDist C.graph.E} (hμ₁ : IsRevSymmetric μ₁)
    (h_ex : ∃ (n : ℕ) (_ : NeZero n) (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α),
      2 ≤ n ∧ (C.permCover α hα).IsPathConnected ∧ ¬ IsCoboundary1 α)
    {γ : ℝ}
    (hγ : ∀ (n : ℕ) [NeZero n] (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α),
      2 ≤ n → (C.permCover α hα).IsPathConnected → ¬ IsCoboundary1 α →
      γ ≤ cheeger0 (C.permCover α hα) (C.coverVertDist α hα μ₀) (C.coverDartDist α hα μ₁)) :
    γ / 2 ≤ permConnectedCosystole1Sym C μ₁ := by
  obtain ⟨n₀, hn0, α₀, hα₀, hle₀, hc₀, hnot₀⟩ := h_ex
  refine le_guardedInf ?_ fun _ ⟨n, hnZ, α, hα, hle, hc, hnot, hEq⟩ ↦
    hEq ▸ half_mul_le_cochain1Norm_of_cheeger0_permCover C hle μ₀ hμ₁ hα (hγ n α hα hle hc hnot)
  exact ⟨_, n₀, hn0, α₀, hα₀, hle₀, hc₀, hnot₀, rfl⟩

end EdgeExpansionCosystole

/-! ### 7. Concrete `[Nontrivial]` Witnesses on `digonComplex` and `circleComplex` -/

section ConcreteWitnesses

/-- `Fintype` instance on `DigonVertex` (`card = 2`). -/
instance instFintypeDigonVertex : Fintype DigonVertex where
  elems := {.left, .right}
  complete v := by cases v <;> simp

instance instNonemptyDigonVertex : Nonempty DigonVertex := ⟨.left⟩

instance instFintypeDigonComplexV : Fintype digonComplex.graph.V := instFintypeDigonVertex

instance instFintypeDigonComplexE : Fintype digonComplex.graph.E :=
  inferInstanceAs (Fintype (Bool × DigonVertex))

instance instFintypeDigonComplexFace : Fintype digonComplex.Face :=
  inferInstanceAs (Fintype Unit)

instance instFintypeCircleComplexV : Fintype circleComplex.graph.V := instFintypeDigonVertex

instance instFintypeCircleComplexE : Fintype circleComplex.graph.E :=
  inferInstanceAs (Fintype (Bool × DigonVertex))

instance instNonemptyCircleComplexE : Nonempty circleComplex.graph.E := ⟨(false, .left)⟩

instance instFintypeCircleComplexFace : Fintype circleComplex.Face :=
  inferInstanceAs (Fintype PEmpty)

/-- Positive `[Nontrivial]` witness on `digonComplex`: because `digonComplex` is simply connected,
its coboundary and cocycle Cheeger constants coincide for every group `G` and weight `w`. -/
theorem digonComplex_coboundaryCheeger1_eq {G : Type z} [Group G] (w : BiInvariantWeight G)
    (μ₁ : FiniteProbDist digonComplex.graph.E) (μ₂ : FiniteProbDist digonComplex.Face) :
    coboundaryCheeger1 digonComplex w μ₁ μ₂ = cheeger1 digonComplex w μ₁ μ₂ :=
  coboundaryCheeger1_eq_cheeger1_of_isSimplyConnected digonComplex isSimplyConnected_digonComplex
    w μ₁ μ₂

/-- Concrete `[Nontrivial]` witness on `circleComplex`: the $\mathbb{F}_2$ $1$-cosystole under the
uniform dart distribution is strictly positive (witnessed by `circleSignCocycle`). -/
theorem circleComplex_cosystole1_zmod2Weight_pos :
    0 < cosystole1 circleComplex zmod2Weight (FiniteProbDist.uniform circleComplex.graph.E) := by
  let μ₁ := FiniteProbDist.uniform circleComplex.graph.E
  rw [cosystole1_zmod2Weight_eq_permDistErrWeight_two, cosystole1_eq_sInf_cochain1Norm]
  let T : Set ℝ := {r : ℝ | ∃ α : Cochain1 circleComplex (Equiv.Perm (Fin 2)),
    IsCocycle1 α ∧ ¬ IsCoboundary1 α ∧ r = cochain1Norm (permDistErrWeight 2) μ₁ α}
  have hne : T.Nonempty := ⟨_, circleSignCocycle, isCocycle1_circleSignCocycle,
    not_isCoboundary1_circleSignCocycle, rfl⟩
  rw [guardedInf_eq_sInf hne]
  have : Finite (Cochain1 circleComplex (Equiv.Perm (Fin 2))) :=
    Finite.of_injective
      (DFunLike.coe : Cochain1 circleComplex (Equiv.Perm (Fin 2)) → _) DFunLike.coe_injective
  have hfin : T.Finite := (Set.finite_univ.image fun α :
      Cochain1 circleComplex (Equiv.Perm (Fin 2)) ↦
      cochain1Norm (permDistErrWeight 2) μ₁ α).subset fun _ ⟨α, _, _, hr⟩ ↦ ⟨α, trivial, hr.symm⟩
  obtain ⟨α, _, hnot, hEq⟩ := hne.csInf_mem hfin
  rw [hEq]
  have hne1 : α ≠ 1 := fun h1 ↦ hnot (h1 ▸ isCoboundary1_one)
  have h0 : cochain1Norm (permDistErrWeight 2) μ₁ α ≠ 0 := fun hz ↦
    hne1 ((cochain1Norm_eq_zero_iff (permDistErrWeight 2) (isFaithful_permDistErrWeight 2)
      FiniteProbDist.isPositive_uniform α).mp hz)
  exact lt_of_le_of_ne (cochain1Norm_nonneg _ μ₁ α) (Ne.symm h0)

/-- Concrete `[Nontrivial]` witness on `circleComplex`: the connected $2$-sheeted permutation
$1$-cosystole under the uniform dart distribution is strictly positive. -/
theorem circleComplex_permConnectedCosystole1_two_pos :
    0 < permConnectedCosystole1 circleComplex 2 (FiniteProbDist.uniform circleComplex.graph.E) := by
  rw [permConnectedCosystole1_two_eq_cosystole1_zmod2Weight circleComplex
    isPathConnected_circleComplex]
  exact circleComplex_cosystole1_zmod2Weight_pos

end ConcreteWitnesses

end TauCeti.PolygonalComplex

end
