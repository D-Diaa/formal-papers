module

public import PaperLib.Analysis.OperatorSpace.BilateralShift
public import PaperLib.Analysis.OperatorSpace.MatrixRange.Basic
public import PaperLib.Analysis.OperatorSpace.MatrixRange.Essential
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Matrix Convex Sets, Noncommutative Realisations, and Simplex Uniqueness

This module develops compact matrix convex sets, noncommutative realisations, minimal and maximal
matrix convex sets $K^{\min}$ and $K^{\max}$, simplex uniqueness, and Smith–Ward geometry under
standard Lean axioms:

1. **Matrix Convexity and Compact Matrix Convexity**:
   `CStarAlgebra.IsMatrixConvex`, `CStarAlgebra.IsCompactMatrixConvex`, and
   `CStarAlgebra.isCompactMatrixConvex_matrixRange`.
2. **Noncommutative Realisations and $K^{\min}$ / $K^{\max}$**:
   `CStarAlgebra.IsNoncommRealisation`, `CStarAlgebra.maxMatrixConvex`,
   `CStarAlgebra.minMatrixConvex`,
   `CStarAlgebra.minMatrixConvex_subset_of_isNoncommRealisation`, and
   `CStarAlgebra.subset_maxMatrixConvex_of_isNoncommRealisation`.
3. **Simplex Uniqueness and Smith–Ward Geometry**:
   `CStarAlgebra.realTupleToComplex`, `CStarAlgebra.minMatrixConvex_eq_maxMatrixConvex_of_simplex`,
   `CStarAlgebra.TupleHasSmithWardProperty`, and `CStarAlgebra.HasSmithWardGeometry`.

## Main declarations

- `CStarAlgebra.IsMatrixConvex`, `CStarAlgebra.IsCompactMatrixConvex`,
  `CStarAlgebra.isCompactMatrixConvex_matrixRange`.
- `CStarAlgebra.IsNoncommRealisation`, `CStarAlgebra.maxMatrixConvex`,
  `CStarAlgebra.minMatrixConvex`,
  `CStarAlgebra.minMatrixConvex_subset_of_isNoncommRealisation`,
  `CStarAlgebra.subset_maxMatrixConvex_of_isNoncommRealisation`.
- `CStarAlgebra.realTupleToComplex`, `CStarAlgebra.minMatrixConvex_eq_maxMatrixConvex_of_simplex`,
  `CStarAlgebra.TupleHasSmithWardProperty`, `CStarAlgebra.HasSmithWardGeometry`.

## Source correspondence

- Matrix-convex sets, noncommutative realisations $K^{\min}$ and $K^{\max}$, simplex uniqueness,
  and Smith–Ward geometry (`minMatrixConvex_eq_maxMatrixConvex_of_simplex`,
  `CStarAlgebra.HasSmithWardGeometry`).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped CStarAlgebra ComplexOrder Matrix

private lemma clusterPt_eq_of_eventually_eq_mr {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {f : α → β} {c c₀ : β}
    (hcl : ClusterPt c (Filter.map f l)) (hev : ∀ᶠ a in l, f a = c₀) : c = c₀ :=
  have ht : Filter.Tendsto id (Filter.map f l) (𝓝 c₀) :=
    tendsto_const_nhds.congr' (Filter.eventually_map.mpr (hev.mono fun _ h ↦ h.symm))
  tendsto_nhds_unique' hcl (Filter.tendsto_id.mono_left inf_le_left) (ht.mono_left inf_le_right)


private def cpOfMatrixCongr {m n : ℕ} (γ : Matrix (Fin m) (Fin n) ℂ) :
    CStarMatrix (Fin m) (Fin m) ℂ →CP CStarMatrix (Fin n) (Fin n) ℂ where
  toLinearMap :=
    { toFun := fun X ↦ CStarMatrix.ofMatrix (γᴴ * CStarMatrix.ofMatrix.symm X * γ)
      map_add' := fun X Y ↦ by
        have h : CStarMatrix.ofMatrix.symm (X + Y) =
            CStarMatrix.ofMatrix.symm X + CStarMatrix.ofMatrix.symm Y := rfl
        rw [h, Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c X ↦ by
        have h : CStarMatrix.ofMatrix.symm (c • X) = c • CStarMatrix.ofMatrix.symm X := rfl
        rw [h, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  map_cstarMatrix_nonneg' k M hM := by
    have heq : M.map (fun X ↦ CStarMatrix.ofMatrix (γᴴ * CStarMatrix.ofMatrix.symm X * γ)) =
        M.map (CStarMatrix.krausMap (fun _ : Unit ↦ CStarMatrix.ofMatrix γ)) := by
      ext i j p q
      change (γᴴ * CStarMatrix.ofMatrix.symm (M i j) * γ) p q =
        (∑ _ : Unit, (CStarMatrix.ofMatrix γ).conjTranspose * M i j * CStarMatrix.ofMatrix γ) p q
      simp [CStarMatrix.sum_apply]
      rfl
    exact heq ▸ (CStarMatrix.krausMap (fun _ : Unit ↦
      CStarMatrix.ofMatrix γ)).map_cstarMatrix_nonneg' k M hM


private lemma properSpace_cstarMatrix_complex (n : ℕ) :
    ProperSpace (CStarMatrix (Fin n) (Fin n) ℂ) := by
  have : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
    Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ) (m := Fin n) (n := Fin n) (A := ℂ))
  exact FiniteDimensional.proper ℂ _


namespace CStarAlgebra

/-!
### Section 3: Matrix Convex Sets, Realisations, $K^{\min}$ / $K^{\max}$, and Smith–Ward Geometry
-/

section MatrixConvexity

/-- A graded family `K : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)` is **matrix
convex** if it is closed under all finite matrix-convex combinations
`i ↦ ∑ j, γ_jᴴ a_j i γ_j` with `∑ j, γ_jᴴ γ_j = 1`, for all `n ≥ 1` and `n_j ≥ 1`. -/
def IsMatrixConvex {d : ℕ}
    (K : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ (n : ℕ), n ≥ 1 →
  ∀ (k : ℕ) (nj : Fin k → ℕ), (∀ j, nj j ≥ 1) →
  ∀ (a : ∀ j : Fin k, Fin d → CStarMatrix (Fin (nj j)) (Fin (nj j)) ℂ),
    (∀ j, a j ∈ K (nj j)) →
  ∀ (γ : ∀ j : Fin k, Matrix (Fin (nj j)) (Fin n) ℂ),
    (∑ j : Fin k, (γ j)ᴴ * γ j) = 1 →
    (fun i : Fin d ↦ ∑ j : Fin k,
      CStarMatrix.ofMatrix ((γ j)ᴴ * CStarMatrix.ofMatrix.symm (a j i) * γ j)) ∈ K n

/-- Definitional unfolding of `CStarAlgebra.IsMatrixConvex`. -/
theorem isMatrixConvex_def {d : ℕ}
    (K : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) :
    IsMatrixConvex K ↔
      ∀ (n : ℕ), n ≥ 1 →
      ∀ (k : ℕ) (nj : Fin k → ℕ), (∀ j, nj j ≥ 1) →
      ∀ (a : ∀ j : Fin k, Fin d → CStarMatrix (Fin (nj j)) (Fin (nj j)) ℂ),
        (∀ j, a j ∈ K (nj j)) →
      ∀ (γ : ∀ j : Fin k, Matrix (Fin (nj j)) (Fin n) ℂ),
        (∑ j : Fin k, (γ j)ᴴ * γ j) = 1 →
        (fun i : Fin d ↦ ∑ j : Fin k,
          CStarMatrix.ofMatrix ((γ j)ᴴ * CStarMatrix.ofMatrix.symm (a j i) * γ j)) ∈ K n :=
  Iff.rfl

/-- Characterization of `CStarAlgebra.IsMatrixConvex`. -/
@[simp, grind =] theorem isMatrixConvex_iff {d : ℕ}
    (K : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) :
    IsMatrixConvex K ↔
      ∀ (n : ℕ), n ≥ 1 →
      ∀ (k : ℕ) (nj : Fin k → ℕ), (∀ j, nj j ≥ 1) →
      ∀ (a : ∀ j : Fin k, Fin d → CStarMatrix (Fin (nj j)) (Fin (nj j)) ℂ),
        (∀ j, a j ∈ K (nj j)) →
      ∀ (γ : ∀ j : Fin k, Matrix (Fin (nj j)) (Fin n) ℂ),
        (∑ j : Fin k, (γ j)ᴴ * γ j) = 1 →
        (fun i : Fin d ↦ ∑ j : Fin k,
          CStarMatrix.ofMatrix ((γ j)ᴴ * CStarMatrix.ofMatrix.symm (a j i) * γ j)) ∈ K n :=
  Iff.rfl

/-- A graded family `K` is **compact matrix convex** if it is matrix convex and each level `K n`
(`n ≥ 1`) is compact. -/
def IsCompactMatrixConvex {d : ℕ}
    (K : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) : Prop :=
  IsMatrixConvex K ∧ ∀ n ≥ 1, IsCompact (K n)

/-- Definitional unfolding of `CStarAlgebra.IsCompactMatrixConvex`. -/
theorem isCompactMatrixConvex_def {d : ℕ}
    (K : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) :
    IsCompactMatrixConvex K ↔ IsMatrixConvex K ∧ ∀ n ≥ 1, IsCompact (K n) := Iff.rfl

/-- Characterization of `CStarAlgebra.IsCompactMatrixConvex`. -/
@[simp, grind =] theorem isCompactMatrixConvex_iff {d : ℕ}
    (K : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) :
    IsCompactMatrixConvex K ↔ IsMatrixConvex K ∧ ∀ n ≥ 1, IsCompact (K n) := Iff.rfl

/-- The matrix range of any finite tuple `x : Fin d → A` is compact matrix convex. -/
theorem isCompactMatrixConvex_matrixRange {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d : ℕ} (x : Fin d → A) :
    IsCompactMatrixConvex (matrixRange x) := by
  refine ⟨?_, ?_⟩
  · intro n _ k nj _ a ha γ hγ
    choose Φ hΦ1 hΦval using fun j : Fin k ↦ mem_matrixRange_iff_exists_ucp_ambient.mp (ha j)
    let Ψ : A →CP CStarMatrix (Fin n) (Fin n) ℂ :=
      { toLinearMap :=
          { toFun := fun u ↦ ∑ j : Fin k, cpOfMatrixCongr (γ j) (Φ j u)
            map_add' := fun u v ↦ by simp only [map_add, Finset.sum_add_distrib]
            map_smul' := fun c u ↦ by
              simp only [map_smul, Finset.smul_sum, RingHom.id_apply] }
        map_cstarMatrix_nonneg' := fun r M hM ↦ by
          have hsum : M.map (fun u ↦ ∑ j : Fin k, cpOfMatrixCongr (γ j) (Φ j u)) =
              ∑ j : Fin k, (M.map (Φ j)).map (cpOfMatrixCongr (γ j)) := by
            ext p q s t; simp [CStarMatrix.sum_apply]
          change 0 ≤ M.map (fun u ↦ ∑ j : Fin k, cpOfMatrixCongr (γ j) (Φ j u))
          rw [hsum]
          exact Finset.sum_nonneg fun j _ ↦
            (cpOfMatrixCongr (γ j)).map_cstarMatrix_nonneg _ ((Φ j).map_cstarMatrix_nonneg M hM) }
    refine mem_matrixRange_iff_exists_ucp_ambient.mpr ⟨Ψ, ?_, fun i ↦ ?_⟩
    · change ∑ j : Fin k,
        CStarMatrix.ofMatrix ((γ j)ᴴ * CStarMatrix.ofMatrix.symm (Φ j 1) * γ j) = 1
      ext p q
      have h1_symm : ∀ j : Fin k,
          CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin (nj j)) (Fin (nj j)) ℂ) = 1 :=
        fun _ ↦ rfl
      simp only [hΦ1, CStarMatrix.sum_apply, CStarMatrix.ofMatrix_apply, h1_symm, Matrix.mul_one]
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M p q) hγ
      rw [Matrix.sum_apply] at h1
      exact h1
    · change ∑ j : Fin k,
        CStarMatrix.ofMatrix ((γ j)ᴴ * CStarMatrix.ofMatrix.symm (Φ j (x i)) * γ j) = _
      simp_rw [hΦval]
  · intro n _
    have : ProperSpace (CStarMatrix (Fin n) (Fin n) ℂ) := properSpace_cstarMatrix_complex n
    let box : Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ) :=
      Set.pi Set.univ fun i : Fin d ↦ Metric.closedBall 0 ‖x i‖
    have hbox_cpct : IsCompact box := isCompact_univ_pi fun i ↦ isCompact_closedBall 0 ‖x i‖
    have hsub : matrixRange x n ⊆ box := fun a ha i _ ↦ by
      simp [Metric.mem_closedBall, dist_zero_right, norm_le_of_mem_matrixRange ha i]
    refine hbox_cpct.of_isClosed_subset ?_ hsub
    -- Show `matrixRange x n` is closed via Tychonoff compactness of UCP maps on `A`.
    rw [← isSeqClosed_iff_isClosed]
    intro u a hu hlim
    choose Φ hΦ1 hΦval using fun m : ℕ ↦ mem_matrixRange_iff_exists_ucp_ambient.mp (hu m)
    have hΦ_bound (m : ℕ) (t : A) : ‖Φ m t‖ ≤ ‖t‖ := by
      have h := (Φ m).norm_apply_le t; rw [hΦ1 m] at h
      have h1 : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
        by_cases hntM : Nontrivial (CStarMatrix (Fin n) (Fin n) ℂ)
        · simp
        · rw [not_nontrivial_iff_subsingleton] at hntM
          rw [Subsingleton.elim (1 : CStarMatrix (Fin n) (Fin n) ℂ) 0]; simp
      exact h.trans (mul_le_of_le_one_left (norm_nonneg t) h1)
    let Kset (t : A) : Set (CStarMatrix (Fin n) (Fin n) ℂ) := Metric.closedBall 0 ‖t‖
    have hK_cpct : IsCompact (Set.pi Set.univ Kset) :=
      isCompact_univ_pi fun t ↦ isCompact_closedBall 0 ‖t‖
    let seq : ℕ → (A → CStarMatrix (Fin n) (Fin n) ℂ) := fun m t ↦ Φ m t
    have hle_p : Filter.map seq atTop ≤ Filter.principal (Set.pi Set.univ Kset) :=
      Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall
        fun m t _ ↦ by simp [Kset, Metric.mem_closedBall, dist_zero_right, seq, hΦ_bound m t]))
    obtain ⟨Ψfun, -, hΨ_cl⟩ := hK_cpct.exists_clusterPt hle_p
    have hcl_map : ∀ {g : (A → CStarMatrix (Fin n) (Fin n) ℂ) → CStarMatrix (Fin n) (Fin n) ℂ},
        Continuous g → ClusterPt (g Ψfun) (Filter.map (fun m ↦ g (seq m)) atTop) := fun {g} hg ↦ by
      have h := hΨ_cl.map hg.continuousAt Filter.tendsto_map
      rwa [Filter.map_map] at h
    let ΨL : A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
      { toFun := Ψfun
        map_add' := fun s t ↦ by
          have hg := hcl_map (g := fun F ↦ F (s + t) - (F s + F t))
            ((continuous_apply (s + t)).sub ((continuous_apply s).add (continuous_apply t)))
          exact sub_eq_zero.mp (clusterPt_eq_of_eventually_eq_mr (c₀ := 0) hg
            (Filter.Eventually.of_forall fun m ↦ by simp [seq, map_add]))
        map_smul' := fun c t ↦ by
          have hg := hcl_map (g := fun F ↦ F (c • t) - c • F t)
            ((continuous_apply (c • t)).sub ((continuous_apply t).const_smul c))
          exact sub_eq_zero.mp (clusterPt_eq_of_eventually_eq_mr (c₀ := 0) hg
            (Filter.Eventually.of_forall fun m ↦ by simp [seq, map_smul])) }
    have hΨ1 : ΨL 1 = 1 :=
      clusterPt_eq_of_eventually_eq_mr (hcl_map (g := fun F ↦ F (1 : A)) (continuous_apply 1))
        (Filter.Eventually.of_forall fun m ↦ hΦ1 m)
    have hΨ_cp : ∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) A), 0 ≤ M → 0 ≤ M.map ΨL := by
      intro r M hM
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
      let qFn : (A → CStarMatrix (Fin n) (Fin n) ℂ) → CStarMatrix (Fin n) (Fin n) ℂ :=
        fun F ↦ ∑ p : Fin r, ∑ q : Fin r, star (v p) * F (M p q) * v q
      have hq_cont : Continuous qFn :=
        continuous_finsetSum Finset.univ fun p _ ↦
          continuous_finsetSum Finset.univ fun q _ ↦
            (continuous_const.mul (continuous_apply (M p q))).mul continuous_const
      exact CStarAlgebra.isClosed_nonneg.closure_subset
        ((hcl_map hq_cont).mem_closure_of_mem (Set.Ici 0) (Filter.eventually_map.mpr
          (Filter.Eventually.of_forall fun m ↦ by
            simpa [qFn, seq] using
              CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ((Φ m).map_cstarMatrix_nonneg M hM) v)))
    refine mem_matrixRange_iff_exists_ucp_ambient.mpr ⟨⟨ΨL, hΨ_cp⟩, hΨ1, fun i ↦ ?_⟩
    have hcl_i : ClusterPt (ΨL (x i)) (Filter.map (fun m ↦ u m i) atTop) := by
      have h := hcl_map (g := fun F ↦ F (x i)) (continuous_apply (x i))
      exact (show (fun m ↦ seq m (x i)) = (fun m ↦ u m i) from funext fun m ↦ hΦval m i) ▸ h
    have ht_i : Tendsto (fun m ↦ u m i) atTop (𝓝 (a i)) :=
      (continuous_apply i).tendsto a |>.comp hlim
    exact tendsto_nhds_unique' hcl_i (Filter.tendsto_id.mono_left inf_le_left)
      (Filter.tendsto_id.mono_left (inf_le_right.trans ht_i))

/-- A compact matrix convex set `Knc` is a **noncommutative realisation** of a classical set
`K : Set (Fin d → ℂ)` if its level-1 slice equals `K` (via `a ↦ (fun i ↦ a i 0 0)`). -/
def IsNoncommRealisation {d : ℕ} (K : Set (Fin d → ℂ))
    (Knc : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) : Prop :=
  IsCompactMatrixConvex Knc ∧
    ∀ a : Fin d → CStarMatrix (Fin 1) (Fin 1) ℂ, a ∈ Knc 1 ↔ (fun i ↦ a i 0 0) ∈ K

/-- Definitional unfolding of `CStarAlgebra.IsNoncommRealisation`. -/
theorem isNoncommRealisation_def {d : ℕ} (K : Set (Fin d → ℂ))
    (Knc : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) :
    IsNoncommRealisation K Knc ↔
      IsCompactMatrixConvex Knc ∧
        ∀ a : Fin d → CStarMatrix (Fin 1) (Fin 1) ℂ, a ∈ Knc 1 ↔ (fun i ↦ a i 0 0) ∈ K := Iff.rfl

/-- Characterization of `CStarAlgebra.IsNoncommRealisation`. -/
@[simp, grind =] theorem isNoncommRealisation_iff {d : ℕ} (K : Set (Fin d → ℂ))
    (Knc : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) :
    IsNoncommRealisation K Knc ↔
      IsCompactMatrixConvex Knc ∧
        ∀ a : Fin d → CStarMatrix (Fin 1) (Fin 1) ℂ, a ∈ Knc 1 ↔ (fun i ↦ a i 0 0) ∈ K := Iff.rfl

/-- The maximal matrix convex set `K^{\max}` over `K : Set (Fin d → ℂ)`: tuples `a` of `n × n`
matrices whose joint numerical range `jointNumericalRange a` is contained in `K`. -/
def maxMatrixConvex {d : ℕ} (K : Set (Fin d → ℂ)) :
    (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ) :=
  fun _ ↦ {a | jointNumericalRange a ⊆ K}

/-- Definitional unfolding of `CStarAlgebra.maxMatrixConvex`. -/
theorem maxMatrixConvex_def {d : ℕ} (K : Set (Fin d → ℂ)) (n : ℕ) :
    maxMatrixConvex K n = {a | jointNumericalRange a ⊆ K} := rfl

/-- Membership characterization for `CStarAlgebra.maxMatrixConvex`. -/
@[simp, grind =] theorem mem_maxMatrixConvex_iff {d n : ℕ} {K : Set (Fin d → ℂ)}
    {a : Fin d → CStarMatrix (Fin n) (Fin n) ℂ} :
    a ∈ maxMatrixConvex K n ↔ jointNumericalRange a ⊆ K := Iff.rfl

/-- The minimal matrix convex set `K^{\min}` over `K : Set (Fin d → ℂ)`: tuples `a` of `n × n`
matrices admitting a finite positive-operator-valued decomposition
`a l = ∑ j, lam j l • h j` with `0 ≤ h j`, `∑ j, h j = 1`, and `lam j ∈ K`. -/
def minMatrixConvex {d : ℕ} (K : Set (Fin d → ℂ)) :
    (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ) :=
  fun n ↦ {a | ∃ (m : ℕ) (h : Fin m → CStarMatrix (Fin n) (Fin n) ℂ)
      (lam : Fin m → (Fin d → ℂ)),
    (∀ j : Fin m, 0 ≤ h j ∧ lam j ∈ K) ∧
    (∑ j : Fin m, h j) = 1 ∧
    ∀ l : Fin d, a l = ∑ j : Fin m, lam j l • h j}

/-- Definitional unfolding of `CStarAlgebra.minMatrixConvex`. -/
theorem minMatrixConvex_def {d : ℕ} (K : Set (Fin d → ℂ)) (n : ℕ) :
    minMatrixConvex K n =
      {a | ∃ (m : ℕ) (h : Fin m → CStarMatrix (Fin n) (Fin n) ℂ)
          (lam : Fin m → (Fin d → ℂ)),
        (∀ j : Fin m, 0 ≤ h j ∧ lam j ∈ K) ∧
        (∑ j : Fin m, h j) = 1 ∧
        ∀ l : Fin d, a l = ∑ j : Fin m, lam j l • h j} := rfl

/-- Membership characterization for `CStarAlgebra.minMatrixConvex`. -/
@[simp, grind =] theorem mem_minMatrixConvex_iff {d n : ℕ} {K : Set (Fin d → ℂ)}
    {a : Fin d → CStarMatrix (Fin n) (Fin n) ℂ} :
    a ∈ minMatrixConvex K n ↔
      ∃ (m : ℕ) (h : Fin m → CStarMatrix (Fin n) (Fin n) ℂ)
        (lam : Fin m → (Fin d → ℂ)),
      (∀ j : Fin m, 0 ≤ h j ∧ lam j ∈ K) ∧
      (∑ j : Fin m, h j) = 1 ∧
      ∀ l : Fin d, a l = ∑ j : Fin m, lam j l • h j := Iff.rfl

private lemma cstarMatrix_unit_vector_state {n : ℕ} (v : Fin n → ℂ)
    (hv : ∑ p : Fin n, star (v p) * v p = 1) :
    ∃ φ ∈ TauCeti.stateSpace (CStarMatrix (Fin n) (Fin n) ℂ),
      ∀ M : CStarMatrix (Fin n) (Fin n) ℂ, φ M = ∑ p, ∑ q, star (v p) * M p q * v q := by
  let fL : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ ∑ p, ∑ q, star (v p) * M p q * v q
      map_add' := fun M N ↦ by
        simp only [CStarMatrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        simp only [CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring }
  have hf_pos : ∀ M : CStarMatrix (Fin n) (Fin n) ℂ, 0 ≤ M → 0 ≤ fL M := fun M hM ↦
    CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM v
  have hf1 : fL 1 = 1 := by
    change ∑ p : Fin n, ∑ q : Fin n, star (v p) * (1 : CStarMatrix (Fin n) (Fin n) ℂ) p q * v q = 1
    have hsum : (∑ p : Fin n, ∑ q : Fin n,
        star (v p) * (1 : CStarMatrix (Fin n) (Fin n) ℂ) p q * v q) =
        ∑ p : Fin n, star (v p) * v p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp.symm]
      · exact fun hp ↦ absurd (Finset.mem_univ p) hp
    exact hsum.trans hv
  let _ : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
    Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ) (m := Fin n) (n := Fin n) (A := ℂ))
  let fc : CStarMatrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
    ⟨fL, fL.continuous_of_finiteDimensional⟩
  exact ⟨StrongDual.toWeakDual fc,
    TauCeti.mem_stateSpace_iff_map_one.mpr ⟨hf_pos, hf1⟩, fun _ ↦ rfl⟩

/-- Every noncommutative realisation `Knc` of `K` contains `minMatrixConvex K` at every level
`n ≥ 1`. -/
theorem minMatrixConvex_subset_of_isNoncommRealisation {d : ℕ} {K : Set (Fin d → ℂ)}
    {Knc : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)}
    (hKnc : IsNoncommRealisation K Knc) {n : ℕ} (hn : n ≥ 1) :
    minMatrixConvex K n ⊆ Knc n := by
  intro a ha
  obtain ⟨m, h, lam, hpos_mem, hsum1, ha_eq⟩ := ha
  choose R hR using fun j : Fin m ↦ CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hpos_mem j).1
  -- Expand each `h j = ∑ p : Fin n, (γ_{j,p})ᴴ * γ_{j,p}` where
  -- `γ_{j,p} : Matrix (Fin 1) (Fin n) ℂ` is the `p`-th row of `R j`.
  let idx := Fin m × Fin n
  let e : idx ≃ Fin (m * n) := finProdFinEquiv
  let nj : Fin (m * n) → ℕ := fun _ ↦ 1
  let aPt : ∀ s : Fin (m * n), Fin d → CStarMatrix (Fin 1) (Fin 1) ℂ :=
    fun s l ↦ CStarMatrix.toOneByOne (Fin 1) ℂ ℂ (lam (e.symm s).1 l)
  have haPt_mem (s : Fin (m * n)) : aPt s ∈ Knc 1 :=
    (hKnc.2 (aPt s)).mpr (hpos_mem (e.symm s).1).2
  let γ : ∀ s : Fin (m * n), Matrix (Fin 1) (Fin n) ℂ :=
    fun s _ q ↦ R (e.symm s).1 (e.symm s).2 q
  have hγ_sum : (∑ s : Fin (m * n), (γ s)ᴴ * γ s) = 1 := by
    ext p q
    rw [Matrix.sum_apply, ← e.sum_comp]
    have hterm (j : Fin m) (r : Fin n) :
        ((γ (e (j, r)))ᴴ * γ (e (j, r))) p q = star (R j r p) * R j r q := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      dsimp only [γ]
      rw [e.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hsub : (∑ x : Fin m, ∑ y : Fin n, ((γ (e (x, y)))ᴴ * γ (e (x, y))) p q) =
        ∑ x : Fin m, ∑ y : Fin n, star (R x y p) * R x y q :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hterm x y
    rw [hsub]
    have hinner (j : Fin m) : (∑ r : Fin n, star (R j r p) * R j r q) = h j p q := by
      rw [hR j, CStarMatrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [CStarMatrix.star_apply]
    simp_rw [hinner]
    change _ = (1 : CStarMatrix (Fin n) (Fin n) ℂ) p q
    rw [← CStarMatrix.sum_apply, hsum1]
  have hcomb := hKnc.1.1 n hn (m * n) nj (fun _ ↦ le_rfl) aPt haPt_mem γ hγ_sum
  convert hcomb using 1
  funext l
  rw [ha_eq l]
  ext p q
  rw [CStarMatrix.sum_apply, CStarMatrix.sum_apply, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [CStarMatrix.smul_apply, smul_eq_mul, hR j, CStarMatrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  dsimp only [γ, aPt]
  rw [e.symm_apply_apply]
  have h11 (z : ℂ) : (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ z) 0 0 = z := rfl
  rw [h11]
  change lam j l * (star (R j r p) * R j r q) = star (R j r p) * lam j l * R j r q
  ring

/-- Every noncommutative realisation `Knc` of `K` is contained in `maxMatrixConvex K` at every
level `n ≥ 1`. -/
theorem subset_maxMatrixConvex_of_isNoncommRealisation {d : ℕ} {K : Set (Fin d → ℂ)}
    {Knc : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)}
    (hKnc : IsNoncommRealisation K Knc) {n : ℕ} (hn : n ≥ 1) :
    Knc n ⊆ maxMatrixConvex K n := by
  intro a ha z hz
  obtain ⟨φ, hφ, hφval⟩ := hz
  let φL : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ := (WeakDual.toStrongDual φ).toLinearMap
  have hφ_pos : ∀ M : CStarMatrix (Fin n) (Fin n) ℂ, 0 ≤ M → 0 ≤ φL M :=
    fun M hM ↦ TauCeti.map_nonneg_of_mem_stateSpace hφ hM
  -- Let `ρ : CStarMatrix (Fin n) (Fin n) ℂ` be the density matrix `ρ i j = φ (stdBasis j i)`.
  let ρ : CStarMatrix (Fin n) (Fin n) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ φ (CStarMatrix.stdBasis j i))
  have hρ_nn : 0 ≤ ρ := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
    have hsum : (∑ i : Fin n, ∑ j : Fin n, star (v i) * ρ i j * v j) =
        φL (CStarMatrix.ofMatrix (Matrix.of fun j i ↦ star (v i) * v j)) := by
      have hmat : CStarMatrix.ofMatrix (Matrix.of fun j i ↦ star (v i) * v j) =
          ∑ i : Fin n, ∑ j : Fin n, (star (v i) * v j) • CStarMatrix.stdBasis j i := by
        ext p q
        simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.sum_apply,
          CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply, smul_eq_mul]
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single p]
          · simp
          · intro j _ hjp; simp [hjp]
          · exact fun hp ↦ absurd (Finset.mem_univ p) hp
        · intro i _ hiq; exact Finset.sum_eq_zero fun j _ ↦ by simp [hiq]
        · exact fun hq ↦ absurd (Finset.mem_univ q) hq
      rw [hmat]; simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        change star (v i) * φ (CStarMatrix.stdBasis j i) * v j =
          star (v i) * v j * φ (CStarMatrix.stdBasis j i); ring
    rw [hsum]
    refine hφ_pos _ ?_
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
    have hsq : (∑ p : Fin n, ∑ q : Fin n,
          star (w p) * (CStarMatrix.ofMatrix (Matrix.of fun j i ↦ star (v i) * v j)) p q * w q) =
        star (∑ q : Fin n, star (v q) * w q) * (∑ q : Fin n, star (v q) * w q) := by
      simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, star_sum, star_mul, star_star,
        Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    exact hsq ▸ star_mul_self_nonneg _
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ_nn
  -- Apply matrix convexity of `Knc` to column vectors `γ r p 0 = star (R r p)`.
  let γ : ∀ _r : Fin n, Matrix (Fin n) (Fin 1) ℂ := fun r p _ ↦ star (R r p)
  have hγ_sum : (∑ r : Fin n, (γ r)ᴴ * γ r) = 1 := by
    ext p q
    have hp : p = 0 := Subsingleton.elim p 0; have hq : q = 0 := Subsingleton.elim q 0
    subst hp hq
    rw [Matrix.sum_apply]
    have hterm (r : Fin n) : ((γ r)ᴴ * γ r) 0 0 = ∑ i : Fin n, star (R r i) * R r i := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_apply]
      dsimp only [γ]
      rw [star_star, mul_comm]
    simp_rw [hterm]; rw [Finset.sum_comm]
    have hdiag (i : Fin n) : (∑ r : Fin n, star (R r i) * R r i) = ρ i i := by
      rw [hR, CStarMatrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [CStarMatrix.star_apply]
    simp_rw [hdiag]
    have h1 : (∑ i : Fin n, φ (CStarMatrix.stdBasis i i)) = 1 := by
      rw [← map_sum, ← CStarMatrix.one_eq_sum_stdBasis]
      exact TauCeti.map_one_of_mem_stateSpace hφ
    simpa [ρ] using h1
  have hcomb := hKnc.1.1 1 le_rfl n (fun _ ↦ n) (fun _ ↦ hn) (fun _ ↦ a) (fun _ ↦ ha) γ hγ_sum
  have hz_eq : (fun l : Fin d ↦ (∑ r : Fin n,
      CStarMatrix.ofMatrix ((γ r)ᴴ * CStarMatrix.ofMatrix.symm (a l) * γ r)) 0 0) = z := by
    funext l
    rw [← hφval l]
    have hlexp : a l = ∑ i : Fin n, ∑ j : Fin n, a l i j • CStarMatrix.stdBasis i j :=
      CStarMatrix.matrix_eq_sum_stdBasis (a l)
    have hφa : φ (a l) = ∑ i : Fin n, ∑ j : Fin n, a l i j * ρ j i := by
      conv_lhs => rw [hlexp]
      simp only [map_sum, map_smul, smul_eq_mul]; rfl
    rw [hφa, CStarMatrix.sum_apply]
    have hterm (r : Fin n) :
        CStarMatrix.ofMatrix ((γ r)ᴴ * CStarMatrix.ofMatrix.symm (a l) * γ r) 0 0 =
        ∑ i : Fin n, ∑ j : Fin n, a l i j * (star (R r j) * R r i) := by
      rw [CStarMatrix.ofMatrix_apply, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply]
      dsimp only [γ]
      simp_rw [star_star, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [hR, CStarMatrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [CStarMatrix.star_apply]
  exact hz_eq ▸ (hKnc.2 _).mp hcomb

/-- Embed a real tuple `Fin d → ℝ` into `Fin d → ℂ`. -/
def realTupleToComplex {d : ℕ} (v : Fin d → ℝ) : Fin d → ℂ := fun i ↦ (v i : ℂ)

/-- Evaluation formula for `CStarAlgebra.realTupleToComplex`. -/
@[simp, grind =] theorem realTupleToComplex_apply {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    realTupleToComplex v i = (v i : ℂ) := rfl

private lemma affineIndependent_barycentric_linear_maps {m d : ℕ}
    {v : Fin (m + 1) → (Fin d → ℝ)} (hv : AffineIndependent ℝ v) :
    ∃ (c : Fin (m + 1) → ℝ) (ℓ : Fin (m + 1) → (Fin d → ℝ) →ₗ[ℝ] ℝ),
      (∀ k : Fin (m + 1), c k + ℓ k (v k) = 1) ∧
      (∀ k j : Fin (m + 1), k ≠ j → c k + ℓ k (v j) = 0) ∧
      (∀ w : Fin d → ℝ, (∑ k : Fin (m + 1), (c k + ℓ k w)) = 1) ∧
      (∀ w ∈ convexHull ℝ (Set.range v),
        (∀ k : Fin (m + 1), 0 ≤ c k + ℓ k w) ∧
        w = ∑ k : Fin (m + 1), (c k + ℓ k w) • v k) := by
  let v0 : Fin d → ℝ := v 0
  let u : Fin m → (Fin d → ℝ) := fun r ↦ v r.succ - v0
  have hu_li : LinearIndependent ℝ u := by
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v (0 : Fin (m + 1))).mp hv
    let e : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
      { toFun := fun r ↦ ⟨r.succ, Fin.succ_ne_zero r⟩
        invFun := fun x ↦ x.1.pred x.2
        left_inv := fun r ↦ Fin.pred_succ r
        right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
    exact hli.comp e e.injective
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Fintype.linearCombination ℝ u
  have hT_ker : LinearMap.ker T = ⊥ :=
    LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hu_li)
  obtain ⟨S, hST⟩ := T.exists_leftInverse_of_injective hT_ker
  have hSu (r : Fin m) : S (u r) = Pi.single r (1 : ℝ) := by
    have h1 := LinearMap.congr_fun hST (Pi.single r (1 : ℝ))
    have hTu : T (Pi.single r (1 : ℝ)) = u r := by
      simp [T, Fintype.linearCombination_apply, Pi.single_apply]
    simpa [hTu] using h1
  let ℓsucc (r : Fin m) : (Fin d → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj r).comp S
  let ℓ0 : (Fin d → ℝ) →ₗ[ℝ] ℝ := -(∑ r : Fin m, ℓsucc r)
  let ℓ : Fin (m + 1) → (Fin d → ℝ) →ₗ[ℝ] ℝ := Fin.cases ℓ0 ℓsucc
  let c : Fin (m + 1) → ℝ := Fin.cases (1 - ℓ0 v0) (fun r ↦ -(ℓsucc r v0))
  have hval (k : Fin (m + 1)) (w : Fin d → ℝ) :
      c k + ℓ k w = Fin.cases (1 + ℓ0 (w - v0)) (fun r ↦ ℓsucc r (w - v0)) k := by
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.cases_zero, c, ℓ, map_sub]; ring
    · intro r; simp only [Fin.cases_succ, c, ℓ, map_sub]; ring
  have hsum_all (w : Fin d → ℝ) : (∑ k : Fin (m + 1), (c k + ℓ k w)) = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [hval, Fin.cases_zero, Fin.cases_succ, ℓ0, LinearMap.neg_apply, LinearMap.sum_apply]
    ring
  have hkronecker (k j : Fin (m + 1)) : c k + ℓ k (v j) = if k = j then 1 else 0 := by
    rw [hval]
    refine Fin.cases ?_ ?_ j
    · refine Fin.cases ?_ ?_ k
      · simp [v0]
      · intro r; simp [v0]
    · intro s
      have hs : v s.succ - v0 = u s := rfl
      refine Fin.cases ?_ ?_ k
      · simp only [Fin.cases_zero, hs, ℓ0, LinearMap.neg_apply, LinearMap.sum_apply,
          ℓsucc, LinearMap.comp_apply, LinearMap.proj_apply, hSu s,
          Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          (Fin.succ_ne_zero s).symm]; ring
      · intro r
        simp only [Fin.cases_succ, hs, ℓsucc, LinearMap.comp_apply, LinearMap.proj_apply,
          hSu s, Pi.single_apply, Fin.succ_inj]
  refine ⟨c, ℓ, fun k ↦ by simp [hkronecker], fun k j hkj ↦ by simp [hkronecker, hkj],
    hsum_all, fun w hw ↦ ?_⟩
  rw [convexHull_range_eq_exists_affineCombination] at hw
  obtain ⟨s, wt, hwt_nn, hwt_sum, rfl⟩ := hw
  let wt' : Fin (m + 1) → ℝ := fun j ↦ if j ∈ s then wt j else 0
  have hwt'_nn (j : Fin (m + 1)) : 0 ≤ wt' j := by
    dsimp only [wt']; split_ifs with hj
    · exact hwt_nn j hj
    · exact le_rfl
  have hwt'_sum : ∑ j : Fin (m + 1), wt' j = 1 := by
    rw [← hwt_sum]; simp [wt', Finset.sum_ite_mem]
  have hw_eq : s.affineCombination ℝ v wt = ∑ j : Fin (m + 1), wt' j • v j := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt_sum]
    simp [wt', Finset.sum_ite_mem]
  have hcoord_eq (k : Fin (m + 1)) : c k + ℓ k (∑ j : Fin (m + 1), wt' j • v j) = wt' k := by
    calc c k + ℓ k (∑ j : Fin (m + 1), wt' j • v j)
      _ = (∑ j : Fin (m + 1), wt' j) * c k + ∑ j : Fin (m + 1), wt' j * ℓ k (v j) := by
          rw [hwt'_sum, one_mul, map_sum]; simp [map_smul, smul_eq_mul]
      _ = ∑ j : Fin (m + 1), wt' j * (c k + ℓ k (v j)) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin (m + 1), wt' j * (if k = j then 1 else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hkronecker]
      _ = wt' k := by simp
  rw [hw_eq]
  exact ⟨fun k ↦ by rw [hcoord_eq k]; exact hwt'_nn k,
    by simp_rw [hcoord_eq]⟩

/-- **Simplex uniqueness of noncommutative realisations**: for any affinely independent family
`v : Fin (m + 1) → (Fin d → ℝ)`, letting `K` be the real simplex `convexHull ℝ (Set.range v)`
embedded into `Fin d → ℂ`, the minimal and maximal matrix convex sets coincide at every level
`n : ℕ`: `minMatrixConvex K n = maxMatrixConvex K n`. -/
theorem minMatrixConvex_eq_maxMatrixConvex_of_simplex {m d : ℕ}
    {v : Fin (m + 1) → (Fin d → ℝ)} (hv : AffineIndependent ℝ v) {n : ℕ} :
    let K : Set (Fin d → ℂ) := realTupleToComplex '' convexHull ℝ (Set.range v)
    minMatrixConvex K n = maxMatrixConvex K n := by
  intro K
  have hK_conv : Convex ℝ K := by
    let f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ) :=
      { toFun := realTupleToComplex
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
    exact (convex_convexHull ℝ (Set.range v)).linear_image f
  refine Set.Subset.antisymm ?_ ?_
  · -- `minMatrixConvex K n ⊆ maxMatrixConvex K n` directly from convex combinations in `K`.
    intro a ha z hz
    obtain ⟨r, h, lam, hpos, hsum1, ha_eq⟩ := ha
    obtain ⟨φ, hφ, hφval⟩ := hz
    let wt : Fin r → ℝ := fun j ↦ (φ (h j)).re
    have hwt_nn (j : Fin r) : 0 ≤ wt j :=
      (Complex.le_def.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ (hpos j).1)).1
    have hφh_real (j : Fin r) : φ (h j) = (wt j : ℂ) := by
      have him := (Complex.le_def.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ (hpos j).1)).2
      exact Complex.ext rfl (by simpa using him.symm)
    have hwt_sum : ∑ j : Fin r, wt j = 1 := by
      have h1 : (∑ j : Fin r, φ (h j)) = 1 := by
        rw [← map_sum, hsum1]; exact TauCeti.map_one_of_mem_stateSpace hφ
      have hre := congrArg Complex.re h1
      simpa [wt] using hre
    have hz_eq : z = ∑ j : Fin r, wt j • lam j := by
      funext l
      rw [← hφval l, ha_eq l, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, hφh_real j, Pi.smul_apply, Complex.real_smul, mul_comm]
    rw [hz_eq]
    exact hK_conv.sum_mem (fun j _ ↦ hwt_nn j) hwt_sum (fun j _ ↦ (hpos j).2)
  · -- `maxMatrixConvex K n ⊆ minMatrixConvex K n` via barycentric coordinates.
    intro a ha
    obtain ⟨c, ℓ, -, -, hsum_all, hbary⟩ := affineIndependent_barycentric_linear_maps hv
    -- Expand each `ℓ k : (Fin d → ℝ) →ₗ[ℝ] ℝ` as `ℓ k w = ∑ l : Fin d, α k l * w l`.
    let α : Fin (m + 1) → Fin d → ℝ := fun k l ↦ ℓ k (Pi.single l 1)
    have hℓ_eq (k : Fin (m + 1)) (w : Fin d → ℝ) : ℓ k w = ∑ l : Fin d, α k l * w l := by
      have hw : w = ∑ l : Fin d, w l • Pi.single l (1 : ℝ) := by
        funext i; simp [Pi.single_apply]
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, smul_eq_mul, α]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    -- Define `h k = (c k : ℂ) • 1 + ∑ l : Fin d, (α k l : ℂ) • a l` in `M_n(ℂ)`.
    let h : Fin (m + 1) → CStarMatrix (Fin n) (Fin n) ℂ :=
      fun k ↦ (c k : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) ℂ) +
        ∑ l : Fin d, (α k l : ℂ) • a l
    have hstate_real (φ : WeakDual ℂ (CStarMatrix (Fin n) (Fin n) ℂ))
        (hφ : φ ∈ TauCeti.stateSpace (CStarMatrix (Fin n) (Fin n) ℂ)) :
        ∃ w ∈ convexHull ℝ (Set.range v), ∀ l : Fin d, φ (a l) = (w l : ℂ) := by
      have hmem : (fun l ↦ φ (a l)) ∈ K := ha ⟨φ, hφ, fun _ ↦ rfl⟩
      obtain ⟨w, hw, hweq⟩ := hmem
      exact ⟨w, hw, fun l ↦ (congrFun hweq l).symm⟩
    have hstate_hk (k : Fin (m + 1)) (φ : WeakDual ℂ (CStarMatrix (Fin n) (Fin n) ℂ))
        (hφ : φ ∈ TauCeti.stateSpace (CStarMatrix (Fin n) (Fin n) ℂ)) :
        ∃ w ∈ convexHull ℝ (Set.range v), φ (h k) = ((c k + ℓ k w : ℝ) : ℂ) := by
      obtain ⟨w, hw, hwa⟩ := hstate_real φ hφ
      refine ⟨w, hw, ?_⟩
      simp only [h, map_add, map_smul, map_sum, TauCeti.map_one_of_mem_stateSpace hφ, smul_eq_mul,
        mul_one, hwa, hℓ_eq k w, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
    -- Show `0 ≤ h k` for every `k` using `TauCeti.nonneg_iff_forall_stateSpace_nonneg`.
    have hh_nn (k : Fin (m + 1)) : 0 ≤ h k := by
      refine TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun φ hφ ↦ ?_
      obtain ⟨w, hw, hφk⟩ := hstate_hk k φ hφ
      rw [hφk]
      simpa [Complex.le_def] using (hbary w hw).1 k
    -- Show `∑ k, h k = 1` using state separation `nonneg_iff_forall_stateSpace_nonneg`.
    have hsum_h : (∑ k : Fin (m + 1), h k) = 1 := by
      let D : CStarMatrix (Fin n) (Fin n) ℂ := (∑ k : Fin (m + 1), h k) - 1
      have hD_zero (φ : WeakDual ℂ (CStarMatrix (Fin n) (Fin n) ℂ))
          (hφ : φ ∈ TauCeti.stateSpace (CStarMatrix (Fin n) (Fin n) ℂ)) : φ D = 0 := by
        obtain ⟨w, -, hwa⟩ := hstate_real φ hφ
        have hsum_φ : ∑ k : Fin (m + 1), φ (h k) = 1 := by
          have hterm (k : Fin (m + 1)) : φ (h k) = ((c k + ℓ k w : ℝ) : ℂ) := by
            simp only [h, map_add, map_smul, map_sum, TauCeti.map_one_of_mem_stateSpace hφ,
              smul_eq_mul, mul_one, hwa, hℓ_eq k w, Complex.ofReal_add, Complex.ofReal_sum,
              Complex.ofReal_mul]
          simp_rw [hterm, ← Complex.ofReal_sum, hsum_all w, Complex.ofReal_one]
        simp only [D, map_sub, map_sum, hsum_φ, TauCeti.map_one_of_mem_stateSpace hφ, sub_self]
      have hD1 : 0 ≤ D := TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun φ hφ ↦ by
        rw [hD_zero φ hφ]
      have hD2 : 0 ≤ -D := TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun φ hφ ↦ by
        rw [map_neg, hD_zero φ hφ, neg_zero]
      exact sub_eq_zero.mp (le_antisymm (neg_nonneg.mp hD2) hD1)
    -- Show `a l = ∑ k, (v k l : ℂ) • h k` using state separation.
    have ha_decomp (l : Fin d) :
        a l = ∑ k : Fin (m + 1), realTupleToComplex (v k) l • h k := by
      let D : CStarMatrix (Fin n) (Fin n) ℂ :=
        a l - ∑ k : Fin (m + 1), realTupleToComplex (v k) l • h k
      have hD_zero (φ : WeakDual ℂ (CStarMatrix (Fin n) (Fin n) ℂ))
          (hφ : φ ∈ TauCeti.stateSpace (CStarMatrix (Fin n) (Fin n) ℂ)) : φ D = 0 := by
        obtain ⟨w, hw, hwa⟩ := hstate_real φ hφ
        have hterm (k : Fin (m + 1)) : φ (h k) = ((c k + ℓ k w : ℝ) : ℂ) := by
          simp only [h, map_add, map_smul, map_sum, TauCeti.map_one_of_mem_stateSpace hφ,
            smul_eq_mul, mul_one, hwa, hℓ_eq k w, Complex.ofReal_add, Complex.ofReal_sum,
            Complex.ofReal_mul]
        have hw_l : w l = ∑ k : Fin (m + 1), (c k + ℓ k w) * v k l := by
          have hw_eq := congrFun (hbary w hw).2 l
          simpa [Finset.sum_apply, smul_eq_mul] using hw_eq
        simp only [D, map_sub, map_sum, map_smul, smul_eq_mul, hwa l, hterm,
          realTupleToComplex_apply]
        rw [hw_l, Complex.ofReal_sum]
        have hsum_eq : (∑ k : Fin (m + 1), ((v k l : ℂ) * ((c k + ℓ k w : ℝ) : ℂ))) =
            ∑ k : Fin (m + 1), (((c k + ℓ k w) * v k l : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Complex.ofReal_mul, mul_comm]
        rw [hsum_eq, sub_self]
      have hD1 : 0 ≤ D := TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun φ hφ ↦ by
        rw [hD_zero φ hφ]
      have hD2 : 0 ≤ -D := TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun φ hφ ↦ by
        rw [map_neg, hD_zero φ hφ, neg_zero]
      exact sub_eq_zero.mp (le_antisymm (neg_nonneg.mp hD2) hD1)
    refine ⟨m + 1, h, fun k ↦ realTupleToComplex (v k),
      fun k ↦ ⟨hh_nn k, ⟨v k, subset_convexHull ℝ (Set.range v) ⟨k, rfl⟩, rfl⟩⟩,
      hsum_h, ha_decomp⟩

/-- A `d`-tuple `x : Fin d → (Ell2 →L[ℂ] Ell2)` has the **Smith–Ward property** if there exists a
compact perturbation `k : Fin d → (Ell2 →L[ℂ] Ell2)` whose full matrix range equals the essential
matrix range of `x` at every level `n ≥ 1`. -/
def TupleHasSmithWardProperty {d : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2)) : Prop :=
  ∃ k : Fin d → (Ell2 →L[ℂ] Ell2),
    (∀ i : Fin d, IsCompactOperator (k i)) ∧
    ∀ n ≥ 1, essentialMatrixRange x n = matrixRange (x + k) n

/-- Definitional unfolding of `CStarAlgebra.TupleHasSmithWardProperty`. -/
theorem tupleHasSmithWardProperty_def {d : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2)) :
    TupleHasSmithWardProperty x ↔
      ∃ k : Fin d → (Ell2 →L[ℂ] Ell2),
        (∀ i : Fin d, IsCompactOperator (k i)) ∧
        ∀ n ≥ 1, essentialMatrixRange x n = matrixRange (x + k) n := Iff.rfl

/-- Characterization of `CStarAlgebra.TupleHasSmithWardProperty`. -/
@[simp, grind =] theorem tupleHasSmithWardProperty_iff {d : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2)) :
    TupleHasSmithWardProperty x ↔
      ∃ k : Fin d → (Ell2 →L[ℂ] Ell2),
        (∀ i : Fin d, IsCompactOperator (k i)) ∧
        ∀ n ≥ 1, essentialMatrixRange x n = matrixRange (x + k) n := Iff.rfl

/-- A matrix convex set `Knc` has **Smith–Ward geometry** if every operator tuple
`x : Fin d → (Ell2 →L[ℂ] Ell2)` whose essential matrix range equals `Knc` at all levels `n ≥ 1`
satisfies `TupleHasSmithWardProperty x`. -/
def HasSmithWardGeometry {d : ℕ}
    (Knc : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ x : Fin d → (Ell2 →L[ℂ] Ell2),
    (∀ n ≥ 1, essentialMatrixRange x n = Knc n) → TupleHasSmithWardProperty x

/-- Definitional unfolding of `CStarAlgebra.HasSmithWardGeometry`. -/
theorem hasSmithWardGeometry_def {d : ℕ}
    (Knc : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) :
    HasSmithWardGeometry Knc ↔
      ∀ x : Fin d → (Ell2 →L[ℂ] Ell2),
        (∀ n ≥ 1, essentialMatrixRange x n = Knc n) → TupleHasSmithWardProperty x := Iff.rfl

/-- Characterization of `CStarAlgebra.HasSmithWardGeometry`. -/
@[simp, grind =] theorem hasSmithWardGeometry_iff {d : ℕ}
    (Knc : (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ)) :
    HasSmithWardGeometry Knc ↔
      ∀ x : Fin d → (Ell2 →L[ℂ] Ell2),
        (∀ n ≥ 1, essentialMatrixRange x n = Knc n) → TupleHasSmithWardProperty x := Iff.rfl

end MatrixConvexity

end CStarAlgebra

end
