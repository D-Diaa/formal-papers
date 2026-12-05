module

public import PaperLib.Optimization.Benders.IntegerLShaped

/-!
# Binary Lagrangian Cuts, Zou--Ahmed--Sun Duality, and Finite Decomposition Convergence

Optimization infrastructure over `ℝ` for two-stage stochastic mixed-integer programs with
binary first-stage state variables (Zou--Ahmed--Sun 2019; Yang--Rhodes--Yang--Roald--Ntaimo 2023):

1. **Binary Lagrangian relaxation**: `lagrangianRelaxation f zHat lam` minimizing
   `f z + lam ⬝ᵥ (zHat - z)` over binary vectors `z : ι → ℝ`, establishing boundedness below,
   infimal characterization, attainment at a binary vector, weak-duality bound
   `lagrangianRelaxation f zHat lam ≤ f zHat`, concavity, and continuity in `lam`.
2. **Lagrangian optimality cuts & Zou--Ahmed--Sun strong duality**: `lagrangianCut v lam zHat z`,
   exactness at `zHat`, Benders cut validity (`IsBendersCut`) on `{z | IsBinaryVec z}`, the
   binary penalty identity `(fun i ↦ M * (2 * zHat i - 1)) ⬝ᵥ (zHat - z) = M * H` (`H` the
   binary Hamming gap), exactness and global dual optimality of the Zou--Ahmed--Sun penalty
   multiplier, supremum representation `sSup (Set.range (lagrangianRelaxation f zHat)) = f zHat`,
   and equivalence with the joint-space MILP Lagrangian relaxation via `infimalValue`.
3. **Multi-scenario Lagrangian master & finite binary decomposition convergence**: clean predicate
   `LagrangianMasterFeasible`, `masterCutFeasibleSet`, `lagrangianMasterObj`,
   `lagrangianMasterLowerBound`, lower-bound and cut-monotonicity properties, and finite
   convergence `lagrangian_decomposition_finite_termination` (monotone lower bounds, antitone
   upper bounds, non-repetition of non-terminal binary states, `nonterm.ncard ≤ 2 ^ card ι₀`,
   global optimality at a repeat index `T ≤ 2 ^ card ι₀`, and relative-gap inclusion).
4. **Wait-and-see, stochastic, and robust ordering**: `ws_le_stochastic_le_robust` ordering the
   wait-and-see expectation, two-stage stochastic optimum, and min-max robust optimum.
5. **Non-vacuity & sharpness witnesses**: `Fin 2` witnesses for nonconvex binary recourse with a
   strict `lam = 0` relaxation gap closed by the Zou--Ahmed--Sun multiplier, a concrete 2-step
   finite decomposition convergence trajectory, and strict `WS < SP < RO` separation.

## Main declarations

- **Binary Lagrangian relaxation**: `lagrangianRelaxation`, `lagrangianRelaxation_def`,
  `lagrangianRelaxation_apply`, `bddBelow_lagrangianRelaxationImage`, `lagrangianRelaxation_le`,
  `le_lagrangianRelaxation`, `exists_isBinaryVec_lagrangianRelaxation_eq`,
  `lagrangianRelaxation_le_self`, `concaveOn_lagrangianRelaxation`,
  `continuous_lagrangianRelaxation`.
- **Lagrangian cuts & Zou--Ahmed--Sun strong duality**: `lagrangianCut`, `lagrangianCut_def`,
  `lagrangianCut_apply`, `lagrangianCut_self`, `isBendersCut_lagrangianCut`,
  `lagrangianCut_isBendersCut_of_le`, `binaryPenalty_dotProduct_sub`,
  `lagrangianRelaxation_binaryPenalty_eq`, `exists_lagrangianRelaxation_eq_self`,
  `sSup_range_lagrangianRelaxation_eq`, `bddBelow_lagrangianRelaxation_joint`,
  `lagrangianRelaxation_infimalValue_eq`.
- **Multi-scenario master & finite decomposition convergence**: `LagrangianMasterFeasible`,
  `lagrangianMasterFeasible_def`, `lagrangianMasterFeasible_iff`, `masterCutFeasibleSet`,
  `masterCutFeasibleSet_def`, `mem_masterCutFeasibleSet_iff`, `lagrangianMasterObj`,
  `lagrangianMasterObj_def`, `lagrangianMasterObj_apply`, `lagrangianMasterLowerBound`,
  `lagrangianMasterLowerBound_def`, `lagrangianMasterLowerBound_apply`,
  `lagrangianMasterFeasible_self`, `isMinOn_lagrangianMaster_le_true_obj`,
  `lagrangianMasterLowerBound_le_true_obj`, `lagrangianMasterLowerBound_mono_cuts`,
  `lagrangian_decomposition_finite_termination`.
- **Wait-and-see, stochastic, and robust bounds**: `waitAndSee_le_stochastic`,
  `stochastic_le_robust`, `ws_le_stochastic_le_robust`.
- **Non-vacuity & sharpness witnesses**:
  `exists_nontrivial_lagrangianRelaxation_strict_gap_and_exact`,
  `exists_nontrivial_lagrangian_decomposition_two_step`,
  `exists_nontrivial_ws_lt_stochastic_lt_robust`.
-/

public section

open Optimization

namespace PaperLib.Optimization

/-! ### 1. Binary Lagrangian relaxation -/

private noncomputable def binaryVecFinset (ι : Type*) [Finite ι] : Finset (ι → ℝ) :=
  (finite_isBinaryVec ι).toFinset

private lemma mem_binaryVecFinset_iff {ι : Type*} [Finite ι] {z : ι → ℝ} :
    z ∈ binaryVecFinset ι ↔ IsBinaryVec z :=
  (finite_isBinaryVec ι).mem_toFinset

private lemma binaryVecFinset_nonempty {ι : Type*} [Finite ι] : (binaryVecFinset ι).Nonempty :=
  ⟨0, mem_binaryVecFinset_iff.mpr isBinaryVec_zero⟩

section BinaryLagrangianRelaxation

variable {ι : Type*} [Fintype ι]

/-- Binary Lagrangian relaxation of `f : (ι → ℝ) → ℝ` around reference point `zHat` with
multiplier `lam`, minimizing `f z + lam ⬝ᵥ (zHat - z)` over all binary vectors `z ∈ {0, 1}^ι`. -/
noncomputable def lagrangianRelaxation (f : (ι → ℝ) → ℝ) (zHat lam : ι → ℝ) : ℝ :=
  sInf ((fun z ↦ f z + lam ⬝ᵥ (zHat - z)) '' {z : ι → ℝ | IsBinaryVec z})

lemma lagrangianRelaxation_def (f : (ι → ℝ) → ℝ) (zHat lam : ι → ℝ) :
    lagrangianRelaxation f zHat lam =
      sInf ((fun z ↦ f z + lam ⬝ᵥ (zHat - z)) '' {z : ι → ℝ | IsBinaryVec z}) := by rfl

@[simp, grind =] lemma lagrangianRelaxation_apply (f : (ι → ℝ) → ℝ) (zHat lam : ι → ℝ) :
    lagrangianRelaxation f zHat lam =
      sInf ((fun z ↦ f z + lam ⬝ᵥ (zHat - z)) '' {z : ι → ℝ | IsBinaryVec z}) := by rfl

/-- The image of `{z | IsBinaryVec z}` under `z ↦ f z + lam ⬝ᵥ (zHat - z)` is finite and hence
bounded below in `ℝ`. -/
theorem bddBelow_lagrangianRelaxationImage (f : (ι → ℝ) → ℝ) (zHat lam : ι → ℝ) :
    BddBelow ((fun z ↦ f z + lam ⬝ᵥ (zHat - z)) '' {z : ι → ℝ | IsBinaryVec z}) :=
  ((finite_isBinaryVec ι).image _).bddBelow

/-- For every binary vector `z`, `lagrangianRelaxation f zHat lam ≤ f z + lam ⬝ᵥ (zHat - z)`. -/
theorem lagrangianRelaxation_le (f : (ι → ℝ) → ℝ) (zHat lam : ι → ℝ)
    {z : ι → ℝ} (hz : IsBinaryVec z) :
    lagrangianRelaxation f zHat lam ≤ f z + lam ⬝ᵥ (zHat - z) :=
  csInf_le (bddBelow_lagrangianRelaxationImage f zHat lam) ⟨z, hz, rfl⟩

/-- If `m` underestimates `f z + lam ⬝ᵥ (zHat - z)` for every binary vector `z`, then
`m ≤ lagrangianRelaxation f zHat lam`. -/
theorem le_lagrangianRelaxation (f : (ι → ℝ) → ℝ) (zHat lam : ι → ℝ) {m : ℝ}
    (h : ∀ z : ι → ℝ, IsBinaryVec z → m ≤ f z + lam ⬝ᵥ (zHat - z)) :
    m ≤ lagrangianRelaxation f zHat lam :=
  le_csInf ⟨f 0 + lam ⬝ᵥ (zHat - 0), 0, isBinaryVec_zero, rfl⟩ (by
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz)

private lemma lagrangianRelaxation_eq_inf' (f : (ι → ℝ) → ℝ) (zHat lam : ι → ℝ) :
    lagrangianRelaxation f zHat lam =
      (binaryVecFinset ι).inf' binaryVecFinset_nonempty (fun z ↦ f z + lam ⬝ᵥ (zHat - z)) := by
  refine le_antisymm ?_ (le_lagrangianRelaxation f zHat lam fun z hz ↦
    Finset.inf'_le (fun z ↦ f z + lam ⬝ᵥ (zHat - z)) (mem_binaryVecFinset_iff.mpr hz))
  obtain ⟨z, hzMem, hzEq⟩ := (binaryVecFinset ι).exists_mem_eq_inf' binaryVecFinset_nonempty
    (fun z ↦ f z + lam ⬝ᵥ (zHat - z))
  exact hzEq ▸ lagrangianRelaxation_le f zHat lam (mem_binaryVecFinset_iff.mp hzMem)

/-- The binary Lagrangian relaxation attains its infimum at some binary vector `z`. -/
theorem exists_isBinaryVec_lagrangianRelaxation_eq (f : (ι → ℝ) → ℝ) (zHat lam : ι → ℝ) :
    ∃ z : ι → ℝ, IsBinaryVec z ∧ lagrangianRelaxation f zHat lam = f z + lam ⬝ᵥ (zHat - z) := by
  obtain ⟨z, hzMem, hzEq⟩ := (binaryVecFinset ι).exists_mem_eq_inf' binaryVecFinset_nonempty
    (fun z ↦ f z + lam ⬝ᵥ (zHat - z))
  exact ⟨z, mem_binaryVecFinset_iff.mp hzMem, (lagrangianRelaxation_eq_inf' f zHat lam).trans hzEq⟩

/-- Weak duality at a binary point `zHat`: `lagrangianRelaxation f zHat lam ≤ f zHat` for all
multipliers `lam`. -/
theorem lagrangianRelaxation_le_self (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ} (hzHat : IsBinaryVec zHat)
    (lam : ι → ℝ) : lagrangianRelaxation f zHat lam ≤ f zHat := by
  simpa using lagrangianRelaxation_le f zHat lam hzHat

/-- For fixed `f` and `zHat`, `lam ↦ lagrangianRelaxation f zHat lam` is concave on `Set.univ` as a
pointwise infimum of affine functions. -/
theorem concaveOn_lagrangianRelaxation (f : (ι → ℝ) → ℝ) (zHat : ι → ℝ) :
    ConcaveOn ℝ Set.univ (lagrangianRelaxation f zHat) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  refine le_lagrangianRelaxation f zHat (a • lam₁ + b • lam₂) fun z hz ↦ ?_
  have hAff : f z + (a • lam₁ + b • lam₂) ⬝ᵥ (zHat - z) =
      a * (f z + lam₁ ⬝ᵥ (zHat - z)) + b * (f z + lam₂ ⬝ᵥ (zHat - z)) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have h1 : f z = a * f z + b * f z := by rw [← add_mul, hab, one_mul]
    linarith
  rw [hAff]
  have h₁ := mul_le_mul_of_nonneg_left (lagrangianRelaxation_le f zHat lam₁ hz) ha
  have h₂ := mul_le_mul_of_nonneg_left (lagrangianRelaxation_le f zHat lam₂ hz) hb
  simpa [smul_eq_mul] using add_le_add h₁ h₂

/-- For fixed `f` and `zHat`, `lam ↦ lagrangianRelaxation f zHat lam` is continuous as a finite
pointwise minimum of continuous affine functions. -/
theorem continuous_lagrangianRelaxation (f : (ι → ℝ) → ℝ) (zHat : ι → ℝ) :
    Continuous (lagrangianRelaxation f zHat) := by
  have hAffCont : ∀ z : ι → ℝ, Continuous (fun lam ↦ f z + lam ⬝ᵥ (zHat - z)) := fun z ↦ by
    simp only [dotProduct]; fun_prop
  have hCont : ∀ S : Finset (ι → ℝ), ∀ hS : S.Nonempty,
      Continuous (fun lam ↦ S.inf' hS (fun z ↦ f z + lam ⬝ᵥ (zHat - z))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro hE; exact absurd hE Finset.not_nonempty_empty
    | @insert a s has ih =>
      intro _
      by_cases hs : s.Nonempty
      · have hEq : (fun lam ↦ (insert a s).inf' (Finset.insert_nonempty a s)
            (fun z ↦ f z + lam ⬝ᵥ (zHat - z))) = fun lam ↦ min (f a + lam ⬝ᵥ (zHat - a))
              (s.inf' hs (fun z ↦ f z + lam ⬝ᵥ (zHat - z))) := by
          ext lam; exact Finset.inf'_insert hs (f := fun z ↦ f z + lam ⬝ᵥ (zHat - z))
        rw [hEq]; exact Continuous.min (hAffCont a) (ih hs)
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        have hEq : (fun lam ↦ (insert a (∅ : Finset (ι → ℝ))).inf' (Finset.insert_nonempty a ∅)
            (fun z ↦ f z + lam ⬝ᵥ (zHat - z))) = fun lam ↦ f a + lam ⬝ᵥ (zHat - a) := by
          ext lam; simp
        rw [hEq]; exact hAffCont a
  have hFun : lagrangianRelaxation f zHat = fun lam ↦
      (binaryVecFinset ι).inf' binaryVecFinset_nonempty (fun z ↦ f z + lam ⬝ᵥ (zHat - z)) :=
    funext fun lam ↦ lagrangianRelaxation_eq_inf' f zHat lam
  rw [hFun]; exact hCont (binaryVecFinset ι) binaryVecFinset_nonempty

end BinaryLagrangianRelaxation

/-! ### 2. Lagrangian cuts and Zou--Ahmed--Sun binary strong duality -/

section LagrangianCutsAndDuality

variable {ι : Type*} [Fintype ι]

/-- Affine Lagrangian optimality cut `z ↦ v + lam ⬝ᵥ (z - zHat)` anchored at `zHat` with
intercept `v` and dual slope `lam`. -/
def lagrangianCut (v : ℝ) (lam zHat z : ι → ℝ) : ℝ := v + lam ⬝ᵥ (z - zHat)

lemma lagrangianCut_def (v : ℝ) (lam zHat z : ι → ℝ) :
    lagrangianCut v lam zHat z = v + lam ⬝ᵥ (z - zHat) := by rfl

@[simp, grind =] lemma lagrangianCut_apply (v : ℝ) (lam zHat z : ι → ℝ) :
    lagrangianCut v lam zHat z = v + lam ⬝ᵥ (z - zHat) := by rfl

/-- At the anchor point `zHat`, `lagrangianCut v lam zHat zHat` evaluates to `v`. -/
theorem lagrangianCut_self (v : ℝ) (lam zHat : ι → ℝ) :
    lagrangianCut v lam zHat zHat = v := by
  simp [lagrangianCut_apply]

/-- For any reference vector `zHat` and multiplier `lam`, the Lagrangian cut with intercept
`lagrangianRelaxation f zHat lam` is a valid Benders optimality cut for `f` on
`{z | IsBinaryVec z}`. -/
theorem isBendersCut_lagrangianCut (f : (ι → ℝ) → ℝ) (zHat lam : ι → ℝ) :
    IsBendersCut {z : ι → ℝ | IsBinaryVec z} f
      (lagrangianCut (lagrangianRelaxation f zHat lam) lam zHat) := by
  intro z hz
  have hLe := lagrangianRelaxation_le f zHat lam hz
  have hNeg : lam ⬝ᵥ (z - zHat) = -(lam ⬝ᵥ (zHat - z)) := by
    rw [← neg_sub zHat z, dotProduct_neg]
  rw [lagrangianCut_apply, hNeg]
  linarith

/-- Any intercept `v ≤ lagrangianRelaxation f zHat lam` yields a valid Benders optimality cut for
`f` on `{z | IsBinaryVec z}`. -/
theorem lagrangianCut_isBendersCut_of_le {f : (ι → ℝ) → ℝ} {zHat lam : ι → ℝ} {v : ℝ}
    (hv : v ≤ lagrangianRelaxation f zHat lam) :
    IsBendersCut {z : ι → ℝ | IsBinaryVec z} f (lagrangianCut v lam zHat) := by
  intro z hz
  have hValid := isBendersCut_lagrangianCut f zHat lam z hz
  simp only [lagrangianCut_apply] at hValid ⊢
  linarith

/-- Binary penalty dot-product identity: for any binary reference vector `zHat` and scalar `M`,
the penalty multiplier `i ↦ M * (2 * zHat i - 1)` pairs with `zHat - z` as
`M * binaryHammingDist zHat z` for every `z : ι → ℝ`. -/
theorem binaryPenalty_dotProduct_sub {zHat : ι → ℝ} (hzHat : IsBinaryVec zHat)
    (M : ℝ) (z : ι → ℝ) :
    (fun i ↦ M * (2 * zHat i - 1)) ⬝ᵥ (zHat - z) = M * binaryHammingDist zHat z := by
  rw [binaryHammingDist_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hzHat i with h0 | h1
  · simp only [h0, zero_ne_one, ↓reduceIte, Pi.sub_apply]
    ring
  · simp only [h1, ↓reduceIte, Pi.sub_apply]
    ring

/-- **Zou--Ahmed--Sun binary strong duality (explicit penalty multiplier)**: for any binary vector
`zHat`, `0 ≤ M`, and uniform gap bound `∀ z, IsBinaryVec z → f zHat - f z ≤ M`, the binary penalty
multiplier `lamStar i := M * (2 * zHat i - 1)` closes the duality gap
`lagrangianRelaxation f zHat lamStar = f zHat` and globally maximizes
`lagrangianRelaxation f zHat`. -/
theorem lagrangianRelaxation_binaryPenalty_eq {f : (ι → ℝ) → ℝ} {zHat : ι → ℝ} {M : ℝ}
    (hzHat : IsBinaryVec zHat) (hM : 0 ≤ M)
    (hBound : ∀ z : ι → ℝ, IsBinaryVec z → f zHat - f z ≤ M) :
    lagrangianRelaxation f zHat (fun i ↦ M * (2 * zHat i - 1)) = f zHat ∧
      IsMaxOn (lagrangianRelaxation f zHat) Set.univ (fun i ↦ M * (2 * zHat i - 1)) := by
  let lamStar : ι → ℝ := fun i ↦ M * (2 * zHat i - 1)
  have hEq : lagrangianRelaxation f zHat lamStar = f zHat := by
    refine le_antisymm (lagrangianRelaxation_le_self f hzHat lamStar)
      (le_lagrangianRelaxation f zHat lamStar fun z hz ↦ ?_)
    rw [binaryPenalty_dotProduct_sub hzHat M z]
    by_cases hEqZ : z = zHat
    · subst hEqZ; rw [binaryHammingDist_self_of_isBinaryVec hzHat, mul_zero, add_zero]
    · have hHam := (one_le_binaryHammingDist_iff hzHat hz).mpr hEqZ
      have hMul : M ≤ M * binaryHammingDist zHat z := by nlinarith
      linarith [hBound z hz]
  exact ⟨hEq, fun lam' _ ↦ hEq ▸ lagrangianRelaxation_le_self f hzHat lam'⟩

/-- **Zou--Ahmed--Sun binary strong duality (existence)**: at every binary reference vector
`zHat`, there exists a dual multiplier `lam` attaining exact equality
`lagrangianRelaxation f zHat lam = f zHat` and globally maximizing
`lagrangianRelaxation f zHat`. -/
theorem exists_lagrangianRelaxation_eq_self (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ}
    (hzHat : IsBinaryVec zHat) :
    ∃ lam : ι → ℝ,
      lagrangianRelaxation f zHat lam = f zHat ∧
        IsMaxOn (lagrangianRelaxation f zHat) Set.univ lam := by
  let gaps : Set ℝ := (fun z ↦ f zHat - f z) '' {z : ι → ℝ | IsBinaryVec z}
  have hBdd : BddAbove gaps := ((finite_isBinaryVec ι).image _).bddAbove
  let M : ℝ := max 0 (sSup gaps)
  have hM : 0 ≤ M := le_max_left 0 _
  have hBound : ∀ z : ι → ℝ, IsBinaryVec z → f zHat - f z ≤ M := fun z hz ↦
    le_trans (le_csSup hBdd ⟨z, hz, rfl⟩) (le_max_right 0 _)
  exact ⟨fun i ↦ M * (2 * zHat i - 1), lagrangianRelaxation_binaryPenalty_eq hzHat hM hBound⟩

/-- Strong duality in supremum form: for any binary vector `zHat`,
`sSup (Set.range (lagrangianRelaxation f zHat)) = f zHat`. -/
theorem sSup_range_lagrangianRelaxation_eq (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ}
    (hzHat : IsBinaryVec zHat) :
    sSup (Set.range (lagrangianRelaxation f zHat)) = f zHat := by
  obtain ⟨lamStar, hEq, _⟩ := exists_lagrangianRelaxation_eq_self f hzHat
  refine le_antisymm
    (csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨lam, rfl⟩; exact lagrangianRelaxation_le_self f hzHat lam))
    (le_csSup ⟨f zHat, by rintro _ ⟨lam, rfl⟩; exact lagrangianRelaxation_le_self f hzHat lam⟩
      ⟨lamStar, hEq⟩)

/-- Boundedness below of the joint-space MILP Lagrangian relaxation set whenever every binary
`z`-fiber of `obj` on `C` is bounded below. -/
theorem bddBelow_lagrangianRelaxation_joint {γ : Type*} {C : Set ((ι → ℝ) × γ)}
    {obj : (ι → ℝ) × γ → ℝ} (zHat lam : ι → ℝ)
    (hBdd : ∀ z : ι → ℝ, IsBinaryVec z → BddBelow ((fun y ↦ obj (z, y)) '' {y | (z, y) ∈ C})) :
    BddBelow {v : ℝ | ∃ z y, IsBinaryVec z ∧ (z, y) ∈ C ∧ v = obj (z, y) + lam ⬝ᵥ (zHat - z)} := by
  refine ⟨lagrangianRelaxation (infimalValue C obj) zHat lam, ?_⟩
  rintro v ⟨z, y, hz, hzy, rfl⟩
  have h1 := lagrangianRelaxation_le (infimalValue C obj) zHat lam hz
  have h2 := infimalValue_le (hBdd z hz) hzy
  linarith

/-- Equivalence between the binary Lagrangian relaxation of `infimalValue C obj` and the
joint-space MILP Lagrangian relaxation over binary `z` and feasible recourse `y` (`(z, y) ∈ C`). -/
theorem lagrangianRelaxation_infimalValue_eq {γ : Type*} {C : Set ((ι → ℝ) × γ)}
    {obj : (ι → ℝ) × γ → ℝ} (zHat lam : ι → ℝ)
    (hNe : ∀ z : ι → ℝ, IsBinaryVec z → {y | (z, y) ∈ C}.Nonempty)
    (hBdd : ∀ z : ι → ℝ, IsBinaryVec z → BddBelow ((fun y ↦ obj (z, y)) '' {y | (z, y) ∈ C})) :
    lagrangianRelaxation (infimalValue C obj) zHat lam =
      sInf {v : ℝ | ∃ z y, IsBinaryVec z ∧ (z, y) ∈ C ∧ v = obj (z, y) + lam ⬝ᵥ (zHat - z)} := by
  let S : Set ℝ :=
    {v : ℝ | ∃ z y, IsBinaryVec z ∧ (z, y) ∈ C ∧ v = obj (z, y) + lam ⬝ᵥ (zHat - z)}
  have hBddS : BddBelow S := bddBelow_lagrangianRelaxation_joint zHat lam hBdd
  obtain ⟨y₀, hy₀⟩ := hNe 0 isBinaryVec_zero
  refine le_antisymm
    (le_csInf ⟨obj (0, y₀) + lam ⬝ᵥ (zHat - 0), 0, y₀, isBinaryVec_zero, hy₀, rfl⟩ (by
      rintro v ⟨z, y, hz, hzy, rfl⟩
      have h1 := lagrangianRelaxation_le (infimalValue C obj) zHat lam hz
      have h2 := infimalValue_le (hBdd z hz) hzy
      linarith))
    (le_lagrangianRelaxation (infimalValue C obj) zHat lam fun z hz ↦ by
      have hFiber : sInf S - lam ⬝ᵥ (zHat - z) ≤ infimalValue C obj z :=
        le_infimalValue (hNe z hz) fun y hzy ↦ by
          have hMem := csInf_le hBddS ⟨z, y, hz, hzy, rfl⟩; linarith
      linarith)

end LagrangianCutsAndDuality

/-! ### 3. Multi-scenario Lagrangian master and finite binary decomposition convergence -/

section MultiScenarioMasterAndConvergence

section MasterDefs

variable {X Ω κ κ₁ κ₂ : Type*}

/-- Feasibility of `(x, V) : X × (Ω → ℝ)` in the multi-scenario Lagrangian relaxed master problem
with first-stage feasible set `P` and cut family `cuts : κ → Ω → X → ℝ`. -/
def LagrangianMasterFeasible (P : Set X) (cuts : κ → Ω → X → ℝ) (x : X) (V : Ω → ℝ) : Prop :=
  x ∈ P ∧ ∀ k : κ, ∀ ω : Ω, cuts k ω x ≤ V ω

lemma lagrangianMasterFeasible_def (P : Set X) (cuts : κ → Ω → X → ℝ) (x : X) (V : Ω → ℝ) :
    LagrangianMasterFeasible P cuts x V = (x ∈ P ∧ ∀ k : κ, ∀ ω : Ω, cuts k ω x ≤ V ω) := by rfl

@[grind =] lemma lagrangianMasterFeasible_iff {P : Set X} {cuts : κ → Ω → X → ℝ}
    {x : X} {V : Ω → ℝ} :
    LagrangianMasterFeasible P cuts x V ↔ x ∈ P ∧ ∀ k : κ, ∀ ω : Ω, cuts k ω x ≤ V ω := by rfl

/-- Feasible set of the multi-scenario Lagrangian relaxed master problem in `X × (Ω → ℝ)`. -/
def masterCutFeasibleSet (P : Set X) (cuts : κ → Ω → X → ℝ) : Set (X × (Ω → ℝ)) :=
  {q | LagrangianMasterFeasible P cuts q.1 q.2}

lemma masterCutFeasibleSet_def (P : Set X) (cuts : κ → Ω → X → ℝ) :
    masterCutFeasibleSet P cuts = {q | LagrangianMasterFeasible P cuts q.1 q.2} := by rfl

@[simp, grind =] lemma mem_masterCutFeasibleSet_iff {P : Set X} {cuts : κ → Ω → X → ℝ}
    {q : X × (Ω → ℝ)} :
    q ∈ masterCutFeasibleSet P cuts ↔ LagrangianMasterFeasible P cuts q.1 q.2 := by rfl

/-- Objective of the multi-scenario Lagrangian relaxed master problem: `c x + ∑ ω, p ω * V ω`. -/
def lagrangianMasterObj [Fintype Ω] (c : X → ℝ) (p : Ω → ℝ) (x : X) (V : Ω → ℝ) : ℝ :=
  c x + ∑ ω : Ω, p ω * V ω

lemma lagrangianMasterObj_def [Fintype Ω] (c : X → ℝ) (p : Ω → ℝ) (x : X) (V : Ω → ℝ) :
    lagrangianMasterObj c p x V = c x + ∑ ω : Ω, p ω * V ω := by rfl

@[simp, grind =] lemma lagrangianMasterObj_apply [Fintype Ω] (c : X → ℝ) (p : Ω → ℝ)
    (x : X) (V : Ω → ℝ) : lagrangianMasterObj c p x V = c x + ∑ ω : Ω, p ω * V ω := by rfl

/-- Infimal optimal value (lower bound) of the multi-scenario Lagrangian relaxed master problem. -/
noncomputable def lagrangianMasterLowerBound [Fintype Ω] (P : Set X) (c : X → ℝ) (p : Ω → ℝ)
    (cuts : κ → Ω → X → ℝ) : ℝ :=
  sInf {z | ∃ x V, LagrangianMasterFeasible P cuts x V ∧ z = lagrangianMasterObj c p x V}

lemma lagrangianMasterLowerBound_def [Fintype Ω] (P : Set X) (c : X → ℝ) (p : Ω → ℝ)
    (cuts : κ → Ω → X → ℝ) : lagrangianMasterLowerBound P c p cuts = sInf {z | ∃ x V,
      LagrangianMasterFeasible P cuts x V ∧ z = lagrangianMasterObj c p x V} := by rfl

@[simp, grind =] lemma lagrangianMasterLowerBound_apply [Fintype Ω] (P : Set X) (c : X → ℝ)
    (p : Ω → ℝ) (cuts : κ → Ω → X → ℝ) : lagrangianMasterLowerBound P c p cuts = sInf {z | ∃ x V,
      LagrangianMasterFeasible P cuts x V ∧ z = lagrangianMasterObj c p x V} := by rfl

/-- If for each scenario `ω`, `fun k ↦ cuts k ω` is a valid Benders cut family for `q ω` on `P`,
then `(x, fun ω ↦ q ω x)` is feasible in the multi-scenario master problem for every `x ∈ P`. -/
theorem lagrangianMasterFeasible_self {P : Set X} {q : Ω → X → ℝ} {cuts : κ → Ω → X → ℝ}
    (hCuts : ∀ ω : Ω, IsBendersCutFamily P (q ω) (fun k ↦ cuts k ω)) {x : X} (hx : x ∈ P) :
    LagrangianMasterFeasible P cuts x (fun ω ↦ q ω x) :=
  ⟨hx, fun k ω ↦ hCuts ω k x hx⟩

/-- Any minimizer `(xStar, VStar)` of the multi-scenario master objective under valid Benders cut
families provides a lower bound on the true two-stage objective `c x + ∑ ω, p ω * q ω x` for
every `x ∈ P`. -/
theorem isMinOn_lagrangianMaster_le_true_obj [Fintype Ω] {P : Set X} {c : X → ℝ} {p : Ω → ℝ}
    {q : Ω → X → ℝ} {cuts : κ → Ω → X → ℝ} {xStar : X} {VStar : Ω → ℝ}
    (hCuts : ∀ ω : Ω, IsBendersCutFamily P (q ω) (fun k ↦ cuts k ω))
    (hMin : IsMinOn (fun pair : X × (Ω → ℝ) ↦ lagrangianMasterObj c p pair.1 pair.2)
      (masterCutFeasibleSet P cuts) (xStar, VStar))
    {x : X} (hx : x ∈ P) :
    lagrangianMasterObj c p xStar VStar ≤ c x + ∑ ω : Ω, p ω * q ω x := by
  have h := isMinOn_iff.mp hMin (x, fun ω ↦ q ω x) (lagrangianMasterFeasible_self hCuts hx)
  simpa [lagrangianMasterObj_apply] using h

/-- Whenever the multi-scenario master objective is bounded below and every cut family is valid for
`q ω` on `P`, `lagrangianMasterLowerBound P c p cuts ≤ c x + ∑ ω, p ω * q ω x` for all `x ∈ P`.
-/
theorem lagrangianMasterLowerBound_le_true_obj [Fintype Ω] {P : Set X} {c : X → ℝ} {p : Ω → ℝ}
    {q : Ω → X → ℝ} {cuts : κ → Ω → X → ℝ}
    (hCuts : ∀ ω : Ω, IsBendersCutFamily P (q ω) (fun k ↦ cuts k ω))
    (hBdd : BddBelow
      {z | ∃ x V, LagrangianMasterFeasible P cuts x V ∧ z = lagrangianMasterObj c p x V})
    {x : X} (hx : x ∈ P) :
    lagrangianMasterLowerBound P c p cuts ≤ c x + ∑ ω : Ω, p ω * q ω x :=
  csInf_le hBdd ⟨x, fun ω ↦ q ω x, lagrangianMasterFeasible_self hCuts hx, rfl⟩

/-- Adding cuts (via an index map `φ : κ₁ → κ₂` preserving existing cuts) shrinks the master
feasible set and monotonically raises `lagrangianMasterLowerBound`. -/
theorem lagrangianMasterLowerBound_mono_cuts [Fintype Ω] {P : Set X} {c : X → ℝ} {p : Ω → ℝ}
    {cuts₁ : κ₁ → Ω → X → ℝ} {cuts₂ : κ₂ → Ω → X → ℝ} (φ : κ₁ → κ₂)
    (hSub : ∀ k, cuts₂ (φ k) = cuts₁ k)
    (hNe : (masterCutFeasibleSet P cuts₂).Nonempty)
    (hBdd : BddBelow
      {z | ∃ x V, LagrangianMasterFeasible P cuts₁ x V ∧ z = lagrangianMasterObj c p x V}) :
    lagrangianMasterLowerBound P c p cuts₁ ≤ lagrangianMasterLowerBound P c p cuts₂ := by
  have hSetSub :
      {z | ∃ x V, LagrangianMasterFeasible P cuts₂ x V ∧ z = lagrangianMasterObj c p x V} ⊆
      {z | ∃ x V, LagrangianMasterFeasible P cuts₁ x V ∧ z = lagrangianMasterObj c p x V} := by
    rintro z ⟨x, V, ⟨hx, hAll⟩, rfl⟩
    refine ⟨x, V, ⟨hx, fun k ω ↦ ?_⟩, rfl⟩
    rw [← congrFun (hSub k) ω]; exact hAll (φ k) ω
  rcases hNe with ⟨⟨x, V⟩, hFeas⟩
  exact csInf_le_csInf hBdd ⟨lagrangianMasterObj c p x V, x, V, hFeas, rfl⟩ hSetSub

end MasterDefs

/-- Finite convergence of the multi-scenario binary Lagrangian cutting-plane decomposition
algorithm: with base valid cuts `cuts₀` (guaranteeing well-posedness of step `0`) and exact
valid Lagrangian cuts generated at each visited binary state `proj ω (stateOf (x t))`, the
master lower bounds `lb` are monotone, the incumbent upper bounds `ub` are antitone, both bracket
`ub t` between `lb t` and `stepCost t`, non-terminal steps (`lb t < ub t`) never revisit a binary
state `stateOf (x t)` (giving `nonterm.ncard ≤ 2 ^ Fintype.card ι₀`), exact termination and
global optimality occur by step `T ≤ 2 ^ Fintype.card ι₀`, and for nonnegative costs every
`ε`-suboptimal step (`ε ≥ 0`) lies in `nonterm`. -/
theorem lagrangian_decomposition_finite_termination
    {Ω ι₀ ι X κ₀ : Type*} [Fintype Ω] [Fintype ι₀] [Fintype ι]
    {P : Set X} {c : X → ℝ} {p : Ω → ℝ}
    {stateOf : X → ι₀ → ℝ} {proj : Ω → (ι₀ → ℝ) → (ι → ℝ)}
    {f : Ω → (ι → ℝ) → ℝ} {cuts₀ : κ₀ → Ω → (ι → ℝ) → ℝ}
    {x : ℕ → X} {V v : ℕ → Ω → ℝ} {lam : ℕ → Ω → ι → ℝ}
    (hp : ∀ ω, 0 ≤ p ω)
    (hState : ∀ x' ∈ P, IsBinaryVec (stateOf x'))
    (hProj : ∀ ω z, IsBinaryVec z → IsBinaryVec (proj ω z))
    (hCuts₀ : ∀ k₀ ω, IsBendersCut {z | IsBinaryVec z} (f ω) (cuts₀ k₀ ω))
    (hCutValid : ∀ t ω, IsBendersCut {z | IsBinaryVec z} (f ω)
      (lagrangianCut (v t ω) (lam t ω) (proj ω (stateOf (x t)))))
    (hCutTight : ∀ t ω,
      lagrangianCut (v t ω) (lam t ω)
        (proj ω (stateOf (x t))) (proj ω (stateOf (x t))) =
        f ω (proj ω (stateOf (x t))))
    (hFeas : ∀ t, LagrangianMasterFeasible P
      (Sum.elim
        (fun k₀ ω x' ↦ cuts₀ k₀ ω (proj ω (stateOf x')))
        (fun k : Fin t ↦ fun ω x' ↦
          lagrangianCut (v k.val ω) (lam k.val ω)
            (proj ω (stateOf (x k.val))) (proj ω (stateOf x'))))
      (x t) (V t))
    (hMin : ∀ t, IsMinOn
      (fun q : X × (Ω → ℝ) ↦ lagrangianMasterObj c p q.1 q.2)
      (masterCutFeasibleSet P
        (Sum.elim
          (fun k₀ ω x' ↦ cuts₀ k₀ ω (proj ω (stateOf x')))
          (fun k : Fin t ↦ fun ω x' ↦
            lagrangianCut (v k.val ω) (lam k.val ω)
              (proj ω (stateOf (x k.val))) (proj ω (stateOf x')))))
      (x t, V t)) :
    let stepCost : ℕ → ℝ := fun t ↦ c (x t) + ∑ ω : Ω, p ω * f ω (proj ω (stateOf (x t)))
    let lb : ℕ → ℝ := fun t ↦ c (x t) + ∑ ω : Ω, p ω * V t ω
    let ub : ℕ → ℝ := fun t ↦
      (Finset.range (t + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) stepCost
    let nonterm : Set ℕ := {t | lb t < ub t}
    Monotone lb ∧ Antitone ub ∧ (∀ t, lb t ≤ stepCost t) ∧ (∀ t, ub t ≤ stepCost t) ∧
      Set.InjOn (fun t ↦ stateOf (x t)) nonterm ∧ nonterm.Finite ∧
      nonterm.ncard ≤ 2 ^ Fintype.card ι₀ ∧
      (∃ T ≤ 2 ^ Fintype.card ι₀, lb T = ub T ∧ lb T = stepCost T ∧
        IsMinOn (fun x' ↦ c x' + ∑ ω : Ω, p ω * f ω (proj ω (stateOf x'))) P (x T)) ∧
      ((∀ t, 0 ≤ stepCost t) → ∀ {ε : ℝ}, 0 ≤ ε → {t | ε * ub t < ub t - lb t} ⊆ nonterm) := by
  intro stepCost lb ub nonterm
  let cutsAt (t : ℕ) : κ₀ ⊕ Fin t → Ω → X → ℝ :=
    Sum.elim (fun k₀ ω x' ↦ cuts₀ k₀ ω (proj ω (stateOf x')))
      (fun k : Fin t ↦ fun ω x' ↦ lagrangianCut (v k.val ω) (lam k.val ω)
        (proj ω (stateOf (x k.val))) (proj ω (stateOf x')))
  have hCutsValid (t : ℕ) (ω : Ω) :
      IsBendersCutFamily P (fun x' ↦ f ω (proj ω (stateOf x'))) (fun k ↦ cutsAt t k ω) := by
    intro k x' hx'
    have hBin : IsBinaryVec (proj ω (stateOf x')) := hProj ω _ (hState x' hx')
    rcases k with k₀ | k
    · exact hCuts₀ k₀ ω _ hBin
    · exact hCutValid k.val ω _ hBin
  have hLbLeTrue (t : ℕ) {x' : X} (hx' : x' ∈ P) :
      lb t ≤ c x' + ∑ ω : Ω, p ω * f ω (proj ω (stateOf x')) :=
    isMinOn_lagrangianMaster_le_true_obj (hCutsValid t) (hMin t) hx'
  have hLbLeStep (t : ℕ) : lb t ≤ stepCost t := hLbLeTrue t (hFeas t).1
  have hLbLeUb (t : ℕ) : lb t ≤ ub t :=
    Finset.le_inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) _ fun r _ ↦
      hLbLeTrue t (hFeas r).1
  have hUbLeStep (t : ℕ) : ub t ≤ stepCost t :=
    Finset.inf'_le stepCost (Finset.mem_range.mpr (Nat.lt_succ_self t))
  have hLbMono : Monotone lb := by
    intro s t hst
    have hFeasS : (x t, V t) ∈ masterCutFeasibleSet P (cutsAt s) := by
      refine ⟨(hFeas t).1, fun k ω ↦ ?_⟩
      rcases k with k₀ | k
      · exact (hFeas t).2 (Sum.inl k₀) ω
      · exact (hFeas t).2 (Sum.inr (Fin.castLE hst k)) ω
    simpa [lb, lagrangianMasterObj_apply] using isMinOn_iff.mp (hMin s) (x t, V t) hFeasS
  have hUbAnti : Antitone ub := fun _ _ hst ↦ Finset.inf'_mono stepCost
    (Finset.range_mono (Nat.succ_le_succ hst)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have hRepeatEq {s t : ℕ} (hst : s < t) (hEq : stateOf (x s) = stateOf (x t)) :
      lb t = ub t ∧ lb t = stepCost t ∧
        IsMinOn (fun x' ↦ c x' + ∑ ω : Ω, p ω * f ω (proj ω (stateOf x'))) P (x t) := by
    have hCutSat : ∀ ω : Ω, f ω (proj ω (stateOf (x t))) ≤ V t ω := fun ω ↦ by
      have hCut := (hFeas t).2 (Sum.inr ⟨s, hst⟩) ω
      dsimp [cutsAt] at hCut
      change lagrangianCut (v s ω) (lam s ω)
        (proj ω (stateOf (x s))) (proj ω (stateOf (x t))) ≤ V t ω at hCut
      rw [← hEq, hCutTight s ω] at hCut; rwa [← hEq]
    have hStepLeLb : stepCost t ≤ lb t :=
      add_le_add_right (Finset.sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (hCutSat ω) (hp ω)) (c (x t))
    have hEq1 : lb t = ub t := le_antisymm (hLbLeUb t) (le_trans (hUbLeStep t) hStepLeLb)
    have hEq2 : lb t = stepCost t := le_antisymm (hLbLeStep t) hStepLeLb
    refine ⟨hEq1, hEq2, isMinOn_iff.mpr fun x' hx' ↦ ?_⟩
    change stepCost t ≤ c x' + ∑ ω : Ω, p ω * f ω (proj ω (stateOf x'))
    rw [← hEq2]; exact hLbLeTrue t hx'
  have hInj : Set.InjOn (fun t ↦ stateOf (x t)) nonterm := by
    intro s hs t ht hEq
    rcases lt_trichotomy s t with hst | rfl | hts
    · exfalso; change lb t < ub t at ht; rw [(hRepeatEq hst hEq).1] at ht; exact lt_irrefl _ ht
    · rfl
    · exfalso; change lb s < ub s at hs; rw [(hRepeatEq hts hEq.symm).1] at hs; exact lt_irrefl _ hs
  have hNontermFin : nonterm.Finite :=
    (finite_isBinaryVec ι₀).of_injOn (fun t _ ↦ hState (x t) (hFeas t).1) hInj
  have hNontermCard : nonterm.ncard ≤ 2 ^ Fintype.card ι₀ :=
    le_trans (Set.ncard_le_ncard_of_injOn (fun t ↦ stateOf (x t))
      (fun t _ ↦ hState (x t) (hFeas t).1) hInj (finite_isBinaryVec ι₀)) (ncard_isBinaryVec_le ι₀)
  have hTermEx : ∃ T ≤ 2 ^ Fintype.card ι₀, lb T = ub T ∧ lb T = stepCost T ∧
      IsMinOn (fun x' ↦ c x' + ∑ ω : Ω, p ω * f ω (proj ω (stateOf x'))) P (x T) := by
    let rng : Set ℕ := (Finset.range (2 ^ Fintype.card ι₀ + 1) : Set ℕ)
    have hNotInj : ¬ Set.InjOn (fun t ↦ stateOf (x t)) rng := by
      intro hInjRng
      have hCardLe := Set.ncard_le_ncard_of_injOn (fun t ↦ stateOf (x t))
        (fun t _ ↦ hState (x t) (hFeas t).1) hInjRng (finite_isBinaryVec ι₀)
      have hCardRng : rng.ncard = 2 ^ Fintype.card ι₀ + 1 := by
        dsimp [rng]; rw [Set.ncard_coe_finset, Finset.card_range]
      have hBound := le_trans (hCardRng ▸ hCardLe) (ncard_isBinaryVec_le ι₀)
      omega
    rw [Set.InjOn] at hNotInj; push Not at hNotInj
    rcases hNotInj with ⟨s, hsRng, t, htRng, hEq, hNe⟩
    have hsLe : s ≤ 2 ^ Fintype.card ι₀ :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hsRng))
    have htLe : t ≤ 2 ^ Fintype.card ι₀ :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp htRng))
    rcases lt_or_gt_of_ne hNe with hst | hts
    · exact ⟨t, htLe, hRepeatEq hst hEq⟩
    · exact ⟨s, hsLe, hRepeatEq hts hEq.symm⟩
  have hEpsSub : (∀ t, 0 ≤ stepCost t) → ∀ {ε : ℝ}, 0 ≤ ε →
      {t | ε * ub t < ub t - lb t} ⊆ nonterm := by
    intro hStepNonneg ε hε t ht
    have hUbNonneg : 0 ≤ ub t :=
      Finset.le_inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) _ fun r _ ↦ hStepNonneg r
    exact sub_pos.mp (lt_of_le_of_lt (mul_nonneg hε hUbNonneg) ht)
  exact ⟨hLbMono, hUbAnti, hLbLeStep, hUbLeStep, hInj, hNontermFin, hNontermCard, hTermEx, hEpsSub⟩

end MultiScenarioMasterAndConvergence

/-! ### 4. Wait-and-see, stochastic, and robust ordering -/

section WaitAndSeeStochasticRobust

/-- Wait-and-see lower bound: for any nonempty feasible set `P` and nonnegative weights `p`,
the `p`-weighted expectation of scenario-wise infimal values is at most the stochastic program
optimal value. -/
theorem waitAndSee_le_stochastic {Ω X : Type*} [Fintype Ω] {P : Set X} (hP : P.Nonempty)
    {p : Ω → ℝ} (hpNonneg : ∀ ω, 0 ≤ p ω) {Q : Ω → X → ℝ}
    (hBdd : ∀ ω, BddBelow (Q ω '' P)) :
    ∑ ω : Ω, p ω * sInf (Q ω '' P) ≤ sInf ((fun x ↦ ∑ ω : Ω, p ω * Q ω x) '' P) := by
  refine le_csInf (hP.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (csInf_le (hBdd ω) ⟨x, hx, rfl⟩)
    (hpNonneg ω)

/-- Stochastic optimal value is at most the worst-case robust optimal value whenever weights `p`
are nonnegative and sum to `1` and the stochastic image is bounded below. -/
theorem stochastic_le_robust {Ω X : Type*} [Fintype Ω] [Nonempty Ω] {P : Set X} (hP : P.Nonempty)
    {p : Ω → ℝ} (hpNonneg : ∀ ω, 0 ≤ p ω) (hpSum : ∑ ω : Ω, p ω = 1) {Q : Ω → X → ℝ}
    (hBddS : BddBelow ((fun x ↦ ∑ ω : Ω, p ω * Q ω x) '' P)) :
    sInf ((fun x ↦ ∑ ω : Ω, p ω * Q ω x) '' P) ≤
      sInf ((fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun ω ↦ Q ω x)) '' P) := by
  refine le_csInf (hP.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine le_trans (csInf_le hBddS ⟨x, hx, rfl⟩) ?_
  calc
    ∑ ω : Ω, p ω * Q ω x ≤
        ∑ ω : Ω, p ω * Finset.univ.sup' Finset.univ_nonempty (fun ω' ↦ Q ω' x) := by
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun ω' ↦ Q ω' x) (Finset.mem_univ ω))
        (hpNonneg ω)
    _ = (∑ ω : Ω, p ω) * Finset.univ.sup' Finset.univ_nonempty (fun ω' ↦ Q ω' x) := by
      rw [Finset.sum_mul]
    _ = Finset.univ.sup' Finset.univ_nonempty (fun ω' ↦ Q ω' x) := by
      rw [hpSum, one_mul]

/-- Classic three-way stochastic optimization inequality `WS ≤ SP ≤ RO`: for any nonempty
feasible set `P`, nonempty finite scenario set `Ω`, probability distribution `p` (`p ≥ 0`,
`∑ p = 1`), and scenario recourse functions `Q ω` bounded below on `P`, the wait-and-see expected
optimal value bounds the two-stage stochastic optimal value from below, which in turn bounds the
worst-case robust optimal value from below. -/
theorem ws_le_stochastic_le_robust {Ω X : Type*} [Fintype Ω] [Nonempty Ω] {P : Set X}
    (hP : P.Nonempty) {p : Ω → ℝ} (hpNonneg : ∀ ω, 0 ≤ p ω) (hpSum : ∑ ω : Ω, p ω = 1)
    {Q : Ω → X → ℝ} (hBdd : ∀ ω, BddBelow (Q ω '' P)) :
    ∑ ω : Ω, p ω * sInf (Q ω '' P) ≤ sInf ((fun x ↦ ∑ ω : Ω, p ω * Q ω x) '' P) ∧
      sInf ((fun x ↦ ∑ ω : Ω, p ω * Q ω x) '' P) ≤
        sInf ((fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun ω ↦ Q ω x)) '' P) := by
  have hWS := waitAndSee_le_stochastic hP hpNonneg hBdd
  have hBddS : BddBelow ((fun x ↦ ∑ ω : Ω, p ω * Q ω x) '' P) :=
    ⟨∑ ω : Ω, p ω * sInf (Q ω '' P), by
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (csInf_le (hBdd ω) ⟨x, hx, rfl⟩) (hpNonneg ω)⟩
  exact ⟨hWS, stochastic_le_robust hP hpNonneg hpSum hBddS⟩

end WaitAndSeeStochasticRobust

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma fin2_isBinaryVec_cases {z : Fin 2 → ℝ} (hz : IsBinaryVec z) :
    z = ![0, 0] ∨ z = ![0, 1] ∨ z = ![1, 0] ∨ z = ![1, 1] := by
  rcases hz 0 with h0 | h0 <;> rcases hz 1 with h1 | h1
  · exact Or.inl (by ext i; fin_cases i <;> assumption)
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> assumption))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> assumption)))
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> assumption)))

private lemma fin2_isBinaryVec_00 : IsBinaryVec (![0, 0] : Fin 2 → ℝ) :=
  fun i ↦ by fin_cases i <;> simp [isBinary_iff]

private lemma fin2_isBinaryVec_01 : IsBinaryVec (![0, 1] : Fin 2 → ℝ) :=
  fun i ↦ by fin_cases i <;> simp [isBinary_iff]

private lemma fin2_isBinaryVec_10 : IsBinaryVec (![1, 0] : Fin 2 → ℝ) :=
  fun i ↦ by fin_cases i <;> simp [isBinary_iff]

private lemma fin2_isBinaryVec_11 : IsBinaryVec (![1, 1] : Fin 2 → ℝ) :=
  fun i ↦ by fin_cases i <;> simp [isBinary_iff]

private lemma fin2_sInf_const {g : Fin 2 → ℝ} {c : ℝ} (h : ∀ x, g x = c) :
    sInf (g '' Set.univ) = c :=
  le_antisymm (csInf_le (Set.Finite.bddBelow (Set.finite_univ.image _)) ⟨0, trivial, h 0⟩)
    (le_csInf ⟨c, 0, trivial, h 0⟩ fun _ ⟨x, _, hy⟩ ↦ (hy ▸ h x).ge)

private lemma fin2_sInf_pair_zero {g : Fin 2 → ℝ} {a : Fin 2} (ha : g a = 0)
    (hNonneg : ∀ x, 0 ≤ g x) : sInf (g '' Set.univ) = 0 :=
  le_antisymm (csInf_le (Set.Finite.bddBelow (Set.finite_univ.image _)) ⟨a, trivial, ha⟩)
    (le_csInf ⟨0, a, trivial, ha⟩ fun _ ⟨x, _, hy⟩ ↦ hy ▸ hNonneg x)

/-- Nontrivial `Fin 2` witness for binary Lagrangian duality: for the nonconvex bilinear recourse
`f z = 4 * (z 0 * (1 - z 1))` at `zHat = ![1, 0]`, `lam = 0` yields a strictly loose relaxation
(`0 < 4`), whereas the Zou--Ahmed--Sun penalty multiplier `lamStar i = 4 * (2 * zHat i - 1)` closes
the duality gap exactly and globally maximizes `lagrangianRelaxation f zHat`. -/
theorem exists_nontrivial_lagrangianRelaxation_strict_gap_and_exact :
    ∃ (f : (Fin 2 → ℝ) → ℝ) (zHat lamStar : Fin 2 → ℝ),
      ¬ ConvexOn ℝ {z : Fin 2 → ℝ | IsUnitIntervalVec z} f ∧ IsBinaryVec zHat ∧
      lagrangianRelaxation f zHat 0 < f zHat ∧
      lagrangianRelaxation f zHat lamStar = f zHat ∧
      IsMaxOn (lagrangianRelaxation f zHat) Set.univ lamStar := by
  let f : (Fin 2 → ℝ) → ℝ := fun z ↦ 4 * (z 0 * (1 - z 1))
  let zHat : Fin 2 → ℝ := ![1, 0]
  let lamStar : Fin 2 → ℝ := fun i ↦ 4 * (2 * zHat i - 1)
  have hNotConv : ¬ ConvexOn ℝ {z : Fin 2 → ℝ | IsUnitIntervalVec z} f := by
    intro hConv
    have hIneq := hConv.2 fin2_isBinaryVec_00.isUnitIntervalVec
      fin2_isBinaryVec_11.isUnitIntervalVec (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hMid : ((1 / 2 : ℝ) • (![0, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![1, 1] : Fin 2 → ℝ)) =
        ![1 / 2, 1 / 2] := by ext i; fin_cases i <;> norm_num
    rw [hMid] at hIneq
    norm_num [f] at hIneq
  have hGap0 : lagrangianRelaxation f zHat 0 < f zHat := by
    have hLe0 := lagrangianRelaxation_le f zHat 0 fin2_isBinaryVec_00
    norm_num [f, zHat] at hLe0 ⊢
    linarith
  have hBound : ∀ z : Fin 2 → ℝ, IsBinaryVec z → f zHat - f z ≤ 4 := fun z hz ↦ by
    rcases fin2_isBinaryVec_cases hz with rfl | rfl | rfl | rfl <;> norm_num [f, zHat]
  obtain ⟨hExact, hMax⟩ :=
    lagrangianRelaxation_binaryPenalty_eq fin2_isBinaryVec_10 (by norm_num) hBound
  exact ⟨f, zHat, lamStar, hNotConv, fin2_isBinaryVec_10, hGap0, hExact, hMax⟩

/-- Concrete nontrivial 2-step finite decomposition convergence witness on `Fin 2`:
with `P = {z | IsBinaryVec z}`, first-stage cost `c z = 2 * z 0 + 3 * z 1`, two equally
weighted scenarios `p = ![1/2, 1/2]`, `f 0 z = 10 * (1 - z 0) * (1 - z 1)`, and
`f 1 z = 8 * (1 - z 1)`, the trajectory visits `![0, 0]`, `![1, 0]`, and `![0, 1]` with strictly
progressing bounds `lb : 0 < 2 < 3` and `ub : 9 > 6 > 3`, terminating at `T = 2` with the unique
global optimum `![0, 1]`. -/
theorem exists_nontrivial_lagrangian_decomposition_two_step :
    let P : Set (Fin 2 → ℝ) := {z | IsBinaryVec z}
    let c : (Fin 2 → ℝ) → ℝ := fun z ↦ 2 * z 0 + 3 * z 1
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : Fin 2 → (Fin 2 → ℝ) → ℝ := fun ω z ↦
      if ω = 0 then 10 * (1 - z 0) * (1 - z 1) else 8 * (1 - z 1)
    let x : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then ![0, 0] else if t = 1 then ![1, 0] else ![0, 1]
    let V : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
    let v : ℕ → Fin 2 → ℝ := fun t ω ↦ f ω (x t)
    let lam : ℕ → Fin 2 → Fin 2 → ℝ := fun t ω ↦
      if t = 0 then (if ω = 0 then ![-10, -10] else ![-8, -8])
      else if t = 1 then (if ω = 0 then ![0, 0] else ![8, -8]) else ![0, 0]
    let stepCost : ℕ → ℝ := fun t ↦ c (x t) + ∑ ω : Fin 2, p ω * f ω (x t)
    let lb : ℕ → ℝ := fun t ↦ c (x t) + ∑ ω : Fin 2, p ω * V t ω
    let ub : ℕ → ℝ := fun t ↦
      (Finset.range (t + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) stepCost
    (∀ t ω, IsBendersCut P (f ω) (lagrangianCut (v t ω) (lam t ω) (x t))) ∧
      (∀ t ω, lagrangianCut (v t ω) (lam t ω) (x t) (x t) = f ω (x t)) ∧
      Monotone lb ∧ Antitone ub ∧ lb 0 < lb 1 ∧ lb 1 < lb 2 ∧
      ub 2 < ub 1 ∧ ub 1 < ub 0 ∧ lb 2 = ub 2 ∧ lb 2 = stepCost 2 ∧
      IsMinOn (fun x' ↦ c x' + ∑ ω : Fin 2, p ω * f ω x') P (x 2) := by
  intro P c p f x V v lam stepCost lb ub
  let cuts₀ : Unit → Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ _ _ ↦ 0
  have hxMem : ∀ t, x t ∈ P := fun t ↦ by
    rcases t with _ | _ | t <;>
      [exact fin2_isBinaryVec_00; exact fin2_isBinaryVec_10; exact fin2_isBinaryVec_01]
  have hCutValid : ∀ t ω, IsBendersCut P (f ω) (lagrangianCut (v t ω) (lam t ω) (x t)) := by
    intro t ω z hz
    rcases fin2_isBinaryVec_cases hz with rfl | rfl | rfl | rfl <;>
    · rcases t with _ | _ | t <;> fin_cases ω <;> simp [lagrangianCut_apply, v, lam, x, f]
  have hCutTight : ∀ t ω, lagrangianCut (v t ω) (lam t ω) (x t) (x t) = f ω (x t) :=
    fun t ω ↦ lagrangianCut_self (v t ω) (lam t ω) (x t)
  have hFeas : ∀ t, LagrangianMasterFeasible P
      (Sum.elim (fun k₀ ω x' ↦ cuts₀ k₀ ω x')
        (fun k : Fin t ↦ fun ω x' ↦ lagrangianCut (v k.val ω) (lam k.val ω) (x k.val) x'))
      (x t) (V t) := by
    intro t
    refine ⟨hxMem t, fun k ω ↦ ?_⟩
    rcases k with k₀ | ⟨k, hkLt⟩
    · simp [cuts₀, V]
    · rcases t with _ | _ | t
      · omega
      · obtain rfl : k = 0 := by omega
        fin_cases ω <;> simp [lagrangianCut_apply, v, lam, x, f, V]
      · rcases k with _ | _ | k <;> fin_cases ω <;> simp [lagrangianCut_apply, v, lam, x, f, V]
  have hMin : ∀ t, IsMinOn
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ lagrangianMasterObj c p q.1 q.2)
      (masterCutFeasibleSet P
        (Sum.elim (fun k₀ ω x' ↦ cuts₀ k₀ ω x')
          (fun k : Fin t ↦ fun ω x' ↦ lagrangianCut (v k.val ω) (lam k.val ω) (x k.val) x')))
      (x t, V t) := by
    intro t ⟨z, V'⟩ hzFeas
    change lagrangianMasterObj c p (x t) (V t) ≤ lagrangianMasterObj c p z V'
    have hVNonneg : ∀ ω, 0 ≤ V' ω := fun ω ↦ hzFeas.2 (Sum.inl ()) ω
    rcases t with _ | _ | t
    · rw [show lagrangianMasterObj c p (x 0) (V 0) = 0 by
        simp [lagrangianMasterObj_apply, c, x, p, V], lagrangianMasterObj_apply]
      rcases fin2_isBinaryVec_cases hzFeas.1 with rfl | rfl | rfl | rfl <;>
        simp [c, p, Fin.sum_univ_two] <;> nlinarith [hVNonneg 0, hVNonneg 1]
    · rw [show lagrangianMasterObj c p (x 1) (V 1) = 2 by
        simp [lagrangianMasterObj_apply, c, x, p, V], lagrangianMasterObj_apply]
      have hCut00 := hzFeas.2 (Sum.inr ⟨0, by omega⟩) 0
      have hCut01 := hzFeas.2 (Sum.inr ⟨0, by omega⟩) 1
      simp only [Sum.elim_inr, lagrangianCut_apply, v, lam, x, f] at hCut00 hCut01
      rcases fin2_isBinaryVec_cases hzFeas.1 with rfl | rfl | rfl | rfl <;>
        simp [c, p, Fin.sum_univ_two] at hCut00 hCut01 ⊢ <;>
        nlinarith [hVNonneg 0, hVNonneg 1, hCut00, hCut01]
    · rw [show lagrangianMasterObj c p (x (t + 2)) (V (t + 2)) = 3 by
        simp [lagrangianMasterObj_apply, c, x, p, V], lagrangianMasterObj_apply]
      have hCut00 := hzFeas.2 (Sum.inr ⟨0, by omega⟩) 0
      have hCut11 := hzFeas.2 (Sum.inr ⟨1, by omega⟩) 1
      simp only [Sum.elim_inr, lagrangianCut_apply, v, lam, x, f] at hCut00 hCut11
      rcases fin2_isBinaryVec_cases hzFeas.1 with rfl | rfl | rfl | rfl <;>
        simp [c, p, Fin.sum_univ_two] at hCut00 hCut11 ⊢ <;>
        nlinarith [hVNonneg 0, hVNonneg 1, hCut00, hCut11]
  have hCuts0Valid : ∀ k₀ ω, IsBendersCut {z | IsBinaryVec z} (f ω) (cuts₀ k₀ ω) := by
    intro _ ω z hz
    rcases fin2_isBinaryVec_cases hz with rfl | rfl | rfl | rfl <;> fin_cases ω <;> simp [cuts₀, f]
  have hConv := lagrangian_decomposition_finite_termination (ι₀ := Fin 2) (ι := Fin 2)
    (stateOf := id) (proj := fun _ z ↦ z) (fun ω ↦ by fin_cases ω <;> norm_num [p])
    (fun _ hx' ↦ hx') (fun _ _ hz ↦ hz) hCuts0Valid hCutValid hCutTight hFeas hMin
  have hLb : lb 0 = 0 ∧ lb 1 = 2 ∧ lb 2 = 3 := by simp [lb, c, x, p, V]
  have hSc : stepCost 0 = 9 ∧ stepCost 1 = 6 ∧ stepCost 2 = 3 := by
    simp [stepCost, c, x, p, f]; norm_num
  have hUb0 : ub 0 = 9 := by simpa [ub] using hSc.1
  have hUb1 : ub 1 = 6 := by simp [ub, Finset.range_add_one, hSc.1, hSc.2.1]; norm_num
  have hUb2 : ub 2 = 3 := by
    have hR : Finset.range 3 = {0, 1, 2} := by decide
    simp only [ub, hR]
    change min (stepCost 0) (min (stepCost 1) (stepCost 2)) = 3
    rw [hSc.1, hSc.2.1, hSc.2.2]; norm_num
  have hMin2 : IsMinOn (fun x' ↦ c x' + ∑ ω : Fin 2, p ω * f ω x') P (x 2) := by
    intro z hz; change stepCost 2 ≤ c z + ∑ ω : Fin 2, p ω * f ω z; rw [hSc.2.2]
    rcases fin2_isBinaryVec_cases hz with rfl | rfl | rfl | rfl <;>
      simp [c, p, f, Fin.sum_univ_two] <;> norm_num
  exact ⟨hCutValid, hCutTight, hConv.1, hConv.2.1, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, hMin2⟩

/-- Strict separation witness for `ws_le_stochastic_le_robust` on `Fin 2`: with two equally
weighted scenarios and opposing binary recourse costs, wait-and-see (`0`), stochastic (`2`), and
robust (`4`) optimal values are strictly separated (`0 < 2 < 4`). -/
theorem exists_nontrivial_ws_lt_stochastic_lt_robust :
    ∃ (p : Fin 2 → ℝ) (Q : Fin 2 → Fin 2 → ℝ),
      (∀ ω, 0 ≤ p ω) ∧ (∑ ω : Fin 2, p ω = 1) ∧
      ∑ ω : Fin 2, p ω * sInf (Q ω '' Set.univ) <
        sInf ((fun x ↦ ∑ ω : Fin 2, p ω * Q ω x) '' Set.univ) ∧
      sInf ((fun x ↦ ∑ ω : Fin 2, p ω * Q ω x) '' Set.univ) <
        sInf ((fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun ω ↦ Q ω x)) '' Set.univ) := by
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let Q : Fin 2 → Fin 2 → ℝ := fun ω x ↦ if ω = x then 0 else 4
  have hWS : ∑ ω : Fin 2, p ω * sInf (Q ω '' Set.univ) = 0 := by
    have h0 := fin2_sInf_pair_zero (g := Q 0) (a := 0) (by simp [Q])
      (fun x ↦ by fin_cases x <;> norm_num [Q])
    have h1 := fin2_sInf_pair_zero (g := Q 1) (a := 1) (by simp [Q])
      (fun x ↦ by fin_cases x <;> norm_num [Q])
    rw [Fin.sum_univ_two, h0, h1]
    simp
  have hSP : sInf ((fun x ↦ ∑ ω : Fin 2, p ω * Q ω x) '' Set.univ) = 2 :=
    fin2_sInf_const fun x ↦ by fin_cases x <;> simp [p, Q, Fin.sum_univ_two] <;> norm_num
  have hRO : sInf ((fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun ω ↦ Q ω x)) ''
      Set.univ) = 4 :=
    fin2_sInf_const fun x ↦ by
      have hU : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      fin_cases x <;> simp [hU, Q]
  refine ⟨p, Q, fun ω ↦ by fin_cases ω <;> norm_num [p],
    by simp [p, Fin.sum_univ_two]; norm_num, ?_, ?_⟩ <;> linarith

end Witnesses

end PaperLib.Optimization
