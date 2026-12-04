module

public import PaperLib.Combinatorics.PolygonalComplex.Cheeger

/-!
# Cross-Degree Permutation Cocycle Distance and Collective Cheeger Constant

Cross-degree `Equiv.Perm.distErr` metric `cochain1DistSym` comparing permutation $1$-cochains
of possibly differing degrees `Fin n` and `Fin m`, distance `distToCocycleSym` to the family of all
permutation $1$-cocycles across `⨆_{m ≥ 2} Equiv.Perm (Fin m)`, and the collective
$1$-dimensional permutation cocycle Cheeger constant `cheeger1Sym` (`h₁(C, Sym)`).

## Main declarations

- `TauCeti.PolygonalComplex.cochain1DistSym`: expected `Equiv.Perm.distErr` distance between
  permutation $1$-cochains of degrees `n` and `m`.
- `TauCeti.PolygonalComplex.distToCocycleSym`: infimal cross-degree distance to `1`-cocycles of
  degree `m ≥ 2`.
- `TauCeti.PolygonalComplex.min_third_distToCocycle_le_distToCocycleSym`: quantitative
  non-degeneracy lower bound relating `distToCocycleSym` at degree `2` to fixed-degree
  `distToCocycle (permDistErrWeight 2)`.
- `TauCeti.PolygonalComplex.cheeger1Sym`: collective cocycle Cheeger constant $h_1(C, \mathrm{Sym})$
  over all degrees `n ≥ 2`.
- `TauCeti.PolygonalComplex.le_cheeger1Sym_of_forall`: general criterion deriving
  `K ≤ cheeger1Sym` from uniform cross-degree stability bounds and a degree-`2` non-cocycle
  witness.
-/

@[expose] public section

universe u v w

namespace TauCeti.PolygonalComplex

section SymCheeger

/-- Cross-degree permutation distance between two $1$-cochains of degrees `n` and `m` using
`Equiv.Perm.distErr`. -/
noncomputable def cochain1DistSym {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n m : ℕ} (μ₁ : FiniteProbDist C.graph.E)
    (α : Cochain1 C (Equiv.Perm (Fin n))) (ω : Cochain1 C (Equiv.Perm (Fin m))) : ℝ :=
  ∑ e : C.graph.E, μ₁ e * Equiv.Perm.distErr (α e) (ω e)

theorem cochain1DistSym_def {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n m : ℕ} (μ₁ : FiniteProbDist C.graph.E)
    (α : Cochain1 C (Equiv.Perm (Fin n))) (ω : Cochain1 C (Equiv.Perm (Fin m))) :
    cochain1DistSym μ₁ α ω =
      ∑ e : C.graph.E, μ₁ e * Equiv.Perm.distErr (α e) (ω e) := rfl

/-- Cross-degree permutation distance `cochain1DistSym` is nonnegative. -/
theorem cochain1DistSym_nonneg {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n m : ℕ} (μ₁ : FiniteProbDist C.graph.E)
    (α : Cochain1 C (Equiv.Perm (Fin n))) (ω : Cochain1 C (Equiv.Perm (Fin m))) :
    0 ≤ cochain1DistSym μ₁ α ω :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (μ₁.nonneg e) (Equiv.Perm.distErr_nonneg _ _)

/-- Within a fixed positive degree `n`, `cochain1DistSym` equals `cochain1Dist` for
`permDistErrWeight n`. -/
theorem cochain1DistSym_eq_cochain1Dist {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n : ℕ} [NeZero n] (μ₁ : FiniteProbDist C.graph.E)
    (α ω : Cochain1 C (Equiv.Perm (Fin n))) :
    cochain1DistSym μ₁ α ω = cochain1Dist (permDistErrWeight n) μ₁ α ω := by
  rw [cochain1DistSym_def, cochain1Dist_def]
  refine Finset.sum_congr rfl fun e _ ↦ congrArg (μ₁ e * ·) ?_
  rw [(permDistErrWeight n).map_mul_comm, permDistErrWeight_apply,
    Equiv.Perm.distErr_eq_movedNorm_div, Equiv.Perm.distErr_eq_movedNorm_div,
    mul_one, mul_inv_rev, inv_inv]

@[simp] theorem cochain1DistSym_self {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n : ℕ} [NeZero n] (μ₁ : FiniteProbDist C.graph.E)
    (α : Cochain1 C (Equiv.Perm (Fin n))) :
    cochain1DistSym μ₁ α α = 0 := by
  simp [cochain1DistSym_def]

private theorem distErr_swap_two_one (m : ℕ) :
    Equiv.Perm.distErr (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin m)) = 1 := by
  rw [Equiv.Perm.distErr_def, Equiv.Perm.agreeCount_def]
  have hempty : (Finset.univ.filter fun j : Fin (min 2 m) ↦
      ((Equiv.swap (0 : Fin 2) 1 (j.castLE (min_le_left 2 m)) : Fin 2) : ℕ) =
        ((1 : Equiv.Perm (Fin m)) (j.castLE (min_le_right 2 m)) : ℕ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    have hj2 : j.1 < 2 := lt_of_lt_of_le j.2 (min_le_left 2 m)
    simp only [Equiv.Perm.coe_one, id_eq, Fin.val_castLE]
    by_cases hj : j.1 = 0
    · simp [show j.castLE (min_le_left 2 m) = (0 : Fin 2) from Fin.ext hj, hj]
    · simp [show j.castLE (min_le_left 2 m) = (1 : Fin 2) from Fin.ext (by dsimp; omega)]; omega
  rw [hempty, Finset.card_empty]; simp

/-- Lower bound on cross-degree distance from `Equiv.Perm (Fin 2)` to `1 : Equiv.Perm (Fin m)`. -/
theorem distErr_perm2_one_ge (m : ℕ) (σ : Equiv.Perm (Fin 2)) :
    permDistErrWeight 2 σ ≤ Equiv.Perm.distErr σ (1 : Equiv.Perm (Fin m)) := by
  by_cases hσ : σ = 1
  · subst hσ; rw [BiInvariantWeight.map_one]; exact Equiv.Perm.distErr_nonneg _ _
  · have hswap : σ = Equiv.swap 0 1 := by revert σ hσ; decide
    subst hswap; rw [distErr_swap_two_one, permDistErrWeight_apply]
    exact Equiv.Perm.distErr_le_one _ _

/-- For `Equiv.Perm (Fin 2)` cochains, `cochain1Norm` bounds `cochain1DistSym` to any trivial
cochain `1` in degree `m`. -/
theorem cochain1DistSym_one_right_ge {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C (Equiv.Perm (Fin 2))) (m : ℕ) :
    cochain1Norm (permDistErrWeight 2) μ₁ α ≤
      cochain1DistSym μ₁ α (1 : Cochain1 C (Equiv.Perm (Fin m))) :=
  Finset.sum_le_sum fun e _ ↦ by
    rw [Cochain1.one_apply]
    exact mul_le_mul_of_nonneg_left (distErr_perm2_one_ge m (α e)) (μ₁.nonneg e)

/-- Cross-degree distance from a permutation $1$-cochain `α` to
`Z¹(C, Sym) = ⋃_{m ≥ 2} Z¹(C, Sym(m))`. -/
noncomputable def distToCocycleSym {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n : ℕ} (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C (Equiv.Perm (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (_ : 2 ≤ m) (ω : Cochain1 C (Equiv.Perm (Fin m))),
    IsCocycle1 ω ∧ r = cochain1DistSym μ₁ α ω}

theorem distToCocycleSym_def {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n : ℕ} (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C (Equiv.Perm (Fin n))) :
    distToCocycleSym μ₁ α = sInf {r : ℝ | ∃ (m : ℕ) (_ : 2 ≤ m)
      (ω : Cochain1 C (Equiv.Perm (Fin m))),
      IsCocycle1 ω ∧ r = cochain1DistSym μ₁ α ω} := rfl

/-- Cross-degree distance to cocycles is nonnegative. -/
theorem distToCocycleSym_nonneg {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n : ℕ} (μ₁ : FiniteProbDist C.graph.E) (α : Cochain1 C (Equiv.Perm (Fin n))) :
    0 ≤ distToCocycleSym μ₁ α :=
  le_csInf ⟨_, 2, le_rfl, (1 : Cochain1 C (Equiv.Perm (Fin 2))), isCocycle1_one, rfl⟩
    fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ cochain1DistSym_nonneg μ₁ α _

/-- Any `1`-cocycle in degree `m ≥ 2` upper-bounds `distToCocycleSym`. -/
theorem distToCocycleSym_le_of_isCocycle1 {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n m : ℕ} (hm : 2 ≤ m) (μ₁ : FiniteProbDist C.graph.E)
    (α : Cochain1 C (Equiv.Perm (Fin n))) {ω : Cochain1 C (Equiv.Perm (Fin m))}
    (hω : IsCocycle1 ω) :
    distToCocycleSym μ₁ α ≤ cochain1DistSym μ₁ α ω :=
  csInf_le ⟨0, by rintro _ ⟨m', _, ω', _, rfl⟩; exact cochain1DistSym_nonneg μ₁ α ω'⟩
    ⟨m, hm, ω, hω, rfl⟩

@[simp] theorem distToCocycleSym_of_isCocycle1 {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (μ₁ : FiniteProbDist C.graph.E)
    {α : Cochain1 C (Equiv.Perm (Fin n))} (hα : IsCocycle1 α) :
    distToCocycleSym μ₁ α = 0 :=
  le_antisymm
    ((distToCocycleSym_le_of_isCocycle1 hn μ₁ α hα).trans_eq (cochain1DistSym_self μ₁ α))
    (distToCocycleSym_nonneg μ₁ α)

theorem distToCocycleSym_one {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (μ₁ : FiniteProbDist C.graph.E) :
    distToCocycleSym μ₁ (1 : Cochain1 C (Equiv.Perm (Fin n))) = 0 :=
  distToCocycleSym_of_isCocycle1 hn μ₁ isCocycle1_one

/-- `distToCocycleSym` is bounded above by fixed-degree `distToCocycle` for `2 ≤ n`. -/
theorem distToCocycleSym_le_distToCocycle {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (μ₁ : FiniteProbDist C.graph.E)
    (α : Cochain1 C (Equiv.Perm (Fin n))) :
    distToCocycleSym μ₁ α ≤ distToCocycle (permDistErrWeight n) μ₁ α := by
  refine le_csInf ⟨_, 1, isCocycle1_one, rfl⟩ ?_
  rintro _ ⟨ω, hω, rfl⟩
  rw [← cochain1DistSym_eq_cochain1Dist]
  exact distToCocycleSym_le_of_isCocycle1 hn μ₁ α hω

/-- For a degree-`2` permutation `1`-cochain `α`, every target cocycle of degree `m ≥ 3` stays at
distance at least `1 / 3`, so `distToCocycleSym` is bounded below by
`min (1 / 3) (distToCocycle (permDistErrWeight 2) μ₁ α)`. -/
theorem min_third_distToCocycle_le_distToCocycleSym {C : PolygonalComplex.{u, v, w}}
    [Fintype C.graph.E] (μ₁ : FiniteProbDist C.graph.E)
    (α : Cochain1 C (Equiv.Perm (Fin 2))) :
    min (1 / 3 : ℝ) (distToCocycle (permDistErrWeight 2) μ₁ α) ≤
      distToCocycleSym μ₁ α := by
  refine le_csInf ⟨_, 2, le_rfl, (1 : Cochain1 C (Equiv.Perm (Fin 2))), isCocycle1_one, rfl⟩ ?_
  rintro _ ⟨m, hm, ω, hω, rfl⟩
  rcases eq_or_lt_of_le hm with rfl | hm3
  · refine min_le_of_right_le ?_
    rw [cochain1DistSym_eq_cochain1Dist]
    exact distToCocycle_le_of_isCocycle1 (permDistErrWeight 2) μ₁ α hω
  · refine min_le_of_left_le ?_
    have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    have hthird : ∀ e : C.graph.E,
        (1 / 3 : ℝ) ≤ Equiv.Perm.distErr (α e) (ω e) := fun e ↦ by
      have hm_r : (↑(2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      have hlb := Equiv.Perm.one_sub_min_div_max_le_distErr (α e) (ω e)
      rw [min_eq_left hm_r, max_eq_right hm] at hlb
      have h2m : (2 : ℝ) / m ≤ 2 / 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_ge3
      linarith
    calc (1 / 3 : ℝ) = ∑ e : C.graph.E, μ₁ e * (1 / 3 : ℝ) := by
          rw [← Finset.sum_mul, μ₁.sum_eq_one, one_mul]
      _ ≤ ∑ e : C.graph.E, μ₁ e * Equiv.Perm.distErr (α e) (ω e) :=
          Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hthird e) (μ₁.nonneg e)

/-- Any degree-`2` `1`-cochain with nonzero fixed-degree `distToCocycle` also has nonzero
cross-degree `distToCocycleSym`. -/
theorem distToCocycleSym_ne_zero_of_distToCocycle_ne_zero {C : PolygonalComplex.{u, v, w}}
    [Fintype C.graph.E] {μ₁ : FiniteProbDist C.graph.E}
    {α : Cochain1 C (Equiv.Perm (Fin 2))}
    (h : distToCocycle (permDistErrWeight 2) μ₁ α ≠ 0) :
    distToCocycleSym μ₁ α ≠ 0 := by
  have hpos : 0 < distToCocycle (permDistErrWeight 2) μ₁ α :=
    lt_of_le_of_ne (distToCocycle_nonneg _ _ _) (Ne.symm h)
  have hmin : 0 < min (1 / 3 : ℝ) (distToCocycle (permDistErrWeight 2) μ₁ α) :=
    lt_min (by norm_num) hpos
  exact (hmin.trans_le (min_third_distToCocycle_le_distToCocycleSym μ₁ α)).ne'

/-- Collective $1$-dimensional permutation cocycle Cheeger constant $h_1(C, \mathrm{Sym})$ across
all finite permutation degrees `n ≥ 2`. -/
noncomputable def cheeger1Sym (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    [Fintype C.Face] (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) : ℝ :=
  guardedInf {r : ℝ | ∃ (n : ℕ) (_ : NeZero n) (_ : 2 ≤ n)
    (α : Cochain1 C (Equiv.Perm (Fin n))),
    distToCocycleSym μ₁ α ≠ 0 ∧
      r = coboundary1Norm (permDistErrWeight n) μ₂ α / distToCocycleSym μ₁ α}

theorem cheeger1Sym_def (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    [Fintype C.Face] (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    cheeger1Sym C μ₁ μ₂ = guardedInf {r : ℝ | ∃ (n : ℕ) (_ : NeZero n) (_ : 2 ≤ n)
      (α : Cochain1 C (Equiv.Perm (Fin n))),
      distToCocycleSym μ₁ α ≠ 0 ∧
        r = coboundary1Norm (permDistErrWeight n) μ₂ α / distToCocycleSym μ₁ α} := rfl

/-- The collective Cheeger constant `cheeger1Sym` is nonnegative. -/
theorem cheeger1Sym_nonneg (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    [Fintype C.Face] (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    0 ≤ cheeger1Sym C μ₁ μ₂ :=
  guardedInf_nonneg fun _ ⟨_, _, _, α, _, hr⟩ ↦
    hr ▸ div_nonneg (coboundary1Norm_nonneg _ μ₂ α) (distToCocycleSym_nonneg μ₁ α)

/-- Fundamental inequality `cheeger1Sym * distToCocycleSym ≤ coboundary1Norm` in degree
`2 ≤ n`. -/
theorem cheeger1Sym_mul_distToCocycleSym_le {C : PolygonalComplex.{u, v, w}}
    [Fintype C.graph.E] [Fintype C.Face] (μ₁ : FiniteProbDist C.graph.E)
    (μ₂ : FiniteProbDist C.Face) {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (α : Cochain1 C (Equiv.Perm (Fin n))) :
    cheeger1Sym C μ₁ μ₂ * distToCocycleSym μ₁ α ≤
      coboundary1Norm (permDistErrWeight n) μ₂ α := by
  by_cases h0 : distToCocycleSym μ₁ α = 0
  · rw [h0, mul_zero]; exact coboundary1Norm_nonneg _ μ₂ α
  · refine (le_div_iff₀ (lt_of_le_of_ne (distToCocycleSym_nonneg μ₁ α) (Ne.symm h0))).mp
      (guardedInf_le ?_ ⟨n, inferInstance, hn, α, h0, rfl⟩)
    exact ⟨0, fun _ ⟨_, _, _, ω, _, hr⟩ ↦
      hr ▸ div_nonneg (coboundary1Norm_nonneg _ μ₂ ω) (distToCocycleSym_nonneg μ₁ ω)⟩

/-- Upper bound on `cheeger1Sym` from any test `1`-cochain with nonzero `distToCocycleSym`. -/
theorem cheeger1Sym_le_div {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    [Fintype C.Face] (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (α : Cochain1 C (Equiv.Perm (Fin n)))
    (h0 : distToCocycleSym μ₁ α ≠ 0) :
    cheeger1Sym C μ₁ μ₂ ≤
      coboundary1Norm (permDistErrWeight n) μ₂ α / distToCocycleSym μ₁ α :=
  (le_div_iff₀ (lt_of_le_of_ne (distToCocycleSym_nonneg μ₁ α) (Ne.symm h0))).mpr
    (cheeger1Sym_mul_distToCocycleSym_le μ₁ μ₂ hn α)

/-- Lower bound criterion for the collective Cheeger constant `cheeger1Sym`: given a non-vacuity
witness in some degree `2 ≤ n` with `distToCocycleSym μ₁ α₀ ≠ 0` and a uniform ratio bound
`K ≤ ‖δα‖ / distToCocycleSym μ₁ α` (equivalently `K * distToCocycleSym ≤ ‖δα‖`),
one has `K ≤ cheeger1Sym C μ₁ μ₂`. -/
theorem le_cheeger1Sym_of_forall {C : PolygonalComplex.{u, v, w}} [Fintype C.graph.E]
    [Fintype C.Face] (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face)
    (h_ex : ∃ (n : ℕ) (_ : NeZero n) (_ : 2 ≤ n)
      (α₀ : Cochain1 C (Equiv.Perm (Fin n))), distToCocycleSym μ₁ α₀ ≠ 0)
    {K : ℝ}
    (hK : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ α : Cochain1 C (Equiv.Perm (Fin n)),
      K * distToCocycleSym μ₁ α ≤ coboundary1Norm (permDistErrWeight n) μ₂ α) :
    K ≤ cheeger1Sym C μ₁ μ₂ := by
  obtain ⟨n₀, hn0, hn0_two, α₀, hne₀⟩ := h_ex
  rw [cheeger1Sym_def]
  refine le_guardedInf ?_ ?_
  · exact ⟨_, n₀, hn0, hn0_two, α₀, hne₀, rfl⟩
  · rintro _ ⟨n, hnZ, hn, α, hne, rfl⟩
    have : NeZero n := hnZ
    exact (le_div_iff₀ (lt_of_le_of_ne (distToCocycleSym_nonneg μ₁ α) (Ne.symm hne))).mpr
      (hK n hn α)

end SymCheeger

end TauCeti.PolygonalComplex

end
