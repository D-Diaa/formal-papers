module

public import PaperLib.Optimization.IntegerProgramming.CutGenerating.Basic
public import PaperLib.Optimization.IntegerProgramming.CutGenerating.Continuous
public import PaperLib.Optimization.LatticeFree.Basic
public import PaperLib.Optimization.LatticeFree.PlanarQuad

/-!
# Planar Classification of Maximal Lattice-Free Convex Sets and Split Polyhedra

Split polyhedra in arbitrary finite dimension `Fin n → ℝ`, the Cornuéjols–Margot planar
trichotomy for full-dimensional maximal `(b + ℤ^2)`-free convex sets, and structural and
extremality properties of maximal lattice-free split polyhedra:

1. **Split polyhedra (`IsSplitPolyhedron`)**: general definition in `Fin n → ℝ` as a
   nondegenerate parallel slab `{x | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂}` (`a ≠ 0`, `c₁ < c₂`),
   canonical two-row irredundant half-space representation
   (`IsSplitPolyhedron.exists_irredundant_halfspaceInter`), basic convexity, topology,
   polyhedrality, and lineality API (`convex`, `isClosed`, `interior_nonempty`,
   `isConvexPolyhedron`, `finrank_linealitySubmodule`, `not_isBounded_of_two_le`), and
   nontrivial positive and negative witnesses on `Fin 2 → ℝ`.
2. **Planar maximal lattice-free trichotomy (`planar_maximalLatticeFree_trichotomy`)**:
   every full-dimensional (`(interior K).Nonempty`) maximal `(b + ℤ^2)`-free convex set
   `K ⊆ (Fin 2 → ℝ)` is a split polyhedron (`IsSplitPolyhedron K`), a full-dimensional
   triangle (`IsFullDimSimplex K`), or a planar quadrilateral (`IsPlanarQuad K`).
3. **Maximal lattice-free split structure and extremality**:
   - Integer normal characterization (`IsSplitPolyhedron.exists_int_normal_of_maximalLatticeFree`):
     every maximal `(b + ℤ^n)`-free split polyhedron admits a nonzero integer normal `p ∈ ℤ^n`
     with slab bounds `c₁ < c₂` each attained by points of `b + ℤ^n`.
   - Explicit gauge formula (`IsSplitPolyhedron.gauge_eq_max_of_zero_mem_interior`): for any
     split polyhedron `K = {x | -c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂}` with `0 < c₁, c₂`,
     `gauge K r = max ((a ⬝ᵥ r) / c₂) (-(a ⬝ᵥ r) / c₁)`.
   - Extremality of split gauges (`isExtremeCCGF_gauge_of_isSplitPolyhedron`): for any
     `b : Fin n → ℝ` and any maximal `(b + ℤ^n)`-free split polyhedron `K` with
     `0 ∈ interior K`, `gauge K` is an extreme continuous cut-generating function
     (`IsExtremeCCGF`) for `affineLattice b` (in arbitrary dimension `n`).

## Main declarations

- `Optimization.LatticeFree.IsSplitPolyhedron`,
  `Optimization.LatticeFree.isSplitPolyhedron_def`,
  `Optimization.LatticeFree.isSplitPolyhedron_iff`,
  `Optimization.LatticeFree.isSplitPolyhedron_iff_unitWidth`,
  `Optimization.LatticeFree.isIrredundantHalfspaceRep_split`,
  `Optimization.LatticeFree.IsSplitPolyhedron.exists_irredundant_halfspaceInter`,
  `Optimization.LatticeFree.IsSplitPolyhedron.convex`,
  `Optimization.LatticeFree.IsSplitPolyhedron.isClosed`,
  `Optimization.LatticeFree.IsSplitPolyhedron.interior_nonempty`,
  `Optimization.LatticeFree.IsSplitPolyhedron.isConvexPolyhedron`,
  `Optimization.LatticeFree.IsSplitPolyhedron.finrank_linealitySubmodule`,
  `Optimization.LatticeFree.IsSplitPolyhedron.not_isBounded_of_two_le`,
  `Optimization.LatticeFree.IsSplitPolyhedron.eq_slab_of_zero_mem_interior`,
  `Optimization.LatticeFree.gauge_split_slab`,
  `Optimization.LatticeFree.IsSplitPolyhedron.gauge_eq_max_of_zero_mem_interior`
- `Optimization.LatticeFree.planar_maximalLatticeFree_trichotomy`
- `Optimization.LatticeFree.IsSplitPolyhedron.exists_int_normal_of_maximalLatticeFree`,
  `Optimization.LatticeFree.IsSplitPolyhedron.exists_int_normal_of_zero_mem_interior`,
  `Optimization.LatticeFree.isMinimalCCGF_gauge_of_isSplitPolyhedron`,
  `Optimization.LatticeFree.isExtremeCCGF_gauge_of_isSplitPolyhedron`
- `Optimization.LatticeFree.exists_isSplitPolyhedron_fin_two`,
  `Optimization.LatticeFree.exists_not_isSplitPolyhedron_fin_two`
-/

@[expose] public section

open Set PaperLib.Optimization.CutGenerating
open scoped Matrix Topology

namespace Optimization.LatticeFree

/-! ### 1. Split polyhedra in `Fin n → ℝ` -/

section SplitPolyhedron

variable {n : ℕ}

/-- A **split polyhedron** in `Fin n → ℝ`: a nondegenerate closed slab bounded by two
parallel hyperplanes `{x | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂}` with `a ≠ 0` and `c₁ < c₂`. -/
def IsSplitPolyhedron (K : Set (Fin n → ℝ)) : Prop :=
  ∃ a : Fin n → ℝ, a ≠ 0 ∧ ∃ c₁ c₂ : ℝ, c₁ < c₂ ∧
    K = {x : Fin n → ℝ | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂}

lemma isSplitPolyhedron_def (K : Set (Fin n → ℝ)) :
    IsSplitPolyhedron K =
      (∃ a : Fin n → ℝ, a ≠ 0 ∧ ∃ c₁ c₂ : ℝ, c₁ < c₂ ∧
        K = {x : Fin n → ℝ | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂}) := rfl

@[simp, grind =]
lemma isSplitPolyhedron_iff {K : Set (Fin n → ℝ)} :
    IsSplitPolyhedron K ↔
      ∃ a : Fin n → ℝ, a ≠ 0 ∧ ∃ c₁ c₂ : ℝ, c₁ < c₂ ∧
        K = {x : Fin n → ℝ | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂} := Iff.rfl

/-- Every split polyhedron admits a unit-width slab representation
`{x | c₀ ≤ p ⬝ᵥ x ∧ p ⬝ᵥ x ≤ c₀ + 1}` with `p ≠ 0`. -/
theorem isSplitPolyhedron_iff_unitWidth {K : Set (Fin n → ℝ)} :
    IsSplitPolyhedron K ↔
      ∃ p : Fin n → ℝ, p ≠ 0 ∧ ∃ c₀ : ℝ,
        K = {x : Fin n → ℝ | c₀ ≤ p ⬝ᵥ x ∧ p ⬝ᵥ x ≤ c₀ + 1} := by
  refine ⟨fun ⟨a, ha, c₁, c₂, hlt, hK⟩ ↦ ?_, fun ⟨p, hp, c₀, hK⟩ ↦
    ⟨p, hp, c₀, c₀ + 1, by linarith, hK⟩⟩
  have hpos : 0 < c₂ - c₁ := sub_pos.mpr hlt
  refine ⟨(c₂ - c₁)⁻¹ • a, smul_ne_zero (inv_ne_zero hpos.ne') ha,
    c₁ / (c₂ - c₁), ?_⟩
  rw [hK]; ext x
  simp only [Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul, inv_mul_eq_div]
  have h1 : c₁ / (c₂ - c₁) + 1 = c₂ / (c₂ - c₁) := by
    rw [div_add_one hpos.ne']; ring
  rw [h1, div_le_div_iff_of_pos_right hpos, div_le_div_iff_of_pos_right hpos]

private lemma dotProduct_self_pos_local {a : Fin n → ℝ} (ha : a ≠ 0) : 0 < a ⬝ᵥ a := by
  have hne : ∃ i : Fin n, a i ≠ 0 := by
    by_contra! hall; exact ha (funext hall)
  obtain ⟨i, hi⟩ := hne
  refine lt_of_lt_of_le (mul_self_pos.mpr hi) ?_
  simpa [dotProduct] using Finset.single_le_sum (f := fun j : Fin n ↦ a j * a j)
    (fun j _ ↦ mul_self_nonneg (a j)) (Finset.mem_univ i)

/-- Every split slab `{x | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂}` (`a ≠ 0`, `c₁ < c₂`) admits the
canonical two-row irredundant half-space representation `halfspaceInter ![a, -a] ![c₂, -c₁]`. -/
theorem isIrredundantHalfspaceRep_split {a : Fin n → ℝ} (ha : a ≠ 0) {c₁ c₂ : ℝ}
    (hlt : c₁ < c₂) :
    IsIrredundantHalfspaceRep (![a, -a] : Fin 2 → Fin n → ℝ) ![c₂, -c₁] ∧
      {x : Fin n → ℝ | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂} =
        halfspaceInter (![a, -a] : Fin 2 → Fin n → ℝ) ![c₂, -c₁] := by
  have haa : 0 < a ⬝ᵥ a := dotProduct_self_pos_local ha
  have hscale (t : ℝ) : a ⬝ᵥ ((t / (a ⬝ᵥ a)) • a) = t := by
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ haa.ne']
  refine ⟨isIrredundantHalfspaceRep_iff.mpr ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · simpa using ha
    · simpa using neg_ne_zero.mpr ha
  · refine ⟨(((c₁ + c₂) / 2) / (a ⬝ᵥ a)) • a, fun i ↦ ?_⟩
    fin_cases i
    · change a ⬝ᵥ (((c₁ + c₂) / 2 / (a ⬝ᵥ a)) • a) < c₂
      rw [hscale]; linarith
    · change (-a) ⬝ᵥ (((c₁ + c₂) / 2 / (a ⬝ᵥ a)) • a) < -c₁
      rw [neg_dotProduct, hscale]; linarith
  · fin_cases i
    · refine ⟨(c₂ / (a ⬝ᵥ a)) • a, ?_, fun j hj ↦ ?_⟩
      · change a ⬝ᵥ ((c₂ / (a ⬝ᵥ a)) • a) = c₂; exact hscale c₂
      · fin_cases j
        · exact absurd rfl hj
        · change (-a) ⬝ᵥ ((c₂ / (a ⬝ᵥ a)) • a) < -c₁
          rw [neg_dotProduct, hscale]; linarith
    · refine ⟨(c₁ / (a ⬝ᵥ a)) • a, ?_, fun j hj ↦ ?_⟩
      · change (-a) ⬝ᵥ ((c₁ / (a ⬝ᵥ a)) • a) = -c₁
        rw [neg_dotProduct, hscale]
      · fin_cases j
        · change a ⬝ᵥ ((c₁ / (a ⬝ᵥ a)) • a) < c₂
          rw [hscale]; linarith
        · exact absurd rfl hj
  · ext x
    simp only [Set.mem_ofPred_eq, mem_halfspaceInter_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_dotProduct, neg_le_neg_iff]
    exact and_comm

/-- Every split polyhedron admits a two-row irredundant half-space representation. -/
theorem IsSplitPolyhedron.exists_irredundant_halfspaceInter {K : Set (Fin n → ℝ)}
    (hK : IsSplitPolyhedron K) :
    ∃ (a : Fin 2 → Fin n → ℝ) (c : Fin 2 → ℝ),
      IsIrredundantHalfspaceRep a c ∧ K = halfspaceInter a c := by
  obtain ⟨u, hu, c₁, c₂, hlt, rfl⟩ := hK
  obtain ⟨hirr, heq⟩ := isIrredundantHalfspaceRep_split hu hlt
  exact ⟨![u, -u], ![c₂, -c₁], hirr, heq⟩

/-- Every split polyhedron is convex. -/
theorem IsSplitPolyhedron.convex {K : Set (Fin n → ℝ)} (hK : IsSplitPolyhedron K) :
    Convex ℝ K := by
  obtain ⟨a, c, _, rfl⟩ := hK.exists_irredundant_halfspaceInter
  exact convex_halfspaceInter a c

/-- Every split polyhedron is closed. -/
theorem IsSplitPolyhedron.isClosed {K : Set (Fin n → ℝ)} (hK : IsSplitPolyhedron K) :
    IsClosed K := by
  obtain ⟨a, c, _, rfl⟩ := hK.exists_irredundant_halfspaceInter
  exact isClosed_halfspaceInter a c

/-- Every split polyhedron has nonempty interior. -/
theorem IsSplitPolyhedron.interior_nonempty {K : Set (Fin n → ℝ)} (hK : IsSplitPolyhedron K) :
    (interior K).Nonempty := by
  obtain ⟨a, c, hirr, rfl⟩ := hK.exists_irredundant_halfspaceInter
  exact hirr.interior_nonempty

/-- Every split polyhedron is nonempty. -/
theorem IsSplitPolyhedron.nonempty {K : Set (Fin n → ℝ)} (hK : IsSplitPolyhedron K) :
    K.Nonempty :=
  hK.interior_nonempty.mono interior_subset

/-- Every split polyhedron is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem IsSplitPolyhedron.isConvexPolyhedron {K : Set (Fin n → ℝ)} (hK : IsSplitPolyhedron K) :
    TauCeti.IsConvexPolyhedron K := by
  obtain ⟨a, c, _, rfl⟩ := hK.exists_irredundant_halfspaceInter
  exact isConvexPolyhedron_halfspaceInter a c

/-- The interior of a split slab `{x | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂}` (`a ≠ 0`, `c₁ < c₂`) is
the open slab `{x | c₁ < a ⬝ᵥ x ∧ a ⬝ᵥ x < c₂}`. -/
theorem interior_split_slab {a : Fin n → ℝ} (ha : a ≠ 0) {c₁ c₂ : ℝ} (hlt : c₁ < c₂) :
    interior {x : Fin n → ℝ | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂} =
      {x : Fin n → ℝ | c₁ < a ⬝ᵥ x ∧ a ⬝ᵥ x < c₂} := by
  obtain ⟨hirr, heq⟩ := isIrredundantHalfspaceRep_split ha hlt
  rw [heq, interior_halfspaceInter_eq hirr.2.1]
  ext x
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_dotProduct, neg_lt_neg_iff]
  exact and_comm

/-- The lineality space of a split slab `{x | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂}`
(`a ≠ 0`, `c₁ < c₂`) is the hyperplane `{v | a ⬝ᵥ v = 0}`. -/
theorem linealitySubmodule_split_slab {a : Fin n → ℝ} (ha : a ≠ 0) {c₁ c₂ : ℝ}
    (hlt : c₁ < c₂) :
    (linealitySubmodule {x : Fin n → ℝ | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂} :
        Set (Fin n → ℝ)) =
      {v : Fin n → ℝ | a ⬝ᵥ v = 0} := by
  obtain ⟨hirr, heq⟩ := isIrredundantHalfspaceRep_split ha hlt
  rw [heq, linealitySubmodule_halfspaceInter hirr.nonempty]
  ext v
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_dotProduct, neg_eq_zero, and_self]

/-- The lineality space of any split polyhedron in `Fin n → ℝ` has dimension `n - 1`. -/
theorem IsSplitPolyhedron.finrank_linealitySubmodule {K : Set (Fin n → ℝ)}
    (hK : IsSplitPolyhedron K) :
    Module.finrank ℝ (linealitySubmodule K) = n - 1 := by
  obtain ⟨a, ha, c₁, c₂, hlt, rfl⟩ := hK
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ a ⬝ᵥ v
      map_add' := fun u v ↦ dotProduct_add a u v
      map_smul' := fun r v ↦ by simp [dotProduct_smul] }
  have hker :
      linealitySubmodule {x : Fin n → ℝ | c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂} = LinearMap.ker φ :=
    SetLike.coe_injective (linealitySubmodule_split_slab ha hlt)
  have hφ_ne : φ ≠ 0 := fun h0 ↦ (dotProduct_self_pos_local ha).ne' <| by
    simpa [φ] using LinearMap.congr_fun h0 a
  have hadd := Module.Dual.finrank_ker_add_one_of_ne_zero hφ_ne
  rw [Module.finrank_pi, Fintype.card_fin] at hadd
  rw [hker]; omega

/-- Every split polyhedron in dimension `n ≥ 2` is unbounded. -/
theorem IsSplitPolyhedron.not_isBounded_of_two_le (hn : 2 ≤ n) {K : Set (Fin n → ℝ)}
    (hK : IsSplitPolyhedron K) : ¬ Bornology.IsBounded K := by
  intro hbdd
  have hbot : linealitySubmodule K = ⊥ :=
    linealitySubmodule_eq_bot_of_isBounded hbdd hK.nonempty
  have hdim := hK.finrank_linealitySubmodule
  rw [hbot, finrank_bot] at hdim
  omega

/-- A split polyhedron containing `0` in its interior can be written as
`{x | -c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂}` with `a ≠ 0`, `0 < c₁`, and `0 < c₂`. -/
theorem IsSplitPolyhedron.eq_slab_of_zero_mem_interior {K : Set (Fin n → ℝ)}
    (hK : IsSplitPolyhedron K) (h0 : (0 : Fin n → ℝ) ∈ interior K) :
    ∃ a : Fin n → ℝ, a ≠ 0 ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      K = {x : Fin n → ℝ | -c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂} := by
  obtain ⟨a, ha, d₁, d₂, hlt, rfl⟩ := hK
  rw [interior_split_slab ha hlt] at h0
  simp only [Set.mem_ofPred_eq, dotProduct_zero] at h0
  exact ⟨a, ha, -d₁, d₂, neg_pos.mpr h0.1, h0.2, by ext x; simp⟩

/-- Explicit gauge formula for a split slab `{x | -c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂}` with
`0 < c₁` and `0 < c₂`: `gauge K r = max ((a ⬝ᵥ r) / c₂) (-(a ⬝ᵥ r) / c₁)`. -/
theorem gauge_split_slab {a : Fin n → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    gauge {x : Fin n → ℝ | -c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂} =
      fun r ↦ max ((a ⬝ᵥ r) / c₂) (-(a ⬝ᵥ r) / c₁) := by
  let ψ : (Fin n → ℝ) → ℝ := fun r ↦ max ((a ⬝ᵥ r) / c₂) (-(a ⬝ᵥ r) / c₁)
  have hψ_nn : ∀ r, 0 ≤ ψ r := fun r ↦ by
    dsimp only [ψ]
    rcases le_total 0 (a ⬝ᵥ r) with h | h
    · exact le_max_of_le_left (div_nonneg h hc₂.le)
    · exact le_max_of_le_right (div_nonneg (neg_nonneg.mpr h) hc₁.le)
  have hψ_sub : Subadditive.IsSublinear ψ := by
    refine ⟨fun r₁ r₂ ↦ ?_, fun t r ht ↦ ?_⟩
    · dsimp only [ψ]
      rw [dotProduct_add, add_div, neg_add, add_div]
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_le_add (le_max_right _ _) (le_max_right _ _))
    · dsimp only [ψ]
      rw [dotProduct_smul, smul_eq_mul, mul_div_assoc, ← mul_neg, mul_div_assoc,
        mul_max_of_nonneg _ _ ht]
  have hsublevel :
      {x : Fin n → ℝ | ψ x ≤ 1} = {x : Fin n → ℝ | -c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂} := by
    ext x
    simp only [Set.mem_ofPred_eq, ψ, max_le_iff, div_le_one hc₂, div_le_one hc₁, neg_le]
    exact and_comm
  rw [← hsublevel]
  exact (gauge_sublevel_eq_of_isSublinear_nonneg hψ_sub hψ_nn).2.2.2

/-- Explicit gauge formula for any split polyhedron containing `0` in its interior. -/
theorem IsSplitPolyhedron.gauge_eq_max_of_zero_mem_interior {K : Set (Fin n → ℝ)}
    (hK : IsSplitPolyhedron K) (h0 : (0 : Fin n → ℝ) ∈ interior K) :
    ∃ a : Fin n → ℝ, a ≠ 0 ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      K = {x : Fin n → ℝ | -c₁ ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ c₂} ∧
      gauge K = fun r ↦ max ((a ⬝ᵥ r) / c₂) (-(a ⬝ᵥ r) / c₁) := by
  obtain ⟨a, ha, c₁, c₂, hc₁, hc₂, rfl⟩ := hK.eq_slab_of_zero_mem_interior h0
  exact ⟨a, ha, c₁, c₂, hc₁, hc₂, rfl, gauge_split_slab hc₁ hc₂⟩

end SplitPolyhedron

/-! ### 2. Planar maximal lattice-free trichotomy -/

section PlanarTrichotomy

private lemma fin2_ext {α : Type*} {x y : Fin 2 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := funext fun j ↦ match j with | 0 => h0 | 1 => h1

/-- Two nonzero vectors in `Fin 2 → ℝ` orthogonal to a common nonzero vector are collinear. -/
private lemma exists_smul_eq_of_orth_fin2 {u v w : Fin 2 → ℝ} (hw : w ≠ 0)
    (huw : u ⬝ᵥ w = 0) (hvw : v ⬝ᵥ w = 0) (hv : v ≠ 0) :
    ∃ t : ℝ, u = t • v := by
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by
    simp only [dotProduct, Fin.sum_univ_two] at huw hvw
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := fun h1 ↦ hw (fin2_ext hw0 h1)
      have hu1 : u 1 = 0 :=
        (mul_eq_zero.mp (by rw [hw0, mul_zero, zero_add] at huw; exact huw)).resolve_right hw1
      have hv1 : v 1 = 0 :=
        (mul_eq_zero.mp (by rw [hw0, mul_zero, zero_add] at hvw; exact hvw)).resolve_right hw1
      rw [hu1, hv1]; ring
    · refine (mul_eq_zero.mp ?_).resolve_left hw0
      calc w 0 * (u 0 * v 1 - u 1 * v 0)
          = (u 0 * w 0 + u 1 * w 1) * v 1 - u 1 * (v 0 * w 0 + v 1 * w 1) := by ring
        _ = 0 := by rw [huw, hvw]; ring
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (fin2_ext hv0 h1)
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.mp (by rw [hv0, mul_zero, sub_zero] at hdet; exact hdet)).resolve_right hv1
    exact ⟨u 1 / v 1, fin2_ext (by simp [hu0, hv0]) (by simp [div_mul_cancel₀ _ hv1])⟩
  · refine ⟨u 0 / v 0, fin2_ext (by simp [div_mul_cancel₀ _ hv0]) ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]; rw [div_mul_eq_mul_div, eq_div_iff hv0]; linarith

/-- A full-dimensional maximal `(b + ℤ^2)`-free convex set with `1`-dimensional lineality
space is a split polyhedron. -/
private lemma isSplitPolyhedron_of_finrank_lineality_eq_one_fin2 {b : Fin 2 → ℝ}
    {K : Set (Fin 2 → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (hint : (interior K).Nonempty)
    (hdim : Module.finrank ℝ (linealitySubmodule K) = 1) :
    IsSplitPolyhedron K := by
  obtain ⟨m, a, c, hirr, hKeq, _⟩ :=
    exists_isIrredundantHalfspaceRep_of_isMaximalLatticeFreeConvex hmax hint
  obtain ⟨u, huL, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show linealitySubmodule K ≠ ⊥ from fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega)
  have ha_orth : ∀ i : Fin m, a i ⬝ᵥ u = 0 := by
    have hmem : u ∈ (linealitySubmodule (halfspaceInter a c) : Set (Fin 2 → ℝ)) := hKeq ▸ huL
    rwa [linealitySubmodule_halfspaceInter hirr.nonempty] at hmem
  have hm_pos : 0 < m := by
    by_contra hm0; have hm_eq : m = 0 := by omega
    subst hm_eq
    have huniv : K = Set.univ := by rw [hKeq]; ext x; simp
    exact Set.disjoint_left.mp (isLatticeFreeOn_iff.mp hmax.isLatticeFreeOn)
      (by simp [huniv]) (self_mem_affineLattice b)
  let i₀ : Fin m := ⟨0, hm_pos⟩
  let v : Fin 2 → ℝ := a i₀
  have hv0 : v ≠ 0 := hirr.1 i₀
  choose t ht using fun i : Fin m ↦ exists_smul_eq_of_orth_fin2 hu0 (ha_orth i) (ha_orth i₀) hv0
  have ht_ne : ∀ i : Fin m, t i ≠ 0 := fun i hti ↦ by
    have := ht i; rw [hti, zero_smul] at this; exact hirr.1 i this
  have hsign_inj : ∀ i j : Fin m, (0 < t i ∧ 0 < t j ∨ t i < 0 ∧ t j < 0) → i = j := by
    intro i j hsame; by_contra hij
    obtain ⟨pi, hpi_eq, hpi_lt⟩ := hirr.2.2 i
    obtain ⟨pj, hpj_eq, hpj_lt⟩ := hirr.2.2 j
    have hpi_j := hpi_lt j (Ne.symm hij); have hpj_i := hpj_lt i hij
    rw [ht i, smul_dotProduct, smul_eq_mul] at hpi_eq hpj_i
    rw [ht j, smul_dotProduct, smul_eq_mul] at hpj_eq hpi_j
    rcases hsame with ⟨hti, htj⟩ | ⟨hti, htj⟩
    · have : c i * t j < c j * t i := by nlinarith
      nlinarith
    · have : c j * (-t i) < c i * (-t j) := by nlinarith
      nlinarith
  have hrec_absurd : ∀ sgn : ℝ, sgn ≠ 0 → (∀ i : Fin m, t i * sgn ≤ 0) → False := by
    intro sgn hsgn hall
    have hrec : sgn • v ∈ (Set.recessionCone ℝ K : Set (Fin 2 → ℝ)) := by
      rw [hKeq, recessionCone_halfspaceInter hirr.nonempty, mem_halfspaceInter_iff]; intro i
      rw [ht i, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (hall i) (dotProduct_self_pos_local hv0).le
    rw [recessionCone_eq_linealitySubmodule_of_maximalLatticeFree hmax, hKeq,
      linealitySubmodule_halfspaceInter hirr.nonempty] at hrec
    have h0 := hrec i₀; rw [dotProduct_smul, smul_eq_mul] at h0
    exact (mul_ne_zero hsgn (dotProduct_self_pos_local hv0).ne') h0
  obtain ⟨i₁, hi₁⟩ : ∃ i : Fin m, t i < 0 := by
    by_contra! hall; exact hrec_absurd (-1) (by norm_num) fun i ↦ by linarith [hall i]
  obtain ⟨i₂, hi₂⟩ : ∃ i : Fin m, 0 < t i := by
    by_contra! hall; exact hrec_absurd 1 one_ne_zero fun i ↦ by linarith [hall i]
  have hall_eq : ∀ i : Fin m, i = i₁ ∨ i = i₂ := fun i ↦
    (lt_or_gt_of_ne (ht_ne i)).elim (fun h ↦ Or.inl (hsign_inj i i₁ (Or.inr ⟨h, hi₁⟩)))
      (fun h ↦ Or.inr (hsign_inj i i₂ (Or.inl ⟨h, hi₂⟩)))
  let c₁ : ℝ := c i₁ / t i₁
  let c₂ : ℝ := c i₂ / t i₂
  have hc_lt : c₁ < c₂ := by
    obtain ⟨x₀, hx₀⟩ := hirr.2.1
    have h1 := hx₀ i₁; have h2 := hx₀ i₂
    rw [ht i₁, smul_dotProduct, smul_eq_mul] at h1
    rw [ht i₂, smul_dotProduct, smul_eq_mul] at h2
    have h1' : c₁ < v ⬝ᵥ x₀ := by dsimp only [c₁]; rw [div_lt_iff_of_neg hi₁]; linarith
    have h2' : v ⬝ᵥ x₀ < c₂ := by dsimp only [c₂]; rw [lt_div_iff₀ hi₂]; linarith
    linarith
  refine ⟨v, hv0, c₁, c₂, hc_lt, ?_⟩
  rw [hKeq]; ext x; simp only [mem_halfspaceInter_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ i ↦ ?_⟩
  · have h1 := hx i₁; have h2 := hx i₂
    rw [ht i₁, smul_dotProduct, smul_eq_mul] at h1
    rw [ht i₂, smul_dotProduct, smul_eq_mul] at h2
    exact ⟨by dsimp only [c₁]; rw [div_le_iff_of_neg hi₁]; linarith,
      by dsimp only [c₂]; rw [le_div_iff₀ hi₂]; linarith⟩
  · rcases hall_eq i with hi | hi
    · rw [hi, ht i₁, smul_dotProduct, smul_eq_mul]
      dsimp only [c₁] at h1; rw [div_le_iff_of_neg hi₁] at h1; linarith
    · rw [hi, ht i₂, smul_dotProduct, smul_eq_mul]
      dsimp only [c₂] at h2; rw [le_div_iff₀ hi₂] at h2; linarith

/-- A bounded irredundant polyhedron in `Fin 2 → ℝ` has at least `3` facets. -/
private lemma three_le_of_isIrredundantHalfspaceRep_isBounded_fin2 {m : ℕ}
    {a : Fin m → Fin 2 → ℝ} {c : Fin m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a c) (hbdd : Bornology.IsBounded (halfspaceInter a c)) :
    3 ≤ m := by
  by_contra hlt
  have hle : m ≤ 2 := by omega
  have hex_ray : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∀ i : Fin m, a i ⬝ᵥ v ≤ 0 := by
    interval_cases m
    · exact ⟨![1, 0], fun h ↦ by simpa using congrFun h 0, fun i ↦ Fin.elim0 i⟩
    · refine ⟨-(a 0), neg_ne_zero.mpr (hirr.1 0), fun i ↦ ?_⟩
      fin_cases i; change a 0 ⬝ᵥ -(a 0) ≤ 0
      rw [dotProduct_neg, neg_nonpos]; exact (dotProduct_self_pos_local (hirr.1 0)).le
    · let d : ℝ := a 0 0 * a 1 1 - a 0 1 * a 1 0
      by_cases hd : d = 0
      · let v : Fin 2 → ℝ := ![-(a 0 1), a 0 0]
        have hv0 : v ≠ 0 := fun h ↦ hirr.1 0 (fin2_ext
          (by simpa [v] using congrFun h 1) (by simpa [v] using congrFun h 0))
        have hdot0 : a 0 ⬝ᵥ v = 0 := by simp [v, dotProduct, Fin.sum_univ_two]; ring
        have hdot1 : a 1 ⬝ᵥ v = 0 := by
          simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          dsimp only [d] at hd; linarith
        refine ⟨v, hv0, fun i ↦ ?_⟩; fin_cases i <;> [exact hdot0.le; exact hdot1.le]
      · let v : Fin 2 → ℝ := ![(a 0 1 - a 1 1) / d, (a 1 0 - a 0 0) / d]
        have hdot0 : a 0 ⬝ᵥ v = -1 := by
          simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hd]; dsimp only [d]; ring
        have hdot1 : a 1 ⬝ᵥ v = -1 := by
          simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hd]; dsimp only [d]; ring
        have hv0 : v ≠ 0 := fun h ↦ by rw [h, dotProduct_zero] at hdot0; norm_num at hdot0
        refine ⟨v, hv0, fun i ↦ ?_⟩
        fin_cases i
        · change a 0 ⬝ᵥ v ≤ 0; linarith
        · change a 1 ⬝ᵥ v ≤ 0; linarith
  obtain ⟨v, hv0, hv_le⟩ := hex_ray
  obtain ⟨x₀, hx₀⟩ := hirr.nonempty
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := x₀).mp hbdd
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have ht_pos : 0 < t := div_pos (by linarith [le_max_right R 0]) hnorm_pos
  have hmem : x₀ + t • v ∈ halfspaceInter a c := mem_halfspaceInter_iff.mpr fun i ↦ by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 := mem_halfspaceInter_iff.mp hx₀ i
    have h2 : t * (a i ⬝ᵥ v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hv_le i)
    linarith
  have hdist : dist (x₀ + t • v) x₀ ≤ R := Metric.mem_closedBall.mp (hR hmem)
  rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
    div_mul_cancel₀ _ hnorm_pos.ne'] at hdist
  linarith [le_max_left R 0]

/-- **Parity pigeonhole on `Fin 2 → ℤ`**: among any `5` integer points in `ℤ^2`, two distinct
points have the same coordinatewise parity. -/
private lemma exists_ne_same_parity_fin5 (z : Fin 5 → Fin 2 → ℤ) :
    ∃ i j : Fin 5, i ≠ j ∧ (∀ k : Fin 2, z i k % 2 = z j k % 2) := by
  let f : Fin 5 → Fin 2 × Fin 2 := fun i ↦
    (⟨(z i 0 % 2).toNat, by omega⟩, ⟨(z i 1 % 2).toNat, by omega⟩)
  have hcard : Fintype.card (Fin 2 × Fin 2) < Fintype.card (Fin 5) := by decide
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have h0 : (z i 0 % 2).toNat = (z j 0 % 2).toNat :=
    congrArg (fun p : Fin 2 × Fin 2 ↦ (p.1 : ℕ)) hfeq
  have h1 : (z i 1 % 2).toNat = (z j 1 % 2).toNat :=
    congrArg (fun p : Fin 2 × Fin 2 ↦ (p.2 : ℕ)) hfeq
  refine ⟨i, j, hij, fun k ↦ ?_⟩
  fin_cases k
  · change z i 0 % 2 = z j 0 % 2; omega
  · change z i 1 % 2 = z j 1 % 2; omega

/-- A full-dimensional maximal `(b + ℤ^2)`-free polyhedron has at most `4` facets. -/
private lemma le_four_of_isIrredundantHalfspaceRep_maximalLatticeFree_fin2 {b : Fin 2 → ℝ}
    {m : ℕ} {a : Fin m → Fin 2 → ℝ} {c : Fin m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a c)
    (hlf : IsLatticeFreeOn (affineLattice b) (halfspaceInter a c))
    (hfac : ∀ i : Fin m,
      (intrinsicInterior ℝ (halfspaceFacet a c i) ∩ affineLattice b).Nonempty) :
    m ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ m := by omega
  let idx : Fin 5 → Fin m := fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 h5⟩
  have hidx_inj : Function.Injective idx := fun i j hij ↦
    Fin.ext (by simpa [idx] using congrArg Fin.val hij)
  choose w hw_int hw_lat using fun k : Fin 5 ↦ hfac (idx k)
  choose z hz using fun k : Fin 5 ↦ mem_affineLattice_iff.mp (hw_lat k)
  obtain ⟨i, j, hij, hpar⟩ := exists_ne_same_parity_fin5 z
  let mid : Fin 2 → ℝ := ((1 / 2 : ℝ) • w i) + ((1 / 2 : ℝ) • w j)
  have hmid_lat : mid ∈ affineLattice b := by
    refine mem_affineLattice_iff.mpr ⟨fun k ↦ (z i k + z j k) / 2, funext fun k ↦ ?_⟩
    have heven : 2 ∣ z i k + z j k := by have hk := hpar k; omega
    have hdiv : ((z i k + z j k) / 2 : ℤ) * 2 = z i k + z j k := Int.ediv_mul_cancel heven
    have hdivR : (((z i k + z j k) / 2 : ℤ) : ℝ) * 2 = (z i k : ℝ) + (z j k : ℝ) := by
      exact_mod_cast hdiv
    have hwi : w i k = b k + (z i k : ℝ) := by simpa using congrFun (hz i) k
    have hwj : w j k = b k + (z j k : ℝ) := by simpa using congrFun (hz j) k
    simp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply, hwi, hwj]
    linarith
  have hmid_int : mid ∈ interior (halfspaceInter a c) := by
    rw [interior_halfspaceInter_eq hirr.2.1]
    intro r
    obtain ⟨hwi_eq, hwi_lt⟩ :=
      (mem_intrinsicInterior_halfspaceFacet_iff hirr (idx i)).mp (hw_int i)
    obtain ⟨hwj_eq, hwj_lt⟩ :=
      (mem_intrinsicInterior_halfspaceFacet_iff hirr (idx j)).mp (hw_int j)
    have hwi_le : a r ⬝ᵥ w i ≤ c r :=
      if hr : r = idx i then hr ▸ hwi_eq.le else (hwi_lt r hr).le
    have hwj_le : a r ⬝ᵥ w j ≤ c r :=
      if hr : r = idx j then hr ▸ hwj_eq.le else (hwj_lt r hr).le
    have hstrict : a r ⬝ᵥ w i < c r ∨ a r ⬝ᵥ w j < c r := by
      by_cases hri : r = idx i
      · exact Or.inr (hwj_lt r (hri ▸ fun h ↦ hij (hidx_inj h)))
      · exact Or.inl (hwi_lt r hri)
    simp only [mid, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rcases hstrict with hlt | hlt <;> linarith
  exact Set.disjoint_left.mp (isLatticeFreeOn_iff.mp hlf) hmid_int hmid_lat

/-- **Planar Classification of Maximal Lattice-Free Convex Sets**: every full-dimensional
(`(interior K).Nonempty`) maximal `(b + ℤ^2)`-free convex set `K ⊆ (Fin 2 → ℝ)` is either a split
polyhedron (`IsSplitPolyhedron K`), a full-dimensional triangle (`IsFullDimSimplex K`), or a
planar quadrilateral (`IsPlanarQuad K`). -/
theorem planar_maximalLatticeFree_trichotomy {b : Fin 2 → ℝ} {K : Set (Fin 2 → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K) (hint : (interior K).Nonempty) :
    IsSplitPolyhedron K ∨ IsFullDimSimplex K ∨ IsPlanarQuad K := by
  have hdim_le : Module.finrank ℝ (linealitySubmodule K) ≤ 2 := by
    simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (linealitySubmodule K)
  have hdim_ne2 : Module.finrank ℝ (linealitySubmodule K) ≠ 2 := by
    intro hdim2
    have htop : linealitySubmodule K = ⊤ := Submodule.eq_top_of_finrank_eq
      (by simpa [Module.finrank_pi, Fintype.card_fin] using hdim2)
    obtain ⟨x₀, hx₀⟩ := hint
    have huniv : K = Set.univ := by
      ext x
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hv : x - x₀ ∈ linealitySubmodule K := htop ▸ Submodule.mem_top
      simpa using mem_linealitySubmodule_iff_forall_add_smul.mp hv x₀ (interior_subset hx₀) 1
    exact Set.disjoint_left.mp (isLatticeFreeOn_iff.mp hmax.isLatticeFreeOn)
      (by simp [huniv]) (self_mem_affineLattice b)
  have hdim_cases : Module.finrank ℝ (linealitySubmodule K) = 0 ∨
      Module.finrank ℝ (linealitySubmodule K) = 1 := by omega
  rcases hdim_cases with hdim0 | hdim1
  · have hbot : linealitySubmodule K = ⊥ := Submodule.finrank_eq_zero.mp hdim0
    have hdot_top : dotOrthogonal (linealitySubmodule K) = ⊤ := by
      rw [hbot]; ext x; simp
    have hbdd : Bornology.IsBounded K := by
      have hb := isBounded_orthogonalSlice_of_maximalLatticeFree hmax hint
      rwa [hdot_top, Submodule.top_coe, Set.inter_univ] at hb
    obtain ⟨m, a, c, hirr, hKeq, hfac⟩ :=
      exists_isIrredundantHalfspaceRep_of_isMaximalLatticeFreeConvex hmax hint
    have hge3 : 3 ≤ m :=
      three_le_of_isIrredundantHalfspaceRep_isBounded_fin2 hirr (hKeq ▸ hbdd)
    have hle4 : m ≤ 4 :=
      le_four_of_isIrredundantHalfspaceRep_maximalLatticeFree_fin2 hirr
        (hKeq ▸ hmax.isLatticeFreeOn) hfac
    have hm_cases : m = 3 ∨ m = 4 := by omega
    rcases hm_cases with rfl | rfl
    · exact Or.inr (Or.inl ((isFullDimSimplex_iff_exists_irredundant_halfspaceInter hbdd).mpr
        ⟨a, c, hirr, hKeq⟩))
    · exact Or.inr (Or.inr (isPlanarQuad_iff.mpr ⟨hbdd, a, c, hirr, hKeq⟩))
  · exact Or.inl (isSplitPolyhedron_of_finrank_lineality_eq_one_fin2 hmax hint hdim1)

end PlanarTrichotomy

/-! ### 3. Integer normal structure and extremality of maximal lattice-free split polyhedra -/

section MaximalSplitExtremality

variable {n : ℕ}

/-- Given a nonzero vector `a` whose kernel `L = {v | a ⬝ᵥ v = 0}` is spanned by `n - 1`
integer vectors `u`, `a` is a positive scalar multiple of a nonzero integer vector. -/
private lemma exists_int_collinear_of_orth_int_basis {a : Fin n → ℝ} (ha : a ≠ 0)
    {L : Submodule ℝ (Fin n → ℝ)}
    (hL_ker : (L : Set (Fin n → ℝ)) = {v : Fin n → ℝ | a ⬝ᵥ v = 0})
    (hdimL : Module.finrank ℝ L = n - 1)
    {u : Fin (Module.finrank ℝ L) → Fin n → ℝ}
    (hspan : Submodule.span ℝ (Set.range u) = L)
    (hint_u : ∀ i, u i ∈ Set.range (intCastVec : (Fin n → ℤ) → (Fin n → ℝ))) :
    ∃ (p : Fin n → ℤ) (α : ℝ), p ≠ 0 ∧ 0 < α ∧ a = α • intCastVec p := by
  have hn_pos : 0 < n := by
    by_contra hn0; have hne : n = 0 := by omega
    subst hne; exact ha (funext fun i ↦ Fin.elim0 i)
  choose zU hzU using hint_u
  let d := Module.finrank ℝ L
  let Φ : (Fin n → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := fun q i ↦ ∑ j : Fin n, (zU i j : ℚ) * q j
      map_add' := fun q₁ q₂ ↦ funext fun i ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r q ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker Φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hdom : Module.finrank ℚ (Fin n → ℚ) = n := by rw [Module.finrank_pi, Fintype.card_fin]
    have hran : Module.finrank ℚ (LinearMap.range Φ) ≤ n - 1 := by
      have hle := Submodule.finrank_le (LinearMap.range Φ)
      rw [Module.finrank_pi, Fintype.card_fin] at hle; omega
    omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨q, hq_ker, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let D : ℕ := ∏ j : Fin n, (q j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (q j).pos
  let p₀ : Fin n → ℤ := fun j ↦ (q j).num * ((D / (q j).den : ℕ) : ℤ)
  have hp₀_cast : ∀ j : Fin n, (p₀ j : ℚ) = (D : ℚ) * q j := fun j ↦ by
    have hmul : ((D / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    dsimp only [p₀]; rw [Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [← Rat.num_div_den (q j)]
    rw [← hmul]; field_simp [Nat.cast_ne_zero.mpr (q j).pos.ne']
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ hq_ne <| funext fun j ↦ by
    have hj := hp₀_cast j; rw [congrFun h0 j, Pi.zero_apply, Int.cast_zero] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hp₀_orth : intCastVec p₀ ∈ dotOrthogonal L := by
    rw [mem_dotOrthogonal_iff]; intro v hvL; rw [← hspan] at hvL
    refine Submodule.span_induction (p := fun v _ ↦ v ⬝ᵥ intCastVec p₀ = 0) ?_ ?_ ?_ ?_ hvL
    · rintro _ ⟨i, rfl⟩
      have hker_i : ∑ j : Fin n, (zU i j : ℚ) * q j = 0 := congrFun hq_ker i
      have hrat : ∑ j : Fin n, (zU i j : ℚ) * (p₀ j : ℚ) = 0 := by
        calc ∑ j : Fin n, (zU i j : ℚ) * (p₀ j : ℚ)
            = (D : ℚ) * ∑ j : Fin n, (zU i j : ℚ) * q j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hp₀_cast j]; ring
          _ = 0 := by rw [hker_i, mul_zero]
      have hreal : (∑ j : Fin n, ((zU i j : ℤ) : ℝ) * (p₀ j : ℝ)) = 0 := by
        simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using congrArg ((↑) : ℚ → ℝ) hrat
      rw [← hzU i]; simpa [dotProduct] using hreal
    · exact zero_dotProduct _
    · intro u v _ _ hu hv; rw [add_dotProduct, hu, hv, add_zero]
    · intro r u _ hu; rw [smul_dotProduct, hu, smul_zero]
  have ha_orth : a ∈ dotOrthogonal L := by
    rw [mem_dotOrthogonal_iff]; intro v hvL
    have hv : a ⬝ᵥ v = 0 := by
      have hv' : v ∈ (L : Set (Fin n → ℝ)) := hvL; rw [hL_ker] at hv'; exact hv'
    rw [dotProduct_comm, hv]
  have hdim_orth : Module.finrank ℝ (dotOrthogonal L) = 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl (isCompl_dotOrthogonal L)
    rw [Module.finrank_pi, Fintype.card_fin, hdimL] at hsum; omega
  have hp₀_vec_ne : intCastVec p₀ ≠ 0 :=
    fun h0 ↦ hp₀_ne (intCastVec_injective (h0.trans intCastVec_zero.symm))
  have hspan_p₀ : Submodule.span ℝ ({(⟨intCastVec p₀, hp₀_orth⟩ : dotOrthogonal L)} :
      Set (dotOrthogonal L)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_singleton (fun h ↦ hp₀_vec_ne (congrArg Subtype.val h)), hdim_orth])
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp
    (hspan_p₀ ▸ Submodule.mem_top (x := (⟨a, ha_orth⟩ : dotOrthogonal L)))
  have ha_eq : β • intCastVec p₀ = a := congrArg Subtype.val hβ
  have hβ_ne : β ≠ 0 := fun h0 ↦ ha (by rw [← ha_eq, h0, zero_smul])
  rcases lt_or_gt_of_ne hβ_ne with hneg | hpos
  · refine ⟨-p₀, -β, neg_ne_zero.mpr hp₀_ne, neg_pos.mpr hneg, ?_⟩
    rw [intCastVec_neg, smul_neg, neg_smul, neg_neg, ha_eq]
  · exact ⟨p₀, β, hp₀_ne, hpos, ha_eq.symm⟩

/-- **Integer normal characterization of maximal lattice-free splits**: every maximal
`(b + ℤ^n)`-free split polyhedron `K ⊆ (Fin n → ℝ)` can be written as
`{x | c₁ ≤ intCastVec p ⬝ᵥ x ∧ intCastVec p ⬝ᵥ x ≤ c₂}` for a nonzero integer vector
`p : Fin n → ℤ` and bounds `c₁ < c₂` each attained by points of `affineLattice b`. -/
theorem IsSplitPolyhedron.exists_int_normal_of_maximalLatticeFree {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hK : IsSplitPolyhedron K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K) :
    ∃ (p : Fin n → ℤ) (c₁ c₂ : ℝ), p ≠ 0 ∧ c₁ < c₂ ∧
      K = {x : Fin n → ℝ | c₁ ≤ intCastVec p ⬝ᵥ x ∧ intCastVec p ⬝ᵥ x ≤ c₂} ∧
      (∃ s₁ ∈ affineLattice b, intCastVec p ⬝ᵥ s₁ = c₁) ∧
      (∃ s₂ ∈ affineLattice b, intCastVec p ⬝ᵥ s₂ = c₂) := by
  have hint : (interior K).Nonempty := hK.interior_nonempty
  have hdimL : Module.finrank ℝ (linealitySubmodule K) = n - 1 := hK.finrank_linealitySubmodule
  obtain ⟨u, _, hspan, hint_u⟩ := exists_rational_basis_linealitySubmodule hmax hint
  obtain ⟨a, ha, d₁, d₂, hlt, hKeq⟩ := hK
  have hL_ker : (linealitySubmodule K : Set (Fin n → ℝ)) = {v | a ⬝ᵥ v = 0} :=
    hKeq ▸ linealitySubmodule_split_slab ha hlt
  obtain ⟨p, α, hp0, hα, ha_eq⟩ :=
    exists_int_collinear_of_orth_int_basis ha hL_ker hdimL hspan hint_u
  have hKeq' :
      K = {x : Fin n → ℝ | d₁ / α ≤ intCastVec p ⬝ᵥ x ∧ intCastVec p ⬝ᵥ x ≤ d₂ / α} := by
    rw [hKeq]; ext x
    simp only [Set.mem_ofPred_eq, ha_eq, smul_dotProduct, smul_eq_mul, div_le_iff₀' hα,
      le_div_iff₀' hα]
  have hd_lt : d₁ / α < d₂ / α := div_lt_div_of_pos_right hlt hα
  have hp_vec_ne : intCastVec p ≠ 0 :=
    fun h0 ↦ hp0 (intCastVec_injective (h0.trans intCastVec_zero.symm))
  obtain ⟨hirr, hhalf⟩ := isIrredundantHalfspaceRep_split hp_vec_ne hd_lt
  have hfac :=
    ((isMaximalLatticeFreeConvex_affineLattice_iff_polyhedron_facets hint).mp hmax).2.2
  let aM : Fin 2 → Fin n → ℝ := ![intCastVec p, -intCastVec p]
  let cM : Fin 2 → ℝ := ![d₂ / α, -(d₁ / α)]
  have hfac0 : (intrinsicInterior ℝ (halfspaceFacet aM cM 0) ∩ affineLattice b).Nonempty :=
    hfac _ (by rw [hKeq', hhalf]; exact halfspaceFacet_isFacet hirr 0)
  have hfac1 : (intrinsicInterior ℝ (halfspaceFacet aM cM 1) ∩ affineLattice b).Nonempty :=
    hfac _ (by rw [hKeq', hhalf]; exact halfspaceFacet_isFacet hirr 1)
  obtain ⟨s₂, hs₂_int, hs₂_lat⟩ := hfac0
  obtain ⟨s₁, hs₁_int, hs₁_lat⟩ := hfac1
  have hs₂_eq : intCastVec p ⬝ᵥ s₂ = d₂ / α := by
    simpa [aM, cM] using ((mem_intrinsicInterior_halfspaceFacet_iff hirr 0).mp hs₂_int).1
  have hs₁_eq : intCastVec p ⬝ᵥ s₁ = d₁ / α := by
    have h := ((mem_intrinsicInterior_halfspaceFacet_iff hirr 1).mp hs₁_int).1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_dotProduct, neg_inj] at h
    exact h
  exact ⟨p, d₁ / α, d₂ / α, hp0, hd_lt, hKeq',
    ⟨s₁, hs₁_lat, hs₁_eq⟩, ⟨s₂, hs₂_lat, hs₂_eq⟩⟩

/-- **Integer normal characterization of maximal lattice-free splits containing `0` in their
interior**: every maximal `(b + ℤ^n)`-free split polyhedron `K` with `0 ∈ interior K` can be
written as `{x | -c₁ ≤ intCastVec p ⬝ᵥ x ∧ intCastVec p ⬝ᵥ x ≤ c₂}` with `p ≠ 0`, `0 < c₁`,
`0 < c₂`, both bounds attained on `affineLattice b`, and explicit gauge formula. -/
theorem IsSplitPolyhedron.exists_int_normal_of_zero_mem_interior {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hK : IsSplitPolyhedron K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) :
    ∃ (p : Fin n → ℤ) (c₁ c₂ : ℝ), p ≠ 0 ∧ 0 < c₁ ∧ 0 < c₂ ∧
      K = {x : Fin n → ℝ | -c₁ ≤ intCastVec p ⬝ᵥ x ∧ intCastVec p ⬝ᵥ x ≤ c₂} ∧
      (∃ s₁ ∈ affineLattice b, intCastVec p ⬝ᵥ s₁ = -c₁) ∧
      (∃ s₂ ∈ affineLattice b, intCastVec p ⬝ᵥ s₂ = c₂) ∧
      (∀ r, gauge K r = max ((intCastVec p ⬝ᵥ r) / c₂) (-(intCastVec p ⬝ᵥ r) / c₁)) := by
  obtain ⟨p, d₁, d₂, hp0, hlt, hKeq, ⟨s₁, hs₁_lat, hs₁_dot⟩, ⟨s₂, hs₂_lat, hs₂_dot⟩⟩ :=
    hK.exists_int_normal_of_maximalLatticeFree hmax
  have hp_vec_ne : intCastVec p ≠ 0 :=
    fun h0' ↦ hp0 (intCastVec_injective (h0'.trans intCastVec_zero.symm))
  have h0_slab : d₁ < 0 ∧ 0 < d₂ := by
    have h0' := h0
    rw [hKeq, interior_split_slab hp_vec_ne hlt] at h0'
    simpa [dotProduct_zero] using h0'
  have hc₁ : 0 < -d₁ := neg_pos.mpr h0_slab.1
  have hKeq_c :
      K = {x : Fin n → ℝ | -(-d₁) ≤ intCastVec p ⬝ᵥ x ∧ intCastVec p ⬝ᵥ x ≤ d₂} := by
    rw [hKeq]; ext x; simp
  refine ⟨p, -d₁, d₂, hp0, hc₁, h0_slab.2, hKeq_c,
    ⟨s₁, hs₁_lat, by linarith⟩, ⟨s₂, hs₂_lat, hs₂_dot⟩,
    fun r ↦ congrFun (hKeq_c ▸ gauge_split_slab hc₁ h0_slab.2) r⟩

/-- Every maximal `(b + ℤ^n)`-free split polyhedron with `0 ∈ interior K` has a minimal
continuous cut-generating gauge `gauge K`. -/
theorem isMinimalCCGF_gauge_of_isSplitPolyhedron {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hK : IsSplitPolyhedron K) (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) :
    IsMinimalCCGF (affineLattice b) (gauge K) := by
  obtain ⟨p, c₁, c₂, _, hc₁, hc₂, _, ⟨s₁, hs₁_lat, hs₁_dot⟩, ⟨s₂, hs₂_lat, hs₂_dot⟩, hgauge⟩ :=
    hK.exists_int_normal_of_zero_mem_interior hmax h0
  have hccgf : IsContinuousCGF (affineLattice b) (gauge K) :=
    (isContinuousCGF_gauge_iff hK.convex h0).mpr (isLatticeFreeOn_iff.mp hmax.isLatticeFreeOn)
  refine isMinimalCCGF_iff.mpr ⟨hccgf, fun ψ' hψ' hle ↦ funext fun r ↦ le_antisymm (hle r) ?_⟩
  have hvan : ∀ v : Fin n → ℝ, intCastVec p ⬝ᵥ v = 0 → ψ' v ≤ 0 := fun v hv ↦ by
    have h := hle v; rw [hgauge v] at h; simpa [hv] using h
  -- Shared bound for any `r` with `t := c / val > 0` and lattice point `s` with `p ⬝ᵥ s = sgn * c`.
  have hbound : ∀ {c : ℝ} {s : Fin n → ℝ} {val : ℝ},
      0 < c → 0 < val → s ∈ affineLattice b →
      intCastVec p ⬝ᵥ (s - (c / val) • r) = 0 → val / c ≤ ψ' r := by
    intro c s val hc hval hs horth
    have hfeas : (![c / val, 1] : Fin 2 → ℝ) ∈
        continuousFeasibleSet (affineLattice b) ![r, s - (c / val) • r] :=
      mem_continuousFeasibleSet_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> [exact (div_pos hc hval).le; exact zero_le_one],
         by simpa [Fin.sum_univ_two] using hs⟩
    have h1 := isContinuousCGF_iff.mp hψ' 2 ![r, s - (c / val) • r] ![c / val, 1] hfeas
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h1
    have h2 : 1 ≤ ψ' r * (c / val) := by linarith [hvan _ horth]
    rw [div_le_iff₀ hc]
    have hmul : ψ' r * c = (ψ' r * (c / val)) * val := by field_simp [hval.ne']
    nlinarith
  rcases lt_trichotomy (intCastVec p ⬝ᵥ r) 0 with hneg | hzero | hpos
  · have h3 : (-(intCastVec p ⬝ᵥ r)) / c₁ ≤ ψ' r :=
      hbound hc₁ (neg_pos.mpr hneg) hs₁_lat (by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hs₁_dot]
        field_simp [hneg.ne]; ring)
    rw [hgauge r]
    exact (max_eq_right (le_trans (div_nonpos_of_nonpos_of_nonneg hneg.le hc₂.le)
      (div_nonneg (neg_nonneg.mpr hneg.le) hc₁.le))).le.trans h3
  · rw [hgauge r]; simp only [hzero, zero_div, neg_zero, max_self]
    have hfeas : (![1, 1] : Fin 2 → ℝ) ∈
        continuousFeasibleSet (affineLattice b) ![s₂ - r, r] :=
      mem_continuousFeasibleSet_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> norm_num, by simpa [Fin.sum_univ_two] using hs₂_lat⟩
    have h1 := isContinuousCGF_iff.mp hψ' 2 ![s₂ - r, r] ![1, 1] hfeas
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h1
    have hs₂r_le : ψ' (s₂ - r) ≤ 1 := by
      refine (hle (s₂ - r)).trans_eq ?_
      rw [hgauge (s₂ - r), dotProduct_sub, hs₂_dot, hzero, sub_zero, div_self hc₂.ne']
      exact max_eq_left (by linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr hc₂) hc₁])
    linarith
  · have h3 : (intCastVec p ⬝ᵥ r) / c₂ ≤ ψ' r :=
      hbound hc₂ hpos hs₂_lat (by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hs₂_dot,
          div_mul_cancel₀ _ hpos.ne', sub_self])
    rw [hgauge r]
    exact (max_eq_left (le_trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) hc₁.le)
      (div_nonneg hpos.le hc₂.le))).le.trans h3

private lemma isMinimalCCGF_left_of_midpoint {S : Set (Fin n → ℝ)}
    {ψ ψ₁ ψ₂ : (Fin n → ℝ) → ℝ} (hmin : IsMinimalCCGF S ψ)
    (hψ₁ : IsContinuousCGF S ψ₁) (hψ₂ : IsContinuousCGF S ψ₂)
    (hmid : ∀ r, ψ r = (ψ₁ r + ψ₂ r) / 2) :
    IsMinimalCCGF S ψ₁ := by
  refine isMinimalCCGF_iff.mpr ⟨hψ₁, fun φ hφ hle ↦ ?_⟩
  let χ : (Fin n → ℝ) → ℝ := fun r ↦ (φ r + ψ₂ r) / 2
  have hχ_eq : χ = (1 / 2 : ℝ) • φ + (1 / 2 : ℝ) • ψ₂ := by
    ext r; simp only [χ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hχ : IsContinuousCGF S χ := by
    rw [hχ_eq]
    exact convex_setOf_isContinuousCGF S hφ hψ₂ (by norm_num) (by norm_num) (by norm_num)
  have heq : χ = ψ :=
    (isMinimalCCGF_iff.mp hmin).2 χ hχ fun r ↦ by dsimp only [χ]; linarith [hle r, hmid r]
  funext r; have := congrFun heq r; dsimp only [χ] at this; linarith [hmid r]

/-- **Extremality of Maximal Lattice-Free Split Gauges** (in arbitrary dimension `n`): for any
`b : Fin n → ℝ` and any maximal `(b + ℤ^n)`-free split polyhedron `K ⊆ (Fin n → ℝ)` with
`0 ∈ interior K`, the Minkowski gauge `gauge K` is an extreme continuous cut-generating function
(`IsExtremeCCGF`) for `affineLattice b`. -/
theorem isExtremeCCGF_gauge_of_isSplitPolyhedron {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hK : IsSplitPolyhedron K) (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) :
    IsExtremeCCGF (affineLattice b) (gauge K) := by
  obtain ⟨p, c₁, c₂, hp0, hc₁, hc₂, hKeq, ⟨s₁, hs₁_lat, hs₁_dot⟩, ⟨s₂, hs₂_lat, hs₂_dot⟩, hgauge⟩ :=
    hK.exists_int_normal_of_zero_mem_interior hmax h0
  have hp_vec_ne : intCastVec p ≠ 0 :=
    fun h0' ↦ hp0 (intCastVec_injective (h0'.trans intCastVec_zero.symm))
  have hmin : IsMinimalCCGF (affineLattice b) (gauge K) :=
    isMinimalCCGF_gauge_of_isSplitPolyhedron hK hmax h0
  refine isExtremeCCGF_iff.mpr ⟨hmin.isContinuousCGF, fun ψ₁ ψ₂ hψ₁ hψ₂ hmid ↦ ?_⟩
  have hsub₁ := isSublinear_of_isMinimalCCGF (isMinimalCCGF_left_of_midpoint hmin hψ₁ hψ₂ hmid)
  have hsub₂ := isSublinear_of_isMinimalCCGF
    (isMinimalCCGF_left_of_midpoint hmin hψ₂ hψ₁ fun r ↦ by rw [hmid r, add_comm])
  -- On `L = linealitySubmodule K = {v | p ⬝ᵥ v = 0}`, `ψ₁` and `ψ₂` are linear and vanish.
  have hlin_zero : ∀ v : Fin n → ℝ, intCastVec p ⬝ᵥ v = 0 → ψ₁ v = 0 ∧ ψ₂ v = 0 := by
    have hneg_add : ∀ v : Fin n → ℝ, intCastVec p ⬝ᵥ v = 0 →
        ψ₁ (-v) = -ψ₁ v ∧ ψ₂ (-v) = -ψ₂ v := fun v hv ↦ by
      have hgv : gauge K v = 0 := by rw [hgauge v]; simp [hv]
      have hgnv : gauge K (-v) = 0 := by rw [hgauge (-v)]; simp [dotProduct_neg, hv]
      have h1 : 0 ≤ ψ₁ v + ψ₁ (-v) := by
        have := hsub₁.subadditive v (-v)
        rw [add_neg_cancel, hsub₁.map_zero] at this; exact this
      have h2 : 0 ≤ ψ₂ v + ψ₂ (-v) := by
        have := hsub₂.subadditive v (-v)
        rw [add_neg_cancel, hsub₂.map_zero] at this; exact this
      have hm1 := hmid v; rw [hgv] at hm1
      have hm2 := hmid (-v); rw [hgnv] at hm2
      exact ⟨by linarith, by linarith⟩
    have hadd_on_L : ∀ u v : Fin n → ℝ, intCastVec p ⬝ᵥ u = 0 → intCastVec p ⬝ᵥ v = 0 →
        ψ₁ (u + v) = ψ₁ u + ψ₁ v := fun u v hu hv ↦ by
      have hle1 : ψ₁ (u + v) ≤ ψ₁ u + ψ₁ v := hsub₁.subadditive u v
      have hle2 : ψ₁ (-(u + v)) ≤ ψ₁ (-u) + ψ₁ (-v) := by
        rw [neg_add]; exact hsub₁.subadditive (-u) (-v)
      have huv : intCastVec p ⬝ᵥ (u + v) = 0 := by rw [dotProduct_add, hu, hv, add_zero]
      rw [(hneg_add (u + v) huv).1, (hneg_add u hu).1, (hneg_add v hv).1] at hle2; linarith
    have hsmul_on_L : ∀ (t : ℝ) (v : Fin n → ℝ), intCastVec p ⬝ᵥ v = 0 →
        ψ₁ (t • v) = t * ψ₁ v := fun t v hv ↦ by
      rcases le_total 0 t with ht | ht
      · exact hsub₁.map_smul_of_nonneg ht v
      · have h1 := hsub₁.map_smul_of_nonneg (neg_nonneg.mpr ht) (-v)
        rw [smul_neg, neg_smul, neg_neg, (hneg_add v hv).1] at h1; linarith
    have hint_zero : ∀ z : Fin n → ℤ, intCastVec p ⬝ᵥ intCastVec z = 0 →
        ψ₁ (intCastVec z) = 0 := fun z hz ↦ by
      have hnonneg : ∀ w : Fin n → ℤ, intCastVec p ⬝ᵥ intCastVec w = 0 →
          0 ≤ ψ₁ (intCastVec w) := fun w hw ↦ by
        by_contra hlt0; push Not at hlt0
        obtain ⟨k, hk⟩ := exists_nat_gt ((ψ₁ s₂ - 1) / (-ψ₁ (intCastVec w)))
        have hk_mul : ψ₁ s₂ - 1 < (k : ℝ) * (-ψ₁ (intCastVec w)) :=
          (div_lt_iff₀ (neg_pos.mpr hlt0)).mp hk
        obtain ⟨zs₂, hzs₂⟩ := mem_affineLattice_iff.mp hs₂_lat
        have hmem_lat : s₂ + (k : ℝ) • intCastVec w ∈ affineLattice b := by
          refine mem_affineLattice_iff.mpr ⟨fun j ↦ zs₂ j + (k : ℤ) * w j, funext fun j ↦ ?_⟩
          have hj := congrFun hzs₂ j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply,
            Int.cast_add, Int.cast_mul, Int.cast_natCast, hj]; ring
        have h1 : 1 ≤ ψ₁ (s₂ + (k : ℝ) • intCastVec w) := hψ₁.one_le_of_mem hmem_lat
        have h2 : ψ₁ (s₂ + (k : ℝ) • intCastVec w) ≤ ψ₁ s₂ + (k : ℝ) * ψ₁ (intCastVec w) :=
          (hsub₁.subadditive _ _).trans_eq (by rw [hsub₁.map_smul_of_nonneg (Nat.cast_nonneg k)])
        linarith
      have h1 := hnonneg z hz
      have h2 := hnonneg (-z) (by rw [intCastVec_neg, dotProduct_neg, hz, neg_zero])
      rw [intCastVec_neg, (hneg_add (intCastVec z) hz).1] at h2; linarith
    have hL_eq : (linealitySubmodule K : Set (Fin n → ℝ)) = {v | intCastVec p ⬝ᵥ v = 0} :=
      hKeq ▸ linealitySubmodule_split_slab hp_vec_ne (by linarith)
    have hL_mem_iff : ∀ x : Fin n → ℝ, x ∈ linealitySubmodule K ↔ intCastVec p ⬝ᵥ x = 0 :=
      fun x ↦ by change x ∈ (linealitySubmodule K : Set (Fin n → ℝ)) ↔ _; rw [hL_eq]; rfl
    have hL_span := span_int_inter_linealitySubmodule hmax ⟨0, h0⟩
    intro v hv
    have hv_mem : v ∈ Submodule.span ℝ ((linealitySubmodule K : Set (Fin n → ℝ)) ∩
        Set.range (intCastVec : (Fin n → ℤ) → (Fin n → ℝ))) := by
      rw [hL_span]; exact (hL_mem_iff v).mpr hv
    have hψ₁_zero : ψ₁ v = 0 := by
      refine Submodule.span_induction
        (p := fun x _ ↦ intCastVec p ⬝ᵥ x = 0 → ψ₁ x = 0) ?_ ?_ ?_ ?_ hv_mem hv
      · rintro _ ⟨_, z, rfl⟩ hz; exact hint_zero z hz
      · intro _; exact hsub₁.map_zero
      · intro x y hx hy ihx ihy _
        have hx0 : intCastVec p ⬝ᵥ x = 0 := (hL_mem_iff x).mp (hL_span ▸ hx)
        have hy0 : intCastVec p ⬝ᵥ y = 0 := (hL_mem_iff y).mp (hL_span ▸ hy)
        rw [hadd_on_L x y hx0 hy0, ihx hx0, ihy hy0, add_zero]
      · intro t x hx ihx _
        have hx0 : intCastVec p ⬝ᵥ x = 0 := (hL_mem_iff x).mp (hL_span ▸ hx)
        rw [hsmul_on_L t x hx0, ihx hx0, mul_zero]
    have hgv : gauge K v = 0 := by rw [hgauge v]; simp [hv]
    have hm := hmid v; rw [hgv, hψ₁_zero] at hm
    exact ⟨hψ₁_zero, by linarith⟩
  have hs₁_val : ψ₁ s₁ = 1 ∧ ψ₂ s₁ = 1 := by
    have h1 := hψ₁.one_le_of_mem hs₁_lat
    have h2 := hψ₂.one_le_of_mem hs₁_lat
    have hg : gauge K s₁ = 1 := by
      rw [hgauge s₁, hs₁_dot, neg_neg, div_self hc₁.ne']
      exact max_eq_right (by linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr hc₁) hc₂])
    have hm := hmid s₁; rw [hg] at hm; exact ⟨by linarith, by linarith⟩
  have hs₂_val : ψ₁ s₂ = 1 ∧ ψ₂ s₂ = 1 := by
    have h1 := hψ₁.one_le_of_mem hs₂_lat
    have h2 := hψ₂.one_le_of_mem hs₂_lat
    have hg : gauge K s₂ = 1 := by
      rw [hgauge s₂, hs₂_dot, div_self hc₂.ne']
      exact max_eq_left (by linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr hc₂) hc₁])
    have hm := hmid s₂; rw [hg] at hm; exact ⟨by linarith, by linarith⟩
  have hshift_eq : ∀ (ψ : (Fin n → ℝ) → ℝ), Subadditive.IsSublinear ψ →
      (∀ v, intCastVec p ⬝ᵥ v = 0 → ψ v = 0) →
      ∀ (x v : Fin n → ℝ), intCastVec p ⬝ᵥ v = 0 → ψ (x + v) = ψ x :=
    fun ψ hsub hzero x v hv ↦ le_antisymm
      ((hsub.subadditive x v).trans_eq (by rw [hzero v hv, add_zero]))
      (by simpa [hzero (-v) (by rw [dotProduct_neg, hv, neg_zero])] using
        hsub.subadditive (x + v) (-v))
  funext r
  rcases lt_trichotomy (intCastVec p ⬝ᵥ r) 0 with hneg | hzero | hpos
  · let t : ℝ := (-(intCastVec p ⬝ᵥ r)) / c₁
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hneg) hc₁
    have horth : intCastVec p ⬝ᵥ (r - t • s₁) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hs₁_dot]
      dsimp only [t]; field_simp [hc₁.ne']; ring
    have hr_eq : r = t • s₁ + (r - t • s₁) := by abel
    rw [hr_eq, hshift_eq ψ₁ hsub₁ (fun v hv ↦ (hlin_zero v hv).1) _ _ horth,
      hshift_eq ψ₂ hsub₂ (fun v hv ↦ (hlin_zero v hv).2) _ _ horth,
      hsub₁.map_smul_of_nonneg ht_pos.le, hsub₂.map_smul_of_nonneg ht_pos.le,
      hs₁_val.1, hs₁_val.2]
  · rw [(hlin_zero r hzero).1, (hlin_zero r hzero).2]
  · let t : ℝ := (intCastVec p ⬝ᵥ r) / c₂
    have ht_pos : 0 < t := div_pos hpos hc₂
    have horth : intCastVec p ⬝ᵥ (r - t • s₂) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hs₂_dot]
      dsimp only [t]; rw [div_mul_cancel₀ _ hc₂.ne', sub_self]
    have hr_eq : r = t • s₂ + (r - t • s₂) := by abel
    rw [hr_eq, hshift_eq ψ₁ hsub₁ (fun v hv ↦ (hlin_zero v hv).1) _ _ horth,
      hshift_eq ψ₂ hsub₂ (fun v hv ↦ (hlin_zero v hv).2) _ _ horth,
      hsub₁.map_smul_of_nonneg ht_pos.le, hsub₂.map_smul_of_nonneg ht_pos.le,
      hs₂_val.1, hs₂_val.2]

end MaximalSplitExtremality

/-! ### 4. Nontrivial separation witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Positive witness for `IsSplitPolyhedron` on `Fin 2 → ℝ`: the vertical strip
`{x | 0 ≤ x 0 ∧ x 0 ≤ 1}` is a split polyhedron. -/
theorem exists_isSplitPolyhedron_fin_two :
    ∃ K : Set (Fin 2 → ℝ), IsSplitPolyhedron K := by
  let a : Fin 2 → ℝ := ![1, 0]
  refine ⟨{x : Fin 2 → ℝ | 0 ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ 1}, a, ?_, 0, 1, zero_lt_one, rfl⟩
  intro h0; have := congrFun h0 0; norm_num [a] at this

/-- Negative witness for `IsSplitPolyhedron` on `Fin 2 → ℝ`: the unit box `[-1, 1]^2` is bounded
and therefore not a split polyhedron. -/
theorem exists_not_isSplitPolyhedron_fin_two :
    ∃ K : Set (Fin 2 → ℝ), (interior K).Nonempty ∧ ¬ IsSplitPolyhedron K := by
  refine ⟨Set.Icc (-1 : Fin 2 → ℝ) 1, ?_, fun hsp ↦
    hsp.not_isBounded_of_two_le le_rfl isCompact_Icc.isBounded⟩
  refine ⟨0, interior_maximal ?_ Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)] at hx
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have hj := abs_lt.mp (Real.norm_eq_abs (x j) ▸ hx j)
    simp only [Pi.neg_apply, Pi.one_apply]; linarith
  · have hj := abs_lt.mp (Real.norm_eq_abs (x j) ▸ hx j)
    simp only [Pi.one_apply]; linarith

end Witnesses

end Optimization.LatticeFree
