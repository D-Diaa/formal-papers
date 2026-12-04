module

public import PaperLib.Combinatorics.Matroid.Multimatroid.Basic
public import Mathlib.Analysis.Convex.Topology

import PaperLib.Optimization.Combinatorial.Greedy
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Independence Polytopes, Minkowski Additivity, and Simplex Decomposition

This module develops the polyhedral geometry of real-valued polymatroids and `ℝ`-multimatroids,
proving Minkowski additivity of polymatroids via Edmonds' greedy theorem and Hahn–Banach
separation, and establishing the Möbius / unit-simplex Minkowski decomposition
(Ardila–Benedetti–Doker Proposition 4.3) under standard Lean axioms for all `IsPolymatroidFn` and
`ℝ`-multimatroids:

* **Multimatroid independence polytopes and complexes (`indepPolytope`, `indepComplex`)**:
  embedding into `E → ℝ` via zero-extension `zeroExtendLM` (`indepPolytope_eq_image_polymatroid`),
  convexity (`convex_indepPolytope`), closedness and compactness (`isClosed_indepPolytope`,
  `isCompact_indepPolytope`), inclusion monotonicity (`indepPolytope_mono`), intersection
  compatibility (`indepPolytope_inter`), and chamber covering by maximally colored sets
  (`indepComplex_eq_biUnion_isMaxColored`).
* **Minkowski additivity and scaling (`polymatroid_add`, `polymatroid_smul`, `indepPolytope_add`)**:
  `polymatroid g + polymatroid h = polymatroid (fun S ↦ g S + h S)` via
  `IsPolymatroidFn.edmonds_greedy_polymatroid`, `greedyVec_add`, and
  `geometric_hahn_banach_closed_point`, extending immediately to `indepPolytope_add`.
* **Unit simplices and Möbius / simplex Minkowski decomposition**:
  hit-set rank functions `simplexRank`, unit simplices `unitSimplex`, identification
  `unitSimplex_eq_polymatroid`, Boolean Möbius inversion `simplexCoeff` with
  `sum_simplexCoeff_mul_simplexRank` and `simplexCoeff_unique`, and the Minkowski decomposition
  `polymatroid_add_negSimplexSum_eq_posSimplexSum` (together with the chamber-wise form
  `indepPolytope_add_negSimplexSum_eq_posSimplexSum`).
* **Nontrivial geometric examples**:
  non-convexity of `indepComplex` on `cubicalFiveFourSix`
  (`not_convex_indepComplex_cubicalFiveFourSix`) together with internal separation and
  Möbius-decomposition checks on `Bool × Fin 2 → Fin 2` and `Fin 2`.

## Main definitions

* `PaperLib.Multimatroid.indepPolytope`, `PaperLib.Multimatroid.indepComplex`,
  `PaperLib.Multimatroid.zeroExtendLM`: independence polytopes, independence polytopal complexes,
  and the zero-extension linear embedding.
* `PaperLib.Multimatroid.simplexRank`, `PaperLib.Multimatroid.unitSimplex`,
  `PaperLib.Multimatroid.simplexCoeff`: hit-set rank functions, unit simplices, and Boolean
  Möbius simplex coefficients.

## Main results

* `PaperLib.Multimatroid.indepPolytope_eq_image_polymatroid`,
  `PaperLib.Multimatroid.convex_indepPolytope`, `PaperLib.Multimatroid.isCompact_indepPolytope`,
  `PaperLib.Multimatroid.indepPolytope_mono`, `PaperLib.Multimatroid.indepPolytope_inter`,
  `PaperLib.Multimatroid.indepComplex_eq_biUnion_isMaxColored`: polyhedral structure of
  independence polytopes and complexes.
* `PaperLib.Multimatroid.polymatroid_add`, `PaperLib.Multimatroid.polymatroid_smul`,
  `PaperLib.Multimatroid.indepPolytope_add`, `PaperLib.Multimatroid.indepPolytope_smul`:
  Minkowski additivity and positive homogeneity.
* `PaperLib.Multimatroid.isPolymatroidFn_simplexRank`,
  `PaperLib.Multimatroid.unitSimplex_eq_polymatroid`,
  `PaperLib.Multimatroid.sum_simplexCoeff_mul_simplexRank`,
  `PaperLib.Multimatroid.polymatroid_add_negSimplexSum_eq_posSimplexSum`,
  `PaperLib.Multimatroid.indepPolytope_add_negSimplexSum_eq_posSimplexSum`:
  unit-simplex identification and signed Minkowski simplex decomposition.

## References

* J. Edmonds, *Submodular Functions, Matroids, and Certain Polyhedra*, Combinatorial Optimization
  — Eureka, You Shrink!, Lecture Notes in Comput. Sci. **2570**, Springer, 2003, pp. 11–26,
  doi:10.1007/3-540-36478-1_2.
* F. Ardila, C. Benedetti, and J. Doker, *Matroid Polytopes and their Volumes*, Discrete Comput.
  Geom. **43** (2010), no. 4, 841–854, doi:10.1007/s00454-009-9232-9.
* A. Postnikov, *Permutohedra, Associahedra, and Beyond*, Int. Math. Res. Not. IMRN **2009**,
  no. 6, 1026–1106, doi:10.1093/imrn/rnn153.
* A. Bouchet and W. H. Cunningham, *Delta-Matroids, Jump Systems, and Bisubmodular Polyhedra*,
  SIAM J. Discrete Math. **8** (1995), no. 1, 17–32, doi:10.1137/s0895480191222926.
* J. Oxley, *Matroid Theory*, 2nd ed., Oxford Univ. Press, 2011,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
* S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Elsevier, 2005,
  doi:10.1016/s0167-5060(05)x8001-3.
-/

public section

open scoped Pointwise

namespace PaperLib.Multimatroid

/-! ### Independence polytopes and independence polytopal complexes -/

section IndepPolytope

variable {E ι : Type*} {π : E → ι}

/-- The *independence polytope* of `rk : ColoredFinset π → ℝ` at a colored set
`S : ColoredFinset π`, realized in `E → ℝ` as the vectors `x ≥ 0` supported on `S.1` satisfying
`∑ e ∈ A, x e ≤ rk ⟨A, _⟩` for every subset `A ⊆ S.1`. -/
@[expose]
def indepPolytope (rk : ColoredFinset π → ℝ) (S : ColoredFinset π) : Set (E → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ (∀ e ∉ S.1, x e = 0) ∧
    ∀ (A : Finset E) (hA : A ⊆ S.1), ∑ e ∈ A, x e ≤ rk ⟨A, S.isColored.subset hA⟩}

/-- Definitional equality for `indepPolytope`. -/
theorem indepPolytope_def (rk : ColoredFinset π → ℝ) (S : ColoredFinset π) :
    indepPolytope rk S =
      {x : E → ℝ | (∀ e, 0 ≤ x e) ∧ (∀ e ∉ S.1, x e = 0) ∧
        ∀ (A : Finset E) (hA : A ⊆ S.1), ∑ e ∈ A, x e ≤ rk ⟨A, S.isColored.subset hA⟩} := rfl

/-- Membership characterization for `indepPolytope`. -/
@[grind =] theorem mem_indepPolytope_iff {rk : ColoredFinset π → ℝ} {S : ColoredFinset π}
    {x : E → ℝ} :
    x ∈ indepPolytope rk S ↔
      (∀ e, 0 ≤ x e) ∧ (∀ e ∉ S.1, x e = 0) ∧
        ∀ (A : Finset E) (hA : A ⊆ S.1), ∑ e ∈ A, x e ≤ rk ⟨A, S.isColored.subset hA⟩ :=
  Iff.rfl

/-- `0` lies in `indepPolytope rk S` iff `rk` is nonnegative on all subsets of `S`. -/
theorem zero_mem_indepPolytope_iff {rk : ColoredFinset π → ℝ} {S : ColoredFinset π} :
    (0 : E → ℝ) ∈ indepPolytope rk S ↔
      ∀ (A : Finset E) (hA : A ⊆ S.1), 0 ≤ rk ⟨A, S.isColored.subset hA⟩ := by
  simp [mem_indepPolytope_iff]

/-- For every `ℝ`-multimatroid `rk` and colored set `S`, `0 ∈ indepPolytope rk S`. -/
theorem IsRealMultimatroid.zero_mem_indepPolytope [DecidableEq E] {rk : ColoredFinset π → ℝ}
    (hrk : IsRealMultimatroid π rk) (S : ColoredFinset π) :
    (0 : E → ℝ) ∈ indepPolytope rk S :=
  zero_mem_indepPolytope_iff.mpr fun A hA ↦ hrk.nonneg ⟨A, S.isColored.subset hA⟩

/-- The *independence polytopal complex* of `rk : ColoredFinset π → ℝ`, defined as the union of
the independence polytopes `indepPolytope rk S` over all `S : ColoredFinset π`. -/
@[expose]
def indepComplex (rk : ColoredFinset π → ℝ) : Set (E → ℝ) :=
  ⋃ S : ColoredFinset π, indepPolytope rk S

/-- Definitional equality for `indepComplex`. -/
theorem indepComplex_def (rk : ColoredFinset π → ℝ) :
    indepComplex rk = ⋃ S : ColoredFinset π, indepPolytope rk S := rfl

/-- Membership characterization for `indepComplex`. -/
@[grind =] theorem mem_indepComplex_iff {rk : ColoredFinset π → ℝ} {x : E → ℝ} :
    x ∈ indepComplex rk ↔ ∃ S : ColoredFinset π, x ∈ indepPolytope rk S :=
  Set.mem_iUnion

/-- Every independence polytope `indepPolytope rk S` is contained in `indepComplex rk`. -/
theorem indepPolytope_subset_indepComplex (rk : ColoredFinset π → ℝ) (S : ColoredFinset π) :
    indepPolytope rk S ⊆ indepComplex rk :=
  Set.subset_iUnion _ S

/-- Zero-extension linear embedding `(↥S → ℝ) →ₗ[ℝ] (E → ℝ)` extending functions on a finite
subset `S : Finset E` by `0` outside `S`. -/
def zeroExtendLM [DecidableEq E] (S : Finset E) : (↥S → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun y e := if he : e ∈ S then y ⟨e, he⟩ else 0
  map_add' y₁ y₂ := by
    ext e
    by_cases he : e ∈ S <;> simp [he]
  map_smul' c y := by
    ext e
    by_cases he : e ∈ S <;> simp [he]

/-- Inside `S`, `zeroExtendLM S y` agrees with `y`. -/
@[simp, grind =] theorem zeroExtendLM_apply_mem [DecidableEq E] {S : Finset E} (y : ↥S → ℝ)
    {e : E} (he : e ∈ S) : zeroExtendLM S y e = y ⟨e, he⟩ := by
  dsimp [zeroExtendLM]
  split_ifs
  rfl

/-- Outside `S`, `zeroExtendLM S y` vanishes. -/
@[simp, grind =] theorem zeroExtendLM_apply_notMem [DecidableEq E] {S : Finset E} (y : ↥S → ℝ)
    {e : E} (he : e ∉ S) : zeroExtendLM S y e = 0 := by
  dsimp [zeroExtendLM]
  split_ifs
  rfl

/-- `zeroExtendLM S` is injective. -/
theorem zeroExtendLM_injective [DecidableEq E] (S : Finset E) :
    Function.Injective (zeroExtendLM S) := by
  intro y₁ y₂ h
  ext ⟨e, he⟩
  simpa only [zeroExtendLM_apply_mem _ he] using congrFun h e

/-- **Restriction Identification**: `indepPolytope rk S` is the exact image under `zeroExtendLM S.1`
of the polymatroid `polymatroid (restrictRank rk S)` on `↥S.1`. -/
theorem indepPolytope_eq_image_polymatroid [DecidableEq E] (rk : ColoredFinset π → ℝ)
    (S : ColoredFinset π) :
    indepPolytope rk S = (zeroExtendLM S.1) '' polymatroid (restrictRank rk S) := by
  ext x
  rw [mem_indepPolytope_iff, Set.mem_image]
  constructor
  · rintro ⟨hx0, hxsupp, hxsum⟩
    refine ⟨fun e ↦ x e.1, ?_, ?_⟩
    · rw [mem_polymatroid_iff]
      refine ⟨fun e ↦ hx0 e.1, fun A ↦ ?_⟩
      have hsub : A.map (.subtype _) ⊆ S.1 := by
        intro e he
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp he
        exact u.2
      have hsum : ∑ e ∈ A, x e.1 = ∑ e ∈ A.map (.subtype _), x e := by
        rw [Finset.sum_map]
        rfl
      rw [hsum, restrictRank_apply]
      exact hxsum (A.map (.subtype _)) hsub
    · ext e
      by_cases he : e ∈ S.1
      · simp [he]
      · simp [he, hxsupp e he]
  · rintro ⟨y, hy, rfl⟩
    rw [mem_polymatroid_iff] at hy
    refine ⟨fun e ↦ ?_, fun e he ↦ zeroExtendLM_apply_notMem y he, fun A hA ↦ ?_⟩
    · by_cases he : e ∈ S.1
      · simp [he, hy.1]
      · simp [he]
    · let A' : Finset ↥S.1 := A.subtype (· ∈ S.1)
      have hmap : A'.map (.subtype _) = A := by
        ext e
        simp only [A', Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
          Finset.mem_subtype, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨hA ha, ha⟩⟩
      have hsum : ∑ e ∈ A, zeroExtendLM S.1 y e = ∑ e ∈ A', y e := by
        conv_lhs => rw [← hmap]
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact zeroExtendLM_apply_mem y u.2
      rw [hsum]
      have hA' := hy.2 A'
      rw [restrictRank_apply] at hA'
      have hof : ColoredFinset.ofSubtype S A' = ⟨A, S.isColored.subset hA⟩ := by
        ext e; rw [ColoredFinset.coe_ofSubtype, hmap]
      rwa [hof] at hA'

/-- Every independence polytope `indepPolytope rk S` is convex over `ℝ`. -/
theorem convex_indepPolytope (rk : ColoredFinset π → ℝ) (S : ColoredFinset π) :
    Convex ℝ (indepPolytope rk S) := by
  intro x hx y hy a b ha hb hab
  rw [mem_indepPolytope_iff] at hx hy ⊢
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)),
    fun e he ↦ by simp [hx.2.1 e he, hy.2.1 e he], fun A hA ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hx.2.2 A hA) ha
  have h2 := mul_le_mul_of_nonneg_left (hy.2.2 A hA) hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * ∑ e ∈ A, x e + b * ∑ e ∈ A, y e
      ≤ a * rk ⟨A, S.isColored.subset hA⟩ + b * rk ⟨A, S.isColored.subset hA⟩ :=
        add_le_add h1 h2
    _ = rk ⟨A, S.isColored.subset hA⟩ := by rw [← add_mul, hab, one_mul]

/-- Every independence polytope `indepPolytope rk S` is closed in `E → ℝ`. -/
theorem isClosed_indepPolytope (rk : ColoredFinset π → ℝ) (S : ColoredFinset π) :
    IsClosed (indepPolytope rk S) := by
  have heq : indepPolytope rk S =
      (⋂ e : E, {x : E → ℝ | 0 ≤ x e}) ∩
      (⋂ e : E, ⋂ (_ : e ∉ S.1), {x : E → ℝ | x e = 0}) ∩
      (⋂ A : Finset E, ⋂ hA : A ⊆ S.1,
        {x : E → ℝ | ∑ e ∈ A, x e ≤ rk ⟨A, S.isColored.subset hA⟩}) := by
    ext x
    rw [mem_indepPolytope_iff]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  refine ((isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter
    (isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply e) continuous_const)).inter
    (isClosed_iInter fun A ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_finsetSum A fun e _ ↦ continuous_apply e) continuous_const)

/-- Every independence polytope `indepPolytope rk S` is compact in `E → ℝ`. -/
theorem isCompact_indepPolytope (rk : ColoredFinset π → ℝ) (S : ColoredFinset π) :
    IsCompact (indepPolytope rk S) := by
  classical
  let K : Set (E → ℝ) := Set.univ.pi fun e ↦
    if e ∈ S.1 then Set.Icc 0 (rk (ColoredFinset.singleton π e)) else {0}
  have hK : IsCompact K := isCompact_univ_pi fun e ↦ by
    split_ifs
    · exact isCompact_Icc
    · exact isCompact_singleton
  refine hK.of_isClosed_subset (isClosed_indepPolytope rk S) fun x hx e _ ↦ ?_
  rw [mem_indepPolytope_iff] at hx
  change x e ∈ if e ∈ S.1 then Set.Icc 0 (rk (ColoredFinset.singleton π e)) else {0}
  by_cases he : e ∈ S.1
  · simp only [he, ↓reduceIte]
    refine ⟨hx.1 e, ?_⟩
    have hsub : ({e} : Finset E) ⊆ S.1 := Finset.singleton_subset_iff.mpr he
    have h1 := hx.2.2 {e} hsub
    have hsing : (⟨{e}, S.isColored.subset hsub⟩ : ColoredFinset π) = ColoredFinset.singleton π e :=
      rfl
    rw [hsing] at h1
    simpa only [Finset.sum_singleton] using h1
  · simp only [he, ↓reduceIte, Set.mem_singleton_iff]
    exact hx.2.1 e he

/-- Inclusion of colored sets induces inclusion of independence polytopes whenever `rk` is
monotone. -/
theorem indepPolytope_mono {rk : ColoredFinset π → ℝ} (hmono : Monotone rk)
    {S T : ColoredFinset π} (hST : S ≤ T) :
    indepPolytope rk S ⊆ indepPolytope rk T := by
  classical
  intro x hx
  rw [mem_indepPolytope_iff] at hx ⊢
  refine ⟨hx.1, fun e heT ↦ hx.2.1 e fun heS ↦ heT (hST heS), fun A hAT ↦ ?_⟩
  have hsum : ∑ e ∈ A, x e = ∑ e ∈ A ∩ S.1, x e := by
    refine (Finset.sum_subset Finset.inter_subset_left fun e _ heInt ↦ ?_).symm
    exact hx.2.1 e fun heS ↦ heInt (Finset.mem_inter.mpr ⟨‹_›, heS⟩)
  rw [hsum]
  have hAS : A ∩ S.1 ⊆ S.1 := Finset.inter_subset_right
  have hle : (⟨A ∩ S.1, S.isColored.subset hAS⟩ : ColoredFinset π) ≤
      ⟨A, T.isColored.subset hAT⟩ := Finset.inter_subset_left
  exact (hx.2.2 (A ∩ S.1) hAS).trans (hmono hle)

/-- Intersection compatibility of independence polytopes for monotone `rk`:
`indepPolytope rk S₁ ∩ indepPolytope rk S₂ = indepPolytope rk (S₁ ⊓ S₂)`. -/
theorem indepPolytope_inter_of_monotone [DecidableEq E] {rk : ColoredFinset π → ℝ}
    (hmono : Monotone rk) (S₁ S₂ : ColoredFinset π) :
    indepPolytope rk S₁ ∩ indepPolytope rk S₂ = indepPolytope rk (S₁ ⊓ S₂) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (indepPolytope_mono hmono inf_le_left)
    (indepPolytope_mono hmono inf_le_right))
  rintro x ⟨hx₁, hx₂⟩
  rw [mem_indepPolytope_iff] at hx₁ hx₂ ⊢
  refine ⟨hx₁.1, fun e he ↦ ?_, fun A hA ↦ ?_⟩
  · rw [ColoredFinset.coe_inf, Finset.mem_inter, not_and] at he
    by_cases he₁ : e ∈ S₁.1
    · exact hx₂.2.1 e (he he₁)
    · exact hx₁.2.1 e he₁
  · have hA₁ : A ⊆ S₁.1 := hA.trans (ColoredFinset.coe_inf S₁ S₂ ▸ Finset.inter_subset_left)
    exact hx₁.2.2 A hA₁

/-- For any `ℝ`-multimatroid `rk`,
`indepPolytope rk S₁ ∩ indepPolytope rk S₂ = indepPolytope rk (S₁ ⊓ S₂)`. -/
theorem indepPolytope_inter [DecidableEq E] {rk : ColoredFinset π → ℝ}
    (hrk : IsRealMultimatroid π rk) (S₁ S₂ : ColoredFinset π) :
    indepPolytope rk S₁ ∩ indepPolytope rk S₂ = indepPolytope rk (S₁ ⊓ S₂) :=
  indepPolytope_inter_of_monotone hrk.mono S₁ S₂

/-- **Maximal-Chamber Covering**: on a finite ground type `E` with surjective coloring `π`, the
independence polytopal complex of an `ℝ`-multimatroid is covered by the independence polytopes
of maximally colored sets. -/
theorem indepComplex_eq_biUnion_isMaxColored [Finite E] [DecidableEq E]
    (hπ : Function.Surjective π) {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk) :
    indepComplex rk = ⋃ (T : ColoredFinset π) (_ : IsMaxColored π T.1), indepPolytope rk T := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [mem_indepComplex_iff] at hx
    obtain ⟨S, hxS⟩ := hx
    obtain ⟨T, hST, hT⟩ := S.exists_le_isMaxColored hπ
    exact Set.mem_iUnion₂.mpr ⟨T, hT, indepPolytope_mono hrk.mono hST hxS⟩
  · intro x hx
    obtain ⟨T, _, hxT⟩ := Set.mem_iUnion₂.mp hx
    exact mem_indepComplex_iff.mpr ⟨T, hxT⟩

end IndepPolytope

/-! ### Minkowski additivity and scaling of polymatroids -/

section PolymatroidMinkowski

variable {E : Type*}

/-- Every real polymatroid `polymatroid f` is closed in `E → ℝ`. -/
theorem isClosed_polymatroid (f : Finset E → ℝ) : IsClosed (polymatroid f) := by
  have heq : polymatroid f =
      (⋂ e : E, {x : E → ℝ | 0 ≤ x e}) ∩
      (⋂ S : Finset E, {x : E → ℝ | ∑ e ∈ S, x e ≤ f S}) := by
    ext x
    simp [mem_polymatroid_iff]
  rw [heq]
  exact (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter
    (isClosed_iInter fun S ↦
      isClosed_le (continuous_finsetSum S fun e _ ↦ continuous_apply e) continuous_const)

/-- Every real polymatroid `polymatroid f` is compact in `E → ℝ`. -/
theorem isCompact_polymatroid (f : Finset E → ℝ) : IsCompact (polymatroid f) := by
  let K : Set (E → ℝ) := Set.univ.pi fun e ↦ Set.Icc 0 (f {e})
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hK.of_isClosed_subset (isClosed_polymatroid f) fun x hx e _ ↦ ?_
  rw [mem_polymatroid_iff] at hx
  refine ⟨hx.1 e, ?_⟩
  simpa only [Finset.sum_singleton] using hx.2 {e}

/-- Polymatroids are downward closed in the nonnegative orthant. -/
theorem mem_polymatroid_of_nonneg_of_le {f : Finset E → ℝ} {x y : E → ℝ}
    (hy : y ∈ polymatroid f) (hx0 : ∀ e, 0 ≤ x e) (hxy : ∀ e, x e ≤ y e) :
    x ∈ polymatroid f := by
  rw [mem_polymatroid_iff] at hy ⊢
  exact ⟨hx0, fun S ↦ (Finset.sum_le_sum fun e _ ↦ hxy e).trans (hy.2 S)⟩

/-- For the identically zero function, `polymatroid (fun _ ↦ 0) = {0}`. -/
theorem polymatroid_zero_fn : polymatroid (fun _ : Finset E ↦ (0 : ℝ)) = {(0 : E → ℝ)} := by
  classical
  ext x
  rw [mem_polymatroid_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx0, hxle⟩ ↦ ?_, fun h ↦ ?_⟩
  · ext e
    have hle : x e ≤ 0 := by simpa only [Finset.sum_singleton] using hxle {e}
    exact le_antisymm hle (hx0 e)
  · subst h
    simp

/-- Scaling a polymatroid by a nonnegative real scalar `c ≥ 0` scales the rank function. -/
theorem polymatroid_smul [DecidableEq E] {c : ℝ} (hc : 0 ≤ c) {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) :
    c • polymatroid f = polymatroid (fun S ↦ c * f S) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · have hzero : (0 : ℝ) • polymatroid f = {(0 : E → ℝ)} := by
      ext x
      rw [Set.mem_smul_set, Set.mem_singleton_iff]
      refine ⟨fun ⟨y, _, hy⟩ ↦ by simpa using hy.symm, fun h ↦ ?_⟩
      exact ⟨0, hf.zero_mem_polymatroid, by simp [h]⟩
    simpa [polymatroid_zero_fn] using hzero
  · ext x
    rw [Set.mem_smul_set, mem_polymatroid_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_polymatroid_iff] at hy
      refine ⟨fun e ↦ mul_nonneg hc (hy.1 e), fun S ↦ ?_⟩
      simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using
        mul_le_mul_of_nonneg_left (hy.2 S) hc
    · rintro ⟨hx0, hxS⟩
      refine ⟨c⁻¹ • x, ?_, by simp [hpos.ne']⟩
      rw [mem_polymatroid_iff]
      refine ⟨fun e ↦ mul_nonneg (inv_nonneg.mpr hc) (hx0 e), fun S ↦ ?_⟩
      have hmul := mul_le_mul_of_nonneg_left (hxS S) (inv_nonneg.mpr hc)
      simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        inv_mul_cancel_left₀ hpos.ne'] using hmul

/-- **Minkowski Additivity of Real Polymatroids**: for `IsPolymatroidFn g` and `IsPolymatroidFn h`
on `[Finite E]`, `polymatroid g + polymatroid h = polymatroid (fun S ↦ g S + h S)`. -/
theorem polymatroid_add [Finite E] [DecidableEq E] {g h : Finset E → ℝ}
    (hg : IsPolymatroidFn g) (hh : IsPolymatroidFn h) :
    polymatroid g + polymatroid h = polymatroid (fun S ↦ g S + h S) := by
  let _ := Fintype.ofFinite E
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨x, hx, y, hy, rfl⟩
    rw [mem_polymatroid_iff] at hx hy ⊢
    refine ⟨fun e ↦ add_nonneg (hx.1 e) (hy.1 e), fun S ↦ ?_⟩
    simpa only [Pi.add_apply, Finset.sum_add_distrib] using add_le_add (hx.2 S) (hy.2 S)
  · intro z hz
    by_contra hznot
    have hcomp : IsCompact (polymatroid g + polymatroid h) := by
      have himg : polymatroid g + polymatroid h =
          (fun p : (E → ℝ) × (E → ℝ) ↦ p.1 + p.2) '' (polymatroid g ×ˢ polymatroid h) := by
        ext v
        simp [Set.mem_add]
      rw [himg]
      exact ((isCompact_polymatroid g).prod (isCompact_polymatroid h)).image continuous_add
    have hclosed : IsClosed (polymatroid g + polymatroid h) := hcomp.isClosed
    have hconv : Convex ℝ (polymatroid g + polymatroid h) :=
      (convex_polymatroid g).add (convex_polymatroid h)
    obtain ⟨L, u, hLu, huz⟩ := geometric_hahn_banach_closed_point hconv hclosed hznot
    let w : E → ℝ := fun e ↦ L (Pi.single e (1 : ℝ))
    have hL_eval : ∀ v : E → ℝ, L v = ∑ e : E, w e * v e := fun v ↦ by
      have hv : v = ∑ e : E, v e • Pi.single e (1 : ℝ) := by
        ext a
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    let wpos : E → ℝ := fun e ↦ max (w e) 0
    have hwpos_nonneg : ∀ e, 0 ≤ wpos e := fun e ↦ le_max_right _ _
    obtain ⟨σ, hσ⟩ := exists_equiv_antitone wpos
    have hgh : IsPolymatroidFn (fun S ↦ g S + h S) := hg.add hh
    have hgreedy := (hgh.edmonds_greedy_polymatroid hwpos_nonneg hσ).2 z hz
    let x : E → ℝ := greedyVec g σ
    let y : E → ℝ := greedyVec h σ
    have hx_mem : x ∈ polymatroid g := hg.greedyVec_mem_polymatroid σ
    have hy_mem : y ∈ polymatroid h := hh.greedyVec_mem_polymatroid σ
    have hxy_add : greedyVec (fun S ↦ g S + h S) σ = x + y := by
      ext e
      exact greedyVec_add g h σ e
    let x' : E → ℝ := fun e ↦ if 0 ≤ w e then x e else 0
    let y' : E → ℝ := fun e ↦ if 0 ≤ w e then y e else 0
    have hx' : x' ∈ polymatroid g :=
      mem_polymatroid_of_nonneg_of_le hx_mem
        (fun e ↦ by
          dsimp only [x']; split_ifs
          exacts [(mem_polymatroid_iff.mp hx_mem).1 e, le_rfl])
        (fun e ↦ by
          dsimp only [x']; split_ifs
          exacts [le_rfl, (mem_polymatroid_iff.mp hx_mem).1 e])
    have hy' : y' ∈ polymatroid h :=
      mem_polymatroid_of_nonneg_of_le hy_mem
        (fun e ↦ by
          dsimp only [y']; split_ifs
          exacts [(mem_polymatroid_iff.mp hy_mem).1 e, le_rfl])
        (fun e ↦ by
          dsimp only [y']; split_ifs
          exacts [le_rfl, (mem_polymatroid_iff.mp hy_mem).1 e])
    have hsum_mem : x' + y' ∈ polymatroid g + polymatroid h := Set.add_mem_add hx' hy'
    have hL_trunc : L (x' + y') = ∑ e : E, wpos e * greedyVec (fun S ↦ g S + h S) σ e := by
      rw [hL_eval, hxy_add]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [Pi.add_apply, x', y', wpos]
      by_cases hw : 0 ≤ w e
      · simp [hw]
      · have hlt : w e < 0 := lt_of_not_ge hw
        simp [hw, max_eq_right hlt.le]
    have hz_pos : ∀ e, 0 ≤ z e := (mem_polymatroid_iff.mp hz).1
    have hLz_le : L z ≤ ∑ e : E, wpos e * z e := by
      rw [hL_eval]
      exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hz_pos e)
    have hlt_u : L (x' + y') < u := hLu _ hsum_mem
    linarith

/-- Finite Minkowski sum of nonnegative scalar multiples of polymatroids on `[Finite E]`. -/
theorem finsetSum_smul_polymatroid [Finite E] [DecidableEq E] {ι' : Type*} (I : Finset ι')
    {c : ι' → ℝ} (hc : ∀ i ∈ I, 0 ≤ c i) {f : ι' → Finset E → ℝ}
    (hf : ∀ i ∈ I, IsPolymatroidFn (f i)) :
    ∑ i ∈ I, c i • polymatroid (f i) = polymatroid (fun S ↦ ∑ i ∈ I, c i * f i S) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change {(0 : E → ℝ)} = _
    rw [← polymatroid_zero_fn]
    congr 1
  | @insert i I' hiI ih =>
    rw [Finset.sum_insert hiI]
    have hci : 0 ≤ c i := hc i (Finset.mem_insert_self i I')
    have hfi : IsPolymatroidFn (f i) := hf i (Finset.mem_insert_self i I')
    have hc' : ∀ j ∈ I', 0 ≤ c j := fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)
    have hf' : ∀ j ∈ I', IsPolymatroidFn (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_poly : IsPolymatroidFn (fun S ↦ ∑ j ∈ I', c j * f j S) := by
      rw [isPolymatroidFn_iff]
      refine ⟨Finset.sum_eq_zero fun j hj ↦ by simp [(hf' j hj).map_empty], ?_, ?_⟩
      · intro S T hST
        exact Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left ((hf' j hj).monotone hST) (hc' j hj)
      · rw [TauCeti.isSubmodular_def]
        intro S T
        change (∑ j ∈ I', c j * f j (S ∪ T)) + (∑ j ∈ I', c j * f j (S ∩ T)) ≤
          (∑ j ∈ I', c j * f j S) + (∑ j ∈ I', c j * f j T)
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j hj ↦ by
          have hsub := mul_le_mul_of_nonneg_left
            ((hf' j hj).submodular.apply S T) (hc' j hj)
          linarith
    have hsmul_poly : IsPolymatroidFn (fun S ↦ c i * f i S) := by
      simpa only [smul_eq_mul] using hfi.smul hci
    rw [ih hc' hf', polymatroid_smul hci hfi, polymatroid_add hsmul_poly hsum_poly]
    congr 1
    ext S
    rw [Finset.sum_insert hiI]

/-- **Minkowski Additivity of Multimatroid Independence Polytopes**: for two `ℝ`-multimatroids
`rk₁` and `rk₂` on `(E, π)` and any colored set `S : ColoredFinset π`,
`indepPolytope rk₁ S + indepPolytope rk₂ S = indepPolytope (fun T ↦ rk₁ T + rk₂ T) S`. -/
theorem indepPolytope_add {ι : Type*} [DecidableEq E] {π : E → ι}
    {rk₁ rk₂ : ColoredFinset π → ℝ} (hrk₁ : IsRealMultimatroid π rk₁)
    (hrk₂ : IsRealMultimatroid π rk₂) (S : ColoredFinset π) :
    indepPolytope rk₁ S + indepPolytope rk₂ S = indepPolytope (fun T ↦ rk₁ T + rk₂ T) S := by
  rw [indepPolytope_eq_image_polymatroid, indepPolytope_eq_image_polymatroid,
    indepPolytope_eq_image_polymatroid]
  have himg : (zeroExtendLM S.1) '' polymatroid (restrictRank rk₁ S) +
      (zeroExtendLM S.1) '' polymatroid (restrictRank rk₂ S) =
      (zeroExtendLM S.1) ''
        (polymatroid (restrictRank rk₁ S) + polymatroid (restrictRank rk₂ S)) := by
    ext v
    simp only [Set.mem_add, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
      exact ⟨y₁ + y₂, Set.add_mem_add hy₁ hy₂, map_add _ _ _⟩
    · rintro ⟨_, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, rfl⟩
      exact ⟨zeroExtendLM S.1 y₁, ⟨y₁, hy₁, rfl⟩, zeroExtendLM S.1 y₂, ⟨y₂, hy₂, rfl⟩,
        (map_add _ _ _).symm⟩
  rw [himg, polymatroid_add (hrk₁.isPolymatroidFn_restrict S) (hrk₂.isPolymatroidFn_restrict S)]
  rfl

/-- Positive homogeneity of `indepPolytope` for `ℝ`-multimatroids. -/
theorem indepPolytope_smul {ι : Type*} [DecidableEq E] {π : E → ι} {c : ℝ} (hc : 0 ≤ c)
    {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk) (S : ColoredFinset π) :
    c • indepPolytope rk S = indepPolytope (fun T ↦ c * rk T) S := by
  rw [indepPolytope_eq_image_polymatroid, indepPolytope_eq_image_polymatroid]
  have himg : c • ((zeroExtendLM S.1) '' polymatroid (restrictRank rk S)) =
      (zeroExtendLM S.1) '' (c • polymatroid (restrictRank rk S)) := by
    ext v
    simp only [Set.mem_smul_set, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨c • y, Set.smul_mem_smul_set hy, map_smul _ _ _⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨zeroExtendLM S.1 y, ⟨y, hy, rfl⟩, (map_smul _ _ _).symm⟩
  rw [himg, polymatroid_smul hc (hrk.isPolymatroidFn_restrict S)]
  rfl

end PolymatroidMinkowski

/-! ### Unit simplices and the Möbius / simplex Minkowski decomposition -/

section SimplexDecomposition

variable {E : Type*}

/-- The hit-set rank function `S ↦ if Disjoint S U then 0 else 1` associated to `U : Finset E`. -/
@[expose]
def simplexRank [DecidableEq E] (U S : Finset E) : ℝ :=
  if Disjoint S U then 0 else 1

/-- Definitional equality for `simplexRank`. -/
theorem simplexRank_def [DecidableEq E] (U S : Finset E) :
    simplexRank U S = if Disjoint S U then 0 else 1 := rfl

/-- Pointwise evaluation of `simplexRank`. -/
@[simp, grind =] theorem simplexRank_apply [DecidableEq E] (U S : Finset E) :
    simplexRank U S = if Disjoint S U then 0 else 1 := rfl

/-- For every `U : Finset E`, `simplexRank U` is a real polymatroid rank function. -/
theorem isPolymatroidFn_simplexRank [DecidableEq E] (U : Finset E) :
    IsPolymatroidFn (simplexRank U) := by
  rw [isPolymatroidFn_iff]
  refine ⟨by simp, fun S T hST ↦ ?_, ?_⟩
  · by_cases hS : Disjoint S U
    · simp only [simplexRank_apply, hS, ↓reduceIte]
      split_ifs <;> norm_num
    · have hT : ¬ Disjoint T U := fun hT ↦ hS (hT.mono_left hST)
      simp [hS, hT]
  · rw [TauCeti.isSubmodular_def]
    intro S T
    change simplexRank U (S ∪ T) + simplexRank U (S ∩ T) ≤ simplexRank U S + simplexRank U T
    simp only [simplexRank_apply, Finset.disjoint_union_left]
    by_cases hS : Disjoint S U <;> by_cases hT : Disjoint T U
    · have hI : Disjoint (S ∩ T) U := hS.mono_left Finset.inter_subset_left
      simp [hS, hT, hI]
    · have hI : Disjoint (S ∩ T) U := hS.mono_left Finset.inter_subset_left
      simp [hS, hT, hI]
    · have hI : Disjoint (S ∩ T) U := hT.mono_left Finset.inter_subset_right
      simp [hS, hT, hI]
    · simp only [hS, hT, and_false, ↓reduceIte]
      split_ifs <;> norm_num

/-- The unit simplex `unitSimplex U := convexHull ℝ (insert 0 (Pi.single '' U))` in `E → ℝ`. -/
@[expose]
def unitSimplex [DecidableEq E] (U : Finset E) : Set (E → ℝ) :=
  convexHull ℝ (insert (0 : E → ℝ) ((fun e ↦ Pi.single e (1 : ℝ)) '' (U : Set E)))

/-- Definitional equality for `unitSimplex`. -/
theorem unitSimplex_def [DecidableEq E] (U : Finset E) :
    unitSimplex U =
      convexHull ℝ (insert (0 : E → ℝ) ((fun e ↦ Pi.single e (1 : ℝ)) '' (U : Set E))) := rfl

/-- Every `unitSimplex U` is convex over `ℝ`. -/
theorem convex_unitSimplex [DecidableEq E] (U : Finset E) : Convex ℝ (unitSimplex U) :=
  convex_convexHull ℝ _

/-- `0` lies in `unitSimplex U`. -/
theorem zero_mem_unitSimplex [DecidableEq E] (U : Finset E) : (0 : E → ℝ) ∈ unitSimplex U :=
  subset_convexHull ℝ _ (Set.mem_insert _ _)

/-- For `e ∈ U`, the standard basis vector `Pi.single e 1` lies in `unitSimplex U`. -/
theorem single_mem_unitSimplex [DecidableEq E] {U : Finset E} {e : E} (he : e ∈ U) :
    Pi.single e (1 : ℝ) ∈ unitSimplex U :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨e, he, rfl⟩)

/-- **Simplex Polymatroid Identification**: `unitSimplex U = polymatroid (simplexRank U)`. -/
theorem unitSimplex_eq_polymatroid [DecidableEq E] (U : Finset E) :
    unitSimplex U = polymatroid (simplexRank U) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_polymatroid (simplexRank U))
    rintro v (rfl | ⟨e, heU, rfl⟩)
    · exact (isPolymatroidFn_simplexRank U).zero_mem_polymatroid
    · rw [mem_polymatroid_iff]
      refine ⟨fun x ↦ by by_cases hx : x = e <;> simp [hx], fun S ↦ ?_⟩
      by_cases heS : e ∈ S
      · have hnd : ¬ Disjoint S U := Finset.not_disjoint_iff.mpr ⟨e, heS, heU⟩
        have hsum : ∑ x ∈ S, Pi.single e (1 : ℝ) x = 1 := by
          simp [Pi.single_apply, heS]
        simp [hsum, hnd]
      · have hsum : ∑ x ∈ S, Pi.single e (1 : ℝ) x = 0 := by
          simp [Pi.single_apply, heS]
        rw [hsum, simplexRank_apply]
        split_ifs <;> norm_num
  · intro x hx
    rw [mem_polymatroid_iff] at hx
    have hxsupp : ∀ e ∉ U, x e = 0 := fun e heU ↦ by
      have hdisj : Disjoint ({e} : Finset E) U := Finset.disjoint_singleton_left.mpr heU
      have hle := hx.2 {e}
      rw [Finset.sum_singleton, simplexRank_apply] at hle
      simp only [hdisj, ↓reduceIte] at hle
      exact le_antisymm hle (hx.1 e)
    let s : ℝ := ∑ e ∈ U, x e
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun e _ ↦ hx.1 e
    have hs_le : s ≤ 1 := by
      have hle := hx.2 U
      rw [simplexRank_apply] at hle
      split_ifs at hle <;> linarith
    rcases eq_or_lt_of_le hs_nonneg with hs0 | hspos
    · have hxU0 : ∀ e ∈ U, x e = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hx.1 e).mp hs0.symm
      have hx0 : x = 0 := by
        ext e
        by_cases heU : e ∈ U
        · exact hxU0 e heU
        · exact hxsupp e heU
      exact hx0 ▸ zero_mem_unitSimplex U
    · let y : E → ℝ := ∑ e ∈ U, (x e / s) • Pi.single e (1 : ℝ)
      have hy_mem : y ∈ unitSimplex U := by
        refine (convex_unitSimplex U).sum_mem (fun e _ ↦ div_nonneg (hx.1 e) hspos.le) ?_
          fun e heU ↦ single_mem_unitSimplex heU
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, mul_inv_cancel₀ hspos.ne']
      have hcomb : (1 - s) • (0 : E → ℝ) + s • y ∈ unitSimplex U :=
        (convex_unitSimplex U) (zero_mem_unitSimplex U) hy_mem (sub_nonneg.mpr hs_le) hspos.le
          (by ring)
      have hxeq : (1 - s) • (0 : E → ℝ) + s • y = x := by
        ext u
        simp only [y, smul_zero, zero_add, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          Finset.mul_sum]
        have hterm : ∀ e ∈ U, s * ((x e / s) * (Pi.single e (1 : ℝ) : E → ℝ) u) =
            x e * (Pi.single e (1 : ℝ) : E → ℝ) u := fun e _ ↦ by
          rw [← mul_assoc, mul_div_cancel₀ _ hspos.ne']
        rw [Finset.sum_congr rfl hterm]
        by_cases hu : u ∈ U
        · simp [Pi.single_apply, hu]
        · simp [Pi.single_apply, hu, hxsupp u hu]
      exact hxeq ▸ hcomb

/-- For `U = ∅`, `unitSimplex ∅ = {0}`. -/
@[simp, grind =] theorem unitSimplex_empty [DecidableEq E] :
    unitSimplex (∅ : Finset E) = {(0 : E → ℝ)} := by
  simp [unitSimplex_def]

/-- Möbius coefficient `a(U)` of `f : Finset E → ℝ` in the hit-set simplex basis, defined by
`a(U) = ∑ T ⊆ U, (-1)^(|U| - |T|) * (f(univ) - f(Tᶜ))`. -/
@[expose]
def simplexCoeff [Fintype E] [DecidableEq E] (f : Finset E → ℝ) (U : Finset E) : ℝ :=
  ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) * (f Finset.univ - f Tᶜ)

/-- Definitional equality for `simplexCoeff`. -/
theorem simplexCoeff_def [Fintype E] [DecidableEq E] (f : Finset E → ℝ) (U : Finset E) :
    simplexCoeff f U =
      ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) * (f Finset.univ - f Tᶜ) := rfl

/-- The empty-set Möbius coefficient always vanishes: `simplexCoeff f ∅ = 0`. -/
@[simp, grind =] theorem simplexCoeff_empty [Fintype E] [DecidableEq E] (f : Finset E → ℝ) :
    simplexCoeff f ∅ = 0 := by
  simp [simplexCoeff_def]

private lemma sum_powerset_neg_one_pow_card [DecidableEq E] (s : Finset E) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s' hxs _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ t ∈ s'.powerset.image (insert x), (-1 : ℝ) ^ t.card =
          - ∑ t ∈ s'.powerset, (-1 : ℝ) ^ t.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hxt : x ∉ t := fun h ↦ hxs (Finset.mem_powerset.mp ht h)
          rw [Finset.card_insert_of_notMem hxt, pow_succ, mul_neg_one]
        · intro t₁ ht₁ t₂ ht₂ heq
          have hx₁ : x ∉ t₁ := fun h ↦ hxs (Finset.mem_powerset.mp ht₁ h)
          have hx₂ : x ∉ t₂ := fun h ↦ hxs (Finset.mem_powerset.mp ht₂ h)
          have h1 := congrArg (fun u ↦ Finset.erase u x) heq
          simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using h1
      rw [himg, add_neg_cancel]
      simp [Finset.insert_ne_empty x s']
    · rw [Finset.disjoint_left]
      intro t ht hti
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hti
      exact hxs (Finset.mem_powerset.mp ht (Finset.mem_insert_self x u))

private lemma sum_interval_neg_one_pow [DecidableEq E] {T X : Finset E} (hTX : T ⊆ X) :
    ∑ U ∈ X.powerset with T ⊆ U, (-1 : ℝ) ^ (U.card - T.card) = if T = X then 1 else 0 := by
  have hbij : ∑ U ∈ X.powerset with T ⊆ U, (-1 : ℝ) ^ (U.card - T.card) =
      ∑ D ∈ (X \ T).powerset, (-1 : ℝ) ^ D.card := by
    refine (Finset.sum_bij (fun D _ ↦ T ∪ D) ?_ ?_ ?_ ?_).symm
    · intro D hD
      rw [Finset.mem_powerset, Finset.subset_sdiff] at hD
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hTX hD.1, Finset.subset_union_left⟩
    · intro D₁ hD₁ D₂ hD₂ heq
      rw [Finset.mem_powerset, Finset.subset_sdiff] at hD₁ hD₂
      have h1 := congrArg (fun u ↦ u \ T) heq
      simpa [Finset.union_sdiff_cancel_left hD₁.2.symm,
        Finset.union_sdiff_cancel_left hD₂.2.symm] using h1
    · intro U hU
      rw [Finset.mem_filter, Finset.mem_powerset] at hU
      refine ⟨U \ T, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hU.1 Finset.Subset.rfl), ?_⟩
      exact Finset.union_sdiff_of_subset hU.2
    · intro D hD
      rw [Finset.mem_powerset, Finset.subset_sdiff] at hD
      rw [Finset.card_union_of_disjoint hD.2.symm, Nat.add_sub_cancel_left]
  rw [hbij, sum_powerset_neg_one_pow_card]
  by_cases heq : T = X
  · subst heq; simp
  · have hne : X \ T ≠ ∅ :=
      fun h ↦ heq (Finset.Subset.antisymm hTX (Finset.sdiff_eq_empty_iff_subset.mp h))
    simp [heq, hne]

/-- Boolean zeta-sum identity for `simplexCoeff`: `∑ U ⊆ X, simplexCoeff f U = f univ - f Xᶜ`. -/
theorem sum_simplexCoeff_powerset [Fintype E] [DecidableEq E] (f : Finset E → ℝ) (X : Finset E) :
    ∑ U ∈ X.powerset, simplexCoeff f U = f Finset.univ - f Xᶜ := by
  simp only [simplexCoeff_def]
  have h1 : ∀ U ∈ X.powerset,
      ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) * (f Finset.univ - f Tᶜ) =
      ∑ T ∈ X.powerset, if T ⊆ U then
        (-1 : ℝ) ^ (U.card - T.card) * (f Finset.univ - f Tᶜ) else 0 := by
    intro U hUX
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hTU ↦ ⟨hTU.trans (Finset.mem_powerset.mp hUX), hTU⟩, fun h ↦ h.2⟩)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ T ∈ X.powerset,
      (∑ U ∈ X.powerset, if T ⊆ U then
        (-1 : ℝ) ^ (U.card - T.card) * (f Finset.univ - f Tᶜ) else 0) =
      (f Finset.univ - f Tᶜ) * if T = X then 1 else 0 := by
    intro T hTX
    rw [← Finset.sum_filter, ← sum_interval_neg_one_pow (Finset.mem_powerset.mp hTX),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ mul_comm _ _
  rw [Finset.sum_congr rfl h2]
  simp [Finset.mem_powerset]

/-- **Möbius Hit-Set Expansion**: if `f ∅ = 0`, then
`∑ U : Finset E, simplexCoeff f U * simplexRank U S = f S` for every `S : Finset E`. -/
theorem sum_simplexCoeff_mul_simplexRank [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    (hf0 : f ∅ = 0) (S : Finset E) :
    ∑ U : Finset E, simplexCoeff f U * simplexRank U S = f S := by
  have huniv : ∑ U : Finset E, simplexCoeff f U = f Finset.univ := by
    have h := sum_simplexCoeff_powerset f Finset.univ
    simpa [hf0] using h
  have hdisj : ∑ U ∈ (Sᶜ).powerset, simplexCoeff f U = f Finset.univ - f S := by
    simpa using sum_simplexCoeff_powerset f Sᶜ
  have hfilt : Finset.univ.filter (fun U : Finset E ↦ Disjoint S U) = (Sᶜ).powerset := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.disjoint_left, Finset.subset_iff, Finset.mem_compl]
    exact ⟨fun h x hxU hxS ↦ h hxS hxU, fun h x hxS hxU ↦ h hxU hxS⟩
  have hsplit : ∑ U : Finset E, simplexCoeff f U * simplexRank U S =
      (∑ U : Finset E, simplexCoeff f U) - ∑ U ∈ (Sᶜ).powerset, simplexCoeff f U := by
    conv_rhs =>
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U ↦ Disjoint S U)
        (fun U ↦ simplexCoeff f U), hfilt, add_sub_cancel_left]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U ↦ Disjoint S U)
      (fun U ↦ simplexCoeff f U * simplexRank U S)]
    have h0 : ∑ U ∈ Finset.univ.filter (fun U : Finset E ↦ Disjoint S U),
        simplexCoeff f U * simplexRank U S = 0 :=
      Finset.sum_eq_zero fun U hU ↦ by
        simp [(Finset.mem_filter.mp hU).2]
    have h1 : ∑ U ∈ Finset.univ.filter (fun U : Finset E ↦ ¬ Disjoint S U),
        simplexCoeff f U * simplexRank U S =
        ∑ U ∈ Finset.univ.filter (fun U : Finset E ↦ ¬ Disjoint S U), simplexCoeff f U :=
      Finset.sum_congr rfl fun U hU ↦ by
        simp [(Finset.mem_filter.mp hU).2]
    rw [h0, zero_add, h1]
  rw [hsplit, huniv, hdisj]
  ring

/-- Uniqueness of the normalized hit-set expansion `f S = ∑ U, a U * simplexRank U S` with
`a ∅ = 0`. -/
theorem simplexCoeff_unique [Fintype E] [DecidableEq E] {f a : Finset E → ℝ}
    (ha0 : a ∅ = 0)
    (hfa : ∀ S : Finset E, ∑ U : Finset E, a U * simplexRank U S = f S) :
    a = simplexCoeff f := by
  funext U
  have hpow : ∀ X : Finset E, ∑ V ∈ X.powerset, a V = f Finset.univ - f Xᶜ := by
    intro X
    have huniv : ∑ V : Finset E, a V = f Finset.univ := by
      have h := hfa Finset.univ
      have h0 : ∑ V : Finset E, a V * simplexRank V Finset.univ = ∑ V : Finset E, a V := by
        refine Finset.sum_congr rfl fun V _ ↦ ?_
        by_cases hV : V = ∅
        · subst hV; simp [ha0]
        · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hV
          have hnd : ¬ Disjoint (Finset.univ : Finset E) V :=
            Finset.not_disjoint_iff.mpr ⟨e, Finset.mem_univ e, he⟩
          simp [hnd]
      linarith
    have hXc : f Xᶜ = ∑ V : Finset E, a V * simplexRank V Xᶜ := (hfa Xᶜ).symm
    rw [hXc, ← huniv]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun V ↦ V ⊆ X) a]
    have hfilt1 : Finset.univ.filter (fun V : Finset E ↦ V ⊆ X) = X.powerset := by
      ext V; simp
    have hfilt2 : ∑ V ∈ Finset.univ.filter (fun V : Finset E ↦ ¬ V ⊆ X), a V =
        ∑ V : Finset E, a V * simplexRank V Xᶜ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun V ↦ V ⊆ X)
        (fun V ↦ a V * simplexRank V Xᶜ)]
      have hzero : ∑ V ∈ Finset.univ.filter (fun V : Finset E ↦ V ⊆ X),
          a V * simplexRank V Xᶜ = 0 :=
        Finset.sum_eq_zero fun V hV ↦ by
          have hdisj : Disjoint Xᶜ V := by
            rw [Finset.disjoint_left]
            intro x hx hxV
            exact (Finset.mem_compl.mp hx) ((Finset.mem_filter.mp hV).2 hxV)
          simp [hdisj]
      have hone : ∑ V ∈ Finset.univ.filter (fun V : Finset E ↦ ¬ V ⊆ X),
          a V * simplexRank V Xᶜ =
          ∑ V ∈ Finset.univ.filter (fun V : Finset E ↦ ¬ V ⊆ X), a V :=
        Finset.sum_congr rfl fun V hV ↦ by
          have hnd : ¬ Disjoint Xᶜ V := by
            rw [Finset.disjoint_left]
            intro hsub
            exact (Finset.mem_filter.mp hV).2 fun x hxV ↦ by
              by_contra hxX
              exact hsub (Finset.mem_compl.mpr hxX) hxV
          simp [hnd]
      rw [hzero, zero_add, hone]
    rw [hfilt1, hfilt2]
    ring
  rw [simplexCoeff_def]
  have hrewrite :
      ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) * (f Finset.univ - f Tᶜ) =
      ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) * ∑ V ∈ T.powerset, a V :=
    Finset.sum_congr rfl fun T _ ↦ by rw [hpow T]
  rw [hrewrite]
  have h1 : ∀ T ∈ U.powerset,
      (-1 : ℝ) ^ (U.card - T.card) * ∑ V ∈ T.powerset, a V =
      ∑ V ∈ U.powerset, if V ⊆ T then (-1 : ℝ) ^ (U.card - T.card) * a V else 0 := by
    intro T hTU
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext V
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hVT ↦ ⟨hVT.trans (Finset.mem_powerset.mp hTU), hVT⟩, fun h ↦ h.2⟩)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ V ∈ U.powerset,
      (∑ T ∈ U.powerset, if V ⊆ T then (-1 : ℝ) ^ (U.card - T.card) * a V else 0) =
      a V * if V = U then 1 else 0 := by
    intro V hVU
    rw [← Finset.sum_filter]
    have hpow_sum :
        (∑ T ∈ U.powerset with V ⊆ T, (-1 : ℝ) ^ (U.card - T.card) * a V) =
        a V * ∑ T ∈ U.powerset with V ⊆ T, (-1 : ℝ) ^ (U.card - T.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ mul_comm _ _
    have hcard_swap :
        ∑ T ∈ U.powerset with V ⊆ T, (-1 : ℝ) ^ (U.card - T.card) =
        if V = U then 1 else 0 := by
      have hbij :
          ∑ T ∈ U.powerset with V ⊆ T, (-1 : ℝ) ^ (U.card - T.card) =
          ∑ D ∈ (U \ V).powerset, (-1 : ℝ) ^ D.card := by
        refine (Finset.sum_bij (fun D _ ↦ U \ D) ?_ ?_ ?_ ?_).symm
        · intro D hD
          rw [Finset.mem_powerset, Finset.subset_sdiff] at hD
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.sdiff_subset, Finset.subset_sdiff.mpr
            ⟨Finset.mem_powerset.mp hVU, hD.2.symm⟩⟩
        · intro D₁ hD₁ D₂ hD₂ heq
          rw [Finset.mem_powerset] at hD₁ hD₂
          have h1 := congrArg (fun s ↦ U \ s) heq
          simpa [Finset.sdiff_sdiff_eq_self (hD₁.trans Finset.sdiff_subset),
            Finset.sdiff_sdiff_eq_self (hD₂.trans Finset.sdiff_subset)] using h1
        · intro T hT
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          refine ⟨U \ T, Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff Finset.Subset.rfl hT.2), ?_⟩
          exact Finset.sdiff_sdiff_eq_self hT.1
        · intro D hD
          rw [Finset.mem_powerset] at hD
          have hDU : D ⊆ U := hD.trans Finset.sdiff_subset
          rw [Finset.card_sdiff_of_subset hDU,
            Nat.sub_sub_self (Finset.card_le_card hDU)]
      rw [hbij, sum_powerset_neg_one_pow_card]
      by_cases heq : V = U
      · subst heq; simp
      · have hne : U \ V ≠ ∅ :=
          fun h ↦ heq (Finset.Subset.antisymm (Finset.mem_powerset.mp hVU)
            (Finset.sdiff_eq_empty_iff_subset.mp h))
        simp [heq, hne]
    rw [hpow_sum, hcard_swap]
  rw [Finset.sum_congr rfl h2]
  simp [Finset.mem_powerset]

/-- **Signed Simplex Minkowski Decomposition (Arbitrary Coefficients)**: whenever
`f : Finset E → ℝ` is `IsPolymatroidFn` on `[Fintype E]` and
`f S = ∑ U : Finset E, a U * simplexRank U S`, splitting `a = a⁺ - a⁻` yields
`polymatroid f + ∑ U, max (-a U) 0 • unitSimplex U = ∑ U, max (a U) 0 • unitSimplex U`. -/
theorem polymatroid_add_negSimplexSum_eq_posSimplexSum_of_eq [Fintype E] [DecidableEq E]
    {f a : Finset E → ℝ} (hf : IsPolymatroidFn f)
    (hfa : ∀ S : Finset E, f S = ∑ U : Finset E, a U * simplexRank U S) :
    polymatroid f + ∑ U : Finset E, max (-a U) 0 • unitSimplex U =
      ∑ U : Finset E, max (a U) 0 • unitSimplex U := by
  let aPos : Finset E → ℝ := fun U ↦ max (a U) 0
  let aNeg : Finset E → ℝ := fun U ↦ max (-a U) 0
  have haPos_nonneg : ∀ U ∈ (Finset.univ : Finset (Finset E)), 0 ≤ aPos U :=
    fun U _ ↦ le_max_right _ _
  have haNeg_nonneg : ∀ U ∈ (Finset.univ : Finset (Finset E)), 0 ≤ aNeg U :=
    fun U _ ↦ le_max_right _ _
  have hpoly_simp : ∀ U ∈ (Finset.univ : Finset (Finset E)),
      IsPolymatroidFn (simplexRank U) :=
    fun U _ ↦ isPolymatroidFn_simplexRank U
  have hunit : ∀ U : Finset E, unitSimplex U = polymatroid (simplexRank U) :=
    unitSimplex_eq_polymatroid
  have hsumNeg : ∑ U : Finset E, aNeg U • unitSimplex U =
      polymatroid (fun S ↦ ∑ U : Finset E, aNeg U * simplexRank U S) := by
    simp_rw [hunit]
    exact finsetSum_smul_polymatroid Finset.univ haNeg_nonneg hpoly_simp
  have hsumPos : ∑ U : Finset E, aPos U • unitSimplex U =
      polymatroid (fun S ↦ ∑ U : Finset E, aPos U * simplexRank U S) := by
    simp_rw [hunit]
    exact finsetSum_smul_polymatroid Finset.univ haPos_nonneg hpoly_simp
  have hfnNeg : IsPolymatroidFn (fun S ↦ ∑ U : Finset E, aNeg U * simplexRank U S) := by
    rw [isPolymatroidFn_iff]
    refine ⟨by simp, fun S T hST ↦ Finset.sum_le_sum fun U _ ↦
      mul_le_mul_of_nonneg_left ((isPolymatroidFn_simplexRank U).monotone hST)
        (haNeg_nonneg U (Finset.mem_univ U)), ?_⟩
    rw [TauCeti.isSubmodular_def]
    intro S T
    change (∑ U : Finset E, aNeg U * simplexRank U (S ∪ T)) +
        (∑ U : Finset E, aNeg U * simplexRank U (S ∩ T)) ≤
      (∑ U : Finset E, aNeg U * simplexRank U S) + (∑ U : Finset E, aNeg U * simplexRank U T)
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun U _ ↦ by
      have hsub := mul_le_mul_of_nonneg_left
        ((isPolymatroidFn_simplexRank U).submodular.apply S T)
        (haNeg_nonneg U (Finset.mem_univ U))
      linarith
  have heq_fn : (fun S ↦ f S + ∑ U : Finset E, aNeg U * simplexRank U S) =
      (fun S ↦ ∑ U : Finset E, aPos U * simplexRank U S) := by
    ext S
    rw [hfa S, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    dsimp only [aPos, aNeg]
    rw [← add_mul]
    congr 1
    rcases le_total 0 (a U) with h0 | h0
    · simp [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]
    · simp [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]
  change polymatroid f + ∑ U : Finset E, aNeg U • unitSimplex U =
    ∑ U : Finset E, aPos U • unitSimplex U
  rw [hsumNeg, hsumPos, polymatroid_add hf hfnNeg, heq_fn]

/-- **Möbius / Simplex Minkowski Decomposition (ABD Proposition 4.3 for `ℝ`-matroids)**:
for any `IsPolymatroidFn f` on `[Fintype E]`, letting `a := simplexCoeff f`,
`polymatroid f + ∑ U, max (-a U) 0 • unitSimplex U = ∑ U, max (a U) 0 • unitSimplex U`. -/
theorem polymatroid_add_negSimplexSum_eq_posSimplexSum [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : IsPolymatroidFn f) :
    polymatroid f + ∑ U : Finset E, max (-simplexCoeff f U) 0 • unitSimplex U =
      ∑ U : Finset E, max (simplexCoeff f U) 0 • unitSimplex U :=
  polymatroid_add_negSimplexSum_eq_posSimplexSum_of_eq hf fun S ↦
    (sum_simplexCoeff_mul_simplexRank hf.map_empty S).symm

/-- **Chamber-wise Simplex Minkowski Decomposition for `ℝ`-Multimatroids**: for any
`ℝ`-multimatroid `rk` and colored set `T : ColoredFinset π`, pushing forward the Möbius
decomposition of `restrictRank rk T` along `zeroExtendLM T.1` decomposes `indepPolytope rk T`
into a signed Minkowski sum of ambient unit simplices. -/
theorem indepPolytope_add_negSimplexSum_eq_posSimplexSum {ι : Type*} [DecidableEq E] {π : E → ι}
    {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk) (T : ColoredFinset π) :
    indepPolytope rk T +
        ∑ A : Finset ↥T.1,
          max (-simplexCoeff (restrictRank rk T) A) 0 • unitSimplex (A.map (.subtype _)) =
      ∑ A : Finset ↥T.1,
        max (simplexCoeff (restrictRank rk T) A) 0 • unitSimplex (A.map (.subtype _)) := by
  have himg_simplex : ∀ A : Finset ↥T.1,
      (zeroExtendLM T.1) '' unitSimplex A = unitSimplex (A.map (.subtype _)) := by
    intro A
    rw [unitSimplex_def, unitSimplex_def, LinearMap.image_convexHull]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨w, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · exact Or.inl (map_zero _)
      · right
        refine ⟨u.1, ⟨u, hu, rfl⟩, ?_⟩
        ext e
        by_cases he : e = u.1
        · subst he; simp [u.2]
        · by_cases heT : e ∈ T.1
          · have hne : (⟨e, heT⟩ : ↥T.1) ≠ u := fun h ↦ he (congrArg Subtype.val h)
            simp [heT, he, hne]
          · simp [heT, he]
    · rintro (rfl | ⟨e, ⟨u, hu, rfl⟩, rfl⟩)
      · exact ⟨0, Or.inl rfl, map_zero _⟩
      · refine ⟨Pi.single u 1, Or.inr ⟨u, hu, rfl⟩, ?_⟩
        ext e'
        by_cases he : e' = u.1
        · subst he; simp [u.2]
        · by_cases heT : e' ∈ T.1
          · have hne : (⟨e', heT⟩ : ↥T.1) ≠ u := fun h ↦ he (congrArg Subtype.val h)
            simp [heT, he, hne]
          · simp [heT, he]
  have himg_sum : ∀ (c : Finset ↥T.1 → ℝ),
      ∑ A : Finset ↥T.1, c A • unitSimplex (A.map (.subtype _)) =
      (zeroExtendLM T.1) '' ∑ A : Finset ↥T.1, c A • unitSimplex A := by
    intro c
    have himg_ind : ∀ I : Finset (Finset ↥T.1),
        ∑ A ∈ I, c A • unitSimplex (A.map (.subtype _)) =
        (zeroExtendLM T.1) '' ∑ A ∈ I, c A • unitSimplex A := fun I ↦ by
      induction I using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        ext v
        simp only [Set.mem_zero, Set.mem_image]
        exact ⟨fun h ↦ ⟨0, rfl, h ▸ map_zero _⟩, by rintro ⟨_, rfl, rfl⟩; exact map_zero _⟩
      | @insert A I' hAI ih =>
        rw [Finset.sum_insert hAI, Finset.sum_insert hAI, ih, ← himg_simplex A]
        ext v
        simp only [Set.mem_add, Set.mem_smul_set, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
          have hlin : (zeroExtendLM T.1) (c A • y + z) =
              c A • (zeroExtendLM T.1) y + (zeroExtendLM T.1) z := by
            rw [map_add, map_smul]
          exact ⟨c A • y + z, Set.add_mem_add (Set.smul_mem_smul_set hy) hz, hlin⟩
        · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, z, hz, rfl⟩, rfl⟩
          have hlin : c A • (zeroExtendLM T.1) y + (zeroExtendLM T.1) z =
              (zeroExtendLM T.1) (c A • y + z) := by
            rw [map_add, map_smul]
          exact ⟨c A • zeroExtendLM T.1 y,
            ⟨zeroExtendLM T.1 y, ⟨y, hy, rfl⟩, rfl⟩,
            zeroExtendLM T.1 z, ⟨z, hz, rfl⟩, hlin⟩
    exact himg_ind Finset.univ
  have hpoly := polymatroid_add_negSimplexSum_eq_posSimplexSum (hrk.isPolymatroidFn_restrict T)
  have hpush := congrArg (fun S ↦ (zeroExtendLM T.1) '' S) hpoly
  have himg_add : ∀ A B : Set (↥T.1 → ℝ),
      (zeroExtendLM T.1) '' (A + B) = (zeroExtendLM T.1) '' A + (zeroExtendLM T.1) '' B := by
    intro A B
    ext v
    simp only [Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, rfl⟩
      exact ⟨zeroExtendLM T.1 y₁, ⟨y₁, hy₁, rfl⟩, zeroExtendLM T.1 y₂, ⟨y₂, hy₂, rfl⟩,
        (map_add _ _ _).symm⟩
    · rintro ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
      exact ⟨y₁ + y₂, Set.add_mem_add hy₁ hy₂, map_add _ _ _⟩
  rw [himg_add, ← indepPolytope_eq_image_polymatroid, ← himg_sum, ← himg_sum] at hpush
  exact hpush

end SimplexDecomposition

/-! ### Geometric and Möbius-decomposition witnesses -/

section Witnesses

/-- Non-vacuity and separation witness for `indepPolytope` and `indepComplex` on `crossingRank`:
`e_{(true, 0)} + e_{(true, 1)}` lies in `indepComplex`, whereas `e_{(true, 0)} + e_{(false, 1)}`
lies outside `indepComplex` because the crossing pair has rank `1`. -/
private theorem crossingRank_indepComplex_witness :
    ((Pi.single (true, (0 : Fin 2)) (1 : ℝ) + Pi.single (true, (1 : Fin 2)) (1 : ℝ)) ∈
        indepComplex (fun S ↦ (crossingRank S : ℝ))) ∧
      ((Pi.single (true, (0 : Fin 2)) (1 : ℝ) + Pi.single (false, (1 : Fin 2)) (1 : ℝ)) ∉
        indepComplex (fun S ↦ (crossingRank S : ℝ))) := by
  have hcol_same : IsColored (Prod.snd : Bool × Fin 2 → Fin 2) {(true, 0), (true, 1)} := by
    simp only [isColored_iff_forall, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl) b (rfl | rfl) hab <;> simp_all
  refine ⟨?_, ?_⟩
  · refine mem_indepComplex_iff.mpr ⟨⟨{(true, 0), (true, 1)}, hcol_same⟩, ?_⟩
    rw [mem_indepPolytope_iff]
    refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun A hA ↦ ?_⟩
    · rcases e with ⟨b, i⟩
      cases b <;> fin_cases i <;> norm_num [Pi.single_apply]
    · rcases e with ⟨b, i⟩
      cases b <;> fin_cases i <;> simp_all
    · have hA_cases : A = ∅ ∨ A = {(true, 0)} ∨ A = {(true, 1)} ∨ A = {(true, 0), (true, 1)} := by
        have hsub : A ⊆ ({(true, 0), (true, 1)} : Finset (Bool × Fin 2)) := hA
        have h0 : (true, (0 : Fin 2)) ∈ A ∨ (true, (0 : Fin 2)) ∉ A := em _
        have h1 : (true, (1 : Fin 2)) ∈ A ∨ (true, (1 : Fin 2)) ∉ A := em _
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · right; right; right
          ext x
          exact ⟨fun hx ↦ hsub hx, fun hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact h0
            · rw [Finset.mem_singleton.mp hx']; exact h1⟩
        · right; left
          ext x
          exact ⟨fun hx ↦ by
            have := hsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact Finset.mem_singleton_self _; exact absurd hx h1],
            fun hx ↦ by rw [Finset.mem_singleton.mp hx]; exact h0⟩
        · right; right; left
          ext x
          exact ⟨fun hx ↦ by
            have := hsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact absurd hx h0; exact Finset.mem_singleton_self _],
            fun hx ↦ by rw [Finset.mem_singleton.mp hx]; exact h1⟩
        · left
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
      rcases hA_cases with rfl | rfl | rfl | rfl
      · simp
      · simp [crossingRank_apply, Pi.single_apply]
      · simp [crossingRank_apply, Pi.single_apply]
      · have hne : (true, (0 : Fin 2)) ≠ (true, (1 : Fin 2)) := by decide
        have hcard2 : (({(true, 0), (true, 1)} : Finset (Bool × Fin 2)).image
            (fun p : Bool × Fin 2 ↦ if p.2 = 0 then p.1 else !p.1)).card = 2 := by decide
        rw [Finset.sum_pair hne, crossingRank_apply, hcard2]
        simp
        norm_num
  · intro hx
    rw [mem_indepComplex_iff] at hx
    obtain ⟨S, hxS⟩ := hx
    rw [mem_indepPolytope_iff] at hxS
    have hmem0 : (true, (0 : Fin 2)) ∈ S.1 := by
      by_contra hnot
      have h0 := hxS.2.1 (true, 0) hnot
      simp at h0
    have hmem1 : (false, (1 : Fin 2)) ∈ S.1 := by
      by_contra hnot
      have h0 := hxS.2.1 (false, 1) hnot
      simp at h0
    have hsub : ({(true, 0), (false, 1)} : Finset (Bool × Fin 2)) ⊆ S.1 :=
      Finset.insert_subset_iff.mpr ⟨hmem0, Finset.singleton_subset_iff.mpr hmem1⟩
    have hle := hxS.2.2 {(true, 0), (false, 1)} hsub
    have hcol : IsColored (Prod.snd : Bool × Fin 2 → Fin 2) {(true, 0), (false, 1)} :=
      S.isColored.subset hsub
    have hrank : crossingRank ⟨{(true, 0), (false, 1)}, hcol⟩ = 1 := by
      rw [crossingRank_pair]; simp
    have hsum : ∑ e ∈ ({(true, (0 : Fin 2)), (false, (1 : Fin 2))} : Finset (Bool × Fin 2)),
        ((Pi.single (true, (0 : Fin 2)) (1 : ℝ) : Bool × Fin 2 → ℝ) +
          (Pi.single (false, (1 : Fin 2)) (1 : ℝ) : Bool × Fin 2 → ℝ)) e = 2 := by
      have hne : (true, (0 : Fin 2)) ≠ (false, (1 : Fin 2)) := by decide
      rw [Finset.sum_pair hne]
      simp
      norm_num
    rw [hsum] at hle
    have hrankR : (crossingRank ⟨{(true, 0), (false, 1)}, hcol⟩ : ℝ) = 1 := by
      exact_mod_cast hrank
    linarith

/-- Non-convexity witness for `indepComplex`: on `cubicalFiveFourSix`, both `5 • e_{(true, 0)}`
and `5 • e_{(false, 0)}` belong to `indepComplex cubicalFiveFourSix`, whereas their midpoint
`((5 / 2) • e_{(true, 0)} + (5 / 2) • e_{(false, 0)})` does not. -/
theorem not_convex_indepComplex_cubicalFiveFourSix :
    ¬ Convex ℝ (indepComplex cubicalFiveFourSix) := by
  intro hconv
  have hmem_true : (5 : ℝ) • Pi.single (true, (0 : Fin 2)) (1 : ℝ) ∈
      indepComplex cubicalFiveFourSix := by
    refine mem_indepComplex_iff.mpr ⟨ColoredFinset.singleton Prod.snd (true, 0), ?_⟩
    rw [mem_indepPolytope_iff]
    refine ⟨fun e ↦ by by_cases he : e = (true, 0) <;> simp [he],
      fun e he ↦ by
        simp only [ColoredFinset.coe_singleton, Finset.mem_singleton] at he
        simp [he],
      fun A hA ↦ ?_⟩
    rw [ColoredFinset.coe_singleton, Finset.subset_singleton_iff] at hA
    rcases hA with rfl | rfl <;> simp [cubicalFiveFourSix_apply]
  have hmem_false : (5 : ℝ) • Pi.single (false, (0 : Fin 2)) (1 : ℝ) ∈
      indepComplex cubicalFiveFourSix := by
    refine mem_indepComplex_iff.mpr ⟨ColoredFinset.singleton Prod.snd (false, 0), ?_⟩
    rw [mem_indepPolytope_iff]
    refine ⟨fun e ↦ by by_cases he : e = (false, 0) <;> simp [he],
      fun e he ↦ by
        simp only [ColoredFinset.coe_singleton, Finset.mem_singleton] at he
        simp [he],
      fun A hA ↦ ?_⟩
    rw [ColoredFinset.coe_singleton, Finset.subset_singleton_iff] at hA
    rcases hA with rfl | rfl <;> simp [cubicalFiveFourSix_apply]
  have hmid := hconv hmem_true hmem_false
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_indepComplex_iff] at hmid
  obtain ⟨S, hS⟩ := hmid
  rw [mem_indepPolytope_iff] at hS
  have ht : (true, (0 : Fin 2)) ∈ S.1 := by
    by_contra hnot
    have hz := hS.2.1 (true, 0) hnot
    simp at hz
  have hf : (false, (0 : Fin 2)) ∈ S.1 := by
    by_contra hnot
    have hz := hS.2.1 (false, 0) hnot
    simp at hz
  have heq := S.isColored ht hf rfl
  simp at heq

/-- Explicit Möbius coefficient witness on `Fin 2`: for the `(5, 4, 6)` polymatroid rank function
`f(∅) = 0, f({0}) = 5, f({1}) = 4, f({0, 1}) = 6`, the Möbius coefficients are
`simplexCoeff f {0} = 2`, `simplexCoeff f {1} = 1`, and `simplexCoeff f {0, 1} = 3`,
giving the positive Minkowski sum `polymatroid f = 2 Δ_{0} + 1 Δ_{1} + 3 Δ_{0, 1}`. -/
private theorem fiveFourSix_simplexCoeff_witness :
    let f : Finset (Fin 2) → ℝ := fun S ↦
      if S = ∅ then 0 else if S = {0} then 5 else if S = {1} then 4 else 6
    IsPolymatroidFn f ∧
      simplexCoeff f {0} = 2 ∧ simplexCoeff f {1} = 1 ∧ simplexCoeff f {0, 1} = 3 ∧
      polymatroid f =
        (2 : ℝ) • unitSimplex {0} + (1 : ℝ) • unitSimplex {1} + (3 : ℝ) • unitSimplex {0, 1} := by
  intro f
  have h01e : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h01_0 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have h01_1 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  have hf01 : f {0, 1} = 6 := by simp [f, h01e, h01_0, h01_1]
  have hf0 : f {0} = 5 := by simp [f]
  have hf1 : f {1} = 4 := by simp [f]
  have hf_empty : f ∅ = 0 := by simp [f]
  have hcases : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := fun S ↦ by
    have h0 : (0 : Fin 2) ∈ S ∨ (0 : Fin 2) ∉ S := em _
    have h1 : (1 : Fin 2) ∈ S ∨ (1 : Fin 2) ∉ S := em _
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
  have hf : IsPolymatroidFn f := by
    rw [isPolymatroidFn_iff]
    refine ⟨hf_empty, fun S T hST ↦ ?_, ?_⟩
    · rcases hcases S with rfl | rfl | rfl | rfl <;>
        rcases hcases T with rfl | rfl | rfl | rfl
      all_goals
        first
        | (exfalso; revert hST; decide)
        | (simp only [hf_empty, hf0, hf1, hf01]; norm_num)
    · rw [TauCeti.isSubmodular_def]
      intro S T
      change f (S ∪ T) + f (S ∩ T) ≤ f S + f T
      have hu01 : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := by decide
      have hu10 : ({1} : Finset (Fin 2)) ∪ {0} = {0, 1} := by decide
      have hi01 : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
      have hi10 : ({1} : Finset (Fin 2)) ∩ {0} = ∅ := by decide
      have hu001 : ({0} : Finset (Fin 2)) ∪ {0, 1} = {0, 1} := by decide
      have hu010 : ({0, 1} : Finset (Fin 2)) ∪ {0} = {0, 1} := by decide
      have hi001 : ({0} : Finset (Fin 2)) ∩ {0, 1} = {0} := by decide
      have hi010 : ({0, 1} : Finset (Fin 2)) ∩ {0} = {0} := by decide
      have hu101 : ({1} : Finset (Fin 2)) ∪ {0, 1} = {0, 1} := by decide
      have hu011 : ({0, 1} : Finset (Fin 2)) ∪ {1} = {0, 1} := by decide
      have hi101 : ({1} : Finset (Fin 2)) ∩ {0, 1} = {1} := by decide
      have hi011 : ({0, 1} : Finset (Fin 2)) ∩ {1} = {1} := by decide
      rcases hcases S with rfl | rfl | rfl | rfl <;>
        rcases hcases T with rfl | rfl | rfl | rfl <;>
        simp only [Finset.empty_union, Finset.union_empty, Finset.empty_inter,
          Finset.inter_empty, Finset.union_self, Finset.inter_self,
          hu01, hu10, hi01, hi10, hu001, hu010, hi001, hi010, hu101, hu011, hi101, hi011,
          hf_empty, hf0, hf1, hf01] <;>
        norm_num
  have hc0 : simplexCoeff f {0} = 2 := by
    rw [simplexCoeff_def]
    have hpow : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hc_empty : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
    have hc_zero : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    rw [hpow, Finset.sum_pair (by decide), huniv, hc_empty, hc_zero, hf01, hf1]
    norm_num
  have hc1 : simplexCoeff f {1} = 1 := by
    rw [simplexCoeff_def]
    have hpow : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hc_empty : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
    have hc_one : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    rw [hpow, Finset.sum_pair (by decide), huniv, hc_empty, hc_one, hf01, hf0]
    norm_num
  have hc01 : simplexCoeff f {0, 1} = 3 := by
    rw [simplexCoeff_def]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv]
    have hsum :
        ∑ T ∈ ({0, 1} : Finset (Fin 2)).powerset,
          (-1 : ℝ) ^ (({0, 1} : Finset (Fin 2)).card - T.card) * (f {0, 1} - f Tᶜ) =
        ((-1 : ℝ) ^ 2 * (f {0, 1} - f {0, 1}) + (-1 : ℝ) ^ 1 * (f {0, 1} - f {1})) +
          ((-1 : ℝ) ^ 1 * (f {0, 1} - f {0}) + (-1 : ℝ) ^ 0 * (f {0, 1} - f ∅)) := by
      have hpow : ({0, 1} : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
      rw [hpow]
      have hne1 : (∅ : Finset (Fin 2)) ∉ ({({0}), ({1}), ({0, 1})} : Finset (Finset (Fin 2))) := by
        decide
      have hne2 : ({0} : Finset (Fin 2)) ∉ ({({1}), ({0, 1})} : Finset (Finset (Fin 2))) := by
        decide
      have hne3 : ({1} : Finset (Fin 2)) ≠ ({0, 1} : Finset (Fin 2)) := by decide
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
      have hc0' : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
      have hc1' : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
      have hc2' : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
      have hc3' : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
      rw [hc0', hc1', hc2', hc3']
      simp only [Finset.card_empty, Finset.card_singleton]
      have hc01' : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
      rw [hc01']
      ring
    rw [hsum, hf01, hf1, hf0, hf_empty]
    norm_num
  refine ⟨hf, hc0, hc1, hc01, ?_⟩
  have hdecomp := polymatroid_add_negSimplexSum_eq_posSimplexSum hf
  have huniv_fin2 : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [huniv_fin2] at hdecomp
  have hne1 : (∅ : Finset (Fin 2)) ∉ ({({0}), ({1}), ({0, 1})} : Finset (Finset (Fin 2))) := by
    decide
  have hne2 : ({0} : Finset (Fin 2)) ∉ ({({1}), ({0, 1})} : Finset (Finset (Fin 2))) := by decide
  have hne3 : ({1} : Finset (Fin 2)) ≠ ({0, 1} : Finset (Fin 2)) := by decide
  have hzero_smul : ∀ U : Finset (Fin 2), (0 : ℝ) • unitSimplex U = 0 := fun U ↦ by
    ext v
    rw [Set.mem_smul_set]
    change (∃ y ∈ unitSimplex U, (0 : ℝ) • y = v) ↔ v = 0
    exact ⟨fun ⟨_, _, hy⟩ ↦ by simpa using hy.symm,
      fun h ↦ ⟨0, zero_mem_unitSimplex U, by simp [h]⟩⟩
  simp only [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3,
    simplexCoeff_empty, neg_zero, max_self, hc0, hc1, hc01] at hdecomp
  have hn2 : max (-(2 : ℝ)) 0 = 0 := by norm_num
  have hn1 : max (-(1 : ℝ)) 0 = 0 := by norm_num
  have hn3 : max (-(3 : ℝ)) 0 = 0 := by norm_num
  have hp2 : max (2 : ℝ) 0 = 2 := by norm_num
  have hp1 : max (1 : ℝ) 0 = 1 := by norm_num
  have hp3 : max (3 : ℝ) 0 = 3 := by norm_num
  rw [hn2, hn1, hn3, hp2, hp1, hp3, hzero_smul, hzero_smul, hzero_smul, hzero_smul,
    add_zero, add_zero, add_zero, add_zero, zero_add] at hdecomp
  simpa only [add_assoc] using hdecomp

end Witnesses

end PaperLib.Multimatroid

end

