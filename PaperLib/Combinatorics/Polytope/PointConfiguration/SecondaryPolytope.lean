module

public import PaperLib.Combinatorics.Polytope.PointConfiguration.Circuit
public import PaperLib.Combinatorics.Polytope.PointConfiguration.Regular

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# GKZ Vectors and the Secondary Polytope

Gel'fand–Kapranov–Zelevinsky (GKZ) volume vectors, the secondary polytope $\Sigma(A)$, strict
linear minimization on regular triangulations (De Loera–Rambau–Santos Lemma 5.1.7), and the
characterization of extreme points of $\Sigma(A)$ as GKZ vectors of regular triangulations
(Theorem 5.1.9). Re-exports all lifting, folding-form, regular-triangulation, and local
wall-folding declarations from `PaperLib.Combinatorics.Polytope.PointConfiguration.Regular`.

## Main definitions

- `PaperLib.PointConfiguration.gkzVector`: the GKZ volume vector of a triangulation or simplex
  family.
- `PaperLib.PointConfiguration.secondaryPolytope`: the secondary polytope $\Sigma(A)$.

## Main results

- `PaperLib.PointConfiguration.gkzVector_nonneg`,
  `PaperLib.PointConfiguration.convex_secondaryPolytope`,
  `PaperLib.PointConfiguration.isCompact_secondaryPolytope`,
  `PaperLib.PointConfiguration.gkzVector_mem_secondaryPolytope`: basic convexity and compactness
  properties of $\Sigma(A)$.
- `PaperLib.PointConfiguration.sum_mul_gkzVector_lt_of_isRegularTriangulationWith`: strict linear
  minimization of $\langle \omega, \mathrm{gkz}(T)\rangle$ at a regular triangulation
  (DRS Lemma 5.1.7).
- `PaperLib.PointConfiguration.gkzVector_injOn_isRegularTriangulation`: injectivity of the GKZ
  vector on regular triangulations.
- `gkzVector_mem_extremePoints_secondaryPolytope_of_isRegularTriangulation` (in
  `PaperLib.PointConfiguration`): the GKZ vector of every regular triangulation is an extreme point
  of $\Sigma(A)$.
- `PaperLib.PointConfiguration.IsFullDim.exists_isFullSimplex`,
  `PaperLib.PointConfiguration.IsFullDim.exists_isRegularTriangulationWith`: existence of a
  full-dimensional simplex and of a regular triangulation induced by any circuit-generic height
  vector in a full-dimensional finite point configuration.
- `mem_extremePoints_secondaryPolytope_iff_exists_isRegularTriangulation` (in
  `PaperLib.PointConfiguration`): bijection between extreme points of $\Sigma(A)$ and regular
  triangulations (DRS Theorem 5.1.9).

## References

- J. A. De Loera, J. Rambau, and F. Santos, *Triangulations: Structures for Algorithms and
  Applications*, Springer, 2010.
- I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, DOI 10.1007/978-0-8176-4771-1.
- L. J. Billera, P. Filliman, and B. Sturmfels, *Constructions and complexity of secondary
  polytopes*, Adv. Math. 83 (1990), 155–179, DOI 10.1016/0001-8708(90)90077-z.
- H. Edelsbrunner and N. R. Shah, *Incremental topological flipping works for regular
  triangulations*, Algorithmica 15 (1996), 223–241, DOI 10.1007/bf01975867.
-/

public section

open scoped Matrix Pointwise
open Function MeasureTheory Set

namespace PaperLib.PointConfiguration

/-! ### 1. GKZ Vector & Secondary Polytope -/

section SecondaryPolytope
variable {J ι : Type*} [DecidableEq J] [Fintype ι]

/-- **Gel'fand–Kapranov–Zelevinsky (GKZ) Vector** of a family of simplices `T`: the `j`-th
coordinate sums `normalizedSimplexVolume A s` over all `s ∈ T` containing `j`. -/
noncomputable def gkzVector (A : J → (ι → ℝ)) (T : Finset (Finset J)) : J → ℝ :=
  fun j ↦ ∑ s ∈ T with j ∈ s, normalizedSimplexVolume A s

/-- Definitional unfolding of `PaperLib.PointConfiguration.gkzVector`. -/
theorem gkzVector_def (A : J → (ι → ℝ)) (T : Finset (Finset J)) :
    gkzVector A T = fun j ↦ ∑ s ∈ T with j ∈ s, normalizedSimplexVolume A s := by rfl

@[simp, grind =]
lemma gkzVector_apply (A : J → (ι → ℝ)) (T : Finset (Finset J)) (j : J) :
    gkzVector A T j = ∑ s ∈ T with j ∈ s, normalizedSimplexVolume A s := by rfl

/-- Nonnegativity of every coordinate of `gkzVector A T`. -/
theorem gkzVector_nonneg (A : J → (ι → ℝ)) (T : Finset (Finset J)) (j : J) :
    0 ≤ gkzVector A T j := Finset.sum_nonneg fun s _ ↦ normalizedSimplexVolume_nonneg A s

/-- **Secondary Polytope** $\Sigma(A) \subseteq \mathbb{R}^J$: convex hull of the GKZ vectors of
all triangulations of `A`. -/
def secondaryPolytope (A : J → (ι → ℝ)) : Set (J → ℝ) :=
  convexHull ℝ {v | ∃ T : Finset (Finset J), IsTriangulation A T ∧ gkzVector A T = v}

/-- Definitional unfolding of `PaperLib.PointConfiguration.secondaryPolytope`. -/
theorem secondaryPolytope_def (A : J → (ι → ℝ)) :
    secondaryPolytope A =
      convexHull ℝ {v | ∃ T : Finset (Finset J), IsTriangulation A T ∧ gkzVector A T = v} := by
  rfl

/-- `secondaryPolytope A` is convex. -/
theorem convex_secondaryPolytope (A : J → (ι → ℝ)) : Convex ℝ (secondaryPolytope A) :=
  convex_convexHull ℝ _

/-- `secondaryPolytope A` is compact when `J` is finite. -/
theorem isCompact_secondaryPolytope [Finite J] (A : J → (ι → ℝ)) :
    IsCompact (secondaryPolytope A) := by
  refine ((Set.finite_range (gkzVector A)).subset ?_).isCompact_convexHull ℝ
  rintro _ ⟨T, _, rfl⟩; exact ⟨T, rfl⟩

/-- The GKZ vector of every triangulation of `A` belongs to `secondaryPolytope A`. -/
theorem gkzVector_mem_secondaryPolytope {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    (hT : IsTriangulation A T) : gkzVector A T ∈ secondaryPolytope A :=
  subset_convexHull ℝ _ ⟨T, hT, rfl⟩

/-! ### 2. Integration over the Standard Simplex & Strict GKZ Minimization (DRS Lemma 5.1.7) -/

private lemma setIntegral_biUnion_finset₀ {κ X : Type*} [MeasurableSpace X] (U : Finset κ)
    {S : κ → Set X} {μ : Measure X} {f : X → ℝ}
    (hdisj : Set.Pairwise (U : Set κ) (AEDisjoint μ on S))
    (hmeas : ∀ k ∈ U, NullMeasurableSet (S k) μ) (hint : ∀ k ∈ U, IntegrableOn f (S k) μ) :
    ∫ x in ⋃ k ∈ U, S k, f x ∂μ = ∑ k ∈ U, ∫ x in S k, f x ∂μ := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U haU ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hdisj
    rw [Finset.set_biUnion_insert, Finset.sum_insert haU,
      setIntegral_union₀ _ _ (hint a (Finset.mem_insert_self a U))
        (integrableOn_finset_iUnion.mpr fun k hk ↦ hint k (Finset.mem_insert_of_mem hk)),
      ih hdisj.1 (fun k hk ↦ hmeas k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ hint k (Finset.mem_insert_of_mem hk))]
    · change μ (S a ∩ ⋃ k ∈ U, S k) = 0; rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff U.countable_toSet).mpr fun k hk ↦
        (hdisj.2 k hk (ne_of_mem_of_not_mem hk haU).symm).1
    · exact NullMeasurableSet.biUnion U.countable_toSet fun k hk ↦
        hmeas k (Finset.mem_insert_of_mem hk)

omit [DecidableEq J] in
private def stdSimplex : Set (ι → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

omit [DecidableEq J] in
private lemma isCompact_stdSimplex : IsCompact (stdSimplex (ι := ι)) := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_
    (fun y ⟨hy0, hysum⟩ ↦ ⟨hy0, fun i ↦
      (Finset.single_le_sum (fun j _ ↦ hy0 j) (Finset.mem_univ i)).trans hysum⟩)
  have heq : (stdSimplex : Set (ι → ℝ)) =
      (⋂ i : ι, {y : ι → ℝ | 0 ≤ y i}) ∩ {y : ι → ℝ | ∑ i : ι, y i ≤ 1} := by
    ext y; simp [stdSimplex]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

omit [DecidableEq J] in
private lemma stdSimplex_coord_integral_eq (k : ι) :
    ∫ y in (stdSimplex : Set (ι → ℝ)), y k =
      ∫ y in (stdSimplex : Set (ι → ℝ)), (1 - ∑ i : ι, y i) := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun y ↦ Function.update y k (-∑ i : ι, y i)
      map_add' := fun y₁ y₂ ↦ by
        ext j; by_cases hj : j = k <;> simp [hj, Finset.sum_add_distrib, add_comm]
      map_smul' := fun r y ↦ by ext j; by_cases hj : j = k <;> simp [hj, ← Finset.mul_sum] }
  have hsum_L : ∀ y : ι → ℝ, ∑ i : ι, L y i = -y k := fun y ↦ by
    have h1 := (Finset.add_sum_erase (Finset.univ : Finset ι) (L y) (Finset.mem_univ k)).symm
    have h2 : ∑ i ∈ Finset.univ.erase k, L y i = ∑ i ∈ Finset.univ.erase k, y i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [L, Finset.ne_of_mem_erase hi]
    have h3 := (Finset.add_sum_erase (Finset.univ : Finset ι) y (Finset.mem_univ k)).symm
    have hLk : L y k = -∑ i : ι, y i := by simp [L]
    linarith
  have hLL : ∀ y, L (L y) = y := fun y ↦ by
    ext j; by_cases hj : j = k
    · subst hj; rw [show L (L y) j = -∑ i, L y i by simp [L], hsum_L y, neg_neg]
    · simp [L, hj]
  have hdet_sq : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← map_mul LinearMap.det L L, show L * L = 1 from LinearMap.ext hLL, map_one LinearMap.det]
  have hdet_abs : |LinearMap.det L| = 1 := by
    rcases mul_self_eq_one_iff.mp hdet_sq with h1 | h1 <;> simp [h1]
  have hdet_ne : LinearMap.det L ≠ 0 := fun h0 ↦ by simp [h0] at hdet_abs
  let eL : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := (L.equivOfDetNeZero hdet_ne).toContinuousLinearEquiv
  let eΦ : (ι → ℝ) ≃ₜ (ι → ℝ) := eL.toHomeomorph.trans (Homeomorph.addLeft (Pi.single k (1 : ℝ)))
  have heΦ_apply : ∀ y, eΦ y = Function.update y k (1 - ∑ i : ι, y i) := fun y ↦ by
    ext j
    change Pi.single (M := fun _ : ι ↦ ℝ) k 1 j + L y j = Function.update y k (1 - ∑ i : ι, y i) j
    by_cases hj : j = k <;> simp [L, hj, sub_eq_add_neg]
  have hsum_eΦ : ∀ y : ι → ℝ, ∑ i : ι, eΦ y i = 1 - y k := fun y ↦ by
    have h1 := (Finset.add_sum_erase (Finset.univ : Finset ι) (eΦ y) (Finset.mem_univ k)).symm
    have h2 : ∑ i ∈ Finset.univ.erase k, eΦ y i = ∑ i ∈ Finset.univ.erase k, y i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [heΦ_apply, Finset.ne_of_mem_erase hi]
    have h3 := (Finset.add_sum_erase (Finset.univ : Finset ι) y (Finset.mem_univ k)).symm
    have hek : eΦ y k = 1 - ∑ i : ι, y i := by simp [heΦ_apply]
    linarith
  have heΦ_inv : ∀ y, eΦ (eΦ y) = y := fun y ↦ by
    ext j; by_cases hj : j = k
    · subst hj; rw [heΦ_apply, Function.update_self, hsum_eΦ y]; ring
    · simp [heΦ_apply, hj]
  have heΦ_maps : ∀ y ∈ (stdSimplex : Set (ι → ℝ)), eΦ y ∈ (stdSimplex : Set (ι → ℝ)) :=
    fun y ⟨hy0, hysum⟩ ↦
      ⟨fun j ↦ by
        by_cases hj : j = k
        · subst hj; simp only [heΦ_apply, Function.update_self]; linarith
        · simp [heΦ_apply, hj, hy0 j],
        by linarith [hsum_eΦ y, hy0 k]⟩
  have hpre : eΦ.toMeasurableEquiv ⁻¹' stdSimplex = stdSimplex :=
    Set.ext fun y ↦ ⟨fun hy ↦ heΦ_inv y ▸ heΦ_maps (eΦ y) hy, fun hy ↦ heΦ_maps y hy⟩
  have hmap : Measure.map eΦ.toMeasurableEquiv volume = volume := by
    have hcoe : (eΦ.toMeasurableEquiv : (ι → ℝ) → (ι → ℝ)) = (Pi.single k (1 : ℝ) + ·) ∘ L := rfl
    rw [hcoe, ← Measure.map_map (by fun_prop) L.continuous_of_finiteDimensional.measurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, abs_inv, hdet_abs, inv_one,
      ENNReal.ofReal_one, one_smul, map_add_left_eq_self]
  have hint := setIntegral_map_equiv eΦ.toMeasurableEquiv (fun y : ι → ℝ ↦ y k)
    (stdSimplex (ι := ι)) (μ := volume)
  rw [hmap, hpre] at hint
  exact hint.trans (setIntegral_congr_fun (isCompact_stdSimplex (ι := ι)).isClosed.measurableSet
    fun y _ ↦ by simp [heΦ_apply])

omit [DecidableEq J] in
private lemma stdSimplex_weight_integral (r : Option ι) :
    (Fintype.card ι + 1 : ℝ) *
      ∫ y in (stdSimplex : Set (ι → ℝ)),
        (match r with | none => 1 - ∑ i : ι, y i | some k => y k) =
      volume.real (stdSimplex (ι := ι)) := by
  let w : Option ι → (ι → ℝ) → ℝ :=
    fun q y ↦ match q with | none => 1 - ∑ i : ι, y i | some k => y k
  have hw_eq : ∀ q : Option ι,
      ∫ y in (stdSimplex : Set (ι → ℝ)), w q y =
        ∫ y in (stdSimplex : Set (ι → ℝ)), w none y := by
    intro q
    cases q with
    | none => rfl
    | some k => exact stdSimplex_coord_integral_eq k
  have hw_int : ∀ q : Option ι, IntegrableOn (w q) stdSimplex volume := by
    rintro (_ | k)
    · exact (by fun_prop : Continuous (w none)).continuousOn.integrableOn_compact
        isCompact_stdSimplex
    · exact (continuous_apply k).continuousOn.integrableOn_compact isCompact_stdSimplex
  have hsum_int :
      ∑ q : Option ι, ∫ y in (stdSimplex : Set (ι → ℝ)), w q y =
        volume.real (stdSimplex (ι := ι)) := by
    rw [← integral_finsetSum Finset.univ fun q _ ↦ hw_int q]
    have hsum1 : ∀ y : ι → ℝ, ∑ q : Option ι, w q y = 1 := fun _ ↦ by simp [w, Fintype.sum_option]
    simp_rw [hsum1, setIntegral_one_eq_measureReal]
  have hsum_const : ∑ q : Option ι, ∫ y in (stdSimplex : Set (ι → ℝ)), w q y =
      (Fintype.card ι + 1 : ℝ) * ∫ y in (stdSimplex : Set (ι → ℝ)), w r y := by
    calc ∑ q : Option ι, ∫ y in (stdSimplex : Set (ι → ℝ)), w q y
      _ = ∑ _q : Option ι, ∫ y in (stdSimplex : Set (ι → ℝ)), w r y :=
          Finset.sum_congr rfl fun q _ ↦ (hw_eq q).trans (hw_eq r).symm
      _ = (Fintype.card ι + 1 : ℝ) * ∫ y in (stdSimplex : Set (ι → ℝ)), w r y := by simp
  exact hsum_const.symm.trans hsum_int

omit [DecidableEq J] in
private lemma simplexHull_eq_affine_image_stdSimplex [DecidableEq ι] (A : J → (ι → ℝ))
    (s : Finset J) (e : Option ι ≃ s) :
    simplexHull A s = (A (e none).1 + ·) ''
      (Matrix.toLin' (Matrix.of fun i c : ι ↦ A (e (some c)).1 i - A (e none).1 i) ''
        (stdSimplex : Set (ι → ℝ))) := by
  have hset : A '' (s : Set J) = Set.range (fun r : Option ι ↦ A (e r).1) :=
    Set.ext fun p ↦ ⟨fun ⟨j, hj, hp⟩ ↦ ⟨e.symm ⟨j, hj⟩, by simpa using hp⟩,
      fun ⟨r, hp⟩ ↦ ⟨(e r).1, (e r).2, hp⟩⟩
  rw [simplexHull_def, hset, ← configHull_def]; ext p; rw [mem_configHull_iff]
  simp only [Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    have hs : w none + ∑ c : ι, w (some c) = 1 := by simpa [Fintype.sum_option] using hw1
    have hnone : w none = 1 - ∑ c : ι, w (some c) := by linarith
    refine ⟨fun c ↦ w (some c), ⟨fun c ↦ hw0 (some c), by linarith [hw0 none]⟩, ?_⟩
    ext i; simp only [Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_option, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hnone]
    rw [Finset.sum_congr rfl fun c _ ↦ sub_mul (A (e (some c)).1 i) (A (e none).1 i) (w (some c)),
      Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_congr rfl fun c _ ↦ mul_comm (A (e (some c)).1 i) (w (some c))]; ring
  · rintro ⟨y, ⟨hy0, hysum⟩, rfl⟩
    let w : Option ι → ℝ := fun r ↦ match r with | none => 1 - ∑ c : ι, y c | some c => y c
    have hw0 : ∀ r, 0 ≤ w r := fun r ↦ by
      cases r with
      | none => dsimp [w]; linarith
      | some c => exact hy0 c
    refine ⟨w, hw0, by simp [w, Fintype.sum_option], ?_⟩
    ext i; simp only [w, Fintype.sum_option, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun c _ ↦ sub_mul (A (e (some c)).1 i) (A (e none).1 i) (y c),
      Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_congr rfl fun c _ ↦ mul_comm (A (e (some c)).1 i) (y c)]; ring

omit [DecidableEq J] in
private lemma fullSimplex_integral_liftedHyperplaneEval {A : J → (ι → ℝ)} (ω : J → ℝ)
    {s : Finset J} (hs : IsFullSimplex A s) :
    ((Fintype.card ι + 1).factorial : ℝ) * ∫ x in simplexHull A s, liftedHyperplaneEval A ω s x =
      normalizedSimplexVolume A s * ∑ j ∈ s, ω j := by
  classical
  let e : Option ι ≃ s := Fintype.equivOfCardEq (by simp [hs.card_eq])
  let p₀ : ι → ℝ := A (e none).1
  let D : Matrix ι ι ℝ := Matrix.of fun i c ↦ A (e (some c)).1 i - p₀ i
  let fD : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' D
  have himg : simplexHull A s = (p₀ + ·) '' (fD '' (stdSimplex : Set (ι → ℝ))) :=
    simplexHull_eq_affine_image_stdSimplex A s e
  have hdet_ne : LinearMap.det fD ≠ 0 := fun h0 ↦ by
    have hvol0 : volume (simplexHull A s) = 0 := by
      rw [himg, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, h0]; simp
    have hpos := hs.normalizedSimplexVolume_pos
    rw [normalizedSimplexVolume_def, Measure.real, hvol0] at hpos; simp at hpos
  let eL : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := (fD.equivOfDetNeZero hdet_ne).toContinuousLinearEquiv
  let eΨ : (ι → ℝ) ≃ₜ (ι → ℝ) := eL.toHomeomorph.trans (Homeomorph.addLeft p₀)
  have heΨ_apply : ∀ y : ι → ℝ, eΨ y = p₀ + fD y := fun _ ↦ rfl
  have hpre : eΨ.symm.toMeasurableEquiv ⁻¹' (stdSimplex : Set (ι → ℝ)) = simplexHull A s := by
    ext x; change eΨ.symm x ∈ (stdSimplex : Set (ι → ℝ)) ↔ x ∈ simplexHull A s; rw [himg]
    refine ⟨fun hx ↦ ⟨fD (eΨ.symm x), ⟨eΨ.symm x, hx, rfl⟩, eΨ.apply_symm_apply x⟩, ?_⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩; change p₀ + fD y = x at hxy
    rw [← hxy, ← heΨ_apply y, eΨ.symm_apply_apply]; exact hy
  have hmap_symm : Measure.map eΨ.symm.toMeasurableEquiv volume =
      ENNReal.ofReal |LinearMap.det fD| • (volume : Measure (ι → ℝ)) := by
    let fInv : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := (eL.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    have hdet_inv : LinearMap.det fInv = (LinearMap.det fD)⁻¹ :=
      LinearEquiv.det_coe_symm (fD.equivOfDetNeZero hdet_ne)
    have hcoe : (eΨ.symm.toMeasurableEquiv : (ι → ℝ) → (ι → ℝ)) = fInv ∘ (-p₀ + ·) := by
      ext x i; change eL.symm (-p₀ + x) i = fInv (-p₀ + x) i; rfl
    rw [hcoe, ← Measure.map_map fInv.continuous_of_finiteDimensional.measurable (by fun_prop),
      map_add_left_eq_self, Measure.map_linearMap_addHaar_eq_smul_addHaar volume
        (hdet_inv ▸ inv_ne_zero hdet_ne), hdet_inv, inv_inv]
  have hcov_int : ∀ g : (ι → ℝ) → ℝ, ∫ x in simplexHull A s, g x =
      |LinearMap.det fD| * ∫ y in (stdSimplex : Set (ι → ℝ)), g (eΨ y) := fun g ↦ by
    have h1 := setIntegral_map_equiv eΨ.symm.toMeasurableEquiv (g ∘ eΨ) (stdSimplex (ι := ι))
      (μ := volume)
    rw [hpre, hmap_symm, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at h1
    have hg_eq : ∫ x in simplexHull A s, g x =
        ∫ x in simplexHull A s, (g ∘ eΨ) (eΨ.symm.toMeasurableEquiv x) := by congr 1 with x; simp
    rw [hg_eq, ← h1]; rfl
  have hvol1 : volume.real (simplexHull A s) =
      |LinearMap.det fD| * volume.real (stdSimplex (ι := ι)) := by
    simpa [setIntegral_one_eq_measureReal] using hcov_int (fun _ ↦ (1 : ℝ))
  let w : Option ι → (ι → ℝ) → ℝ :=
    fun r y ↦ match r with | none => 1 - ∑ c : ι, y c | some c => y c
  have heval_eΨ : ∀ y : ι → ℝ,
      liftedHyperplaneEval A ω s (eΨ y) = ∑ r : Option ι, ω (e r).1 * w r y := fun y ↦ by
    have hw1 : ∑ r : Option ι, w r y = 1 := by simp [w, Fintype.sum_option]
    have heΨ_sum : eΨ y = ∑ r : Option ι, w r y • A (e r).1 := by
      rw [heΨ_apply y]; ext i
      simp only [p₀, fD, w, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, D, Matrix.of_apply,
        Fintype.sum_option, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun c _ ↦ sub_mul (A (e (some c)).1 i) (A (e none).1 i) (y c),
        Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_congr rfl fun c _ ↦ mul_comm (A (e (some c)).1 i) (y c)]; ring
    rw [heΨ_sum, liftedHyperplaneEval_sum_smul ω hs Finset.univ (fun r ↦ w r y)
      (fun r ↦ A (e r).1) hw1]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [liftedHyperplaneEval_apply_mem ω hs (e r).2, mul_comm]
  have hint_term : ∀ r : Option ι,
      IntegrableOn (fun y ↦ ω (e r).1 * w r y) stdSimplex volume := by
    rintro (_ | k)
    · exact (continuous_const.mul (by fun_prop)).continuousOn.integrableOn_compact
        isCompact_stdSimplex
    · exact (continuous_const.mul (continuous_apply k)).continuousOn.integrableOn_compact
        isCompact_stdSimplex
  have hsum_e : ∑ r : Option ι, ω (e r).1 = ∑ j ∈ s, ω j := by
    rw [e.sum_comp (fun x : s ↦ ω x.1), Finset.sum_coe_sort s]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    hcov_int (liftedHyperplaneEval A ω s)]
  simp_rw [heval_eΨ]; rw [integral_finsetSum Finset.univ fun r _ ↦ hint_term r,
    Finset.mul_sum, Finset.mul_sum]
  have hr_eq : ∀ r : Option ι, ((Fintype.card ι : ℝ) + 1) * (Fintype.card ι).factorial *
        (|LinearMap.det fD| * ∫ y in (stdSimplex : Set (ι → ℝ)), ω (e r).1 * w r y) =
      ((Fintype.card ι).factorial * (|LinearMap.det fD| * volume.real (stdSimplex (ι := ι)))) *
        ω (e r).1 := fun r ↦ by
    rw [integral_const_mul]
    have hw := stdSimplex_weight_integral r
    dsimp only [w]
    linear_combination (Fintype.card ι).factorial * |LinearMap.det fD| * ω (e r).1 * hw
  rw [Finset.sum_congr rfl fun r _ ↦ hr_eq r, ← Finset.mul_sum, ← hvol1,
    ← normalizedSimplexVolume_def, hsum_e]

omit [DecidableEq J] in
private lemma exists_homothety_simplexHull_subset_ball {A : J → (ι → ℝ)} {s : Finset J}
    (hs : IsFullSimplex A s) (y : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ IsCompact (AffineMap.homothety y μ '' simplexHull A s) ∧
      0 < volume (AffineMap.homothety y μ '' simplexHull A s) ∧
      (∀ z ∈ AffineMap.homothety y μ '' simplexHull A s, dist z y < r) := by
  have hcont_sub : Continuous fun x : ι → ℝ ↦ x - y := by fun_prop
  obtain ⟨M, hM_pos, hM_bd⟩ :=
    ((isCompact_simplexHull A s).image hcont_sub).isBounded.exists_pos_norm_le
  let μ : ℝ := min (1 / 2) (r / (2 * M))
  have hμ_pos : 0 < μ := lt_min (by norm_num) (div_pos hr (mul_pos zero_lt_two hM_pos))
  have hμ_lt_one : μ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hs_vol_pos : 0 < volume (simplexHull A s) := by
    by_contra h0
    have hvol0 : volume (simplexHull A s) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hpos := hs.normalizedSimplexVolume_pos
    rw [normalizedSimplexVolume_def, Measure.real, hvol0] at hpos; simp at hpos
  refine ⟨μ, hμ_pos, hμ_lt_one, (isCompact_simplexHull A s).image (by fun_prop), ?_, ?_⟩
  · rw [Measure.addHaar_image_homothety]
    exact ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero _ hμ_pos.ne'))).ne' hs_vol_pos.ne'
  · rintro _ ⟨w, hw, rfl⟩
    rw [dist_eq_norm, show AffineMap.homothety y μ w - y = μ • (w - y) by
      simp [AffineMap.homothety_apply], norm_smul, Real.norm_of_nonneg hμ_pos.le]
    have h1 : μ * ‖w - y‖ ≤ μ * M :=
      mul_le_mul_of_nonneg_left (hM_bd (w - y) ⟨w, hw, rfl⟩) hμ_pos.le
    have h2 : μ * M ≤ (r / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
    have h3 : (r / (2 * M)) * M = r / 2 := by field_simp [hM_pos.ne']
    linarith

private lemma sum_mul_gkzVector_eq_integral [Fintype J] {A : J → (ι → ℝ)} (ω : J → ℝ)
    {T : Finset (Finset J)} (hT : IsTriangulation A T) :
    ∑ j : J, ω j * gkzVector A T j =
      ((Fintype.card ι + 1).factorial : ℝ) * ∫ x in configHull A, plLift A ω T x := by
  have hdisj : Set.Pairwise (T : Set (Finset J)) (AEDisjoint volume on simplexHull A) := by
    intro s₁ hs₁ s₂ hs₂ hne; change volume (simplexHull A s₁ ∩ simplexHull A s₂) = 0
    rw [hT.simplexHull_inter hs₁ hs₂]
    exact volume_simplexHull_eq_zero_of_card_le A
      (card_inter_le_of_isFullSimplex_of_ne (hT.isFullSimplex hs₁) (hT.isFullSimplex hs₂) hne)
  have hmeas : ∀ s ∈ T, NullMeasurableSet (simplexHull A s) volume :=
    fun s _ ↦ (isCompact_simplexHull A s).isClosed.measurableSet.nullMeasurableSet
  have hint_hull : IntegrableOn (plLift A ω T) (configHull A) volume :=
    (continuousOn_plLift ω hT).integrableOn_compact (isCompact_configHull A)
  have hint : ∀ s ∈ T, IntegrableOn (plLift A ω T) (simplexHull A s) volume :=
    fun s _ ↦ hint_hull.mono_set (simplexHull_subset_configHull A s)
  rw [← hT.biUnion_simplexHull, setIntegral_biUnion_finset₀ T hdisj hmeas hint, Finset.mul_sum]
  have hterm : ∀ s ∈ T, ((Fintype.card ι + 1).factorial : ℝ) *
      ∫ x in simplexHull A s, plLift A ω T x = normalizedSimplexVolume A s * ∑ j ∈ s, ω j :=
    fun s hs ↦ by
      rw [setIntegral_congr_fun₀ (hmeas s hs) fun _ hx ↦ plLift_eq_liftedHyperplaneEval ω hT hs hx,
        fullSimplex_integral_liftedHyperplaneEval ω (hT.isFullSimplex hs)]
  rw [Finset.sum_congr rfl hterm]
  calc ∑ j : J, ω j * gkzVector A T j
    _ = ∑ j : J, ∑ s ∈ T, if j ∈ s then ω j * normalizedSimplexVolume A s else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [gkzVector_apply, Finset.mul_sum, Finset.sum_filter]
    _ = ∑ s ∈ T, ∑ j : J, if j ∈ s then ω j * normalizedSimplexVolume A s else 0 := Finset.sum_comm
    _ = ∑ s ∈ T, normalizedSimplexVolume A s * ∑ j ∈ s, ω j :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **De Loera–Rambau–Santos Lemma 5.1.7 (Strict GKZ Minimization)**: if `T₀` is regular with
respect to `ω`, then `T₀` strictly minimizes the linear pairing `∑ j, ω j * gkzVector A T j` among
all triangulations `T ≠ T₀` of `A`. -/
theorem sum_mul_gkzVector_lt_of_isRegularTriangulationWith [Fintype J] {A : J → (ι → ℝ)}
    {ω : J → ℝ} {T₀ T : Finset (Finset J)} (hT₀ : IsRegularTriangulationWith A ω T₀)
    (hT : IsTriangulation A T) (hne : T ≠ T₀) :
    ∑ j : J, ω j * gkzVector A T₀ j < ∑ j : J, ω j * gkzVector A T j := by
  have hle_pt : ∀ x ∈ configHull A, plLift A ω T₀ x ≤ plLift A ω T x := fun x hx ↦ by
    obtain ⟨s₀, hs₀, hxs₀⟩ := Set.mem_iUnion₂.mp (hT₀.isTriangulation.biUnion_simplexHull.symm ▸ hx)
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp (hT.biUnion_simplexHull.symm ▸ hx)
    rw [plLift_eq_liftedHyperplaneEval ω hT₀.isTriangulation hs₀ hxs₀,
      plLift_eq_liftedHyperplaneEval ω hT hs hxs]
    rcases mem_simplexHull_iff.mp hxs with ⟨c, hc0, hc1, rfl⟩
    rw [liftedHyperplaneEval_sum_smul ω (hT₀.isTriangulation.isFullSimplex hs₀) s c A hc1,
      liftedHyperplaneEval_sum_smul ω (hT.isFullSimplex hs) s c A hc1]
    exact Finset.sum_le_sum fun j hj ↦ by
      rw [liftedHyperplaneEval_apply_mem ω (hT.isFullSimplex hs) hj]
      exact mul_le_mul_of_nonneg_left (hT₀.liftedHyperplaneEval_le hs₀ j) (hc0 j hj)
  have hex_s' : ∃ s' ∈ T, s' ∉ T₀ := by
    by_contra hsub; push Not at hsub
    have hsum := Finset.sum_sdiff (show T ⊆ T₀ from hsub) (f := normalizedSimplexVolume A)
    rw [sum_normalizedSimplexVolume_eq hT, sum_normalizedSimplexVolume_eq hT₀.isTriangulation]
      at hsum
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      normalizedSimplexVolume_nonneg A s).mp (by linarith)
    refine hne (Finset.Subset.antisymm hsub fun s hs₀ ↦ ?_)
    by_contra hsT
    exact (hT₀.isTriangulation.isFullSimplex hs₀).normalizedSimplexVolume_pos.ne'
      (hall0 s (Finset.mem_sdiff.mpr ⟨hs₀, hsT⟩))
  rcases hex_s' with ⟨s', hs'T, hs'not⟩
  have hs'_full := hT.isFullSimplex hs'T
  have hs'_card_pos : (0 : ℝ) < (s'.card : ℝ) := Nat.cast_pos.mpr hs'_full.nonempty.card_pos
  let b : ι → ℝ := ∑ j ∈ s', ((s'.card : ℝ))⁻¹ • A j
  have hb_sum : ∑ _j ∈ s', ((s'.card : ℝ))⁻¹ = 1 := by simp [mul_inv_cancel₀ hs'_card_pos.ne']
  have hb_s' : b ∈ simplexHull A s' := mem_simplexHull_iff.mpr
    ⟨fun _ ↦ ((s'.card : ℝ))⁻¹, fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), hb_sum, rfl⟩
  have hb_hull : b ∈ configHull A := simplexHull_subset_configHull A s' hb_s'
  obtain ⟨s₀, hs₀T₀, hbs₀⟩ :=
    Set.mem_iUnion₂.mp (hT₀.isTriangulation.biUnion_simplexHull.symm ▸ hb_hull)
  have hex_j : ∃ j ∈ s', j ∉ s₀ := by
    by_contra hall; push Not at hall
    exact hs'not ((Finset.eq_of_subset_of_card_le hall
      (by rw [hs'_full.card_eq, (hT₀.isTriangulation.isFullSimplex hs₀T₀).card_eq])) ▸ hs₀T₀)
  rcases hex_j with ⟨jStar, hjStar_s', hjStar_not⟩
  have hlt_b : plLift A ω T₀ b < plLift A ω T b := by
    rw [plLift_eq_liftedHyperplaneEval ω hT₀.isTriangulation hs₀T₀ hbs₀,
      plLift_eq_liftedHyperplaneEval ω hT hs'T hb_s',
      liftedHyperplaneEval_sum_smul ω (hT₀.isTriangulation.isFullSimplex hs₀T₀) s' _ A hb_sum,
      liftedHyperplaneEval_sum_smul ω hs'_full s' _ A hb_sum, ← sub_pos, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]; rw [← Finset.add_sum_erase _ _ hjStar_s']
    refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun j hj ↦ ?_)
    · rw [liftedHyperplaneEval_apply_mem ω hs'_full hjStar_s']
      exact mul_pos (inv_pos.mpr hs'_card_pos)
        (sub_pos.mpr (hT₀.liftedHyperplaneEval_lt hs₀T₀ hjStar_not))
    · rw [liftedHyperplaneEval_apply_mem ω hs'_full (Finset.mem_of_mem_erase hj)]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (sub_nonneg.mpr (hT₀.liftedHyperplaneEval_le hs₀T₀ j))
  let h : (ι → ℝ) → ℝ := fun x ↦ plLift A ω T x - plLift A ω T₀ x
  have hh_cont : ContinuousOn h (configHull A) :=
    (continuousOn_plLift ω hT).sub (continuousOn_plLift ω hT₀.isTriangulation)
  have hh_int : IntegrableOn h (configHull A) volume :=
    hh_cont.integrableOn_compact (isCompact_configHull A)
  have hδ₀_pos : 0 < h b := sub_pos.mpr hlt_b
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.continuousWithinAt_iff.mp (hh_cont b hb_hull) (h b / 2) (half_pos hδ₀_pos)
  obtain ⟨μ, hμ_pos, hμ_lt_one, hK_compact, hK_vol, hK_dist⟩ :=
    exists_homothety_simplexHull_subset_ball hs'_full b hr_pos
  let K : Set (ι → ℝ) := AffineMap.homothety b μ '' simplexHull A s'
  have hK_sub_hull : K ⊆ configHull A := by
    rintro _ ⟨z, hz, rfl⟩
    have heq : AffineMap.homothety b μ z = (1 - μ) • b + μ • z := by
      ext i; simp [AffineMap.homothety_apply, smul_sub]; ring
    exact simplexHull_subset_configHull A s' (heq ▸ (convex_simplexHull A s') hb_s' hz
      (sub_nonneg.mpr hμ_lt_one.le) hμ_pos.le (sub_add_cancel 1 μ))
  have hK_lower : ∀ y ∈ K, h b / 2 ≤ h y := fun y hy ↦ by
    have hclose := hr_ball (hK_sub_hull hy) (hK_dist y hy)
    rw [Real.dist_eq, abs_lt] at hclose; linarith [hclose.1]
  have hint_pos : 0 < ∫ x in configHull A, h x := by
    have hle1 : (h b / 2) * volume.real K ≤ ∫ x in K, h x :=
      setIntegral_ge_of_const_le_real hK_compact.isClosed.measurableSet
        hK_compact.measure_lt_top.ne hK_lower (hh_int.mono_set hK_sub_hull)
    have hle2 : ∫ x in K, h x ≤ ∫ x in configHull A, h x := setIntegral_mono_set hh_int
      ((ae_restrict_iff' (isCompact_configHull A).isClosed.measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx ↦ sub_nonneg.mpr (hle_pt x hx)))
      (Filter.Eventually.of_forall fun x hx ↦ hK_sub_hull hx)
    exact lt_of_lt_of_le
      (mul_pos (half_pos hδ₀_pos) (ENNReal.toReal_pos hK_vol.ne' hK_compact.measure_lt_top.ne))
      (hle1.trans hle2)
  rw [integral_sub ((continuousOn_plLift ω hT).integrableOn_compact (isCompact_configHull A))
    ((continuousOn_plLift ω hT₀.isTriangulation).integrableOn_compact (isCompact_configHull A)),
    sub_pos] at hint_pos
  rw [sum_mul_gkzVector_eq_integral ω hT₀.isTriangulation, sum_mul_gkzVector_eq_integral ω hT]
  exact mul_lt_mul_of_pos_left hint_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-! ### 3. Extreme Points of the Secondary Polytope (DRS Theorem 5.1.9) -/

/-- A regular triangulation is uniquely determined among all triangulations of a finite
configuration by its GKZ vector. -/
theorem gkzVector_injOn_isRegularTriangulation [Finite J] {A : J → (ι → ℝ)}
    {T₁ T₂ : Finset (Finset J)} (h₁ : IsRegularTriangulation A T₁) (h₂ : IsTriangulation A T₂)
    (hgkz : gkzVector A T₁ = gkzVector A T₂) : T₁ = T₂ := by
  cases nonempty_fintype J
  rcases isRegularTriangulation_iff.mp h₁ with ⟨ω, hω⟩
  by_contra hne
  have hlt := sum_mul_gkzVector_lt_of_isRegularTriangulationWith hω h₂ (Ne.symm hne)
  rw [hgkz] at hlt; exact lt_irrefl _ hlt

/-- Every regular triangulation has its GKZ vector as an extreme point of `secondaryPolytope A`. -/
theorem gkzVector_mem_extremePoints_secondaryPolytope_of_isRegularTriangulation [Finite J]
    {A : J → (ι → ℝ)} {T : Finset (Finset J)} (hT : IsRegularTriangulation A T) :
    gkzVector A T ∈ (secondaryPolytope A).extremePoints ℝ := by
  cases nonempty_fintype J; rcases isRegularTriangulation_iff.mp hT with ⟨ω, hω⟩
  let ℓ : (J → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∑ j : J, ω j * u j
      map_add' := fun u₁ u₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [mul_left_comm, ← Finset.mul_sum] }
  let C : Set (J → ℝ) := {x | x = gkzVector A T ∨ ℓ (gkzVector A T) < ℓ x}
  have hle_C : ∀ z ∈ C, ℓ (gkzVector A T) ≤ ℓ z := fun z hz ↦ hz.elim (fun h ↦ h ▸ le_rfl) le_of_lt
  have hC_conv : Convex ℝ C := by
    rintro x hx y hy a b ha hb hab
    by_cases heq_comb : a • x + b • y = gkzVector A T
    · exact Or.inl heq_comb
    · right
      have hlin : ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := by simp
      have h1 : (a + b) * ℓ (gkzVector A T) = ℓ (gkzVector A T) := by rw [hab, one_mul]
      by_cases hax : 0 < a ∧ ℓ (gkzVector A T) < ℓ x
      · linarith [mul_lt_mul_of_pos_left hax.2 hax.1, mul_le_mul_of_nonneg_left (hle_C y hy) hb]
      · by_cases hby : 0 < b ∧ ℓ (gkzVector A T) < ℓ y
        · linarith [mul_le_mul_of_nonneg_left (hle_C x hx) ha, mul_lt_mul_of_pos_left hby.2 hby.1]
        · exfalso; apply heq_comb
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rcases hy with rfl | hy_lt
            · simp [hb1]
            · exact (hby ⟨hb1 ▸ zero_lt_one, hy_lt⟩).elim
          · have hx_eq : x = gkzVector A T := hx.resolve_right fun hlt ↦ hax ⟨ha_pos, hlt⟩
            rcases eq_or_lt_of_le hb with rfl | hb_pos
            · simp [hx_eq, show a = 1 by linarith]
            · have hy_eq : y = gkzVector A T := hy.resolve_right fun hlt ↦ hby ⟨hb_pos, hlt⟩
              rw [hx_eq, hy_eq, ← add_smul, hab, one_smul]
  have hsub_C : secondaryPolytope A ⊆ C := by
    rw [secondaryPolytope_def]
    refine convexHull_min ?_ hC_conv
    rintro _ ⟨T', hT', rfl⟩
    by_cases hTT' : T' = T
    · left; rw [hTT']
    · right; exact sum_mul_gkzVector_lt_of_isRegularTriangulationWith hω hT' hTT'
  rw [mem_extremePoints_iff_left]
  refine ⟨gkzVector_mem_secondaryPolytope hω.isTriangulation, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, heq⟩
  have hsum_ℓ : a * ℓ x₁ + b * ℓ x₂ = ℓ (gkzVector A T) := by simpa using congrArg ℓ heq
  refine (hsub_C hx₁).resolve_right fun hlt ↦ ?_
  have h1 := mul_lt_mul_of_pos_left hlt ha
  have h2 := mul_le_mul_of_nonneg_left (hle_C x₂ (hsub_C hx₂)) hb.le
  have h3 : (a + b) * ℓ (gkzVector A T) = ℓ (gkzVector A T) := by rw [hab, one_mul]
  linarith

omit [DecidableEq J] in
/-- Every full-dimensional finite point configuration contains at least one full-dimensional
simplex. -/
theorem IsFullDim.exists_isFullSimplex [Finite J] {A : J → (ι → ℝ)} (hA : IsFullDim A) :
    ∃ s : Finset J, IsFullSimplex A s := by
  classical
  cases nonempty_fintype J
  let Ind : Finset (Finset J) :=
    Finset.univ.filter fun s : Finset J ↦ AffineIndependent ℝ (fun j : s ↦ A j.1)
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := Ind.exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, affineIndependent_of_subsingleton ℝ _⟩⟩
  have hs₀_ind : AffineIndependent ℝ (fun j : s₀ ↦ A j.1) := (Finset.mem_filter.mp hs₀_mem).2
  have hspan_top : affineSpan ℝ (A '' (s₀ : Set J)) = ⊤ := by
    rw [eq_top_iff, ← isFullDim_iff.mp hA, affineSpan_le]
    rintro _ ⟨j, rfl⟩; by_contra hj_not_aff
    have hj_not_s₀ : j ∉ s₀ := fun hjs₀ ↦ hj_not_aff (subset_affineSpan ℝ _ ⟨j, hjs₀, rfl⟩)
    have hins : AffineIndepOn ℝ A (insert j (s₀ : Set J)) := AffineIndepOn.insert hs₀_ind hj_not_aff
    rw [← Finset.coe_insert] at hins
    have hle := hs₀_max (insert j s₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins⟩)
    rw [Finset.card_insert_of_notMem hj_not_s₀] at hle; omega
  have hc_le : s₀.card ≤ Fintype.card ι + 1 :=
    not_lt.mp fun hgt ↦ isAffinelyDependentSet_iff.mp (isAffinelyDependentSet_of_card_gt A hgt)
      hs₀_ind
  have hc_gt : ¬ (s₀.card ≤ Fintype.card ι) := fun hle ↦
    affineSpan_ne_top_of_card_le A hle hspan_top
  exact ⟨s₀, by omega, hs₀_ind⟩

private lemma fundamentalCircuit_of_isFullSimplex [Fintype J] {A : J → (ι → ℝ)} {s : Finset J}
    (hs : IsFullSimplex A s) {j₀ : J} (hj₀ : j₀ ∉ s) :
    ∃ (Z : Finset J) (u : J → ℝ), IsCircuit A Z ∧ IsAffineDepVec A u ∧
      Function.support u = (Z : Set J) ∧ u j₀ = 1 ∧ (∀ k ∉ insert j₀ s, u k = 0) ∧
      (∀ ω : J → ℝ, ∑ k : J, u k * ω k = ω j₀ - liftedHyperplaneEval A ω s (A j₀)) := by
  have hdep : IsAffinelyDependentSet A (insert j₀ s) := isAffinelyDependentSet_of_card_gt A
    (by rw [Finset.card_insert_of_notMem hj₀, hs.card_eq]; omega)
  obtain ⟨Z, hZ_sub, hZ⟩ := exists_subset_isCircuit_of_isAffinelyDependentSet hdep
  have hj₀Z : j₀ ∈ Z := by
    by_contra hj₀Z
    have hZs : Z ⊆ s := fun k hk ↦ (Finset.mem_insert.mp (hZ_sub hk)).resolve_left
      fun hkj ↦ hj₀Z (hkj ▸ hk)
    exact isAffinelyDependentSet_iff.mp (hZ.isAffinelyDependentSet.mono hZs) hs.affineIndependent
  obtain ⟨w₀, hw₀, hw₀_supp⟩ := hZ.exists_isAffineDepVec
  have hw₀j₀ : w₀ j₀ ≠ 0 := Function.mem_support.mp (hw₀_supp.symm ▸ hj₀Z)
  let c₀ : ℝ := (w₀ j₀)⁻¹
  let u : J → ℝ := fun k ↦ c₀ * w₀ k
  have hu_dep : IsAffineDepVec A u := hw₀.smul (inv_ne_zero hw₀j₀)
  have hu_supp : Function.support u = (Z : Set J) := by
    refine hZ.support_eq_of_isAffineDepVec hu_dep fun k hk ↦ ?_
    exact hw₀_supp ▸ Function.mem_support.mpr fun h0 ↦ hk (by simp [u, h0])
  have huj₀ : u j₀ = 1 := inv_mul_cancel₀ hw₀j₀
  have hu_out : ∀ k ∉ insert j₀ s, u k = 0 := fun k hk ↦
    Function.notMem_support.mp fun hm ↦ hk (hZ_sub (Finset.mem_coe.mp (hu_supp ▸ hm)))
  refine ⟨Z, u, hZ, hu_dep, hu_supp, huj₀, hu_out, fun ω ↦ ?_⟩
  have hsum_s : ∑ k ∈ s, (-u k) = 1 := by
    have h1 : u j₀ + ∑ k ∈ s, u k = 0 := by
      rw [← Finset.sum_insert hj₀,
        Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hu_out k hk, hu_dep.sum_eq_zero]
    rw [Finset.sum_neg_distrib]; linarith
  have hvec_s : ∑ k ∈ s, (-u k) • A k = A j₀ := by
    have h1 : u j₀ • A j₀ + ∑ k ∈ s, u k • A k = 0 := by
      rw [← Finset.sum_insert (f := fun k ↦ u k • A k) hj₀,
        Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by simp [hu_out k hk],
        hu_dep.sum_smul_eq_zero]
    ext i; have hi := congrFun h1 i
    simp only [huj₀, one_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, neg_mul, Finset.sum_neg_distrib] at hi ⊢; linarith
  rw [← hvec_s, liftedHyperplaneEval_sum_smul ω hs s (fun k ↦ -u k) A hsum_s,
    ← Finset.sum_subset (Finset.subset_univ (insert j₀ s)) fun k _ hk ↦ by simp [hu_out k hk],
    Finset.sum_insert hj₀, huj₀, one_mul]
  have hs_eval : ∑ k ∈ s, -u k * liftedHyperplaneEval A ω s (A k) = -∑ k ∈ s, u k * ω k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [liftedHyperplaneEval_apply_mem ω hs hk]; ring
  rw [hs_eval]; ring

omit [DecidableEq J] [Fintype ι] in
private lemma nonneg_sum_mul_of_isMinOn_weights [Fintype J] {A : J → (ι → ℝ)} {ω' : J → ℝ}
    {x : ι → ℝ} {αStar : J → ℝ} (hα0 : ∀ j, 0 ≤ αStar j) (hα1 : ∑ j : J, αStar j = 1)
    (hα_eq : ∑ j : J, αStar j • A j = x)
    (hmin : IsMinOn (fun α : J → ℝ ↦ ∑ j : J, α j * ω' j)
      {α | (∀ j, 0 ≤ α j) ∧ ∑ j : J, α j = 1 ∧ ∑ j : J, α j • A j = x} αStar)
    {u : J → ℝ} (hu_sum : ∑ j : J, u j = 0) (hu_vec : ∑ j : J, u j • A j = 0)
    (hu_zero : ∀ j : J, αStar j = 0 → 0 ≤ u j) : 0 ≤ ∑ j : J, u j * ω' j := by
  classical
  let Spos : Finset J := Finset.univ.filter fun j ↦ 0 < αStar j
  have hSpos_ne : Spos.Nonempty := by
    by_contra hemp
    have hall0 : ∀ j : J, αStar j = 0 := fun j ↦ le_antisymm
      (not_lt.mp fun hp ↦ Finset.notMem_empty j (Finset.not_nonempty_iff_eq_empty.mp hemp ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)) (hα0 j)
    simp [hall0] at hα1
  obtain ⟨j₁, _, hmax⟩ :=
    Finset.univ.exists_max_image (fun j ↦ |u j|) ⟨hSpos_ne.choose, Finset.mem_univ _⟩
  let M : ℝ := |u j₁| + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨z₀, hz₀, hz₀_min⟩ := Spos.exists_min_image αStar hSpos_ne
  have hαz₀_pos : 0 < αStar z₀ := (Finset.mem_filter.mp hz₀).2
  let ε : ℝ := αStar z₀ / (2 * M)
  have hε_pos : 0 < ε := div_pos hαz₀_pos (mul_pos zero_lt_two hM_pos)
  let α' : J → ℝ := αStar + ε • u
  have hα'_mem : (∀ j, 0 ≤ α' j) ∧ ∑ j : J, α' j = 1 ∧ ∑ j : J, α' j • A j = x := by
    refine ⟨fun j ↦ ?_,
      by simp [α', Finset.sum_add_distrib, ← Finset.mul_sum, hα1, hu_sum],
      by simp [α', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hα_eq, hu_vec]⟩
    by_cases hj : 0 < αStar j
    · have h1 : αStar z₀ ≤ αStar j := hz₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have hbd : |u j| ≤ M :=
        (hmax j (Finset.mem_univ j)).trans (le_add_of_nonneg_right zero_le_one)
      have h3 : ε * (-M) ≤ ε * u j := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hbd) hε_pos.le
      have h4 : ε * (-M) = -αStar z₀ / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
      simp only [α', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · have h0 : αStar j = 0 := le_antisymm (not_lt.mp hj) (hα0 j)
      simp only [α', Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, zero_add]
      exact mul_nonneg hε_pos.le (hu_zero j h0)
  have hle : ∑ j : J, αStar j * ω' j ≤ ∑ j : J, α' j * ω' j := isMinOn_iff.mp hmin α' hα'_mem
  have hexp : ∑ j : J, α' j * ω' j = ∑ j : J, αStar j * ω' j + ε * ∑ j : J, u j * ω' j := by
    simp [α', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  exact nonneg_of_mul_nonneg_right (by linarith) hε_pos

omit [DecidableEq J] in
private lemma regular_covering_witness [Fintype J] {A : J → (ι → ℝ)} (hA : IsFullDim A)
    {ω' : J → ℝ} (hgen : ∀ Z, IsCircuit A Z → ∀ w, IsAffineDepVec A w →
      Function.support w ⊆ (Z : Set J) → ∑ j : J, w j * ω' j ≠ 0)
    (T₁ : Finset (Finset J))
    (hT₁ : ∀ s : Finset J, s ∈ T₁ ↔
      IsFullSimplex A s ∧ ∀ j : J, j ∉ s → liftedHyperplaneEval A ω' s (A j) < ω' j) :
    ⋃ s ∈ T₁, simplexHull A s = configHull A := by
  classical
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun s _ ↦ simplexHull_subset_configHull A s) ?_
  let N : Set (ι → ℝ) :=
    ⋃ τ ∈ (Finset.univ : Finset (Finset J)).filter (fun τ ↦ τ.card ≤ Fintype.card ι),
      simplexHull A τ
  have hN_null : volume N = 0 := (measure_biUnion_null_iff (Set.to_countable _)).mpr fun τ hτ ↦
    volume_simplexHull_eq_zero_of_card_le A (Finset.mem_filter.mp hτ).2
  have hcov_nonnull : ∀ x ∈ configHull A, x ∉ N → x ∈ ⋃ s ∈ T₁, simplexHull A s := by
    intro x hx hxN
    let W : Set (J → ℝ) := {α | (∀ j, 0 ≤ α j) ∧ ∑ j : J, α j = 1 ∧ ∑ j : J, α j • A j = x}
    have hW_compact : IsCompact W := by
      refine (isCompact_Icc (a := (0 : J → ℝ)) (b := 1)).of_isClosed_subset ?_
        (fun α ⟨hα0, hα1, _⟩ ↦ ⟨hα0, fun j ↦
          (Finset.single_le_sum (fun k _ ↦ hα0 k) (Finset.mem_univ j)).trans hα1.le⟩)
      have heq : W = (⋂ j : J, {α : J → ℝ | 0 ≤ α j}) ∩ {α : J → ℝ | ∑ j : J, α j = 1} ∩
          {α : J → ℝ | ∑ j : J, α j • A j = x} := by ext α; simp [W, and_assoc]
      rw [heq]
      exact ((isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_eq (by fun_prop) continuous_const)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    obtain ⟨αStar, ⟨hα0, hα1, hα_eq⟩, hαStar_min⟩ := hW_compact.exists_isMinOn
      (mem_configHull_iff.mp hx)
      (by fun_prop : Continuous fun α : J → ℝ ↦ ∑ j, α j * ω' j).continuousOn
    let sStar : Finset J := Finset.univ.filter fun j ↦ 0 < αStar j
    have hα_zero_out : ∀ j ∉ sStar, αStar j = 0 := fun j hj ↦
      le_antisymm (not_lt.mp fun hp ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)) (hα0 j)
    have hx_sStar : x ∈ simplexHull A sStar :=
      mem_simplexHull_iff_fintype.mpr ⟨αStar, hα0, hα_zero_out, hα1, hα_eq⟩
    have hsStar_ind : AffineIndependent ℝ (fun j : sStar ↦ A j.1) := by
      by_contra hdep
      obtain ⟨Z, hZs, hZ⟩ :=
        exists_subset_isCircuit_of_isAffinelyDependentSet (isAffinelyDependentSet_iff.mpr hdep)
      obtain ⟨w₀, hw₀, hw₀_supp⟩ := hZ.exists_isAffineDepVec
      have hw_zero : ∀ j : J, αStar j = 0 → w₀ j = 0 := fun j hj0 ↦
        Function.notMem_support.mp fun hm ↦
          (Finset.mem_filter.mp (hZs (Finset.mem_coe.mp (hw₀_supp ▸ hm)))).2.ne' hj0
      have hge := nonneg_sum_mul_of_isMinOn_weights hα0 hα1 hα_eq hαStar_min hw₀.sum_eq_zero
        hw₀.sum_smul_eq_zero fun j hj0 ↦ (hw_zero j hj0).ge
      have hle := nonneg_sum_mul_of_isMinOn_weights hα0 hα1 hα_eq hαStar_min hw₀.neg.sum_eq_zero
        hw₀.neg.sum_smul_eq_zero fun j hj0 ↦ by simp [hw_zero j hj0]
      have hneg_sum : (∑ j : J, (-w₀) j * ω' j) = -∑ j : J, w₀ j * ω' j := by
        simp [neg_mul, Finset.sum_neg_distrib]
      exact hgen Z hZ w₀ hw₀ hw₀_supp.subset (by linarith)
    have hsStar_card : sStar.card = Fintype.card ι + 1 := by
      have hle : sStar.card ≤ Fintype.card ι + 1 :=
        not_lt.mp fun hgt ↦
          isAffinelyDependentSet_iff.mp (isAffinelyDependentSet_of_card_gt A hgt) hsStar_ind
      have hgt : ¬ (sStar.card ≤ Fintype.card ι) := fun hc_le ↦
        hxN (Set.mem_iUnion₂.mpr ⟨sStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_le⟩,
          hx_sStar⟩)
      omega
    have hsStar_full : IsFullSimplex A sStar := ⟨hsStar_card, hsStar_ind⟩
    refine Set.mem_iUnion₂.mpr ⟨sStar, (hT₁ sStar).mpr ⟨hsStar_full, ?_⟩, hx_sStar⟩
    intro j₀ hj₀
    obtain ⟨Z, u, hZ_circ, hu_dep, hu_supp, huj₀, hu_out, hu_eval⟩ :=
      fundamentalCircuit_of_isFullSimplex hsStar_full hj₀
    have hu_ne := hgen Z hZ_circ u hu_dep hu_supp.subset
    have hu_nonneg := nonneg_sum_mul_of_isMinOn_weights hα0 hα1 hα_eq hαStar_min
      hu_dep.sum_eq_zero hu_dep.sum_smul_eq_zero fun k hk0 ↦ by
        by_cases hkj : k = j₀
        · simp [hkj, huj₀]
        · have hks : k ∉ sStar := fun hm ↦ (Finset.mem_filter.mp hm).2.ne' hk0
          rw [hu_out k (by simp [hkj, hks])]
    have hu_pos : 0 < ∑ k : J, u k * ω' k := lt_of_le_of_ne hu_nonneg hu_ne.symm
    rw [hu_eval ω'] at hu_pos; linarith
  obtain ⟨s₀, hs₀⟩ := hA.exists_isFullSimplex
  have hU_closed : IsClosed (⋃ s ∈ T₁, simplexHull A s) :=
    T₁.finite_toSet.isClosed_biUnion fun s _ ↦ (isCompact_simplexHull A s).isClosed
  intro y hy; rw [← hU_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨μ, hμ_pos, hμ_lt_one, _, hK_vol, hK_dist⟩ :=
    exists_homothety_simplexHull_subset_ball hs₀ y hε
  have hex_z : ∃ z ∈ AffineMap.homothety y μ '' simplexHull A s₀, z ∉ N := by
    by_contra hall; push Not at hall; exact hK_vol.ne' (measure_mono_null hall hN_null)
  rcases hex_z with ⟨_, ⟨w, hw, rfl⟩, hzN⟩
  have hz_hull : AffineMap.homothety y μ w ∈ configHull A := by
    have heq : AffineMap.homothety y μ w = (1 - μ) • y + μ • w := by
      ext i; simp [AffineMap.homothety_apply, smul_sub]; ring
    exact heq ▸ (convex_configHull A) hy (simplexHull_subset_configHull A s₀ hw)
      (sub_nonneg.mpr hμ_lt_one.le) hμ_pos.le (sub_add_cancel 1 μ)
  exact ⟨AffineMap.homothety y μ w, hcov_nonnull _ hz_hull hzN,
    by rw [dist_comm]; exact hK_dist _ ⟨w, hw, rfl⟩⟩

/-- Any height vector `ω` whose pairing `∑ j, w j * ω j` is nonzero on every circuit dependence
vector of a full-dimensional finite point configuration `A` induces a regular triangulation of `A`.
-/
theorem IsFullDim.exists_isRegularTriangulationWith [Fintype J] {A : J → (ι → ℝ)}
    (hA : IsFullDim A) {ω : J → ℝ}
    (hgen : ∀ Z, IsCircuit A Z → ∀ w, IsAffineDepVec A w → Function.support w ⊆ (Z : Set J) →
      ∑ j : J, w j * ω j ≠ 0) :
    ∃ T₁ : Finset (Finset J), IsRegularTriangulationWith A ω T₁ := by
  classical
  let T₁ : Finset (Finset J) := Finset.univ.filter fun s ↦
    IsFullSimplex A s ∧ ∀ j : J, j ∉ s → liftedHyperplaneEval A ω s (A j) < ω j
  refine ⟨T₁, isRegularTriangulationWith_iff.mpr
    ⟨⟨fun s hs ↦ (Finset.mem_filter.mp hs).2.1, ?_, ?_⟩,
      fun s hs ↦ (Finset.mem_filter.mp hs).2.2⟩⟩
  · exact regular_covering_witness hA hgen T₁ fun s ↦ by simp [T₁]
  · intro s₁ hs₁ s₂ hs₂
    rcases Finset.mem_filter.mp hs₁ with ⟨_, hs₁_full, hs₁_lt⟩
    rcases Finset.mem_filter.mp hs₂ with ⟨_, hs₂_full, hs₂_lt⟩
    refine Set.Subset.antisymm ?_ (Set.subset_inter
      (simplexHull_mono A Finset.inter_subset_left) (simplexHull_mono A Finset.inter_subset_right))
    rintro x ⟨hx₁, hx₂⟩
    rcases mem_simplexHull_iff.mp hx₁ with ⟨α, hα0, hα1, hα_eq⟩
    rcases mem_simplexHull_iff.mp hx₂ with ⟨β, hβ0, hβ1, hβ_eq⟩
    have hf₁_le : ∀ k : J, liftedHyperplaneEval A ω s₁ (A k) ≤ ω k := fun k ↦ by
      by_cases hks : k ∈ s₁
      · rw [liftedHyperplaneEval_apply_mem ω hs₁_full hks]
      · exact (hs₁_lt k hks).le
    have hf₂_le : ∀ k : J, liftedHyperplaneEval A ω s₂ (A k) ≤ ω k := fun k ↦ by
      by_cases hks : k ∈ s₂
      · rw [liftedHyperplaneEval_apply_mem ω hs₂_full hks]
      · exact (hs₂_lt k hks).le
    have hf₁_x : liftedHyperplaneEval A ω s₁ x = ∑ j ∈ s₁, α j * ω j := by
      rw [← hα_eq, liftedHyperplaneEval_sum_smul ω hs₁_full s₁ α A hα1]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [liftedHyperplaneEval_apply_mem ω hs₁_full hj]
    have hf₂_x : liftedHyperplaneEval A ω s₂ x = ∑ k ∈ s₂, β k * ω k := by
      rw [← hβ_eq, liftedHyperplaneEval_sum_smul ω hs₂_full s₂ β A hβ1]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [liftedHyperplaneEval_apply_mem ω hs₂_full hk]
    have hineq₁ : ∑ j ∈ s₁, α j * ω j ≤ ∑ k ∈ s₂, β k * ω k := by
      rw [← hf₁_x, ← hβ_eq, liftedHyperplaneEval_sum_smul ω hs₁_full s₂ β A hβ1]
      exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hf₁_le k) (hβ0 k hk)
    have hineq₂ : ∑ k ∈ s₂, β k * ω k ≤ ∑ j ∈ s₁, α j * ω j := by
      rw [← hf₂_x, ← hα_eq, liftedHyperplaneEval_sum_smul ω hs₂_full s₁ α A hα1]
      exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hf₂_le j) (hα0 j hj)
    have heq_β : ∑ k ∈ s₂, β k * liftedHyperplaneEval A ω s₁ (A k) = ∑ k ∈ s₂, β k * ω k := by
      rw [← liftedHyperplaneEval_sum_smul ω hs₁_full s₂ β A hβ1, hβ_eq, hf₁_x,
        le_antisymm hineq₁ hineq₂]
    have hdiff0 : ∑ k ∈ s₂, β k * (ω k - liftedHyperplaneEval A ω s₁ (A k)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, heq_β, sub_self]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
      mul_nonneg (hβ0 k hk) (sub_nonneg.mpr (hf₁_le k))).mp hdiff0
    have hβ_out : ∀ k ∈ s₂, k ∉ s₁ → β k = 0 := fun k hk₂ hk₁ ↦
      (mul_eq_zero.mp (hall0 k hk₂)).resolve_right (sub_pos.mpr (hs₁_lt k hk₁)).ne'
    exact mem_simplexHull_iff.mpr ⟨β, fun k hk ↦ hβ0 k (Finset.mem_inter.mp hk).2,
      hβ1 ▸ (Finset.sum_subset Finset.inter_subset_right fun k hk₂ hk_not ↦
        hβ_out k hk₂ fun hk₁ ↦ hk_not (Finset.mem_inter.mpr ⟨hk₁, hk₂⟩)),
      hβ_eq ▸ (Finset.sum_subset Finset.inter_subset_right fun k hk₂ hk_not ↦ by
        simp [hβ_out k hk₂ fun hk₁ ↦ hk_not (Finset.mem_inter.mpr ⟨hk₁, hk₂⟩)])⟩

/-- **De Loera–Rambau–Santos Theorem 5.1.9**: for any full-dimensional finite point configuration
`A`, the extreme points of `secondaryPolytope A` are precisely the GKZ vectors of the regular
triangulations of `A`. -/
theorem mem_extremePoints_secondaryPolytope_iff_exists_isRegularTriangulation [Finite J]
    {A : J → (ι → ℝ)} (hA : IsFullDim A) {v : J → ℝ} :
    v ∈ (secondaryPolytope A).extremePoints ℝ ↔
      ∃ T : Finset (Finset J), IsRegularTriangulation A T ∧ gkzVector A T = v := by
  refine ⟨fun hv_ext ↦ ?_, fun ⟨T, hT, hv⟩ ↦
    hv ▸ gkzVector_mem_extremePoints_secondaryPolytope_of_isRegularTriangulation hT⟩
  classical
  cases nonempty_fintype J
  let S : Set (J → ℝ) := {u | ∃ T : Finset (Finset J), IsTriangulation A T ∧ gkzVector A T = u}
  have hS_fin : S.Finite := (Set.finite_range (gkzVector A)).subset <| by
    rintro _ ⟨T, _, rfl⟩; exact ⟨T, rfl⟩
  have hv_mem_S : v ∈ S := extremePoints_convexHull_subset (secondaryPolytope_def A ▸ hv_ext)
  rcases hv_mem_S with ⟨T₀, hT₀, hv_eq⟩
  have hv_not_conv : v ∉ convexHull ℝ (S \ {v}) := fun hv_in ↦ by
    have hiff := ((convex_secondaryPolytope A).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).mp
      hv_ext
    exact hiff.2 (convexHull_mono (Set.sdiff_subset_sdiff (subset_convexHull ℝ S) Set.Subset.rfl)
      hv_in)
  obtain ⟨f, α, hfv, hfK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (S \ {v}))
    ((hS_fin.sdiff).isCompact_convexHull ℝ).isClosed hv_not_conv
  let ω : J → ℝ := fun j ↦ f (Pi.single j 1)
  have hf_eq_sum : ∀ u : J → ℝ, f u = ∑ j : J, ω j * u j := fun u ↦ by
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hsingle : Pi.single j (u j) = u j • Pi.single j (1 : ℝ) := by
        ext k; by_cases hjk : k = j <;> simp [hjk]
      rw [hsingle, map_smul, smul_eq_mul, mul_comm]
  let Ugood : Set (J → ℝ) :=
    ⋂ u ∈ S \ {v}, {ω' : J → ℝ | ∑ j : J, ω' j * v j < ∑ j : J, ω' j * u j}
  have hUgood_open : IsOpen Ugood :=
    (hS_fin.sdiff).isOpen_biInter fun u _ ↦ isOpen_lt (by fun_prop) (by fun_prop)
  have hω_Ugood : ω ∈ Ugood := Set.mem_iInter₂.mpr fun u hu ↦ by
    change ∑ j : J, ω j * v j < ∑ j : J, ω j * u j
    rw [← hf_eq_sum v, ← hf_eq_sum u]; exact hfv.trans (hfK u (subset_convexHull ℝ _ hu))
  let Circs : Finset (Finset J) := Finset.univ.filter (IsCircuit A)
  let wCirc : Circs → (J → ℝ) := fun Z ↦ (Finset.mem_filter.mp Z.2).2.exists_isAffineDepVec.choose
  have hwCirc_spec : ∀ Z : Circs,
      IsAffineDepVec A (wCirc Z) ∧ Function.support (wCirc Z) = (Z.1 : Set J) :=
    fun Z ↦ (Finset.mem_filter.mp Z.2).2.exists_isAffineDepVec.choose_spec
  let Λ : Circs → ((J → ℝ) →ₗ[ℝ] ℝ) := fun Z ↦
    { toFun := fun η ↦ ∑ j : J, wCirc Z j * η j
      map_add' := fun η₁ η₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c η ↦ by simp [mul_left_comm, ← Finset.mul_sum] }
  let Badω : Set (J → ℝ) := ⋃ Z ∈ (Finset.univ : Finset Circs), (LinearMap.ker (Λ Z) : Set (J → ℝ))
  have hBadω_null : volume Badω = 0 := by
    refine (measure_biUnion_null_iff (Set.to_countable _)).mpr fun Z _ ↦ ?_
    have hne_top : LinearMap.ker (Λ Z) ≠ ⊤ := fun htop ↦ by
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp Z.2).2.nonempty
      have hmem : Pi.single z (1 : ℝ) ∈ LinearMap.ker (Λ Z) := htop.symm ▸ Submodule.mem_top
      have h0 : wCirc Z z = 0 := by simpa [Λ, Pi.single_apply] using hmem
      exact Function.mem_support.mp ((hwCirc_spec Z).2.symm ▸ hz) h0
    exact Measure.addHaar_submodule volume _ hne_top
  have hUgood_pos : 0 < volume Ugood := hUgood_open.measure_pos volume ⟨ω, hω_Ugood⟩
  have hex_ω' : ∃ ω' ∈ Ugood, ω' ∉ Badω := by
    by_contra hall; push Not at hall; exact hUgood_pos.ne' (measure_mono_null hall hBadω_null)
  rcases hex_ω' with ⟨ω', hω'_good, hω'_not_bad⟩
  have hω'_gen : ∀ Z, IsCircuit A Z → ∀ w, IsAffineDepVec A w →
      Function.support w ⊆ (Z : Set J) → ∑ j : J, w j * ω' j ≠ 0 := by
    intro Z hZ w hw hsupp
    let Zc : Circs := ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hZ⟩⟩
    obtain ⟨c, hc_ne, rfl⟩ :=
      hZ.exists_ne_zero_eq_smul (hwCirc_spec Zc).1 (hwCirc_spec Zc).2.subset hw hsupp
    have hΛ_ne : Λ Zc ω' ≠ 0 := fun h0 ↦
      hω'_not_bad (Set.mem_iUnion₂.mpr ⟨Zc, Finset.mem_univ Zc, h0⟩)
    have hsc : (∑ j : J, (c • wCirc Zc) j * ω' j) = c * Λ Zc ω' := by
      simp [Λ, mul_assoc, ← Finset.mul_sum]
    rw [hsc]; exact mul_ne_zero hc_ne hΛ_ne
  obtain ⟨T₁, hT₁_reg⟩ := hA.exists_isRegularTriangulationWith hω'_gen
  have hu₁_eq : gkzVector A T₁ = v := by
    by_contra hne_u
    have hu₁_mem : gkzVector A T₁ ∈ S \ {v} := ⟨⟨T₁, hT₁_reg.isTriangulation, rfl⟩, hne_u⟩
    have hlt₁ : ∑ j : J, ω' j * v j < ∑ j : J, ω' j * gkzVector A T₁ j :=
      Set.mem_iInter₂.mp hω'_good _ hu₁_mem
    have hlt₂ := sum_mul_gkzVector_lt_of_isRegularTriangulationWith hT₁_reg hT₀
      (fun heq ↦ hne_u (heq ▸ hv_eq))
    rw [hv_eq] at hlt₂; linarith
  exact ⟨T₁, hT₁_reg.isRegularTriangulation, hu₁_eq⟩

end SecondaryPolytope

end PaperLib.PointConfiguration
