module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.ClosedModuliEquiv
public import PaperLib.Geometry.Hyperbolic.WeilPetersson.FrickeContinuity
public import PaperLib.Geometry.Hyperbolic.WeilPetersson.MulticurveCutSpecs
public import PaperLib.Meta.Megatheorem
import PaperLib.Geometry.Hyperbolic.WeilPetersson.PantsStabilizer
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Group.DirichletDomain.Compact

/-!
# Weil–Petersson Moduli Volumes, Large-Genus Asymptotics, and Cut-Surface Orbits

Develops topological cut-surface decompositions (`CutSurfaceDecomposition`, `CutSurfaceDatum`,
`three_le_three_mul_add_of_euler_pos`), multi-index volume polynomial combinatorics
(`wpMultiIndices`), choice-free Wolpert base-case and Euler-stability sharpness theorems
(`wpVolume_zero_three_of_isWolpertModuliMeasure`, `wpClosedVolume_eq_zero_of_lt_two`,
`wpCuspVolume_eq_zero_of_unstable`), multicurve cut specifications (`MulticurveCutSpec`,
`IsConnectedMulticurveCutSpec`, `HasMulticurveCutSpec`), and the consolidated published
Weil–Petersson / mapping-class-group pillars.

## Main definitions

* `PaperLib.WeilPetersson.wpMultiIndices`: multi-index set of the Weil–Petersson volume polynomial.
* `PaperLib.WeilPetersson.CutSurfaceDecomposition`, `PaperLib.WeilPetersson.CutSurfaceDatum`:
  topological cut-surface decompositions classifying `Σ_g \ Y`.
* `PaperLib.WeilPetersson.mirzakhaniRefVol`: reference Weil–Petersson volume sequence `V(r)`.
* `PaperLib.WeilPetersson.wholeSurfaceSubsurface`: whole-surface geodesic subsurface.
* `PaperLib.WeilPetersson.MulticurveCutSpec`, `PaperLib.WeilPetersson.IsConnectedMulticurveCutSpec`,
  `PaperLib.WeilPetersson.HasMulticurveCutSpec`: topological cut specifications, connectedness /
  double-incidence validity, and geometric realization for ordered multicurves.

## Main results

* Standard-axiom combinatorics, base-case, and sharpness theorems:
  `PaperLib.WeilPetersson.finite_cutSurfaceDatum`,
  `PaperLib.WeilPetersson.totalBoundaryLength_cutInnerLengths`,
  `PaperLib.WeilPetersson.sum_totalBoundaryLength_cutCompLengths`,
  `PaperLib.WeilPetersson.wpVolume_zero_three_of_isWolpertModuliMeasure`,
  `PaperLib.WeilPetersson.wpClosedVolume_eq_zero_of_lt_two`,
  `PaperLib.WeilPetersson.wpCuspVolume_eq_zero_of_unstable`,
  `PaperLib.WeilPetersson.wholeSurfaceSubsurface_invariants`,
  `PaperLib.WeilPetersson.le_three_mul_sub_three_of_isConnectedMulticurveCutSpec`.
* Atomic published pillars (`PaperLib.WeilPetersson.wolpert_global_wp_measure`,
  `PaperLib.WeilPetersson.mirzakhani_wpVolume_polynomial`,
  `PaperLib.WeilPetersson.mirzakhaniZograf_wpCoeff_asymptotic`,
  `PaperLib.WeilPetersson.mirzakhani_cuspVolume_le_refVol`,
  `PaperLib.WeilPetersson.farb_margalit_multicurve_change_of_coordinates`) and their
  `@[megatheorem_corollary]` consequences (including `wolpert_closed_wp_measure`,
  `wolpert_bordered_wp_measure`, `wolpert_closedVolume_eq_cuspVolume`,
  `mirzakhaniZograf_coeff_lower_bound`, `mirzakhaniZograf_cuspVolume_asymptotic`,
  `farb_margalit_separating_curve_orbits`, `farb_margalit_nonseparating_curve_orbit`,
  and volume-growth / positivity bounds).

## References

* S. A. Wolpert, *The Fenchel–Nielsen deformation*, *Ann. of Math. (2)* **115** (1982), 501–528,
  Theorem 1.3, DOI `10.2307/2007011`, MR0657237, Zbl `0497.32018`.
* S. A. Wolpert, *On the Weil–Petersson geometry of the moduli space of curves*,
  *Amer. J. Math.* **107** (1985), 969–997, Theorem 3.1, DOI `10.2307/2374363`, MR0796909.
* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progr. Math. **106**, Birkhäuser,
  1992 (2010 reprint), Theorems 4.2.4, 6.5.6 & 6.6.1, DOI `10.1007/978-0-8176-4992-0`.
* M. Mirzakhani, *Simple geodesics and Weil–Petersson volumes of moduli spaces of bordered Riemann
  surfaces*, *Invent. Math.* **167** (2007), 179–222, Theorem 1.1 & §3,
  DOI `10.1007/s00222-006-0013-2`, MR2264808.
* M. Mirzakhani, *Growth of Weil–Petersson volumes and random hyperbolic surfaces of large genus*,
  *J. Differential Geom.* **94** (2013), 267–300, Lemmas 3.2 & 3.3,
  DOI `10.4310/jdg/1367438650`, MR3080483.
* M. Mirzakhani and P. Zograf, *Towards large genus asymptotics of intersection numbers on moduli
  spaces of curves*, *Geom. Funct. Anal.* **25** (2015), 1258–1289, Theorems 1.1 & 1.2,
  DOI `10.1007/s00039-015-0336-5`, MR3385633.
* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, PMS **49**, Princeton Univ. Press,
  2012, §1.3.1–§1.3.2 (pp. 37–39), ISBN `978-0-691-14794-9`, DOI `10.1515/9781400839049`, MR2850125.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology UpperHalfPlane
  WeilPetersson
open TauCeti (dirichletDomain freeLocus mem_freeLocus)
open scoped ENNReal

namespace PaperLib.WeilPetersson

private lemma fnDim_eq (g n : ℕ) : fnDim g n = 3 * g + n - 3 := rfl

private lemma borderedArea_eq (g n : ℕ) : borderedArea g n = 2 * Real.pi * (2 * (g : ℝ) - 2 + n) :=
  rfl

private lemma totalBoundaryLength_eq {n : ℕ} (L : Fin n → ℝ) : totalBoundaryLength L = ∑ i, L i :=
  rfl

private lemma fnPositiveOctant_eq (g n : ℕ) : fnPositiveOctant g n = {p | ∀ i, 0 < p.1 i} := rfl

private lemma wpVolume_eq (g n : ℕ) (L : Fin n → ℝ) :
    wpVolume g n L = (wpModuliMeasure g n L Set.univ).toReal := rfl

private lemma wpCuspVolume_eq (g n : ℕ) : wpCuspVolume g n = wpVolume g n 0 := rfl

private lemma wpClosedVolume_eq (g : ℕ) : wpClosedVolume g = (wpMeasure g Set.univ).toReal := rfl

private lemma wpProb_eq (g : ℕ) (A : Set (ModuliSpace g)) :
    wpProb g A = (wpMeasure g A).toReal / wpClosedVolume g := rfl

private lemma subsurfaceArea_eq {g} {X : ModuliSpace g} (Y : GeodesicSubsurface X) :
    subsurfaceArea Y = borderedArea Y.subGenus Y.numBoundary := rfl

private lemma subsurfaceBoundaryLength_eq {g} {X : ModuliSpace g} (Y : GeodesicSubsurface X) :
    subsurfaceBoundaryLength Y = totalBoundaryLength Y.boundaryLengths :=
  subsurfaceBoundaryLength_eq_totalBoundaryLength Y

private lemma eulerMag_eq {g} {X : ModuliSpace g} (Y : GeodesicSubsurface X) :
    eulerMag Y = 2 * Y.subGenus + Y.numBoundary - 2 := rfl

/-! ### 1. Multi-Index Sets and Topological Cut-Surface Decompositions -/

/-- Finite set of multi-indices `α : Fin n → ℕ` of total weight `∑ i, α i ≤ fnDim g n`
indexing the monomials of the Weil–Petersson volume polynomial `V_{g, n}(L)`. -/
@[expose] def wpMultiIndices (g n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (fnDim g n + 1)).filter
    fun α ↦ ∑ i, α i ≤ fnDim g n

/-- Membership characterization for `wpMultiIndices g n`. -/
@[simp] theorem mem_wpMultiIndices_iff {g n : ℕ} {α : Fin n → ℕ} :
    α ∈ wpMultiIndices g n ↔ ∑ i, α i ≤ fnDim g n := by
  simp only [wpMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hi := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i); omega

/-- Euler stability `1 ≤ 2g - 2 + n` implies `3 ≤ 3g + n`. -/
theorem three_le_three_mul_add_of_euler_pos {g n : ℕ} (h : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)) :
    3 ≤ 3 * g + n := by omega

/-- Topological cut-surface decomposition classifying `Σ_g \ Y` for `Y ≅ Σ_{g₀, k}`. -/
@[ext] structure CutSurfaceDecomposition (g g₀ k : ℕ) : Type where
  /-- Number `q` of connected components of `Σ_g \ Y`. -/ numComp : ℕ
  /-- Number `n₀` of self-glued boundary pairs of `Y` in `Σ_g`. -/ numSelfPairs : ℕ
  /-- Genus `g_i` of the `i`-th complementary connected component. -/ compGenus : Fin numComp → ℕ
  /-- Boundary count `n_i` of component `i`. -/ compBoundary : Fin numComp → ℕ
  one_le_numComp : 1 ≤ numComp
  one_le_compBoundary : ∀ i : Fin numComp, 1 ≤ compBoundary i
  comp_euler_pos : ∀ i : Fin numComp, 1 ≤ 2 * (compGenus i : ℤ) - 2 + (compBoundary i : ℤ)
  boundary_sum_eq : 2 * numSelfPairs + ∑ i : Fin numComp, compBoundary i = k
  euler_sum_eq :
    (2 * g₀ + k - 2) + ∑ i : Fin numComp, (2 * compGenus i + compBoundary i - 2) = 2 * g - 2

/-- Alias for `CutSurfaceDecomposition`, classifying topological types of `Σ_g \ Y`. -/
abbrev CutSurfaceDatum (g g₀ k : ℕ) : Type := CutSurfaceDecomposition g g₀ k

instance instModuliVolumeFiniteCutSurfaceDecomposition (g g₀ k : ℕ) :
    Finite (CutSurfaceDecomposition g g₀ k) := by
  let Target := (q : Fin (k + 1)) × Fin (k + 1) × (Fin q.1 → Fin (g + 1) × Fin (k + 1))
  refine Finite.of_injective (β := Target)
    (fun D ↦
      have hq : D.numComp < k + 1 := by
        have h1 : D.numComp ≤ ∑ i : Fin D.numComp, D.compBoundary i := by
          simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ D.one_le_compBoundary i
        have hb := D.boundary_sum_eq; omega
      have hn : D.numSelfPairs < k + 1 := by have hb := D.boundary_sum_eq; omega
      ⟨⟨D.numComp, hq⟩, ⟨D.numSelfPairs, hn⟩, fun i ↦
        ⟨⟨D.compGenus i, by
          have hi : 2 * D.compGenus i + D.compBoundary i - 2 ≤
              ∑ j : Fin D.numComp, (2 * D.compGenus j + D.compBoundary j - 2) :=
            Finset.single_le_sum (f := fun j ↦ 2 * D.compGenus j + D.compBoundary j - 2)
              (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have hb1 := D.one_le_compBoundary i; have he := D.euler_sum_eq; omega⟩,
         ⟨D.compBoundary i, by
          have hi : D.compBoundary i ≤ ∑ j : Fin D.numComp, D.compBoundary j :=
            Finset.single_le_sum (f := D.compBoundary) (fun j _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)
          have hb := D.boundary_sum_eq; omega⟩⟩⟩) ?_
  intro D₁ D₂ hEq
  rcases D₁ with ⟨q₁, n₁, cg₁, cb₁, hq₁, hcb₁, hce₁, hbs₁, hes₁⟩
  rcases D₂ with ⟨q₂, n₂, cg₂, cb₂, hq₂, hcb₂, hce₂, hbs₂, hes₂⟩
  dsimp only at hEq
  have hqEq : q₁ = q₂ := congrArg (fun x : Target ↦ x.1.1) hEq
  subst hqEq
  have hPair := Sigma.mk.inj_iff.mp hEq |>.2
  rw [heq_eq_eq, Prod.mk.injEq] at hPair
  have hnEq : n₁ = n₂ := Fin.mk.inj hPair.1
  subst hnEq
  congr
  · funext i; exact Fin.mk.inj (Prod.mk.inj (congrFun hPair.2 i)).1
  · funext i; exact Fin.mk.inj (Prod.mk.inj (congrFun hPair.2 i)).2

/-- For fixed `(g, g₀, k)`, there are only finitely many topological cut-surface data. -/
theorem finite_cutSurfaceDatum (g g₀ k : ℕ) : Finite (CutSurfaceDatum g g₀ k) := by
  exact inferInstance

/-- Total boundary length of `Y` induced by a cut-curve length vector `v`, weighting self-glued
curves twice and interface curves once. -/
@[expose] def cutTotalLength {g g₀ k : ℕ} (D : CutSurfaceDatum g g₀ k)
    (v : Fin (k - D.numSelfPairs) → ℝ) : ℝ :=
  (∑ r ∈ Finset.univ.filter (fun r : Fin (k - D.numSelfPairs) ↦ r.1 < D.numSelfPairs), 2 * v r) +
    ∑ r ∈ Finset.univ.filter (fun r : Fin (k - D.numSelfPairs) ↦ D.numSelfPairs ≤ r.1), v r

/-- Boundary-length assignment `Fin k → ℝ` on the subsurface `Y` induced by `v`. -/
@[expose] def cutInnerLengths {g g₀ k : ℕ} (D : CutSurfaceDatum g g₀ k)
    (v : Fin (k - D.numSelfPairs) → ℝ) : Fin k → ℝ :=
  fun j ↦
    if hj : j.1 < 2 * D.numSelfPairs then
      v ⟨j.1 / 2, by have := D.boundary_sum_eq; omega⟩
    else
      v ⟨D.numSelfPairs + (j.1 - 2 * D.numSelfPairs), by have := D.boundary_sum_eq; omega⟩

/-- Boundary-length assignment `Fin (D.compBoundary i) → ℝ` on the `i`-th complementary component
induced by `v`. -/
@[expose] def cutCompLengths {g g₀ k : ℕ} (D : CutSurfaceDatum g g₀ k)
    (v : Fin (k - D.numSelfPairs) → ℝ) (i : Fin D.numComp) : Fin (D.compBoundary i) → ℝ :=
  fun j ↦
    v ⟨D.numSelfPairs + (∑ r ∈ Finset.univ.filter (· < i), D.compBoundary r) + j.1, by
      have hdisj : Disjoint (Finset.univ.filter (· < i)) ({i} : Finset (Fin D.numComp)) :=
        Finset.disjoint_singleton_right.mpr (by simp)
      have hsub : (Finset.univ.filter (· < i) ∪ {i}).sum D.compBoundary ≤
          ∑ r : Fin D.numComp, D.compBoundary r :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_union hdisj, Finset.sum_singleton] at hsub
      have hb := D.boundary_sum_eq; have hj := j.2; omega⟩

private lemma sum_range_two_mul_div_two (f : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), f (m / 2) = ∑ q ∈ Finset.range n, 2 * f q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, show (2 * n) / 2 = n by omega,
      show (2 * n + 1) / 2 = n by omega]
    ring

private lemma sum_fin_filter_lt_eq_range {m a : ℕ} (ha : a ≤ m) (v : Fin m → ℝ)
    (v₀ : ℕ → ℝ) (hv : ∀ r : Fin m, v r = v₀ r.1) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.1 < a), 2 * v r) =
      ∑ q ∈ Finset.range a, 2 * v₀ q := by
  have h1 : (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.1 < a), 2 * v r) =
      ∑ r : Fin m, if r.1 < a then 2 * v₀ r.1 else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ by rw [hv r]
  rw [h1, Fin.sum_univ_eq_sum_range (fun q ↦ if q < a then 2 * v₀ q else 0) m,
    show m = a + (m - a) by omega, Finset.sum_range_add]
  have hL : (∑ x ∈ Finset.range a, if x < a then 2 * v₀ x else 0) =
      ∑ x ∈ Finset.range a, 2 * v₀ x :=
    Finset.sum_congr rfl fun x hx ↦ by simp [Finset.mem_range.mp hx]
  have hR : (∑ x ∈ Finset.range (m - a), if a + x < a then 2 * v₀ (a + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [show ¬(a + x < a) by omega]
  rw [hL, hR, add_zero]

private lemma sum_fin_filter_ge_eq_range {m a : ℕ} (ha : a ≤ m) (v : Fin m → ℝ)
    (v₀ : ℕ → ℝ) (hv : ∀ r : Fin m, v r = v₀ r.1) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ a ≤ r.1), v r) =
      ∑ t ∈ Finset.range (m - a), v₀ (a + t) := by
  have h1 : (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ a ≤ r.1), v r) =
      ∑ r : Fin m, if a ≤ r.1 then v₀ r.1 else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ by rw [hv r]
  rw [h1, Fin.sum_univ_eq_sum_range (fun q ↦ if a ≤ q then v₀ q else 0) m]
  conv_lhs => rw [show m = a + (m - a) by omega, Finset.sum_range_add]
  have hL : (∑ x ∈ Finset.range a, if a ≤ x then v₀ x else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have := Finset.mem_range.mp hx
      simp [show ¬(a ≤ x) by omega]
  have hR : (∑ x ∈ Finset.range (m - a), if a ≤ a + x then v₀ (a + x) else 0) =
      ∑ x ∈ Finset.range (m - a), v₀ (a + x) :=
    Finset.sum_congr rfl fun x _ ↦ by simp [show a ≤ a + x by omega]
  rw [hL, hR, zero_add]

/-- The sum of all `k` inner boundary lengths on `Y` equals `cutTotalLength D v`. -/
@[simp] theorem totalBoundaryLength_cutInnerLengths {g g₀ k : ℕ} (D : CutSurfaceDatum g g₀ k)
    (v : Fin (k - D.numSelfPairs) → ℝ) :
    totalBoundaryLength (cutInnerLengths D v) = cutTotalLength D v := by
  let v₀ : ℕ → ℝ := fun r ↦ if hr : r < k - D.numSelfPairs then v ⟨r, hr⟩ else 0
  have hv : ∀ r : Fin (k - D.numSelfPairs), v r = v₀ r.1 := by
    intro r; simp only [v₀, r.2, ↓reduceDIte]
  have hb := D.boundary_sum_eq
  have ha : D.numSelfPairs ≤ k - D.numSelfPairs := by omega
  rw [totalBoundaryLength_eq]
  have hIn : ∀ j : Fin k, cutInnerLengths D v j =
      if j.1 < 2 * D.numSelfPairs then v₀ (j.1 / 2)
      else v₀ (D.numSelfPairs + (j.1 - 2 * D.numSelfPairs)) := by
    intro j; simp only [cutInnerLengths]; split_ifs <;> exact hv _
  simp_rw [hIn]
  set d := k - D.numSelfPairs - D.numSelfPairs
  have hk : Finset.range k = Finset.range (2 * D.numSelfPairs + d) :=
    congrArg Finset.range (by omega)
  rw [Fin.sum_univ_eq_sum_range
    (fun m ↦ if m < 2 * D.numSelfPairs then v₀ (m / 2)
      else v₀ (D.numSelfPairs + (m - 2 * D.numSelfPairs))) k, hk, Finset.sum_range_add]
  have hL : (∑ x ∈ Finset.range (2 * D.numSelfPairs),
      if x < 2 * D.numSelfPairs then v₀ (x / 2)
      else v₀ (D.numSelfPairs + (x - 2 * D.numSelfPairs))) =
      ∑ q ∈ Finset.range D.numSelfPairs, 2 * v₀ q := by
    have hcongr : (∑ x ∈ Finset.range (2 * D.numSelfPairs),
        if x < 2 * D.numSelfPairs then v₀ (x / 2)
        else v₀ (D.numSelfPairs + (x - 2 * D.numSelfPairs))) =
        ∑ x ∈ Finset.range (2 * D.numSelfPairs), v₀ (x / 2) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hlt := Finset.mem_range.mp hx; split_ifs; rfl
    rw [hcongr]; exact sum_range_two_mul_div_two v₀ D.numSelfPairs
  have hR : (∑ x ∈ Finset.range d,
      if 2 * D.numSelfPairs + x < 2 * D.numSelfPairs then v₀ ((2 * D.numSelfPairs + x) / 2)
      else v₀ (D.numSelfPairs + (2 * D.numSelfPairs + x - 2 * D.numSelfPairs))) =
      ∑ x ∈ Finset.range d, v₀ (D.numSelfPairs + x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hlt
    · omega
    · rw [Nat.add_sub_cancel_left]
  rw [hL, hR, cutTotalLength, sum_fin_filter_lt_eq_range ha v v₀ hv,
    sum_fin_filter_ge_eq_range ha v v₀ hv]

private lemma sum_fin_sum_range_offset :
    ∀ (q : ℕ) (b : Fin q → ℕ) (f : ℕ → ℝ),
      (∑ i : Fin q, ∑ j ∈ Finset.range (b i),
        f ((∑ r ∈ Finset.univ.filter (· < i), b r) + j)) =
      ∑ t ∈ Finset.range (∑ i : Fin q, b i), f t
  | 0, b, f => by simp
  | q + 1, b, f => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_range_add]
    congr 1
    · have hpre : ∀ i : Fin q,
          (∑ r ∈ Finset.univ.filter (· < Fin.castSucc i), b r) =
            ∑ r ∈ Finset.univ.filter (· < i), b (Fin.castSucc r) := by
        intro i
        have hmap : Finset.univ.filter (· < Fin.castSucc i) =
            (Finset.univ.filter (· < i)).map Fin.castSuccEmb := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply]
          refine ⟨fun hr ↦ ?_, fun ⟨a, ha, heq⟩ ↦ heq ▸ Fin.castSucc_lt_castSucc_iff.mpr ha⟩
          have hrq : r.1 < q := lt_trans (show r.1 < i.1 from hr) i.2
          refine ⟨⟨r.1, hrq⟩, hr, ?_⟩
          ext; rfl
        rw [hmap, Finset.sum_map]; rfl
      simp_rw [hpre]
      exact sum_fin_sum_range_offset q (b ∘ Fin.castSucc) f
    · have hlast : (∑ r ∈ Finset.univ.filter (· < Fin.last q), b r) =
          ∑ r : Fin q, b (Fin.castSucc r) := by
        have hmap : Finset.univ.filter (· < Fin.last q) =
            (Finset.univ : Finset (Fin q)).map Fin.castSuccEmb := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply]
          exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, by ext; rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
        rw [hmap, Finset.sum_map]; rfl
      rw [hlast]

/-- The sum of boundary lengths across all complementary components equals the sum of interface
curve lengths. -/
theorem sum_totalBoundaryLength_cutCompLengths {g g₀ k : ℕ} (D : CutSurfaceDatum g g₀ k)
    (v : Fin (k - D.numSelfPairs) → ℝ) :
    ∑ i : Fin D.numComp, totalBoundaryLength (cutCompLengths D v i) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (k - D.numSelfPairs) ↦ D.numSelfPairs ≤ r.1), v r := by
  let v₀ : ℕ → ℝ := fun r ↦ if hr : r < k - D.numSelfPairs then v ⟨r, hr⟩ else 0
  have hv : ∀ r : Fin (k - D.numSelfPairs), v r = v₀ r.1 := by
    intro r; simp only [v₀, r.2, ↓reduceDIte]
  have hb := D.boundary_sum_eq
  have ha : D.numSelfPairs ≤ k - D.numSelfPairs := by omega
  have hcomp : ∀ i : Fin D.numComp, totalBoundaryLength (cutCompLengths D v i) =
      ∑ j ∈ Finset.range (D.compBoundary i),
        v₀ (D.numSelfPairs + ((∑ r ∈ Finset.univ.filter (· < i), D.compBoundary r) + j)) := by
    intro i
    rw [totalBoundaryLength_eq]
    have hjEq : ∀ j : Fin (D.compBoundary i), cutCompLengths D v i j =
        v₀ (D.numSelfPairs + ((∑ r ∈ Finset.univ.filter (· < i), D.compBoundary r) + j.1)) := by
      intro j; simp only [cutCompLengths, ← add_assoc]; exact hv _
    simp_rw [hjEq]
    exact Fin.sum_univ_eq_sum_range
      (fun j ↦ v₀ (D.numSelfPairs + ((∑ r ∈ Finset.univ.filter (· < i), D.compBoundary r) + j)))
      (D.compBoundary i)
  simp_rw [hcomp]
  rw [sum_fin_sum_range_offset D.numComp D.compBoundary (fun t ↦ v₀ (D.numSelfPairs + t)),
    sum_fin_filter_ge_eq_range ha v v₀ hv,
    show ∑ i : Fin D.numComp, D.compBoundary i = k - D.numSelfPairs - D.numSelfPairs by omega]

/-- Decomposition of `cutTotalLength D v` into twice the self-glued curve lengths plus the total
boundary lengths of all complementary components. -/
theorem cutTotalLength_eq_add {g g₀ k : ℕ} (D : CutSurfaceDatum g g₀ k)
    (v : Fin (k - D.numSelfPairs) → ℝ) :
    cutTotalLength D v =
      (∑ r ∈ Finset.univ.filter (fun r : Fin (k - D.numSelfPairs) ↦ r.1 < D.numSelfPairs),
        2 * v r) +
      ∑ i : Fin D.numComp, totalBoundaryLength (cutCompLengths D v i) := by
  rw [cutTotalLength, sum_totalBoundaryLength_cutCompLengths]


/-! ### 2. Base-Case, Sharpness, Probability, and Whole-Surface Lemmas -/

/-- Base case `S_{0, 3}` under standard Lean axioms: whenever `BorderedModuliSpace 0 3 L`
carries a Wolpert Fenchel–Nielsen measure `ν`, its Weil–Petersson volume is
`wpVolume 0 3 L = 1`. -/
theorem wpVolume_zero_three_of_isWolpertModuliMeasure {L : Fin 3 → ℝ}
    {ν : Measure (BorderedModuliSpace 0 3 L)} (hν : IsWolpertModuliMeasure 0 3 L ν) :
    wpVolume 0 3 L = 1 := by
  have hdim : fnDim 0 3 = 0 := by simp [fnDim_eq]
  have : IsEmpty (Fin (fnDim 0 3)) := ⟨fun i ↦ Nat.not_lt_zero i.1 (lt_of_lt_of_eq i.2 hdim)⟩
  have : Subsingleton (FNCoord 0 3) := inferInstance
  have hoct : fnPositiveOctant 0 3 = Set.univ := by ext p; simp [fnPositiveOctant_eq]
  have : Subsingleton (fnPositiveOctant 0 3) := inferInstance
  let q₀ : fnPositiveOctant 0 3 := ⟨(isEmptyElim, isEmptyElim), isEmptyElim⟩
  rw [wpVolume_eq, wpModuliMeasure_eq_of_isWolpertModuliMeasure hν]
  obtain ⟨⟨γ, e₀, D₀, heFN, hDrange, hDmeas, hDtrans⟩, huniq⟩ := hν
  rw [← huniq γ e₀ D₀ heFN hDrange ⟨hDmeas, hDtrans⟩]
  have heOpen : IsOpenEmbedding e₀ := heFN.2.2.1
  have hpre : e₀ ⁻¹' D₀ = Set.univ := by
    obtain ⟨y₀, ⟨hyD, -⟩, -⟩ := hDtrans (e₀ q₀)
    obtain ⟨q₁, rfl⟩ := hDrange hyD
    ext q; simp [Subsingleton.elim q q₁, hyD]
  have hopenOct : IsOpen (fnPositiveOctant 0 3) := by rw [hoct]; exact isOpen_univ
  have hvalEmb : MeasurableEmbedding (Subtype.val : fnPositiveOctant 0 3 → FNCoord 0 3) :=
    hopenOct.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hpi : (volume : Measure (Fin (fnDim 0 3) → ℝ)) Set.univ = 1 := by
    change (Measure.pi fun _ : Fin (fnDim 0 3) ↦ (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]
    simp
  have hvol : (volume : Measure (FNCoord 0 3)) Set.univ = 1 := by
    change (volume.prod volume) (Set.univ : Set ((Fin (fnDim 0 3) → ℝ) × (Fin (fnDim 0 3) → ℝ))) = 1
    rw [← Set.univ_prod_univ, Measure.prod_prod, hpi, mul_one]
  let π : BorderedTeichmullerSpace 0 3 L → BorderedModuliSpace 0 3 L :=
    Quotient.mk (orbitRel (BorderedMappingClassGroup 0 3) (BorderedTeichmullerSpace 0 3 L))
  have hπ_meas : Measurable π := continuous_quotient_mk'.borel_measurable
  have hpush : fnModuliPushforward e₀ D₀ = Measure.map π
      ((Measure.map e₀ (Measure.comap Subtype.val volume)).restrict D₀) :=
    (congrArg (Measure.withDensity (Measure.map π
      ((Measure.map e₀ (Measure.comap Subtype.val volume)).restrict D₀))) (funext fun q ↦ by
      have hcard := PaperLib.WeilPetersson.natCard_stabilizer_borderedMappingClassGroup_zero_three
        (Quotient.out q)
      change (Nat.card (MulAction.stabilizer (BorderedMappingClassGroup 0 3)
        (Quotient.out q)) : ℝ≥0∞)⁻¹ = 1
      rw [hcard]; simp)).trans MeasureTheory.withDensity_one
  rw [hpush, Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.map_apply heOpen.continuous.measurable hDmeas, hpre, hvalEmb.comap_apply,
    Subtype.coe_image_univ, hoct, hvol, ENNReal.toReal_one]

/-- Sharpness of `2 ≤ g`: for `g < 2`, the closed Weil–Petersson volume vanishes. -/
theorem wpClosedVolume_eq_zero_of_lt_two {g : ℕ} (hg : g < 2) : wpClosedVolume g = 0 := by
  have he : {ν : Measure (ModuliSpace g) | IsWolpertClosedMeasure g ν} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨_, _, _, ⟨hg2, _⟩, _⟩, _⟩ ↦ hg.not_ge hg2
  rw [wpClosedVolume_eq]
  change ((sSup {ν : Measure (ModuliSpace g) | IsWolpertClosedMeasure g ν}) Set.univ).toReal = 0
  rw [he, sSup_empty]; exact ENNReal.toReal_zero

/-- Sharpness of Euler stability: when `2g - 2 + n ≤ 0`, the cusped Weil–Petersson volume
vanishes. -/
theorem wpCuspVolume_eq_zero_of_unstable {g n : ℕ} (h : 2 * (g : ℤ) - 2 + (n : ℤ) ≤ 0) :
    wpCuspVolume g n = 0 := by
  rw [wpCuspVolume_eq]
  exact wpVolume_eq_zero_of_unstable 0 h

/-- Reference Weil–Petersson volume `V(r)` at negative Euler characteristic `r = 2g + n - 2`,
equal to `V_{r/2 + 1}` for even `r` and `V_{(r + 1)/2, 1}` for odd `r`. -/
@[expose] def mirzakhaniRefVol (r : ℕ) : ℝ :=
  if Even r then wpClosedVolume (r / 2 + 1) else wpCuspVolume ((r + 1) / 2) 1

/-- At `r = 0`, `mirzakhaniRefVol 0 = 0`. -/
@[simp] theorem mirzakhaniRefVol_zero : mirzakhaniRefVol 0 = 0 := by
  simp [mirzakhaniRefVol, wpClosedVolume_eq_zero_of_lt_two]

/-- For `2 ≤ g`, `mirzakhaniRefVol (2 * g - 2) = wpClosedVolume g`. -/
@[simp] theorem mirzakhaniRefVol_two_mul_sub_two {g : ℕ} (hg : 2 ≤ g) :
    mirzakhaniRefVol (2 * g - 2) = wpClosedVolume g := by
  have hev : Even (2 * g - 2) := ⟨g - 1, by omega⟩
  simp only [mirzakhaniRefVol, hev, ↓reduceIte]
  congr 1; omega

/-- Complement rule `wpProb g Aᶜ = 1 - wpProb g A` for measurable events in `ModuliSpace g`. -/
theorem wpProb_compl (g : ℕ) {A : Set (ModuliSpace g)} (hA : MeasurableSet A)
    (hpos : 0 < wpClosedVolume g) (hfin : wpMeasure g Set.univ ≠ ⊤) :
    wpProb g Aᶜ = 1 - wpProb g A := by
  have hAfin : wpMeasure g A ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (Set.subset_univ A))
  rw [wpProb_eq, wpProb_eq, measure_compl hA hAfin,
    ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ A)) hfin, ← wpClosedVolume_eq,
    sub_div, div_self hpos.ne']

/-- Markov's inequality for the Weil–Petersson probability `wpProb g`. -/
theorem wpProb_ge_le_integral_div (g : ℕ) {f : ModuliSpace g → ℝ}
    (hf_nonneg : 0 ≤ᵐ[wpMeasure g] f) (hf_int : Integrable f (wpMeasure g))
    {c : ℝ} (hc : 0 < c) :
    wpProb g {X | c ≤ f X} ≤ (∫ X, f X ∂wpMeasure g) / (c * wpClosedVolume g) := by
  by_cases h0 : wpClosedVolume g = 0
  · rw [wpProb_eq, h0, mul_zero, div_zero, div_zero]
  · have hpos : 0 < wpClosedVolume g :=
      lt_of_le_of_ne (wpClosedVolume_nonneg g) (Ne.symm h0)
    have hmarkov : c * (wpMeasure g {X | c ≤ f X}).toReal ≤ ∫ X, f X ∂wpMeasure g := by
      simpa [Measure.real] using mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int c
    rw [wpProb_eq, div_le_div_iff₀ hpos (mul_pos hc hpos)]
    nlinarith

/-- The entire closed hyperbolic surface `X` satisfies `IsGeodesicSubsurface X Set.univ`. -/
theorem isGeodesicSubsurface_univ {g : ℕ} (X : ModuliSpace g) :
    IsGeodesicSubsurface X Set.univ := by
  have hΓ := moduliIsClosed X; have := hΓ.discrete; have := hΓ.cancelSMul
  have hg : 2 ≤ g := isClosedFuchsianGroup_two_le hΓ
  have hF := Subgroup.isFundamentalDomain_dirichletDomain (moduliGroup X)
    ((mem_freeLocus (moduliGroup X) ℍ).mpr
      ((isCancelSMul_iff_stabilizer_eq_bot.mp hΓ.cancelSMul) UpperHalfPlane.I))
  refine ⟨isOpen_univ, Set.univ_nonempty, isPreconnected_univ, ∅, g, 0, 0,
    closedToBorderedMarked (moduliMarkedRep X), 1, isIsometricCoreEmbedding_univ X,
    fun i _ _ ↦ i.elim0, by simp, by simp, by simp, by simp [frontier_univ],
    fun i ↦ i.elim0, by simp, by omega, ?_, ?_, fun _ hγ ↦ (Finset.notMem_empty _ hγ).elim⟩
  · rw [Set.preimage_univ, Set.inter_univ, ← hF.covolume_eq_volume, hΓ.covolume_eq, borderedArea_eq]
    congr 1; push_cast; ring
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    have : IsEmpty (ConnectedComponents {x : QuotientSurface (moduliGroup X) //
        x ∈ (Set.univ : Set (QuotientSurface (moduliGroup X))) ∧
          ∃ y ∈ frontier (Set.univ : Set (QuotientSurface (moduliGroup X))), dist x y < ε}) :=
      ⟨fun c ↦ Quotient.inductionOn c fun ⟨_, _, _, hy, _⟩ ↦ by simp [frontier_univ] at hy⟩
    simp

/-- The whole surface `X : ModuliSpace g` viewed as a `GeodesicSubsurface X` with empty boundary. -/
@[expose] def wholeSurfaceSubsurface {g : ℕ} (X : ModuliSpace g) : GeodesicSubsurface X :=
  ⟨Set.univ, isGeodesicSubsurface_univ X⟩

/-- Topological and geometric invariants of `wholeSurfaceSubsurface X`. -/
@[simp] theorem wholeSurfaceSubsurface_invariants {g : ℕ} (X : ModuliSpace g) :
    (wholeSurfaceSubsurface X).numBoundary = 0 ∧
      (wholeSurfaceSubsurface X).subGenus = g ∧
      subsurfaceArea (wholeSurfaceSubsurface X) = 4 * Real.pi * ((g : ℝ) - 1) ∧
      subsurfaceBoundaryLength (wholeSurfaceSubsurface X) = 0 := by
  set Y := wholeSurfaceSubsurface X
  have hΓ := moduliIsClosed X
  have := hΓ.discrete; have := hΓ.cancelSMul
  have hg : 2 ≤ g := isClosedFuchsianGroup_two_le hΓ
  have hncard := Y.eventually_ncard_collar_components
  have hvol := Y.volume_carrier_eq
  have heuler := Y.euler_pos
  have hk : Y.numBoundary = 0 := by
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
    obtain ⟨ε, hε⟩ := hncard.exists
    have : IsEmpty (ConnectedComponents {x : QuotientSurface (moduliGroup X) //
        x ∈ Y.carrier ∧ ∃ y ∈ frontier Y.carrier, dist x y < ε}) :=
      ⟨fun c ↦ Quotient.inductionOn c fun ⟨_, _, _, hy, _⟩ ↦ by
        change _ ∈ frontier Set.univ at hy
        simp [frontier_univ] at hy⟩
    simp only [Set.univ_eq_empty_iff.mpr ‹_›, Set.ncard_empty] at hε
    exact hε.symm
  have harea : borderedArea Y.subGenus Y.numBoundary = 4 * Real.pi * ((g : ℝ) - 1) := by
    have hfree : UpperHalfPlane.I ∈ freeLocus (moduliGroup X) ℍ :=
      (mem_freeLocus (moduliGroup X) ℍ).mpr
        ((isCancelSMul_iff_stabilizer_eq_bot.mp hΓ.cancelSMul) UpperHalfPlane.I)
    have hF := Subgroup.isFundamentalDomain_dirichletDomain (moduliGroup X) hfree
    have hvol' : volume (dirichletDomain (moduliGroup X) UpperHalfPlane.I ∩
        QuotientSurface.mk (moduliGroup X) ⁻¹' Set.univ) =
        ENNReal.ofReal (borderedArea Y.subGenus Y.numBoundary) := hvol
    rw [Set.preimage_univ, Set.inter_univ, ← hF.covolume_eq_volume, hΓ.covolume_eq] at hvol'
    have hpos1 : 0 ≤ 4 * Real.pi * ((g : ℝ) - 1) := by
      have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      nlinarith [Real.pi_pos]
    have hpos2 : 0 ≤ borderedArea Y.subGenus Y.numBoundary := by
      rw [borderedArea_eq]
      have heR : (1 : ℝ) ≤ 2 * (Y.subGenus : ℝ) - 2 + (Y.numBoundary : ℝ) := by
        exact_mod_cast heuler
      nlinarith [Real.pi_pos]
    exact (ENNReal.ofReal_eq_ofReal_iff hpos1 hpos2).mp hvol' |>.symm
  have hsubg : Y.subGenus = g := by
    have ha := harea
    rw [borderedArea_eq, hk, Nat.cast_zero, add_zero] at ha
    have hcast : (Y.subGenus : ℝ) = (g : ℝ) := by
      have hmul : 2 * (Y.subGenus : ℝ) - 2 = 2 * ((g : ℝ) - 1) :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
      linarith
    exact Nat.cast_injective hcast
  have hbl : subsurfaceBoundaryLength Y = 0 := by
    rw [subsurfaceBoundaryLength_eq, totalBoundaryLength_eq]
    exact Finset.sum_eq_zero fun i _ ↦ (Nat.not_lt_zero i.1 (lt_of_lt_of_eq i.2 hk)).elim
  exact ⟨hk, hsubg, (subsurfaceArea_eq Y).trans harea, hbl⟩

-- Concrete non-vacuity witness for `wholeSurfaceSubsurface` on the genus-`2` regular octagon
-- surface `standardModuliPoint`.
example :
    let X := standardModuliPoint (g := 2) (by decide)
    let Y := wholeSurfaceSubsurface X
    subsurfaceArea Y = 4 * Real.pi ∧ subsurfaceBoundaryLength Y = 0 ∧ eulerMag Y = 2 := by
  let X := standardModuliPoint (g := 2) (by decide)
  let Y := wholeSurfaceSubsurface X
  obtain ⟨hk, hsubg, harea, hbl⟩ := wholeSurfaceSubsurface_invariants X
  refine ⟨by linear_combination harea, hbl, ?_⟩
  rw [eulerMag_eq, hk, hsubg]


/-! ### 3. Cut-Surface Data to Multicurve Cut Specifications -/

/-- Canonical `MulticurveCutSpec g (k - D.numSelfPairs)` induced by `D : CutSurfaceDatum g g₀ k`. -/
@[expose] def CutSurfaceDatum.toMulticurveCutSpec {g g₀ k : ℕ} (D : CutSurfaceDatum g g₀ k)
    (hk : 1 ≤ k) (heuler : 1 ≤ 2 * (g₀ : ℤ) - 2 + (k : ℤ)) :
    MulticurveCutSpec g (k - D.numSelfPairs) where
  numPieces := D.numComp + 1
  pieceGenus
    | ⟨0, _⟩ => g₀
    | ⟨m + 1, hm⟩ => D.compGenus ⟨m, Nat.lt_of_succ_lt_succ hm⟩
  pieceBoundary
    | ⟨0, _⟩ => k
    | ⟨m + 1, hm⟩ => D.compBoundary ⟨m, Nat.lt_of_succ_lt_succ hm⟩
  curveIndex
    | ⟨0, _⟩, j =>
      if hj : j.1 < 2 * D.numSelfPairs then
        ⟨j.1 / 2, by have := D.boundary_sum_eq; omega⟩
      else
        ⟨D.numSelfPairs + (j.1 - 2 * D.numSelfPairs), by
          have hj2 : j.1 < k := j.2; have := D.boundary_sum_eq; omega⟩
    | ⟨m + 1, hm⟩, j =>
      let i : Fin D.numComp := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      ⟨D.numSelfPairs + (∑ r ∈ Finset.univ.filter (· < i), D.compBoundary r) + j.1, by
        have hdisj : Disjoint (Finset.univ.filter (· < i)) ({i} : Finset (Fin D.numComp)) :=
          Finset.disjoint_singleton_right.mpr (by simp)
        have hsub : (Finset.univ.filter (· < i) ∪ {i}).sum D.compBoundary ≤
            ∑ r : Fin D.numComp, D.compBoundary r :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_union hdisj, Finset.sum_singleton] at hsub
        have hb := D.boundary_sum_eq; have hj2 : j.1 < D.compBoundary i := j.2; omega⟩
  one_le_numPieces := Nat.le_add_left 1 D.numComp
  one_le_pieceBoundary
    | ⟨0, _⟩ => hk
    | ⟨m + 1, hm⟩ => D.one_le_compBoundary ⟨m, Nat.lt_of_succ_lt_succ hm⟩
  piece_euler_pos
    | ⟨0, _⟩ => heuler
    | ⟨m + 1, hm⟩ => D.comp_euler_pos ⟨m, Nat.lt_of_succ_lt_succ hm⟩
  euler_sum_eq := by
    rw [Fin.sum_univ_succ]
    exact D.euler_sum_eq

/-- Product of piece Weil–Petersson volumes for `D.toMulticurveCutSpec` equals
`wpVolume g₀ k (cutInnerLengths D v) * ∏ i, wpVolume (D.compGenus i) (D.compBoundary i) (...)`. -/
theorem prod_wpVolume_toMulticurveCutSpec {g g₀ k : ℕ} (D : CutSurfaceDatum g g₀ k)
    (hk : 1 ≤ k) (heuler : 1 ≤ 2 * (g₀ : ℤ) - 2 + (k : ℤ))
    (v : Fin (k - D.numSelfPairs) → ℝ) :
    (∏ a : Fin (D.toMulticurveCutSpec hk heuler).numPieces,
      wpVolume ((D.toMulticurveCutSpec hk heuler).pieceGenus a)
        ((D.toMulticurveCutSpec hk heuler).pieceBoundary a)
        ((D.toMulticurveCutSpec hk heuler).pieceLengths v a)) =
      wpVolume g₀ k (cutInnerLengths D v) *
        ∏ i : Fin D.numComp,
          wpVolume (D.compGenus i) (D.compBoundary i) (cutCompLengths D v i) := by
  change (∏ a : Fin (D.numComp + 1),
      wpVolume ((D.toMulticurveCutSpec hk heuler).pieceGenus a)
        ((D.toMulticurveCutSpec hk heuler).pieceBoundary a)
        ((D.toMulticurveCutSpec hk heuler).pieceLengths v a)) = _
  rw [Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) (congrArg (wpVolume g₀ k) ?_) rfl
  funext (j : Fin k)
  change v (if hj : j.1 < 2 * D.numSelfPairs then
      ⟨j.1 / 2, by have := D.boundary_sum_eq; omega⟩
    else
      ⟨D.numSelfPairs + (j.1 - 2 * D.numSelfPairs), by
        have hj2 : j.1 < k := j.2; have := D.boundary_sum_eq; omega⟩) =
    cutInnerLengths D v j
  dsimp only [cutInnerLengths]
  split_ifs <;> rfl

/-- Strict half-surface area bound `borderedArea g₀ k < 2π(g - 1)` rules out any complementary
component of `D : CutSurfaceDatum g g₀ k` having topological signature `(g₀, k)`. -/
theorem cutDatum_comp_ne_sig_of_borderedArea_lt {g g₀ k : ℕ} (D : CutSurfaceDatum g g₀ k)
    (harea : borderedArea g₀ k < 2 * Real.pi * ((g : ℝ) - 1)) (i : Fin D.numComp) :
    D.compGenus i ≠ g₀ ∨ D.compBoundary i ≠ k := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hgi, hbi⟩
  have hsingle : ∑ j : Fin D.numComp, D.compBoundary j =
      D.compBoundary i + ∑ j ∈ Finset.univ.erase i, D.compBoundary j :=
    (Finset.add_sum_erase Finset.univ D.compBoundary (Finset.mem_univ i)).symm
  have herase_zero : ∑ j ∈ Finset.univ.erase i, D.compBoundary j = 0 := by
    have hb := D.boundary_sum_eq
    omega
  have hq1 : D.numComp = 1 := by
    by_contra hne1
    have hgt1 : 1 < D.numComp := by have := D.one_le_numComp; omega
    obtain ⟨j, hj_ne⟩ : ∃ j : Fin D.numComp, j ≠ i := by
      by_cases hi0 : i.1 = 0
      · exact ⟨⟨1, hgt1⟩, fun h ↦ by
          have hv : (1 : ℕ) = i.1 := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
    have hj_le : D.compBoundary j ≤ ∑ r ∈ Finset.univ.erase i, D.compBoundary r :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)
    have := D.one_le_compBoundary j
    omega
  have hi0 : ∑ j : Fin D.numComp, (2 * D.compGenus j + D.compBoundary j - 2) =
      2 * D.compGenus i + D.compBoundary i - 2 := by
    have he_sum := (Finset.add_sum_erase Finset.univ
      (fun j ↦ 2 * D.compGenus j + D.compBoundary j - 2) (Finset.mem_univ i)).symm
    have hrest : ∑ j ∈ Finset.univ.erase i, (2 * D.compGenus j + D.compBoundary j - 2) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjv := j.2; have hiv := i.2
      have hv_ne : j.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
      omega
    omega
  have heul := D.euler_sum_eq
  rw [hi0, hgi, hbi] at heul
  have hce : 1 ≤ 2 * (g₀ : ℤ) - 2 + (k : ℤ) := by
    have h := D.comp_euler_pos i; rwa [hgi, hbi] at h
  have h2gk : 3 ≤ 2 * g₀ + k := by omega
  have hg2 : 2 ≤ g := by omega
  have hba : borderedArea g₀ k = 2 * Real.pi * ((g : ℝ) - 1) := by
    rw [borderedArea_eq]
    have hz : 2 * (2 * (g₀ : ℤ) - 2 + (k : ℤ)) = 2 * ((g : ℤ) - 1) := by omega
    have hr : 2 * (2 * (g₀ : ℝ) - 2 + (k : ℝ)) = 2 * ((g : ℝ) - 1) := by exact_mod_cast hz
    nlinarith [Real.pi_pos, hr]
  linarith

/-! ### 4. Atomic Published Pillars: Wolpert Measure, Mirzakhani Volumes, and Cut-Surface Orbits -/

/-- **Wolpert's Global Fenchel–Nielsen Symplectic Measure Theorem**
(S. A. Wolpert, *The Fenchel–Nielsen deformation*, *Ann. of Math. (2)* **115** (1982), 501–528,
Theorem 1.3, DOI `10.2307/2007011`, MR0657237;
S. A. Wolpert, *On the Weil–Petersson geometry of the moduli space of curves*, *Amer. J. Math.*
**107** (1985), 969–997, Theorem 3.1, DOI `10.2307/2374363`, MR0796909;
M. Mirzakhani, *Simple geodesics and Weil–Petersson volumes of moduli spaces of bordered Riemann
surfaces*, *Invent. Math.* **167** (2007), 179–222, §3, DOI `10.1007/s00222-006-0013-2`, MR2264808):
In the stable Euler range `1 ≤ 2g - 2 + n` with `L ≥ 0`, `wpModuliMeasure g n L` satisfies
`IsWolpertGlobalMeasure g n L (wpModuliMeasure g n L)` (and at `n = 0`, admits a global
Fenchel–Nielsen chart covering `Set.range closedToBorderedTeichmuller`). -/
megatheorem wolpert_global_wp_measure (g n : ℕ)
    (heuler : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    IsWolpertGlobalMeasure g n L (wpModuliMeasure g n L)

-- Base-case check under standard Lean axioms for `IsWolpertGlobalMeasure` at `S_{0, 3}`.
example {L : Fin 3 → ℝ} {ν : Measure (BorderedModuliSpace 0 3 L)}
    (hν : IsWolpertGlobalMeasure 0 3 L ν) : wpVolume 0 3 L = 1 :=
  wpVolume_zero_three_of_isWolpertModuliMeasure
    (isWolpertModuliMeasure_of_isWolpertGlobalMeasure hν)

/-- **Wolpert's Closed-Surface Fenchel–Nielsen Symplectic Measure Theorem**
(S. Wolpert, *Ann. of Math. (2)* **115** (1982), 501–528, Theorem 1.3;
S. Wolpert, *Amer. J. Math.* **107** (1985), 969–997, Theorem 3.1;
P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser, 1992, Theorems 6.5.6
& 6.6.1):
For `g ≥ 2`, `wpMeasure g` satisfies `IsWolpertClosedMeasure g (wpMeasure g)`. -/
@[megatheorem_corollary]
theorem wolpert_closed_wp_measure (g : ℕ) (hg : 2 ≤ g) :
    IsWolpertClosedMeasure g (wpMeasure g) :=
  isWolpertClosedMeasure_of_isWolpertGlobalMeasure_zero hg
    (wolpert_global_wp_measure g 0 (by omega) 0 (fun i ↦ i.elim0))

/-- **Wolpert's Bordered Moduli Fenchel–Nielsen Symplectic Measure Theorem**
(S. Wolpert, *Ann. of Math. (2)* **115** (1982), 501–528, Theorem 1.3;
S. Wolpert, *Amer. J. Math.* **107** (1985), 969–997, Theorem 3.1;
M. Mirzakhani, *Invent. Math.* **167** (2007), 179–222, §3):
In the stable Euler range `1 ≤ 2g - 2 + n` with `L ≥ 0`, `wpModuliMeasure g n L` satisfies
`IsWolpertModuliMeasure g n L (wpModuliMeasure g n L)`. -/
@[megatheorem_corollary]
theorem wolpert_bordered_wp_measure (g n : ℕ)
    (heuler : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    IsWolpertModuliMeasure g n L (wpModuliMeasure g n L) :=
  isWolpertModuliMeasure_of_isWolpertGlobalMeasure (wolpert_global_wp_measure g n heuler L hL)

/-- **Closed-to-Cusped Weil–Petersson Volume Identification**
(S. Wolpert, *Amer. J. Math.* **107** (1985), 969–997, Theorem 3.1;
M. Mirzakhani, *Invent. Math.* **167** (2007), 179–222, §3.1):
For `g ≥ 2`, the closed Weil–Petersson volume `wpClosedVolume g` agrees with `wpCuspVolume g 0`,
proved from `wolpert_closed_wp_measure` and `wolpert_bordered_wp_measure` via
`wpClosedVolume_eq_wpCuspVolume_of_isWolpert`. -/
@[megatheorem_corollary]
theorem wolpert_closedVolume_eq_cuspVolume (g : ℕ) (hg : 2 ≤ g) :
    wpClosedVolume g = wpCuspVolume g 0 :=
  wpClosedVolume_eq_wpCuspVolume_of_isWolpert
    (wolpert_closed_wp_measure g hg)
    (wolpert_bordered_wp_measure g 0 (by omega) 0 (fun i ↦ i.elim0))

/-- **Mirzakhani's Weil–Petersson Volume Polynomial Theorem**
(M. Mirzakhani, *Invent. Math.* **167** (2007), 179–222, Theorem 1.1;
M. Mirzakhani, *J. Differential Geom.* **94** (2013), 267–300, Lemma 3.2):
In the stable Euler range `1 ≤ 2g - 2 + n`, `wpVolume g n L` is a polynomial in `L_i²` with
positive rational coefficients `q α` (`α ∈ wpMultiIndices g n`) scaled by
`π^{2(3g - 3 + n - |α|)}`, satisfying the recursive coefficient upper bound against
`wpCuspVolume g n`. -/
megatheorem mirzakhani_wpVolume_polynomial (g n : ℕ)
    (heuler : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)) :
    ∃ q : (Fin n → ℕ) → ℚ,
      (∀ α ∈ wpMultiIndices g n, 0 < q α) ∧
      (∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
        wpVolume g n L = ∑ α ∈ wpMultiIndices g n,
          (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) * ∏ i, L i ^ (2 * α i)) ∧
      (∀ α ∈ wpMultiIndices g n,
        (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) *
          (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ)) ≤
            wpCuspVolume g n)

/-- **Mirzakhani–Zograf Large-Genus Asymptotic for Normalized Volume-Polynomial Coefficients**
(M. Mirzakhani and P. Zograf, *Towards large genus asymptotics of intersection numbers on moduli
spaces of curves*, *Geom. Funct. Anal.* **25** (2015), 1258–1289, Theorems 1.1 & 1.2,
DOI `10.1007/s00039-015-0336-5`, MR3385633;
M. Mirzakhani, *J. Differential Geom.* **94** (2013), 267–300, Lemma 3.2):
There exists a universal constant `α_MZ > 0` such that for fixed `n ≥ 0`, every normalized
coefficient of `wpVolume g n L` (`g ≥ 1`, `1 ≤ 2g - 2 + n`, `α ∈ wpMultiIndices g n`) equals
`(α_MZ / √g) (2g + n - 3)! (4π²)^{2g + n - 3} (1 + O_n((1 + |α|²) / g))`. -/
megatheorem mirzakhaniZograf_wpCoeff_asymptotic :
    ∃ α_MZ : ℝ, 0 < α_MZ ∧ ∀ n : ℕ, ∃ C_n : ℝ, 0 < C_n ∧
      ∀ g : ℕ, 1 ≤ g → 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ) →
        ∀ q : (Fin n → ℕ) → ℚ,
          (∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
            wpVolume g n L = ∑ α ∈ wpMultiIndices g n,
              (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) * ∏ i, L i ^ (2 * α i)) →
          ∀ α ∈ wpMultiIndices g n,
            |((q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) *
                (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ))) /
              ((α_MZ / Real.sqrt g) * ((2 * g + n - 3).factorial : ℝ) *
                (4 * Real.pi ^ 2) ^ (2 * g + n - 3)) - 1| ≤
              C_n * (1 + (∑ i, (α i : ℝ)) ^ 2) / (g : ℝ)

private lemma wpVolume_poly_eval_zero {g n : ℕ} {q : (Fin n → ℕ) → ℚ}
    (hpoly : ∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
      wpVolume g n L = ∑ α ∈ wpMultiIndices g n,
        (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) * ∏ i, L i ^ (2 * α i)) :
    wpCuspVolume g n = (q 0 : ℝ) * Real.pi ^ (2 * fnDim g n) := by
  rw [wpCuspVolume_eq, hpoly 0 (fun _ ↦ le_rfl), Finset.sum_eq_single (0 : Fin n → ℕ)]
  · simp
  · intro α _ hα0
    obtain ⟨i, hi⟩ : ∃ i : Fin n, α i ≠ 0 := by
      by_contra hall; push Not at hall; exact hα0 (funext hall)
    have h0p : (∏ j : Fin n, (0 : Fin n → ℝ) j ^ (2 * α j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow (by omega : 2 * α i ≠ 0)])
    rw [h0p, mul_zero]
  · intro hnot; exact (hnot (by simp)).elim

/-- **Mirzakhani–Zograf Polynomial Coefficient Lower Bound**
(M. Mirzakhani and P. Zograf, *Geom. Funct. Anal.* **25** (2015), 1258–1289, Theorem 1.1;
M. Mirzakhani and B. Petri, *Comment. Math. Helv.* **94** (2019), 869–889, Proposition 3.1):
For fixed `n ≥ 1`, normalized Weil–Petersson polynomial coefficients satisfy the uniform
`1 - O_n(|α|² / g)` lower bound against `wpCuspVolume g n`. -/
@[megatheorem_corollary]
theorem mirzakhaniZograf_coeff_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ g : ℕ, 1 ≤ g → ∀ q : (Fin n → ℕ) → ℚ,
      (∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
        wpVolume g n L = ∑ α ∈ wpMultiIndices g n,
          (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) * ∏ i, L i ^ (2 * α i)) →
      ∀ α ∈ wpMultiIndices g n,
        (1 - K * ((∑ i, (α i : ℝ)) ^ 2 / (g : ℝ))) * wpCuspVolume g n ≤
          (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) *
            (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ)) := by
  obtain ⟨α_MZ, hαMZ, hasymp⟩ := mirzakhaniZograf_wpCoeff_asymptotic
  obtain ⟨C_n, hCn, hbound⟩ := hasymp n
  refine ⟨3 * C_n, by positivity, fun g hg q hpoly α hα ↦ ?_⟩
  have heuler : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ) := by omega
  obtain ⟨q₁, hq₁_pos, hpoly₁, -⟩ := mirzakhani_wpVolume_polynomial g n heuler
  -- Uniqueness of polynomial coefficients on `wpMultiIndices g n` guarantees `q α = q₁ α > 0`.
  have hq_eq : ∀ β ∈ wpMultiIndices g n, q β = q₁ β := by
    let c : (Fin n → ℕ) → ℝ := fun β ↦
      if β ∈ wpMultiIndices g n then
        ((q β : ℝ) - (q₁ β : ℝ)) * Real.pi ^ (2 * (fnDim g n - ∑ i, β i))
      else 0
    have hc0 : ∀ β ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (fnDim g n + 1)), c β = 0 :=
      even_poly_zero_nd n (fnDim g n) c fun L hL ↦ by
        have hdiff : ∑ β ∈ wpMultiIndices g n,
            ((q β : ℝ) - (q₁ β : ℝ)) * Real.pi ^ (2 * (fnDim g n - ∑ i, β i)) *
              ∏ i, L i ^ (2 * β i) = 0 := by
          have h1 := (hpoly L hL).symm.trans (hpoly₁ L hL)
          have hsub : (∑ β ∈ wpMultiIndices g n,
              (q β : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, β i)) * ∏ i, L i ^ (2 * β i)) -
              ∑ β ∈ wpMultiIndices g n,
                (q₁ β : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, β i)) * ∏ i, L i ^ (2 * β i) = 0 :=
            sub_eq_zero.mpr h1
          rw [← Finset.sum_sub_distrib] at hsub
          simpa [sub_mul] using hsub
        rw [← hdiff]
        have hsum_eq : ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (fnDim g n + 1)),
            c α * ∏ i, L i ^ (2 * α i) =
            ∑ β ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (fnDim g n + 1))).filter
              (fun α ↦ α ∈ wpMultiIndices g n),
              ((q β : ℝ) - (q₁ β : ℝ)) * Real.pi ^ (2 * (fnDim g n - ∑ i, β i)) *
                ∏ i, L i ^ (2 * β i) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          by_cases hα' : α ∈ wpMultiIndices g n
          · simp only [c, hα', ↓reduceIte]
          · simp only [c, hα', ↓reduceIte, zero_mul]
        rw [hsum_eq]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext β; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hβ ↦ Finset.filter_subset _ _ hβ
    intro β hβ
    have hmem : β ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (fnDim g n + 1)) :=
      Finset.filter_subset _ _ hβ
    have h0 := hc0 β hmem
    simp only [c, hβ, ↓reduceIte] at h0
    have hsub0 : (q β : ℝ) - (q₁ β : ℝ) = 0 :=
      (mul_eq_zero.mp h0).resolve_right (by positivity)
    exact Rat.cast_injective (sub_eq_zero.mp hsub0)
  have hcα_pos : 0 < (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) *
      (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ)) := by
    rw [hq_eq α hα]
    have hqpos : (0 : ℝ) < (q₁ α : ℝ) := Rat.cast_pos.mpr (hq₁_pos α hα)
    have hprod : 0 < ∏ i : Fin n, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ) :=
      Finset.prod_pos fun i _ ↦ mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    positivity
  have hcusp_pos : 0 < wpCuspVolume g n := by
    rw [wpVolume_poly_eval_zero hpoly, hq_eq 0 (by simp)]
    have hq0 : (0 : ℝ) < (q₁ 0 : ℝ) := Rat.cast_pos.mpr (hq₁_pos 0 (by simp))
    positivity
  by_cases hα0 : α = 0
  · subst hα0
    have hval := wpVolume_poly_eval_zero hpoly
    simp [hval]
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, α i ≠ 0 := by
      by_contra hall; push Not at hall; exact hα0 (funext hall)
    set S : ℝ := ∑ i : Fin n, (α i : ℝ)
    have hS1 : 1 ≤ S := by
      have hi1 : (1 : ℝ) ≤ (α i₀ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi₀
      exact hi1.trans (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (α j)) (Finset.mem_univ i₀))
    have hS2 : 1 ≤ S ^ 2 := by nlinarith
    set A : ℝ := (α_MZ / Real.sqrt g) * ((2 * g + n - 3).factorial : ℝ) *
      (4 * Real.pi ^ 2) ^ (2 * g + n - 3)
    have hA_pos : 0 < A := by
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
      have hfac : (0 : ℝ) < ((2 * g + n - 3).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    set x : ℝ := S ^ 2 / (g : ℝ)
    have hx_pos : 0 < x := div_pos (by positivity) (by exact_mod_cast hg)
    by_cases hneg : 1 - 3 * C_n * x ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg hcusp_pos.le).trans hcα_pos.le
    · push Not at hneg
      have h0_bound := hbound g hg heuler q hpoly 0 (by simp)
      have hα_bound := hbound g hg heuler q hpoly α hα
      have h0_eq : (q 0 : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i : Fin n, (0 : Fin n → ℕ) i)) *
          (∏ i : Fin n, (2 : ℝ) ^ (2 * (0 : Fin n → ℕ) i) *
            ((2 * (0 : Fin n → ℕ) i + 1).factorial : ℝ)) = wpCuspVolume g n := by
        simpa using (wpVolume_poly_eval_zero hpoly).symm
      rw [h0_eq] at h0_bound
      have h0_upper : wpCuspVolume g n ≤ A * (1 + C_n * x) := by
        have h1 : wpCuspVolume g n / A - 1 ≤ C_n / (g : ℝ) := by
          simpa [A] using (abs_le.mp h0_bound).2
        have h2 : C_n / (g : ℝ) ≤ C_n * x := by
          rw [show C_n * x = C_n * S ^ 2 / (g : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        have h3 : wpCuspVolume g n / A ≤ 1 + C_n * x := by linarith
        exact (div_le_iff₀ hA_pos).mp h3 |>.trans_eq (by ring)
      have hα_lower : A * (1 - 2 * C_n * x) ≤
          (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) *
            (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ)) := by
        have h1 : -(C_n * (1 + S ^ 2) / (g : ℝ)) ≤
            ((q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) *
              (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ))) / A - 1 := by
          simpa [A, S] using (abs_le.mp hα_bound).1
        have h2 : C_n * (1 + S ^ 2) / (g : ℝ) ≤ 2 * C_n * x := by
          rw [show 2 * C_n * x = C_n * (2 * S ^ 2) / (g : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        have h3 : 1 - 2 * C_n * x ≤
            ((q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) *
              (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ))) / A := by linarith
        simpa [mul_comm] using (le_div_iff₀ hA_pos).mp h3
      have hprod_le : (1 - 3 * C_n * x) * (1 + C_n * x) ≤ 1 - 2 * C_n * x := by
        nlinarith [sq_nonneg (C_n * x)]
      calc
        (1 - 3 * C_n * x) * wpCuspVolume g n ≤ (1 - 3 * C_n * x) * (A * (1 + C_n * x)) :=
          mul_le_mul_of_nonneg_left h0_upper hneg.le
        _ = A * ((1 - 3 * C_n * x) * (1 + C_n * x)) := by ring
        _ ≤ A * (1 - 2 * C_n * x) := mul_le_mul_of_nonneg_left hprod_le hA_pos.le
        _ ≤ _ := hα_lower

/-- **Mirzakhani–Zograf Large-Genus Cusped Volume Asymptotic**
(M. Mirzakhani and P. Zograf, *Geom. Funct. Anal.* **25** (2015), 1258–1289, Theorem 1.2):
There exists a universal constant `α_MZ > 0` such that for fixed `n ≥ 0`,
`wpCuspVolume g n = (α_MZ / √g) (2g + n - 3)! (4π²)^{2g + n - 3} (1 + O_n(1 / g))`. -/
@[megatheorem_corollary]
theorem mirzakhaniZograf_cuspVolume_asymptotic :
    ∃ α_MZ : ℝ, 0 < α_MZ ∧ ∀ n : ℕ, ∃ C_n : ℝ, 0 < C_n ∧ ∀ g : ℕ, 2 ≤ g →
      |wpCuspVolume g n /
        ((α_MZ / Real.sqrt g) * ((2 * g + n - 3).factorial : ℝ) *
          (4 * Real.pi ^ 2) ^ (2 * g + n - 3)) - 1| ≤ C_n / (g : ℝ) := by
  obtain ⟨α_MZ, hαMZ, hasymp⟩ := mirzakhaniZograf_wpCoeff_asymptotic
  refine ⟨α_MZ, hαMZ, fun n ↦ ?_⟩
  obtain ⟨C_n, hCn, hbound⟩ := hasymp n
  refine ⟨C_n, hCn, fun g hg ↦ ?_⟩
  obtain ⟨q, -, hpoly, -⟩ := mirzakhani_wpVolume_polynomial g n (by omega)
  have h0 := hbound g (by omega) (by omega) q hpoly 0 (by simp)
  simpa [wpVolume_poly_eval_zero hpoly] using h0

/-- **Uniform Genus-Trading Cusped Volume Bound**
(M. Mirzakhani, *J. Differential Geom.* **94** (2013), 267–300, Lemma 3.3):
There exists a universal constant `C_trade > 0` such that `wpCuspVolume g n ≤ C_trade *
mirzakhaniRefVol (2g + n - 2)` across the entire stable Euler range `1 ≤ 2g - 2 + n`. -/
megatheorem mirzakhani_cuspVolume_le_refVol :
    ∃ C_trade : ℝ, 0 < C_trade ∧ ∀ g n : ℕ, 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ) →
      wpCuspVolume g n ≤ C_trade * mirzakhaniRefVol (2 * g + n - 2)

/-- **Change-of-Coordinates Classification of Ordered Multicurve Orbits**
(B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series **49**,
Princeton University Press, 2012, §1.3.1–§1.3.2, pp. 37–39, ISBN `978-0-691-14794-9`,
DOI `10.1515/9781400839049`, MR2850125;
P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
Birkhäuser, 1992, Theorem 4.2.4, DOI `10.1007/978-0-8176-4992-0`):
For `g ≥ 2` and `r ≥ 1`, every connected double-incident cut specification
`S : MulticurveCutSpec g r` is realized by an ordered `r`-multicurve `γ₀`, and every
pairwise-disjoint ordered simple closed geodesic `r`-tuple `c` on `X : ModuliSpace g` admits a
valid cut specification `S` classifying its `Mod_g`-orbit. -/
megatheorem farb_margalit_multicurve_change_of_coordinates (g r : ℕ) (hg : 2 ≤ g) (hr : 1 ≤ r) :
    (∀ S : MulticurveCutSpec g r, IsConnectedMulticurveCutSpec S →
      ∃ γ₀ : Fin r → PrimitiveEssentialCurve g, HasMulticurveCutSpec γ₀ S) ∧
    (∀ (X : ModuliSpace g) (c : Fin r → UnorientedPrimitiveGeodesic X),
      Injective c →
      (∀ i, IsSimpleUnoriented (c i)) →
      (∀ i j, i ≠ j →
        Disjoint (unorientedGeodesicImage (c i)) (unorientedGeodesicImage (c j))) →
      ∃ S : MulticurveCutSpec g r, IsConnectedMulticurveCutSpec S ∧
        ∀ γ₀ : Fin r → PrimitiveEssentialCurve g,
          HasMulticurveCutSpec γ₀ S → c ∈ orderedGeodesicOrbit γ₀ X)

/-- **Change-of-Coordinates Classification of Separating Simple Curve Orbits**
(B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series **49**,
Princeton University Press, 2012, §1.3.1):
Separating simple closed curves on `Σ_g` (`g ≥ 2`) decompose into pairwise disjoint `Mod_g`-orbits
indexed by `k ∈ [1, g / 2]` with topological cut specification `sepCutSpec g k`. -/
@[megatheorem_corollary]
theorem farb_margalit_separating_curve_orbits (g : ℕ) (hg : 2 ≤ g) :
    ∃ γ_sep : ℕ → Fin 1 → PrimitiveEssentialCurve g,
      (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkg : k ≤ g / 2),
        HasMulticurveCutSpec (γ_sep k) (sepCutSpec g k hg hk1 hkg)) ∧
      ∀ X : ModuliSpace g,
        (∀ k₁ ∈ Finset.Icc 1 (g / 2), ∀ k₂ ∈ Finset.Icc 1 (g / 2), k₁ ≠ k₂ →
          Disjoint ((fun c : Fin 1 → UnorientedPrimitiveGeodesic X ↦ c 0) ''
              orderedGeodesicOrbit (γ_sep k₁) X)
            ((fun c : Fin 1 → UnorientedPrimitiveGeodesic X ↦ c 0) ''
              orderedGeodesicOrbit (γ_sep k₂) X)) ∧
        {δ : UnorientedPrimitiveGeodesic X | IsSeparatingSimpleUnoriented δ} =
          ⋃ k ∈ Finset.Icc 1 (g / 2),
            (fun c : Fin 1 → UnorientedPrimitiveGeodesic X ↦ c 0) ''
              orderedGeodesicOrbit (γ_sep k) X := by
  obtain ⟨hex, hclass⟩ := farb_margalit_multicurve_change_of_coordinates g 1 hg le_rfl
  obtain ⟨γ_nsep, hγ_nsep⟩ :=
    hex (nonsepCutSpec g hg) (isConnectedMulticurveCutSpec_nonsepCutSpec g hg)
  let γ_sep : ℕ → Fin 1 → PrimitiveEssentialCurve g := fun k ↦
    if hk : 1 ≤ k ∧ k ≤ g / 2 then
      (hex (sepCutSpec g k hg hk.1 hk.2)
        (isConnectedMulticurveCutSpec_sepCutSpec g k hg hk.1 hk.2)).choose
    else γ_nsep
  have hγ_sep : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkg : k ≤ g / 2),
      HasMulticurveCutSpec (γ_sep k) (sepCutSpec g k hg hk1 hkg) := fun k hk1 hkg ↦ by
    simp only [γ_sep, hk1, hkg, and_self, ↓reduceDIte]
    exact (hex (sepCutSpec g k hg hk1 hkg)
      (isConnectedMulticurveCutSpec_sepCutSpec g k hg hk1 hkg)).choose_spec
  refine ⟨γ_sep, hγ_sep, fun X ↦ ⟨fun k₁ hk₁ k₂ hk₂ hne ↦ ?_, ?_⟩⟩
  · rw [Finset.mem_Icc] at hk₁ hk₂
    refine Set.disjoint_left.mpr fun δ ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩ ↦ hne <|
      eq_of_mem_sepCutSpec_both (hγ_sep k₁ hk₁.1 hk₁.2) (hγ_sep k₂ hk₂.1 hk₂.2) hc₁ hc₂
        (h1.trans h2.symm)
  · ext δ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Finset.mem_Icc]
    constructor
    · intro hδ
      have hsimp : IsSimpleUnoriented δ := (isSeparatingSimpleUnoriented_iff δ).mp hδ |>.1
      obtain ⟨S, hS, hmem⟩ := hclass X (fun _ ↦ δ) (fun i j _ ↦ Subsingleton.elim i j)
        (fun _ ↦ hsimp) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
      rcases classify_cutSpec_one hg S hS with ⟨e, hG, hB⟩ | ⟨k, hk1, hkg, e, hG, hB⟩
      · have hS' := hasMulticurveCutSpec_one_of_equiv hγ_nsep e hG hB
        have hns := isNonseparating_of_nonsepCutSpec hγ_nsep (hmem γ_nsep hS')
        exact ((isSeparatingSimpleUnoriented_iff δ).mp hδ).2
          ((isNonseparatingSimpleUnoriented_iff δ).mp hns).2 |>.elim
      · have hS' := hasMulticurveCutSpec_one_of_equiv (hγ_sep k hk1 hkg) e hG hB
        exact ⟨k, ⟨hk1, hkg⟩, fun _ ↦ δ, hmem (γ_sep k) hS', rfl⟩
    · rintro ⟨k, ⟨hk1, hkg⟩, c, hc, rfl⟩
      exact isSeparating_of_sepCutSpec (hγ_sep k hk1 hkg) hc

/-- **Change-of-Coordinates Transitivity on Non-Separating Simple Curves**
(B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series **49**,
Princeton University Press, 2012, §1.3.1):
Non-separating simple closed curves on `Σ_g` (`g ≥ 2`) form a single `Mod_g`-orbit with cut
specification `nonsepCutSpec g`. -/
@[megatheorem_corollary]
theorem farb_margalit_nonseparating_curve_orbit (g : ℕ) (hg : 2 ≤ g) :
    ∃ γ_nsep : Fin 1 → PrimitiveEssentialCurve g,
      HasMulticurveCutSpec γ_nsep (nonsepCutSpec g hg) ∧
      ∀ X : ModuliSpace g,
        (fun c : Fin 1 → UnorientedPrimitiveGeodesic X ↦ c 0) '' orderedGeodesicOrbit γ_nsep X =
          {δ : UnorientedPrimitiveGeodesic X | IsNonseparatingSimpleUnoriented δ} := by
  obtain ⟨hex, hclass⟩ := farb_margalit_multicurve_change_of_coordinates g 1 hg le_rfl
  obtain ⟨γ_nsep, hγ_nsep⟩ :=
    hex (nonsepCutSpec g hg) (isConnectedMulticurveCutSpec_nonsepCutSpec g hg)
  refine ⟨γ_nsep, hγ_nsep, fun X ↦ ?_⟩
  ext δ; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact isNonseparating_of_nonsepCutSpec hγ_nsep hc
  · intro hδ
    have hsimp : IsSimpleUnoriented δ := (isNonseparatingSimpleUnoriented_iff δ).mp hδ |>.1
    obtain ⟨S, hS, hmem⟩ := hclass X (fun _ ↦ δ) (fun i j _ ↦ Subsingleton.elim i j)
      (fun _ ↦ hsimp) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    rcases classify_cutSpec_one hg S hS with ⟨e, hG, hB⟩ | ⟨k, hk1, hkg, e, hG, hB⟩
    · have hS' := hasMulticurveCutSpec_one_of_equiv hγ_nsep e hG hB
      exact ⟨fun _ ↦ δ, hmem γ_nsep hS', rfl⟩
    · obtain ⟨γ_k, hγ_k⟩ := hex (sepCutSpec g k hg hk1 hkg)
        (isConnectedMulticurveCutSpec_sepCutSpec g k hg hk1 hkg)
      have hS' := hasMulticurveCutSpec_one_of_equiv hγ_k e hG hB
      have hsep := isSeparating_of_sepCutSpec hγ_k (hmem γ_k hS')
      exact (((isSeparatingSimpleUnoriented_iff δ).mp hsep).2
        ((isNonseparatingSimpleUnoriented_iff δ).mp hδ).2).elim

/-! ### 5. Volume-Growth and Positivity Corollaries -/

/-- Polynomial expansion of `wpVolume g n L` with positive rational coefficients and upper
coefficient bounds in terms of `wpCuspVolume g n` (Mirzakhani 2007 Theorem 1.1; Mirzakhani 2013
Lemma 3.2). -/
@[megatheorem_corollary]
theorem exists_wpVolume_polynomial {g n : ℕ} (h : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)) :
    ∃ q : (Fin n → ℕ) → ℚ,
      (∀ α ∈ wpMultiIndices g n, 0 < q α) ∧
      (∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
        wpVolume g n L = ∑ α ∈ wpMultiIndices g n,
          (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) * ∏ i, L i ^ (2 * α i)) ∧
      (∀ α ∈ wpMultiIndices g n,
        (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) *
          (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ)) ≤ wpCuspVolume g n) :=
  mirzakhani_wpVolume_polynomial g n h

/-- Uniform large-genus lower bound on the coefficients of `wpVolume g n L`
(Mirzakhani–Zograf 2015 Theorem 1.1). -/
@[megatheorem_corollary]
theorem exists_wpVolume_coeff_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ g : ℕ, 1 ≤ g → ∀ q : (Fin n → ℕ) → ℚ,
      (∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
        wpVolume g n L = ∑ α ∈ wpMultiIndices g n,
          (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) * ∏ i, L i ^ (2 * α i)) →
      ∀ α ∈ wpMultiIndices g n,
        (1 - K * ((∑ i, (α i : ℝ)) ^ 2 / (g : ℝ))) * wpCuspVolume g n ≤
          (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) *
            (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ)) :=
  mirzakhaniZograf_coeff_lower_bound n hn

@[megatheorem_corollary]
private lemma exists_cusp_monomial {g n : ℕ} (h : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)) :
    ∃ q₀ : ℚ, 0 < q₀ ∧ wpCuspVolume g n = (q₀ : ℝ) * Real.pi ^ (2 * fnDim g n) ∧
      ∀ {L : Fin n → ℝ}, (∀ i, 0 ≤ L i) → wpCuspVolume g n ≤ wpVolume g n L := by
  obtain ⟨q, hq_pos, hpoly, -⟩ := exists_wpVolume_polynomial h
  have h0_mem : (0 : Fin n → ℕ) ∈ wpMultiIndices g n := by simp
  have hcusp : wpCuspVolume g n = (q 0 : ℝ) * Real.pi ^ (2 * fnDim g n) := by
    rw [wpCuspVolume_eq, hpoly 0 (fun _ ↦ le_refl 0), Finset.sum_eq_single (0 : Fin n → ℕ)]
    · simp
    · intro α _ hα0
      obtain ⟨i, hi⟩ : ∃ i : Fin n, α i ≠ 0 := by
        by_contra hall; push Not at hall; exact hα0 (funext hall)
      have h0p : (∏ j : Fin n, (0 : Fin n → ℝ) j ^ (2 * α j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow (by omega : 2 * α i ≠ 0)])
      rw [h0p, mul_zero]
    · exact fun hnot ↦ (hnot h0_mem).elim
  refine ⟨q 0, hq_pos 0 h0_mem, hcusp, fun {L} hL ↦ ?_⟩
  rw [hcusp, hpoly L hL]
  simpa using Finset.single_le_sum
    (f := fun α ↦ (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) * ∏ i, L i ^ (2 * α i))
    (fun α hα ↦ mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (hq_pos α hα).le) (by positivity))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hL i) _)) h0_mem

/-- In the stable Euler range `1 ≤ 2g - 2 + n`, `wpCuspVolume g n` is strictly positive. -/
@[megatheorem_corollary]
theorem wpCuspVolume_pos {g n : ℕ} (h : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)) :
    0 < wpCuspVolume g n := by
  obtain ⟨q₀, hq₀, hcusp, -⟩ := exists_cusp_monomial h
  exact hcusp ▸ mul_pos (Rat.cast_pos.mpr hq₀) (by positivity)

/-- For any nonnegative boundary-length vector `L ≥ 0` in the stable range,
`wpCuspVolume g n ≤ wpVolume g n L`. -/
@[megatheorem_corollary]
theorem wpCuspVolume_le_wpVolume {g n : ℕ} (h : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ))
    {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) :
    wpCuspVolume g n ≤ wpVolume g n L :=
  (exists_cusp_monomial h).choose_spec.2.2 hL

/-- In the stable Euler range with `L ≥ 0`, `wpModuliMeasure g n L` has finite total mass. -/
@[megatheorem_corollary]
theorem wpModuliMeasure_univ_ne_top {g n : ℕ} (h : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ))
    {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) :
    wpModuliMeasure g n L Set.univ ≠ ⊤ := by
  intro htop
  have hpos := (wpCuspVolume_pos h).trans_le (wpCuspVolume_le_wpVolume h hL)
  rw [wpVolume_eq, htop, ENNReal.toReal_top] at hpos
  exact lt_irrefl 0 hpos

/-- For `2 ≤ g`, `wpClosedVolume g` agrees with `wpCuspVolume g 0`. -/
@[megatheorem_corollary]
theorem wpClosedVolume_eq_wpCuspVolume {g : ℕ} (hg : 2 ≤ g) :
    wpClosedVolume g = wpCuspVolume g 0 :=
  wolpert_closedVolume_eq_cuspVolume g hg

/-- For `2 ≤ g`, the closed Weil–Petersson volume `wpClosedVolume g` is strictly positive. -/
@[megatheorem_corollary]
theorem wpClosedVolume_pos {g : ℕ} (hg : 2 ≤ g) : 0 < wpClosedVolume g :=
  wpClosedVolume_eq_wpCuspVolume hg ▸ wpCuspVolume_pos (by omega)

/-- For `2 ≤ g`, the Weil–Petersson measure on `ModuliSpace g` has finite total mass. -/
@[megatheorem_corollary]
theorem wpMeasure_univ_ne_top {g : ℕ} (hg : 2 ≤ g) : wpMeasure g Set.univ ≠ ⊤ := by
  intro htop
  have hpos := wpClosedVolume_pos hg
  rw [wpClosedVolume_eq, htop, ENNReal.toReal_top] at hpos
  exact lt_irrefl 0 hpos

/-- Unconditional `S_{0, 3}` base case `wpVolume 0 3 L = 1` for `L ≥ 0`. -/
@[megatheorem_corollary]
theorem wpVolume_zero_three {L : Fin 3 → ℝ} (hL : ∀ i, 0 ≤ L i) :
    wpVolume 0 3 L = 1 :=
  wpVolume_zero_three_of_isWolpertModuliMeasure (wolpert_bordered_wp_measure 0 3 (by decide) L hL)

private lemma hasDerivAt_power_div_fac (m : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ z ^ (m + 1) / ((m + 1).factorial : ℝ))
      (x ^ m / (m.factorial : ℝ)) x := by
  have hd := (hasDerivAt_pow (m + 1) x).div_const (((m + 1).factorial : ℝ))
  have hval : ((m + 1 : ℕ) : ℝ) * x ^ m / ((m + 1).factorial : ℝ) =
      x ^ m / (m.factorial : ℝ) := by
    rw [Nat.factorial_succ m, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
  simpa only [Nat.add_sub_cancel, hval] using hd

private lemma hasDerivAt_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (x : ℝ) (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun z ↦ ∑ i ∈ s, f i z) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma sum_odd_taylor_le_sinh :
    ∀ (M : ℕ) {y : ℝ}, 0 ≤ y →
      ∑ k ∈ Finset.range M, y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) ≤ Real.sinh y
  | 0, y, hy => by simpa using Real.sinh_nonneg_iff.mpr hy
  | M + 1, y, hy => by
    have hcosh : ∀ x : ℝ, 0 ≤ x →
        0 ≤ Real.cosh x - ∑ k ∈ Finset.range (M + 1), x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
      let gfn : ℝ → ℝ := fun x ↦
        Real.cosh x - ∑ k ∈ Finset.range (M + 1), x ^ (2 * k) / ((2 * k).factorial : ℝ)
      have hg_deriv : ∀ x : ℝ, HasDerivAt gfn
          (Real.sinh x -
            ∑ j ∈ Finset.range M, x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) x := by
        intro x
        have hsum : HasDerivAt
            (fun z ↦ ∑ k ∈ Finset.range (M + 1), z ^ (2 * k) / ((2 * k).factorial : ℝ))
            (∑ j ∈ Finset.range M, x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) x := by
          have hfn : (fun z : ℝ ↦ ∑ k ∈ Finset.range (M + 1),
              z ^ (2 * k) / ((2 * k).factorial : ℝ)) =
            fun z ↦ 1 + ∑ j ∈ Finset.range M,
              z ^ (2 * j + 1 + 1) / ((2 * j + 1 + 1).factorial : ℝ) := by
            ext z
            rw [Finset.sum_range_succ']
            simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
            rw [add_comm]
            refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
            rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
          rw [hfn]
          exact HasDerivAt.const_add (1 : ℝ) <|
            hasDerivAt_sum_finset (Finset.range M)
              (fun j z ↦ z ^ (2 * j + 1 + 1) / ((2 * j + 1 + 1).factorial : ℝ))
              (fun j ↦ x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) x
              fun j _ ↦ hasDerivAt_power_div_fac (2 * j + 1) x
        exact (Real.hasDerivAt_cosh x).sub hsum
      have hmono : MonotoneOn gfn (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
          fun x hx ↦ by
            rw [(hg_deriv x).deriv]
            linarith [sum_odd_taylor_le_sinh M (interior_subset hx)]
      intro x hx
      have h0 : gfn 0 = 0 := by simp [gfn, Finset.sum_range_succ']
      simpa [gfn, h0] using hmono (Set.mem_Ici.mpr le_rfl) hx hx
    let ffn : ℝ → ℝ := fun x ↦
      Real.sinh x - ∑ k ∈ Finset.range (M + 1), x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
    have hf_deriv : ∀ x : ℝ, HasDerivAt ffn
        (Real.cosh x -
          ∑ k ∈ Finset.range (M + 1), x ^ (2 * k) / ((2 * k).factorial : ℝ)) x := by
      intro x
      have hsum := hasDerivAt_sum_finset (Finset.range (M + 1))
        (fun k z ↦ z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
        (fun k ↦ x ^ (2 * k) / ((2 * k).factorial : ℝ)) x
        fun k _ ↦ hasDerivAt_power_div_fac (2 * k) x
      exact (Real.hasDerivAt_sinh x).sub hsum
    have hmono : MonotoneOn ffn (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by rw [(hf_deriv x).deriv]; exact hcosh x (interior_subset hx)
    have h0 : ffn 0 = 0 := by simp [ffn]
    have hge := hmono (Set.mem_Ici.mpr le_rfl) hy hy
    rw [h0] at hge; dsimp only [ffn] at hge; linarith

private lemma sum_even_div_odd_fac_le_sinh_div (M : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∑ k ∈ Finset.range (M + 1), (L / 2) ^ (2 * k) / ((2 * k + 1).factorial : ℝ) ≤
      if L = 0 then 1 else Real.sinh (L / 2) / (L / 2) := by
  split_ifs with h0
  · subst h0; rw [Finset.sum_range_succ']; simp
  · have hy : 0 < L / 2 := half_pos (lt_of_le_of_ne hL (Ne.symm h0))
    rw [le_div_iff₀ hy, Finset.sum_mul]
    have hmul : (∑ x ∈ Finset.range (M + 1),
        (L / 2) ^ (2 * x) / ((2 * x + 1).factorial : ℝ) * (L / 2)) =
        ∑ x ∈ Finset.range (M + 1), (L / 2) ^ (2 * x + 1) / ((2 * x + 1).factorial : ℝ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [pow_succ, div_mul_eq_mul_div]
    rw [hmul]; exact sum_odd_taylor_le_sinh (M + 1) hy.le

private lemma sinh_div_le_exp_half {L : ℝ} (hL : 0 ≤ L) :
    (if L = 0 then (1 : ℝ) else Real.sinh (L / 2) / (L / 2)) ≤ Real.exp (L / 2) := by
  split_ifs with h0
  · subst h0; simp
  · have hy : 0 < L / 2 := half_pos (lt_of_le_of_ne hL (Ne.symm h0))
    rw [div_le_iff₀ hy]
    let kfn : ℝ → ℝ := fun y ↦ y * Real.cosh y - Real.sinh y
    have hk_deriv : ∀ y : ℝ, HasDerivAt kfn (y * Real.sinh y) y := by
      intro y
      have hp : HasDerivAt (fun z : ℝ ↦ z * Real.cosh z)
          (1 * Real.cosh y + y * Real.sinh y) y :=
        (hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)
      have hs := hp.sub (Real.hasDerivAt_sinh y)
      have hval : 1 * Real.cosh y + y * Real.sinh y - Real.cosh y = y * Real.sinh y := by ring
      rw [hval] at hs
      exact hs
    have hmono : MonotoneOn kfn (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ ↦ (hk_deriv y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hk_deriv y).differentiableAt.differentiableWithinAt)
        fun y hy_in ↦ by
          rw [(hk_deriv y).deriv]
          have hy0 : 0 ≤ y := interior_subset hy_in
          exact mul_nonneg hy0 (Real.sinh_nonneg_iff.mpr hy0)
    have hk0 : kfn 0 = 0 := by simp [kfn]
    have hkle : Real.sinh (L / 2) ≤ (L / 2) * Real.cosh (L / 2) := by
      have hge := hmono (Set.mem_Ici.mpr le_rfl) hy.le hy.le
      rw [hk0] at hge; dsimp only [kfn] at hge; linarith
    have hcexp : Real.cosh (L / 2) ≤ Real.exp (L / 2) := by
      rw [Real.cosh_eq]
      have hexp : Real.exp (-(L / 2)) ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    nlinarith

/-- Hyperbolic sine product upper bound on `wpVolume g n L` (Mirzakhani 2013 Lemma 3.2):
`V_{g, n}(L) ≤ V_{g, n} ∏_i sinh(L_i / 2) / (L_i / 2)`. -/
@[megatheorem_corollary]
theorem wpVolume_le_mul_prod_sinh_div {g n : ℕ} (h : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ))
    {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) :
    wpVolume g n L ≤
      wpCuspVolume g n * ∏ i, if L i = 0 then 1 else Real.sinh (L i / 2) / (L i / 2) := by
  obtain ⟨q, -, hpoly, hcoeff⟩ := exists_wpVolume_polynomial h
  have hcusp_pos : 0 ≤ wpCuspVolume g n := (wpCuspVolume_pos h).le
  rw [hpoly L hL]
  let term : (Fin n → ℕ) → ℝ := fun α ↦
    ∏ i : Fin n, (L i / 2) ^ (2 * α i) / ((2 * α i + 1).factorial : ℝ)
  have hterm_le : ∀ α ∈ wpMultiIndices g n,
      (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) * (∏ i, L i ^ (2 * α i)) ≤
        wpCuspVolume g n * term α := by
    intro α hα
    have hden_pos : 0 < ∏ i : Fin n, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ) :=
      Finset.prod_pos fun i _ ↦ mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hnum_nonneg : 0 ≤ ∏ i : Fin n, L i ^ (2 * α i) :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hL i) _
    have hdiv : term α =
        (∏ i, L i ^ (2 * α i)) /
          (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ)) := by
      dsimp only [term]; rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [div_pow, div_div]
    rw [hdiv, ← mul_div_assoc, le_div_iff₀ hden_pos]
    calc
      (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) * (∏ i, L i ^ (2 * α i)) *
          (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ)) =
        ((q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) *
          (∏ i, (2 : ℝ) ^ (2 * α i) * ((2 * α i + 1).factorial : ℝ))) *
          (∏ i, L i ^ (2 * α i)) := by ring
      _ ≤ wpCuspVolume g n * (∏ i, L i ^ (2 * α i)) :=
        mul_le_mul_of_nonneg_right (hcoeff α hα) hnum_nonneg
  calc
    (∑ α ∈ wpMultiIndices g n,
        (q α : ℝ) * Real.pi ^ (2 * (fnDim g n - ∑ i, α i)) * ∏ i, L i ^ (2 * α i)) ≤
      ∑ α ∈ wpMultiIndices g n, wpCuspVolume g n * term α := Finset.sum_le_sum hterm_le
    _ ≤ ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (fnDim g n + 1)),
          wpCuspVolume g n * term α := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun α _ _ ↦
        mul_nonneg hcusp_pos (Finset.prod_nonneg fun i _ ↦
          div_nonneg (pow_nonneg (div_nonneg (hL i) zero_le_two) _) (Nat.cast_nonneg _))
    _ = wpCuspVolume g n *
          ∏ i : Fin n, ∑ k ∈ Finset.range (fnDim g n + 1),
            (L i / 2) ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
      rw [← Finset.mul_sum]; congr 1
      exact (Finset.prod_univ_sum (fun _ : Fin n ↦ Finset.range (fnDim g n + 1))
        (fun (i : Fin n) (k : ℕ) ↦ (L i / 2) ^ (2 * k) / ((2 * k + 1).factorial : ℝ))).symm
    _ ≤ wpCuspVolume g n *
          ∏ i : Fin n, if L i = 0 then 1 else Real.sinh (L i / 2) / (L i / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hcusp_pos
      refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun k _ ↦
        div_nonneg (pow_nonneg (div_nonneg (hL i) zero_le_two) _) (Nat.cast_nonneg _)) fun i _ ↦ ?_
      exact sum_even_div_odd_fac_le_sinh_div (fnDim g n) (hL i)

/-- Exponential boundary-length upper bound `wpVolume g n L ≤ exp(ℓ(∂Σ)/2) * wpCuspVolume g n`
(Mirzakhani 2013 Lemma 3.2). -/
@[megatheorem_corollary]
theorem wpVolume_le_exp_half_sum_mul {g n : ℕ} (h : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ))
    {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) :
    wpVolume g n L ≤ Real.exp (totalBoundaryLength L / 2) * wpCuspVolume g n := by
  have hcusp_pos : 0 ≤ wpCuspVolume g n := (wpCuspVolume_pos h).le
  have hprod : (∏ i : Fin n, if L i = 0 then (1 : ℝ) else Real.sinh (L i / 2) / (L i / 2)) ≤
      Real.exp (totalBoundaryLength L / 2) := by
    calc
      (∏ i : Fin n, if L i = 0 then (1 : ℝ) else Real.sinh (L i / 2) / (L i / 2)) ≤
          ∏ i : Fin n, Real.exp (L i / 2) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ sinh_div_le_exp_half (hL i)
        split_ifs with h0
        · norm_num
        · have hy : 0 < L i / 2 := half_pos (lt_of_le_of_ne (hL i) (Ne.symm h0))
          exact div_nonneg (Real.sinh_nonneg_iff.mpr hy.le) hy.le
      _ = Real.exp (totalBoundaryLength L / 2) := by
        rw [← Real.exp_sum, totalBoundaryLength_eq, Finset.sum_div]
  calc
    wpVolume g n L ≤
        wpCuspVolume g n * ∏ i, if L i = 0 then 1 else Real.sinh (L i / 2) / (L i / 2) :=
      wpVolume_le_mul_prod_sinh_div h hL
    _ ≤ wpCuspVolume g n * Real.exp (totalBoundaryLength L / 2) :=
      mul_le_mul_of_nonneg_left hprod hcusp_pos
    _ = Real.exp (totalBoundaryLength L / 2) * wpCuspVolume g n := mul_comm _ _


/-- Mirzakhani–Zograf large-genus asymptotic expansion of `wpCuspVolume g n`
(Mirzakhani–Zograf 2015 Theorem 1.2). -/
@[megatheorem_corollary]
theorem exists_mirzakhaniZograf_asymptotic :
    ∃ α_MZ : ℝ, 0 < α_MZ ∧ ∀ n : ℕ, ∃ C_n : ℝ, 0 < C_n ∧ ∀ g : ℕ, 2 ≤ g →
      |wpCuspVolume g n /
        ((α_MZ / Real.sqrt g) * ((2 * g + n - 3).factorial : ℝ) *
          (4 * Real.pi ^ 2) ^ (2 * g + n - 3)) - 1| ≤ C_n / (g : ℝ) :=
  mirzakhaniZograf_cuspVolume_asymptotic

/-- Uniform upper bound comparing `wpCuspVolume g n` against `mirzakhaniRefVol (2g + n - 2)`
(Mirzakhani 2013 Lemma 3.3). -/
@[megatheorem_corollary]
theorem exists_wpCuspVolume_le_mirzakhaniRefVol :
    ∃ C_trade : ℝ, 0 < C_trade ∧ ∀ g n : ℕ, 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ) →
      wpCuspVolume g n ≤ C_trade * mirzakhaniRefVol (2 * g + n - 2) :=
  mirzakhani_cuspVolume_le_refVol

end PaperLib.WeilPetersson
