module

public import PaperLib.Geometry.Euclidean.SimplexMetric
public import PaperLib.Geometry.Euclidean.SimplexIncenter

import PaperLib.Geometry.Convex.Jung
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Euclidean.Simplex

/-!
# Blumenthal–Wahlin Theorem, Simplex Inscribing, and Gale's Theorems

This module develops Helly-based ball-enclosing criteria, simplex inscribing, exact metric radii
of equilateral simplices, and Gale's inscribing and enclosing theorems in finite-dimensional real
inner product spaces:

* **Blumenthal–Wahlin theorem**: `Set.subset_closedBall_of_forall_range_subset_closedBall`,
  `Set.subset_closedBall_of_forall_finset_card_le`, and
  `Set.subset_closedBall_of_forall_finset_card_eq`, reducing global containment in a closed ball of
  radius $r$ to containment of at most $\dim_{\mathbb{R}} E + 1$ points via
  `Convex.helly_theorem_compact'` and `Convex.helly_theorem_compact`.
* **Simplex inscribing**: `Set.IsInscribedInSimplex`, characterizing sets $P \subseteq \Delta(s)$
  that meet every facet $\Delta_{\{i\}^c}(s)$, together with opposite-facet equivalence
  `Set.isInscribedInSimplex_iff_faceOpposite` and self-inscribing of any positive-dimensional
  simplex `Set.closedSimplex_isInscribedInSimplex_self`.
* **Equilateral simplex radii**: exact closed-form formulas for the circumcenter, circumradius
  `Affine.Simplex.Equilateral.circumradius_eq`, altitude height
  `Affine.Simplex.Equilateral.height_eq`, inradius `Affine.Simplex.Equilateral.inradius_eq`, and
  diameter of an equilateral simplex with insphere diameter $1$
  (`Affine.Simplex.Equilateral.maxEdgeLength_of_two_mul_inradius_eq_one`).
* **Gale's inscribing theorem**: `Set.exists_equilateral_isInscribedInSimplex_of_diam_eq_one`,
  showing every closed subset $P$ of diameter $1$ in a finite-dimensional real inner product space
  $E$ forces $1 \le \dim_{\mathbb{R}} E$ and is inscribed in an equilateral
  $(\dim_{\mathbb{R}} E)$-simplex of edge length at most $\sqrt{d(d + 1)/2}$.
* **Gale's enclosing theorem**: `Set.exists_vadd_subset_closedBall_equilateral`, showing every
  bounded subset $P$ of diameter $1$ translates into the circumsphere of any unit-edge equilateral
  $(\dim_{\mathbb{R}} E)$-simplex via Jung's theorem.
* **Concrete planar witnesses**: `EuclideanGeometry.centeredGaleSimplex2D` inscribing the
  unit-diameter disk $\overline{B}(0, 1/2)$ in $\mathbb{R}^2$, negative non-inscribing witness on
  $\{0\}$, exact radii and enclosing witness on
  `PaperLib.Affine.Triangle.equilateralTriangle2D`, and sharpness of Blumenthal–Wahlin's
  $(d + 1)$-point threshold.

## Main declarations

* `Set.subset_closedBall_of_forall_range_subset_closedBall`,
  `Set.subset_closedBall_of_forall_finset_card_le`,
  `Set.subset_closedBall_of_forall_finset_card_eq`.
* `Set.IsInscribedInSimplex`, `Set.isInscribedInSimplex_def`, `Set.isInscribedInSimplex_iff`,
  `Set.isInscribedInSimplex_iff_faceOpposite`, `Set.closedSimplex_isInscribedInSimplex_self`.
* `Affine.Simplex.Equilateral.dist_eq_maxEdgeLength`,
  `Affine.Simplex.Equilateral.circumcenter_eq_centroid`,
  `Affine.Simplex.Equilateral.circumradius_eq`,
  `Affine.Simplex.Equilateral.height_eq`,
  `Affine.Simplex.Equilateral.inradius_eq`,
  `Affine.Simplex.Equilateral.maxEdgeLength_of_two_mul_inradius_eq_one`.
* `Set.exists_equilateral_isInscribedInSimplex_of_diam_eq_one`,
  `Set.exists_vadd_subset_closedBall_equilateral`.
* `EuclideanGeometry.centeredGaleVertices2D`, `EuclideanGeometry.centeredGaleSimplex2D`,
  `EuclideanGeometry.closedBall_isInscribedInSimplex_centeredGaleSimplex2D`,
  `EuclideanGeometry.not_singleton_isInscribedInSimplex_centeredGaleSimplex2D`,
  `EuclideanGeometry.exists_vadd_closedBall_subset_equilateralTriangle2D`,
  `EuclideanGeometry.equilateralTriangle2D_range_pair_subset_closedBall_and_not_all`.
-/

public section

open Set
open scoped EuclideanGeometry Pointwise RealInnerProductSpace

/-! ### Blumenthal–Wahlin Theorem -/

namespace Set

section BlumenthalWahlin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Blumenthal–Wahlin theorem (finite-subset form)**: in a finite-dimensional real normed space
$E$, a set $P \subseteq E$ is contained in some closed ball of radius $r$ provided every finite
subset of $P$ of cardinality at most $\dim_{\mathbb{R}} E + 1$ is contained in a closed ball of
radius $r$. -/
theorem subset_closedBall_of_forall_finset_card_le {P : Set E} {r : ℝ}
    (hsub : ∀ S : Finset E, (S : Set E) ⊆ P → S.card ≤ Module.finrank ℝ E + 1 →
      ∃ c : E, (S : Set E) ⊆ Metric.closedBall c r) :
    ∃ c : E, P ⊆ Metric.closedBall c r := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨c, hc⟩ := Convex.helly_theorem_compact' (𝕜 := ℝ)
    (F := fun x : P ↦ Metric.closedBall x.1 r)
    (fun x ↦ convex_closedBall x.1 r) (fun x ↦ isCompact_closedBall x.1 r) fun I hI ↦ by
      let S : Finset E := I.image Subtype.val
      have hSP : (S : Set E) ⊆ P := by
        intro y hy
        rw [Finset.coe_image] at hy
        rcases hy with ⟨x, _, rfl⟩
        exact x.2
      have hScard : S.card ≤ Module.finrank ℝ E + 1 := Finset.card_image_le.trans hI
      obtain ⟨c, hcS⟩ := hsub S hSP hScard
      refine ⟨c, mem_iInter₂.mpr fun x hx ↦ ?_⟩
      have hxS : x.1 ∈ (S : Set E) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
      rw [Metric.mem_closedBall, dist_comm]
      exact Metric.mem_closedBall.mp (hcS hxS)
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_comm]
  exact Metric.mem_closedBall.mp (mem_iInter.mp hc ⟨x, hx⟩)

/-- **Blumenthal–Wahlin theorem (indexed-tuple form)**: in a finite-dimensional real normed space
$E$, a set $P \subseteq E$ is contained in some closed ball of radius $r$ provided every
$(\dim_{\mathbb{R}} E + 1)$-tuple of points in $P$ lies in some closed ball of radius $r$. -/
theorem subset_closedBall_of_forall_range_subset_closedBall {P : Set E} {r : ℝ}
    (hsub : ∀ f : Fin (Module.finrank ℝ E + 1) → E,
      Set.range f ⊆ P → ∃ c : E, Set.range f ⊆ Metric.closedBall c r) :
    ∃ c : E, P ⊆ Metric.closedBall c r := by
  refine subset_closedBall_of_forall_finset_card_le fun S hSP hcard ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, by simp⟩
  · have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
    let e : S ≃ Fin S.card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let f : Fin (Module.finrank ℝ E + 1) → E :=
      fun i ↦ (e.symm ⟨min i.1 (S.card - 1), by omega⟩).1
    have hf_range : Set.range f ⊆ (S : Set E) := by
      rintro y ⟨i, rfl⟩
      exact (e.symm _).2
    obtain ⟨c, hcf⟩ := hsub f (hf_range.trans hSP)
    refine ⟨c, fun y hy ↦ hcf ?_⟩
    let k : Fin S.card := e ⟨y, hy⟩
    have hk_lt : k.1 < S.card := k.isLt
    let i : Fin (Module.finrank ℝ E + 1) := ⟨k.1, by omega⟩
    refine ⟨i, ?_⟩
    have hk_le : i.1 ≤ S.card - 1 := by
      change k.1 ≤ S.card - 1
      omega
    have hmin : min i.1 (S.card - 1) = k.1 := min_eq_left hk_le
    have hidx : (⟨min i.1 (S.card - 1), by omega⟩ : Fin S.card) = k := Fin.ext hmin
    dsimp [f]
    rw [hidx, show e.symm k = ⟨y, hy⟩ from e.symm_apply_apply ⟨y, hy⟩]

/-- **Blumenthal–Wahlin theorem (exact-cardinality form)**: if $P \subseteq E$ has cardinality at
least $\dim_{\mathbb{R}} E + 1$ and every subset $S \subseteq P$ of cardinality
$\dim_{\mathbb{R}} E + 1$ lies in a closed ball of radius $r$, then $P$ lies in a closed ball of
radius $r$. -/
theorem subset_closedBall_of_forall_finset_card_eq {P : Set E} {r : ℝ}
    (hcard : Module.finrank ℝ E + 1 ≤ ENat.card P)
    (hsub : ∀ S : Finset E, (S : Set E) ⊆ P → S.card = Module.finrank ℝ E + 1 →
      ∃ c : E, (S : Set E) ⊆ Metric.closedBall c r) :
    ∃ c : E, P ⊆ Metric.closedBall c r := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨c, hc⟩ := Convex.helly_theorem_compact (𝕜 := ℝ)
    (F := fun x : P ↦ Metric.closedBall x.1 r) hcard
    (fun x ↦ convex_closedBall x.1 r) (fun x ↦ isCompact_closedBall x.1 r) fun I hI ↦ by
      let S : Finset E := I.image Subtype.val
      have hSP : (S : Set E) ⊆ P := by
        intro y hy
        rw [Finset.coe_image] at hy
        rcases hy with ⟨x, _, rfl⟩
        exact x.2
      have hScard : S.card = Module.finrank ℝ E + 1 := by
        rw [Finset.card_image_of_injective I Subtype.val_injective, hI]
      obtain ⟨c, hcS⟩ := hsub S hSP hScard
      refine ⟨c, mem_iInter₂.mpr fun x hx ↦ ?_⟩
      have hxS : x.1 ∈ (S : Set E) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
      rw [Metric.mem_closedBall, dist_comm]
      exact Metric.mem_closedBall.mp (hcS hxS)
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_comm]
  exact Metric.mem_closedBall.mp (mem_iInter.mp hc ⟨x, hx⟩)

end BlumenthalWahlin

/-! ### Inscribing a Set in a Simplex -/

section SimplexInscribing

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}

/-- A set $P \subseteq E$ is inscribed in an $m$-simplex $s$ if $P \subseteq \Delta(s)$ and $P$
meets every $(m - 1)$-dimensional facet $\Delta_{\{i\}^c}(s)$ of $s$. -/
def IsInscribedInSimplex (P : Set E) (s : Affine.Simplex ℝ E m) : Prop :=
  P ⊆ s.closedSimplex ∧ ∀ i : Fin (m + 1), (P ∩ s.faceSet ({i}ᶜ)).Nonempty

/-- Definitional unfolding of `Set.IsInscribedInSimplex`. -/
theorem isInscribedInSimplex_def (P : Set E) (s : Affine.Simplex ℝ E m) :
    P.IsInscribedInSimplex s =
      (P ⊆ s.closedSimplex ∧ ∀ i : Fin (m + 1), (P ∩ s.faceSet ({i}ᶜ)).Nonempty) := by
  rfl

/-- Characterization of `Set.IsInscribedInSimplex`. -/
@[simp, grind =]
theorem isInscribedInSimplex_iff (P : Set E) (s : Affine.Simplex ℝ E m) :
    P.IsInscribedInSimplex s ↔
      P ⊆ s.closedSimplex ∧ ∀ i : Fin (m + 1), (P ∩ s.faceSet ({i}ᶜ)).Nonempty :=
  Iff.rfl

/-- For $m \ge 1$, a set $P$ is inscribed in an $m$-simplex $s$ if and only if
$P \subseteq \Delta(s)$ and $P$ meets every opposite-facet closed simplex
$\Delta(s.\mathrm{faceOpposite}\,i)$. -/
theorem isInscribedInSimplex_iff_faceOpposite [NeZero m] (P : Set E) (s : Affine.Simplex ℝ E m) :
    P.IsInscribedInSimplex s ↔
      P ⊆ s.closedSimplex ∧
        ∀ i : Fin (m + 1), (P ∩ (s.faceOpposite i).closedSimplex).Nonempty := by
  simp_rw [isInscribedInSimplex_iff, s.faceOpposite_closedSimplex]

/-- Any set inscribed in a simplex meets a given facet $\Delta_{\{i\}^c}(s)$. -/
theorem IsInscribedInSimplex.faceSet_inter_nonempty {P : Set E} {s : Affine.Simplex ℝ E m}
    (h : P.IsInscribedInSimplex s) (i : Fin (m + 1)) : (P ∩ s.faceSet ({i}ᶜ)).Nonempty :=
  h.2 i

/-- Every set inscribed in a simplex is nonempty. -/
theorem IsInscribedInSimplex.nonempty {P : Set E} {s : Affine.Simplex ℝ E m}
    (h : P.IsInscribedInSimplex s) : P.Nonempty := by
  obtain ⟨x, hxP, _⟩ := h.2 0
  exact ⟨x, hxP⟩

/-- If $P \subseteq Q \subseteq \Delta(s)$ and $P$ is inscribed in $s$, then $Q$ is inscribed in
$s$. -/
theorem IsInscribedInSimplex.mono {P Q : Set E} {s : Affine.Simplex ℝ E m}
    (hP : P.IsInscribedInSimplex s) (hPQ : P ⊆ Q) (hQs : Q ⊆ s.closedSimplex) :
    Q.IsInscribedInSimplex s :=
  ⟨hQs, fun i ↦ (hP.2 i).mono (inter_subset_inter_left _ hPQ)⟩

/-- Every $m$-simplex ($m \ge 1$) has its closed simplex $\Delta(s)$ inscribed in itself. -/
theorem closedSimplex_isInscribedInSimplex_self [NeZero m] (s : Affine.Simplex ℝ E m) :
    s.closedSimplex.IsInscribedInSimplex s := by
  refine ⟨Subset.rfl, fun i ↦ ?_⟩
  obtain ⟨j, hji⟩ := exists_ne i
  refine ⟨s.points j, s.point_mem_closedSimplex j, s.point_mem_faceSet ?_⟩
  simp [hji]

/-- No subset can be inscribed in a $0$-simplex, since its sole complementary facet index set is
empty. -/
theorem not_isInscribedInSimplex_zero (P : Set E) (s : Affine.Simplex ℝ E 0) :
    ¬ P.IsInscribedInSimplex s := by
  intro h
  obtain ⟨x, _, hx⟩ := h.2 0
  have hcomp : ({(0 : Fin 1)}ᶜ : Finset (Fin 1)) = ∅ := by decide
  rw [hcomp, s.faceSet_empty] at hx
  exact hx

end SimplexInscribing

end Set

/-! ### Exact Radii of Equilateral Simplices -/

namespace Affine.Simplex

section EquilateralTorsor

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] {m : ℕ}

private lemma equilateral_dist_point_centroid_sq_of_const {s : Simplex ℝ P m} {a : ℝ}
    (ha : ∀ i j : Fin (m + 1), i ≠ j → dist (s.points i) (s.points j) = a) (k : Fin (m + 1)) :
    dist (s.points k) s.centroid ^ 2 = ((m : ℝ) / (2 * (m : ℝ) + 2)) * a ^ 2 := by
  let u : Fin (m + 1) → V := fun i ↦ s.points i -ᵥ s.centroid
  have hu_sum : ∑ i : Fin (m + 1), u i = 0 := s.centroid_weighted_vsub_eq_zero
  let S : ℝ := ∑ j : Fin (m + 1), ‖u j‖ ^ 2
  have hrow : ∀ i : Fin (m + 1), ((m : ℝ) + 1) * ‖u i‖ ^ 2 + S = (m : ℝ) * a ^ 2 := by
    intro i
    have hlhs : ∑ j : Fin (m + 1), dist (s.points i) (s.points j) ^ 2 = (m : ℝ) * a ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), dist_self, sq, mul_zero, zero_add]
      have hconst : ∀ j ∈ Finset.univ.erase i, dist (s.points i) (s.points j) ^ 2 = a ^ 2 :=
        fun j hj ↦ by rw [ha i j (Finset.ne_of_mem_erase hj).symm]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        add_tsub_cancel_right, nsmul_eq_mul]
    have hrhs : ∑ j : Fin (m + 1), dist (s.points i) (s.points j) ^ 2 =
        ((m : ℝ) + 1) * ‖u i‖ ^ 2 + S := by
      have hexp : ∀ j : Fin (m + 1),
          dist (s.points i) (s.points j) ^ 2 = ‖u i‖ ^ 2 + ‖u j‖ ^ 2 - 2 * ⟪u i, u j⟫ := by
        intro j
        rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right (s.points i) (s.points j) s.centroid,
          norm_sub_sq_real]
        dsimp only [u]
        ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← Finset.mul_sum, ← inner_sum, hu_sum, inner_zero_right, mul_zero, sub_zero]
      rfl
    linarith
  have hsum_rows : ((m : ℝ) + 1) * S + ((m : ℝ) + 1) * S = ((m : ℝ) + 1) * ((m : ℝ) * a ^ 2) := by
    calc
      ((m : ℝ) + 1) * S + ((m : ℝ) + 1) * S
        = ∑ i : Fin (m + 1), (((m : ℝ) + 1) * ‖u i‖ ^ 2 + S) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ = ∑ _i : Fin (m + 1), ((m : ℝ) * a ^ 2) := Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = ((m : ℝ) + 1) * ((m : ℝ) * a ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
            Nat.cast_one]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hS : S = (m : ℝ) * a ^ 2 / 2 := by
    have hmul : ((m : ℝ) + 1) * (2 * S) = ((m : ℝ) + 1) * ((m : ℝ) * a ^ 2) := by linarith
    have h2S : 2 * S = (m : ℝ) * a ^ 2 := mul_left_cancel₀ hm1_pos.ne' hmul
    linarith
  have hk_row := hrow k
  rw [hS] at hk_row
  have hnorm_sq : ((m : ℝ) + 1) * ‖u k‖ ^ 2 =
      ((m : ℝ) + 1) * (((m : ℝ) / (2 * (m : ℝ) + 2)) * a ^ 2) := by
    have h2m2 : (2 * (m : ℝ) + 2) = 2 * ((m : ℝ) + 1) := by ring
    rw [h2m2]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := hm1_pos.ne'
    field_simp [hm1_ne]
    linarith
  rw [dist_eq_norm_vsub V]
  exact mul_left_cancel₀ hm1_pos.ne' hnorm_sq

/-- In an equilateral $m$-simplex, the circumcenter coincides with the centroid. -/
theorem Equilateral.circumcenter_eq_centroid {s : Simplex ℝ P m} (hs : s.Equilateral) :
    s.circumcenter = s.centroid := by
  rcases hs with ⟨a, ha⟩
  have hdist : ∀ i : Fin (m + 1),
      dist (s.points i) s.centroid = Real.sqrt (((m : ℝ) / (2 * (m : ℝ) + 2)) * a ^ 2) := by
    intro i
    rw [← Real.sqrt_sq dist_nonneg, equilateral_dist_point_centroid_sq_of_const ha i]
  exact (s.eq_circumcenter_of_dist_eq s.centroid_mem_affineSpan hdist).symm

/-- Every opposite facet of an equilateral $m$-simplex ($m \ge 1$) is equilateral. -/
theorem Equilateral.faceOpposite [NeZero m] {s : Simplex ℝ P m} (hs : s.Equilateral)
    (i : Fin (m + 1)) : (s.faceOpposite i).Equilateral := by
  rcases hs with ⟨a, ha⟩
  refine ⟨a, fun j k hjk ↦ ?_⟩
  simp only [faceOpposite_point_eq_point_succAbove]
  exact ha _ _ (Fin.succAbove_right_injective.ne (Fin.cast_injective _ |>.ne hjk))

/-- In an equilateral $m$-simplex ($m \ge 1$), every altitude foot coincides with the centroid of
the opposite facet. -/
theorem Equilateral.altitudeFoot_eq_faceOppositeCentroid [NeZero m] {s : Simplex ℝ P m}
    (hs : s.Equilateral) (i : Fin (m + 1)) : s.altitudeFoot i = s.faceOppositeCentroid i := by
  rcases hs with ⟨a, ha⟩
  have hdist : ∀ j : Fin (m - 1 + 1), dist ((s.faceOpposite i).points j) (s.points i) = a := by
    intro j
    rw [faceOpposite_point_eq_point_succAbove]
    exact ha _ _ (Fin.succAbove_ne i _)
  have hproj := (s.faceOpposite i).orthogonalProjection_eq_circumcenter_of_dist_eq hdist
  have hface_eq : (s.faceOpposite i).Equilateral := Equilateral.faceOpposite ⟨a, ha⟩ i
  rw [altitudeFoot, hproj, hface_eq.circumcenter_eq_centroid, faceOppositeCentroid]

end EquilateralTorsor

section EquilateralNormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- In an equilateral $m$-simplex, every pair of distinct vertices has distance equal to
`s.maxEdgeLength`. -/
theorem Equilateral.dist_eq_maxEdgeLength {s : Simplex ℝ E m} (hs : s.Equilateral)
    {i j : Fin (m + 1)} (hij : i ≠ j) : dist (s.points i) (s.points j) = s.maxEdgeLength := by
  rcases hs with ⟨a, ha⟩
  have ha_nonneg : 0 ≤ a := by
    rw [← ha i j hij]
    exact dist_nonneg
  have hle : s.maxEdgeLength ≤ a := by
    rw [maxEdgeLength_def, vertexMaxEdgeLength_le_iff]
    intro p q
    by_cases hpq : p = q
    · subst hpq; simpa using ha_nonneg
    · exact (ha p q hpq).le
  have hge : a ≤ s.maxEdgeLength := by
    rw [← ha i j hij]
    exact s.dist_points_le_maxEdgeLength i j
  rw [ha i j hij, le_antisymm hle hge]

/-- In an equilateral $m$-simplex, the distance from each vertex to the centroid equals
$\sqrt{m / (2 m + 2)} \cdot L(s)$. -/
theorem Equilateral.dist_point_centroid_eq {s : Simplex ℝ E m} (hs : s.Equilateral)
    (i : Fin (m + 1)) :
    dist (s.points i) s.centroid =
      Real.sqrt ((m : ℝ) / (2 * (m : ℝ) + 2)) * s.maxEdgeLength := by
  have ha : ∀ p q : Fin (m + 1), p ≠ q → dist (s.points p) (s.points q) = s.maxEdgeLength :=
    fun p q hpq ↦ hs.dist_eq_maxEdgeLength hpq
  have hsq := equilateral_dist_point_centroid_sq_of_const ha i
  have hm_nonneg : 0 ≤ (m : ℝ) / (2 * (m : ℝ) + 2) := by positivity
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_mul hm_nonneg,
    Real.sqrt_sq s.maxEdgeLength_nonneg]

/-- The circumradius of an equilateral $m$-simplex equals
$\sqrt{m / (2 m + 2)} \cdot L(s)$. -/
theorem Equilateral.circumradius_eq {s : Simplex ℝ E m} (hs : s.Equilateral) :
    s.circumradius = Real.sqrt ((m : ℝ) / (2 * (m : ℝ) + 2)) * s.maxEdgeLength := by
  rw [← s.dist_circumcenter_eq_circumradius 0, hs.circumcenter_eq_centroid,
    hs.dist_point_centroid_eq 0]

/-- Every altitude height of an equilateral $m$-simplex ($m \ge 1$) equals
$\sqrt{(m + 1) / (2 m)} \cdot L(s)$. -/
theorem Equilateral.height_eq [NeZero m] {s : Simplex ℝ E m} (hs : s.Equilateral)
    (i : Fin (m + 1)) :
    s.height i = Real.sqrt (((m : ℝ) + 1) / (2 * (m : ℝ))) * s.maxEdgeLength := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hcent := s.dist_point_centroid i
  have hface := s.dist_point_faceOppositeCentroid i
  have hdist_alt : s.height i = dist (s.points i) (s.faceOppositeCentroid i) := by
    rw [height, hs.altitudeFoot_eq_faceOppositeCentroid i]
  have hratio : s.height i = (((m : ℝ) + 1) / (m : ℝ)) * dist (s.points i) s.centroid := by
    rw [hdist_alt, hface, hcent]
    field_simp [hm_pos.ne']
  rw [hratio, hs.dist_point_centroid_eq i, ← mul_assoc]
  congr 1
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [← Real.sqrt_sq (div_pos hm1_pos hm_pos).le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp [hm_pos.ne', hm1_pos.ne']

/-- The inradius of an equilateral $m$-simplex ($m \ge 1$) equals
$L(s) / \sqrt{2 m (m + 1)}$. -/
theorem Equilateral.inradius_eq [NeZero m] {s : Simplex ℝ E m} (hs : s.Equilateral) :
    s.inradius = s.maxEdgeLength / Real.sqrt (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
  have hpos_sum : 0 < ∑ i : Fin (m + 1), s.excenterWeightsUnnorm ∅ i :=
    s.sum_excenterWeightsUnnorm_empty_pos
  have hsum : ∑ i : Fin (m + 1), s.excenterWeightsUnnorm ∅ i =
      ((m : ℝ) + 1) / (Real.sqrt (((m : ℝ) + 1) / (2 * (m : ℝ))) * s.maxEdgeLength) := by
    simp_rw [excenterWeightsUnnorm_empty_apply, hs.height_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  rw [inradius_eq_abs_inv_sum, abs_of_pos (inv_pos.mpr hpos_sum), hsum, inv_div]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsq : Real.sqrt (((m : ℝ) + 1) / (2 * (m : ℝ))) *
      Real.sqrt (2 * (m : ℝ) * ((m : ℝ) + 1)) = (m : ℝ) + 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hinside : (((m : ℝ) + 1) / (2 * (m : ℝ))) * (2 * (m : ℝ) * ((m : ℝ) + 1)) =
        ((m : ℝ) + 1) ^ 2 := by
      field_simp [hm_pos.ne']
    rw [hinside, Real.sqrt_sq hm1_pos.le]
  rw [div_eq_div_iff hm1_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne']
  calc
    Real.sqrt (((m : ℝ) + 1) / (2 * (m : ℝ))) * s.maxEdgeLength *
        Real.sqrt (2 * (m : ℝ) * ((m : ℝ) + 1))
      = s.maxEdgeLength * (Real.sqrt (((m : ℝ) + 1) / (2 * (m : ℝ))) *
          Real.sqrt (2 * (m : ℝ) * ((m : ℝ) + 1))) := by ring
    _ = s.maxEdgeLength * ((m : ℝ) + 1) := by rw [hsq]

/-- **Gale's regular-simplex diameter lemma**: if an equilateral $m$-simplex ($m \ge 1$) has
insphere diameter $2 r(s) = 1$, then its edge length equals $\sqrt{m (m + 1) / 2}$. -/
theorem Equilateral.maxEdgeLength_of_two_mul_inradius_eq_one [NeZero m] {s : Simplex ℝ E m}
    (hs : s.Equilateral) (hr : 2 * s.inradius = 1) :
    s.maxEdgeLength = Real.sqrt ((m : ℝ) * ((m : ℝ) + 1) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hden_pos : 0 < Real.sqrt (2 * (m : ℝ) * ((m : ℝ) + 1)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hinr : s.inradius = 1 / 2 := by linarith
  rw [hs.inradius_eq, div_eq_iff hden_pos.ne'] at hinr
  rw [hinr, show (1 / 2 : ℝ) * Real.sqrt (2 * (m : ℝ) * ((m : ℝ) + 1)) =
      Real.sqrt ((1 / 2 : ℝ) ^ 2) * Real.sqrt (2 * (m : ℝ) * ((m : ℝ) + 1)) by
        rw [Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

end EquilateralNormed

end Affine.Simplex

/-! ### Gale's Inscribing and Enclosing Theorems -/

namespace Set

section GaleTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  ∑ j : Fin (d + 1), EuclideanSpace.single j (1 : ℝ)

private lemma inner_onesVec_single (d : ℕ) (j : Fin (d + 1)) :
    ⟪onesVec d, EuclideanSpace.single j (1 : ℝ)⟫ = 1 := by
  rw [onesVec, sum_inner]
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (d + 1))
  have hterm : ∀ k : Fin (d + 1),
      ⟪EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
        if k = j then (1 : ℝ) else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp [hon.norm_eq_one]
    · simp [hkj, hon.inner_eq_zero hkj]
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ j, Finset.mem_univ, ite_true]

private lemma onesVec_ne_zero (d : ℕ) : onesVec d ≠ 0 := by
  intro h
  have h1 := inner_onesVec_single d 0
  rw [h, inner_zero_left] at h1
  exact zero_ne_one h1

private lemma inner_onesVec_self (d : ℕ) : ⟪onesVec d, onesVec d⟫ = (d : ℝ) + 1 := by
  have hdef : onesVec d = ∑ j : Fin (d + 1), EuclideanSpace.single j (1 : ℝ) := rfl
  nth_rw 2 [hdef]
  rw [inner_sum]
  simp_rw [inner_onesVec_single d]
  simp

private noncomputable def frameVecInOrthogonal (d : ℕ) (i : Fin (d + 1)) :
    (ℝ ∙ onesVec d)ᗮ :=
  ⟨EuclideanSpace.single i (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • onesVec d, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm, inner_sub_right,
      inner_smul_right, inner_onesVec_single, inner_onesVec_self, inv_mul_cancel₀ (by positivity),
      sub_self]⟩

private lemma exists_tight_frame [FiniteDimensional ℝ E] (d : ℕ) (hd : 1 ≤ d)
    (hdim : Module.finrank ℝ E = d) :
    ∃ u : Fin (d + 1) → E,
      (∑ i : Fin (d + 1), u i = 0) ∧
      (∀ i : Fin (d + 1), ‖u i‖ = 1) ∧
      (∀ {i j : Fin (d + 1)}, i ≠ j → ⟪u i, u j⟫ = -(d : ℝ)⁻¹) ∧
      (∀ x : E, ∑ i : Fin (d + 1), ⟪x, u i⟫ • u i = (((d : ℝ) + 1) / (d : ℝ)) • x) := by
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let φ₁ : (ℝ ∙ onesVec d)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton d (onesVec_ne_zero d)).repr
  let φ₂ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (stdOrthonormalBasis ℝ E).repr
  let e_fin : Fin d ≃ Fin (Module.finrank ℝ E) := finCongr hdim.symm
  let ψ_idx : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e_fin
  let ψ : (ℝ ∙ onesVec d)ᗮ ≃ₗᵢ[ℝ] E := (φ₁.trans ψ_idx).trans φ₂.symm
  let c : ℝ := Real.sqrt (((d : ℝ) + 1) / (d : ℝ))
  let u : Fin (d + 1) → E := fun i ↦ c • ψ (frameVecInOrthogonal d i)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc_sq : c ^ 2 = ((d : ℝ) + 1) / (d : ℝ) := Real.sq_sqrt (by positivity)
  have hsum_e : ∑ i : Fin (d + 1), frameVecInOrthogonal d i = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
    simp only [frameVecInOrthogonal, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, onesVec]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one,
      mul_inv_cancel₀ (by positivity), one_smul, sub_self]
  have hu_sum : ∑ i : Fin (d + 1), u i = 0 := by
    simp_rw [u, ← Finset.smul_sum, ← map_sum, hsum_e, map_zero, smul_zero]
  have hinner_e : ∀ i j : Fin (d + 1),
      ⟪frameVecInOrthogonal d i, frameVecInOrthogonal d j⟫ =
        (if i = j then (1 : ℝ) else 0) - ((d : ℝ) + 1)⁻¹ := by
    intro i j
    change ⟪(frameVecInOrthogonal d i : EuclideanSpace ℝ (Fin (d + 1))),
      frameVecInOrthogonal d j⟫ = _
    simp only [frameVecInOrthogonal]
    have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (d + 1))
    have hij_single : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
        if i = j then (1 : ℝ) else 0 := by
      by_cases hij : i = j
      · subst hij; simp [hon.norm_eq_one]
      · simp [hij, hon.inner_eq_zero hij]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hij_single, inner_onesVec_single,
      real_inner_comm (onesVec d), inner_onesVec_single, inner_onesVec_self]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd1]
    ring
  have hu_inner : ∀ i j : Fin (d + 1),
      ⟪u i, u j⟫ = if i = j then 1 else -(d : ℝ)⁻¹ := by
    intro i j
    simp only [u, real_inner_smul_left, real_inner_smul_right, ψ.inner_map_map, hinner_e]
    rw [← mul_assoc, ← sq, hc_sq]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 1 ≠ 0)]
      ring
    · simp only [hij, ite_false, zero_sub]
      field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 1 ≠ 0)]
  have hu_norm : ∀ i : Fin (d + 1), ‖u i‖ = 1 := by
    intro i
    have h1 := hu_inner i i
    simp only [ite_true, real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h1)
  have hu_off : ∀ {i j : Fin (d + 1)}, i ≠ j → ⟪u i, u j⟫ = -(d : ℝ)⁻¹ := by
    intro i j hij
    simpa [hij] using hu_inner i j
  have hzero_of_ortho : ∀ z : E, (∀ i : Fin (d + 1), ⟪z, u i⟫ = 0) → z = 0 := by
    intro z hz
    let z₀ : (ℝ ∙ onesVec d)ᗮ := ψ.symm z
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hz_ones : ⟪(z₀ : EuclideanSpace ℝ (Fin (d + 1))), onesVec d⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp z₀.2)
    have hz_coord : ∀ i : Fin (d + 1), (z₀ : EuclideanSpace ℝ (Fin (d + 1))) i = 0 := by
      intro i
      have hzi := hz i
      have hpsi : z = ψ z₀ := (ψ.apply_symm_apply z).symm
      rw [hpsi, real_inner_smul_right, ψ.inner_map_map] at hzi
      have h0 : ⟪(z₀ : EuclideanSpace ℝ (Fin (d + 1))),
          (frameVecInOrthogonal d i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 :=
        (mul_eq_zero.mp hzi).resolve_left hc_pos.ne'
      simp only [frameVecInOrthogonal, inner_sub_right, inner_smul_right, hz_ones, mul_zero,
        sub_zero] at h0
      have hsingle : ⟪(z₀ : EuclideanSpace ℝ (Fin (d + 1))), EuclideanSpace.single i (1 : ℝ)⟫ =
          (z₀ : EuclideanSpace ℝ (Fin (d + 1))) i := by
        rw [EuclideanSpace.inner_single_right]
        simp
      rwa [hsingle] at h0
    have hz0 : z₀ = 0 := by
      apply Subtype.ext
      ext i
      exact hz_coord i
    calc
      z = ψ z₀ := (ψ.apply_symm_apply z).symm
      _ = ψ 0 := by rw [hz0]
      _ = 0 := map_zero ψ
  have hu_parseval : ∀ x : E,
      ∑ i : Fin (d + 1), ⟪x, u i⟫ • u i = (((d : ℝ) + 1) / (d : ℝ)) • x := by
    intro x
    apply sub_eq_zero.mp
    apply hzero_of_ortho
    intro j
    rw [inner_sub_left, sum_inner]
    have hsum_proj : ∑ i : Fin (d + 1), ⟪x, u i⟫ = 0 := by
      rw [← inner_sum, hu_sum, inner_zero_right]
    have hlhs : ∑ i : Fin (d + 1), ⟪⟪x, u i⟫ • u i, u j⟫ =
        (((d : ℝ) + 1) / (d : ℝ)) * ⟪x, u j⟫ := by
      simp_rw [real_inner_smul_left, hu_inner]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hother : ∑ i ∈ Finset.univ.erase j,
          ⟪x, u i⟫ * (if i = j then (1 : ℝ) else -(d : ℝ)⁻¹) =
          -(d : ℝ)⁻¹ * ∑ i ∈ Finset.univ.erase j, ⟪x, u i⟫ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [Finset.ne_of_mem_erase hi, mul_comm]
      have hsum_erase : ∑ i ∈ Finset.univ.erase j, ⟪x, u i⟫ = -⟪x, u j⟫ := by
        have h := Finset.add_sum_erase Finset.univ (fun i ↦ ⟪x, u i⟫) (Finset.mem_univ j)
        linarith
      simp only [↓reduceIte, mul_one, hother, hsum_erase]
      field_simp [hd_pos.ne']
    rw [hlhs, real_inner_smul_left, sub_self]
  exact ⟨u, hu_sum, hu_norm, hu_off, hu_parseval⟩

private lemma gale_simplex_from_frame {d : ℕ} (hd : 1 ≤ d)
    {P : Set E} (hcomp : IsCompact P) (hnt : P.Nontrivial)
    (w : Fin (d + 1) → E)
    (hw_sum : ∑ i : Fin (d + 1), w i = 0)
    (hw_norm : ∀ i : Fin (d + 1), ‖w i‖ = 1)
    (hw_inner : ∀ {i j : Fin (d + 1)}, i ≠ j → ⟪w i, w j⟫ = -(d : ℝ)⁻¹)
    (hw_parseval : ∀ x : E,
      ∑ i : Fin (d + 1), ⟪x, w i⟫ • w i = (((d : ℝ) + 1) / (d : ℝ)) • x)
    (hb_sum_le : ∑ i : Fin (d + 1), sSup ((fun x : E ↦ ⟪x, w i⟫) '' P) ≤ ((d : ℝ) + 1) / 2) :
    ∃ s : Affine.Simplex ℝ E d,
      s.Equilateral ∧ P.IsInscribedInSimplex s ∧
        s.maxEdgeLength ≤ Real.sqrt ((d : ℝ) * ((d : ℝ) + 1) / 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hne : P.Nonempty := hnt.nonempty
  have hcont : ∀ v : E, Continuous (fun x : E ↦ ⟪x, v⟫) := fun v ↦ by fun_prop
  let b : Fin (d + 1) → ℝ := fun i ↦ sSup ((fun x : E ↦ ⟪x, w i⟫) '' P)
  have hb_att : ∀ i : Fin (d + 1), ∃ x ∈ P, ⟪x, w i⟫ = b i := fun i ↦
    (hcomp.image (hcont (w i))).sSup_mem (hne.image _)
  have hb_le : ∀ {x : E}, x ∈ P → ∀ i : Fin (d + 1), ⟪x, w i⟫ ≤ b i := fun {x} hx i ↦
    le_csSup (hcomp.image (hcont (w i))).bddAbove ⟨x, hx, rfl⟩
  let bBar : ℝ := (∑ i : Fin (d + 1), b i) / ((d : ℝ) + 1)
  have hbBar_le : bBar ≤ 1 / 2 := by
    dsimp [bBar]
    rw [div_le_iff₀ hd1_pos]
    linarith
  have hsum_inner_zero : ∀ x : E, ∑ i : Fin (d + 1), ⟪x, w i⟫ = 0 := fun x ↦ by
    rw [← inner_sum, hw_sum, inner_zero_right]
  have hb_sum_nonneg : 0 ≤ ∑ i : Fin (d + 1), b i := by
    obtain ⟨x₀, hx₀⟩ := hne
    calc
      0 = ∑ i : Fin (d + 1), ⟪x₀, w i⟫ := (hsum_inner_zero x₀).symm
      _ ≤ ∑ i : Fin (d + 1), b i := Finset.sum_le_sum fun i _ ↦ hb_le hx₀ i
  have hb_sum_pos : 0 < ∑ i : Fin (d + 1), b i := by
    refine lt_of_le_of_ne hb_sum_nonneg ?_
    intro hzero
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := hnt
    have hxeq : ∀ x ∈ P, ∀ i : Fin (d + 1), ⟪x, w i⟫ = b i := by
      intro x hx i
      have hdiff0 : ∑ j : Fin (d + 1), (b j - ⟪x, w j⟫) = 0 := by
        rw [Finset.sum_sub_distrib, ← hzero, hsum_inner_zero, sub_zero]
      have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sub_nonneg.mpr (hb_le hx j)).mp hdiff0 i (Finset.mem_univ i)
      linarith
    have hortho : ∀ i : Fin (d + 1), ⟪x₀ - y₀, w i⟫ = 0 := fun i ↦ by
      rw [inner_sub_left, hxeq x₀ hx₀ i, hxeq y₀ hy₀ i, sub_self]
    have hzero_vec : (((d : ℝ) + 1) / (d : ℝ)) • (x₀ - y₀) = 0 := by
      rw [← hw_parseval (x₀ - y₀)]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hortho i, zero_smul]
    have hratio_ne : (((d : ℝ) + 1) / (d : ℝ)) ≠ 0 := by positivity
    exact hxy (sub_eq_zero.mp ((smul_eq_zero_iff_right hratio_ne).mp hzero_vec))
  have hbBar_pos : 0 < bBar := div_pos hb_sum_pos hd1_pos
  let c : E := ((d : ℝ) / ((d : ℝ) + 1)) • ∑ i : Fin (d + 1), b i • w i
  let v : Fin (d + 1) → E := fun k ↦ c - ((d : ℝ) * bBar) • w k
  have hv_aff : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_of_fintype]
    intro t ht_sum ht_vsub i
    have ht_w : ∑ k : Fin (d + 1), t k • w k = 0 := by
      have hweighted : ∑ k : Fin (d + 1), t k • v k = 0 := by
        rw [Finset.weightedVSub_eq_linear_combination Finset.univ ht_sum] at ht_vsub
        exact ht_vsub
      have hexp : ∑ k : Fin (d + 1), t k • v k =
          -(((d : ℝ) * bBar) • ∑ k : Fin (d + 1), t k • w k) := by
        calc
          ∑ k : Fin (d + 1), t k • v k
            = ∑ k : Fin (d + 1), (t k • c - (((d : ℝ) * bBar) * t k) • w k) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp only [v, smul_sub, smul_smul, mul_comm]
          _ = (∑ k : Fin (d + 1), t k) • c -
                ((d : ℝ) * bBar) • ∑ k : Fin (d + 1), t k • w k := by
                simp_rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← smul_smul,
                  ← Finset.smul_sum]
          _ = -(((d : ℝ) * bBar) • ∑ k : Fin (d + 1), t k • w k) := by
                rw [ht_sum, zero_smul, zero_sub]
      rw [hexp, neg_eq_zero] at hweighted
      have hscale : (d : ℝ) * bBar ≠ 0 := by positivity
      exact (smul_eq_zero_iff_right hscale).mp hweighted
    have hinner0 : ⟪∑ k : Fin (d + 1), t k • w k, w i⟫ = 0 := by rw [ht_w, inner_zero_left]
    rw [sum_inner] at hinner0
    have hinner_val : ∑ k : Fin (d + 1), ⟪t k • w k, w i⟫ = (1 + (d : ℝ)⁻¹) * t i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hself : ⟪t i • w i, w i⟫ = t i := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hw_norm i, one_pow, mul_one]
      have hother : ∑ k ∈ Finset.univ.erase i, ⟪t k • w k, w i⟫ =
          -(d : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i, t k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [real_inner_smul_left, hw_inner (Finset.ne_of_mem_erase hk), mul_comm]
      have hsum_erase : ∑ k ∈ Finset.univ.erase i, t k = -t i := by
        have h := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)
        linarith
      rw [hself, hother, hsum_erase]
      ring
    rw [hinner_val] at hinner0
    have hcoeff : (1 + (d : ℝ)⁻¹) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hinner0).resolve_left hcoeff
  let s : Affine.Simplex ℝ E d := ⟨v, hv_aff⟩
  have hdist_v : ∀ {i j : Fin (d + 1)}, i ≠ j →
      dist (v i) (v j) = Real.sqrt (2 * (d : ℝ) * ((d : ℝ) + 1)) * bBar := by
    intro i j hij
    have hdiff : v i - v j = ((d : ℝ) * bBar) • (w j - w i) := by
      simp only [v]
      rw [smul_sub]
      abel
    have hwnorm_sq : ‖w j - w i‖ ^ 2 = 2 * ((d : ℝ) + 1) / (d : ℝ) := by
      rw [norm_sub_sq_real, hw_norm j, hw_norm i, hw_inner hij.symm]
      field_simp [hd_pos.ne']
      ring
    have hwnorm : ‖w j - w i‖ = Real.sqrt (2 * ((d : ℝ) + 1) / (d : ℝ)) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hwnorm_sq]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), hwnorm]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp_rw [mul_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    calc
      (d : ℝ) ^ 2 * bBar ^ 2 * (2 * ((d : ℝ) + 1) / (d : ℝ))
        = ((d : ℝ) / (d : ℝ)) * (2 * (d : ℝ) * ((d : ℝ) + 1) * bBar ^ 2) := by ring
      _ = 2 * (d : ℝ) * ((d : ℝ) + 1) * bBar ^ 2 := by rw [div_self hd_ne, one_mul]
  have hs_eq : s.Equilateral :=
    ⟨Real.sqrt (2 * (d : ℝ) * ((d : ℝ) + 1)) * bBar, fun i j hij ↦ hdist_v hij⟩
  have hL_eq : s.maxEdgeLength = Real.sqrt (2 * (d : ℝ) * ((d : ℝ) + 1)) * bBar := by
    let i₀ : Fin (d + 1) := ⟨0, by omega⟩
    let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
    rw [← hs_eq.dist_eq_maxEdgeLength h01]
    exact hdist_v h01
  have hL_le : s.maxEdgeLength ≤ Real.sqrt ((d : ℝ) * ((d : ℝ) + 1) / 2) := by
    rw [hL_eq]
    calc
      Real.sqrt (2 * (d : ℝ) * ((d : ℝ) + 1)) * bBar
        ≤ Real.sqrt (2 * (d : ℝ) * ((d : ℝ) + 1)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hbBar_le (Real.sqrt_nonneg _)
      _ = Real.sqrt ((d : ℝ) * ((d : ℝ) + 1) / 2) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_mul (by positivity)]
          congr 1
          ring
  have hcoords : ∀ {x : E}, x ∈ P →
      let α : Fin (d + 1) → ℝ := fun k ↦ (b k - ⟪x, w k⟫) / (((d : ℝ) + 1) * bBar)
      (∀ k, 0 ≤ α k) ∧ (∑ k : Fin (d + 1), α k = 1) ∧ ∑ k : Fin (d + 1), α k • v k = x := by
    intro x hx α
    have hden_pos : 0 < ((d : ℝ) + 1) * bBar := mul_pos hd1_pos hbBar_pos
    have hden_eq : ((d : ℝ) + 1) * bBar = ∑ k : Fin (d + 1), b k := by
      dsimp [bBar]
      exact mul_div_cancel₀ _ hd1_pos.ne'
    refine ⟨fun k ↦ div_nonneg (sub_nonneg.mpr (hb_le hx k)) hden_pos.le, ?_, ?_⟩
    · simp only [α, ← Finset.sum_div, Finset.sum_sub_distrib, hsum_inner_zero, sub_zero, hden_eq]
      exact div_self hb_sum_pos.ne'
    · have hα_sum : ∑ k : Fin (d + 1), α k = 1 := by
        simp only [α, ← Finset.sum_div, Finset.sum_sub_distrib, hsum_inner_zero, sub_zero, hden_eq]
        exact div_self hb_sum_pos.ne'
      have hcoeff : ∀ k : Fin (d + 1),
          α k * ((d : ℝ) * bBar) = ((d : ℝ) / ((d : ℝ) + 1)) * (b k - ⟪x, w k⟫) := by
        intro k
        dsimp [α]
        field_simp [hbBar_pos.ne', hd1_pos.ne']
      calc
        ∑ k : Fin (d + 1), α k • v k
          = ∑ k : Fin (d + 1), (α k • c - (α k * ((d : ℝ) * bBar)) • w k) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [v, smul_sub, smul_smul]
        _ = (∑ k : Fin (d + 1), α k) • c -
              ((d : ℝ) / ((d : ℝ) + 1)) • ∑ k : Fin (d + 1), (b k - ⟪x, w k⟫) • w k := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.smul_sum]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [smul_smul, hcoeff k]
        _ = c - ((d : ℝ) / ((d : ℝ) + 1)) •
              (∑ k : Fin (d + 1), b k • w k - ∑ k : Fin (d + 1), ⟪x, w k⟫ • w k) := by
              rw [hα_sum, one_smul]
              congr 2
              simp_rw [sub_smul, Finset.sum_sub_distrib]
        _ = ((d : ℝ) / ((d : ℝ) + 1)) • ∑ k : Fin (d + 1), ⟪x, w k⟫ • w k := by
              dsimp [c]
              rw [smul_sub]
              abel
        _ = ((d : ℝ) / ((d : ℝ) + 1)) • ((((d : ℝ) + 1) / (d : ℝ)) • x) := by
              rw [hw_parseval x]
        _ = x := by
              rw [smul_smul]
              have hprod : ((d : ℝ) / ((d : ℝ) + 1)) * (((d : ℝ) + 1) / (d : ℝ)) = 1 := by
                field_simp [hd_pos.ne', hd1_pos.ne']
              rw [hprod, one_smul]
  have hsub : P ⊆ s.closedSimplex := by
    intro x hx
    obtain ⟨h0, h1, hsum⟩ := hcoords hx
    exact s.mem_closedSimplex_iff.mpr ⟨_, h0, h1, hsum⟩
  have hfacets : ∀ k : Fin (d + 1), (P ∩ s.faceSet ({k}ᶜ)).Nonempty := by
    intro k
    obtain ⟨xk, hxkP, hxk_att⟩ := hb_att k
    obtain ⟨h0, h1, hsum⟩ := hcoords hxkP
    let α : Fin (d + 1) → ℝ := fun j ↦ (b j - ⟪xk, w j⟫) / (((d : ℝ) + 1) * bBar)
    have hαk : α k = 0 := by simp [α, hxk_att]
    refine ⟨xk, hxkP, ?_⟩
    rw [Affine.Simplex.faceSet_def]
    have herase : ({k}ᶜ : Finset (Fin (d + 1))) = Finset.univ.erase k := by ext j; simp
    have hKsum : ∑ j ∈ ({k}ᶜ : Finset (Fin (d + 1))), α j = 1 := by
      have h := Finset.add_sum_erase Finset.univ α (Finset.mem_univ k)
      rw [← herase, hαk, zero_add] at h
      exact h.trans h1
    have hKcm : ({k}ᶜ : Finset (Fin (d + 1))).centerMass α s.points = xk := by
      rw [Finset.centerMass, hKsum, inv_one, one_smul]
      have hv := Finset.add_sum_erase Finset.univ (fun j ↦ α j • v j) (Finset.mem_univ k)
      rw [← herase, hαk, zero_smul, zero_add] at hv
      exact hv.trans hsum
    rw [← hKcm]
    exact Finset.centerMass_mem_convexHull _ (fun j _ ↦ h0 j) (hKsum.symm ▸ zero_lt_one)
      fun j hj ↦ Set.mem_image_of_mem _ (Finset.mem_coe.mpr hj)
  exact ⟨s, hs_eq, ⟨hsub, hfacets⟩, hL_le⟩

/-- **Gale's inscribing theorem**: every closed subset $P$ of diameter $1$ in a finite-dimensional
real inner product space $E$ forces $1 \le \dim_{\mathbb{R}} E$ and is inscribed in an equilateral
$(\dim_{\mathbb{R}} E)$-simplex $s$ of edge length at most
$\sqrt{\dim_{\mathbb{R}} E (\dim_{\mathbb{R}} E + 1) / 2}$. -/
theorem exists_equilateral_isInscribedInSimplex_of_diam_eq_one [FiniteDimensional ℝ E]
    {P : Set E} (hclosed : IsClosed P) (hdiam : Metric.diam P = 1) :
    1 ≤ Module.finrank ℝ E ∧
      ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ E),
        s.Equilateral ∧ P.IsInscribedInSimplex s ∧
          s.maxEdgeLength ≤
            Real.sqrt ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 1) / 2) := by
  have hbdd : Bornology.IsBounded P := by
    by_contra hnot
    have h0 := Metric.diam_eq_zero_of_unbounded hnot
    linarith
  have hcomp : IsCompact P := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hnt : P.Nontrivial := by
    by_contra hnot
    rw [Set.not_nontrivial_iff] at hnot
    have h0 := Metric.diam_subsingleton hnot
    linarith
  have hne : P.Nonempty := hnt.nonempty
  have hd : 1 ≤ Module.finrank ℝ E := by
    by_contra hd0
    have hrank0 : Module.finrank ℝ E = 0 := by omega
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hrank0
    have h0 := Metric.diam_subsingleton (Set.subsingleton_of_subsingleton (s := P))
    linarith
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨u, hu_sum, hu_norm, hu_inner, hu_parseval⟩ := exists_tight_frame d hd rfl
  have hcont : ∀ v : E, Continuous (fun x : E ↦ ⟪x, v⟫) := fun v ↦ by fun_prop
  let bPlus : Fin (d + 1) → ℝ := fun i ↦ sSup ((fun x : E ↦ ⟪x, u i⟫) '' P)
  let bMinus : Fin (d + 1) → ℝ := fun i ↦ sSup ((fun x : E ↦ ⟪x, -u i⟫) '' P)
  have hb_pair : ∀ i : Fin (d + 1), bPlus i + bMinus i ≤ 1 := by
    intro i
    obtain ⟨x, hxP, hx_eq⟩ := (hcomp.image (hcont (u i))).sSup_mem (hne.image _)
    obtain ⟨y, hyP, hy_eq⟩ := (hcomp.image (hcont (-u i))).sSup_mem (hne.image _)
    calc
      bPlus i + bMinus i = ⟪x, u i⟫ + ⟪y, -u i⟫ := by
        dsimp only [bPlus, bMinus]
        rw [← hx_eq, ← hy_eq]
      _ = ⟪x - y, u i⟫ := by rw [inner_neg_right, inner_sub_left]; ring
      _ ≤ ‖x - y‖ * ‖u i‖ := real_inner_le_norm (x - y) (u i)
      _ = dist x y := by rw [hu_norm i, mul_one, dist_eq_norm]
      _ ≤ Metric.diam P := Metric.dist_le_diam_of_mem hbdd hxP hyP
      _ = 1 := hdiam
  have hsum_pair : (∑ i : Fin (d + 1), bPlus i) + (∑ i : Fin (d + 1), bMinus i) ≤ (d : ℝ) + 1 := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun i _ ↦ hb_pair i).trans_eq (by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one])
  refine ⟨hd, ?_⟩
  rcases le_total (∑ i : Fin (d + 1), bPlus i) (∑ i : Fin (d + 1), bMinus i) with hle | hle
  · exact gale_simplex_from_frame hd hcomp hnt u hu_sum hu_norm hu_inner hu_parseval
      (by linarith)
  · have hneg_sum : ∑ i : Fin (d + 1), -u i = 0 := by rw [Finset.sum_neg_distrib, hu_sum, neg_zero]
    have hneg_norm : ∀ i : Fin (d + 1), ‖-u i‖ = 1 := fun i ↦ by rw [norm_neg, hu_norm i]
    have hneg_inner : ∀ {i j : Fin (d + 1)}, i ≠ j → ⟪-u i, -u j⟫ = -(d : ℝ)⁻¹ :=
      fun {i j} hij ↦ by rw [inner_neg_neg]; exact hu_inner hij
    have hneg_parseval : ∀ x : E,
        ∑ i : Fin (d + 1), ⟪x, -u i⟫ • (-u i) = (((d : ℝ) + 1) / (d : ℝ)) • x := by
      intro x
      simp_rw [inner_neg_right, neg_smul, smul_neg, neg_neg]
      exact hu_parseval x
    exact gale_simplex_from_frame hd hcomp hnt (fun i ↦ -u i) hneg_sum hneg_norm hneg_inner
      hneg_parseval (by linarith)

/-- **Gale's enclosing theorem**: every bounded subset $P$ of diameter $1$ in a
$d$-dimensional real inner product space $E$ is contained in a closed ball of radius equal to the
circumradius of any unit-edge equilateral $d$-simplex $s$, and hence some translate $v + P$ lies in
the closed circumsphere ball of $s$. -/
theorem exists_vadd_subset_closedBall_equilateral [FiniteDimensional ℝ E] {P : Set E}
    (hbdd : Bornology.IsBounded P) (hdiam : Metric.diam P = 1)
    {d : ℕ} (hd : d = Module.finrank ℝ E) (s : Affine.Simplex ℝ E d)
    (hs : s.Equilateral) (hs_diam : s.maxEdgeLength = 1) :
    (∃ c : E, P ⊆ Metric.closedBall c s.circumradius) ∧
      ∃ v : E, (v +ᵥ P) ⊆ Metric.closedBall s.circumcenter s.circumradius := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hdiam
  have hjung := Metric.subset_closedBall_circumcenter_jung hne hbdd
  have hR : s.circumradius =
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) *
        Metric.diam P := by
    rw [hs.circumradius_eq, hs_diam, hdiam, hd]
    ring_nf
  have hc : P ⊆ Metric.closedBall (Metric.circumcenter hne hbdd) s.circumradius := by
    simpa only [← hR] using hjung
  refine ⟨⟨Metric.circumcenter hne hbdd, hc⟩, s.circumcenter - Metric.circumcenter hne hbdd, ?_⟩
  intro y hy
  rw [mem_vadd_set] at hy
  rcases hy with ⟨x, hx, rfl⟩
  have hdist : dist ((s.circumcenter - Metric.circumcenter hne hbdd) +ᵥ x) s.circumcenter =
      dist x (Metric.circumcenter hne hbdd) := by
    rw [vadd_eq_add, dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  rw [Metric.mem_closedBall, hdist]
  exact Metric.mem_closedBall.mp (hc hx)

end GaleTheorems

end Set

/-! ### Concrete Two-Dimensional Witnesses -/

namespace EuclideanGeometry

/-- Vertices $(0, 1)$, $(\sqrt{3}/2, -1/2)$, and $(-\sqrt{3}/2, -1/2)$ in $\mathbb{R}^2$ of a
centered equilateral triangle of edge length $\sqrt{3}$ and inradius $1/2$. -/
noncomputable def centeredGaleVertices2D : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 1], !₂[Real.sqrt 3 / 2, -(1 / 2)], !₂[-(Real.sqrt 3 / 2), -(1 / 2)]]

/-- Definitional unfolding of `EuclideanGeometry.centeredGaleVertices2D`. -/
theorem centeredGaleVertices2D_def :
    centeredGaleVertices2D =
      ![!₂[0, 1], !₂[Real.sqrt 3 / 2, -(1 / 2)], !₂[-(Real.sqrt 3 / 2), -(1 / 2)]] := by
  rfl

/-- Evaluation of `centeredGaleVertices2D` at index `0`. -/
@[simp, grind =]
theorem centeredGaleVertices2D_zero :
    centeredGaleVertices2D 0 = !₂[0, 1] := by
  rfl

/-- Evaluation of `centeredGaleVertices2D` at index `1`. -/
@[simp, grind =]
theorem centeredGaleVertices2D_one :
    centeredGaleVertices2D 1 = !₂[Real.sqrt 3 / 2, -(1 / 2)] := by
  rfl

/-- Evaluation of `centeredGaleVertices2D` at index `2`. -/
@[simp, grind =]
theorem centeredGaleVertices2D_two :
    centeredGaleVertices2D 2 = !₂[-(Real.sqrt 3 / 2), -(1 / 2)] := by
  rfl

/-- The vertices `centeredGaleVertices2D` are affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_centeredGaleVertices2D :
    AffineIndependent ℝ centeredGaleVertices2D := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · simp
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 3 // x ≠ 0}),
    g x • (centeredGaleVertices2D x -ᵥ centeredGaleVertices2D 0) = 0 at hg
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hc0 : g ⟨1, by decide⟩ * (Real.sqrt 3 / 2) - g ⟨2, by decide⟩ * (Real.sqrt 3 / 2) = 0 := by
    simpa [centeredGaleVertices2D, vsub_eq_sub, sub_eq_add_neg] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have hc1 : g ⟨1, by decide⟩ * (-(3 / 2)) + g ⟨2, by decide⟩ * (-(3 / 2)) = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp [centeredGaleVertices2D, vsub_eq_sub] at h
    linarith
  have hs3 : 0 < Real.sqrt 3 / 2 := by positivity
  have hdiff : g ⟨1, by decide⟩ = g ⟨2, by decide⟩ := by nlinarith
  have hsum : g ⟨1, by decide⟩ + g ⟨2, by decide⟩ = 0 := by linarith
  have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
  have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact hg1
  · exact hg2

/-- The centered equilateral $2$-simplex in $\mathbb{R}^2$ with inradius $1/2$ and edge length
$\sqrt{3}$. -/
noncomputable def centeredGaleSimplex2D : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨centeredGaleVertices2D, affineIndependent_centeredGaleVertices2D⟩

/-- Definitional unfolding of `EuclideanGeometry.centeredGaleSimplex2D`. -/
theorem centeredGaleSimplex2D_def :
    centeredGaleSimplex2D =
      ⟨centeredGaleVertices2D, affineIndependent_centeredGaleVertices2D⟩ := by
  rfl

/-- Vertex family of `EuclideanGeometry.centeredGaleSimplex2D`. -/
@[simp, grind =]
theorem centeredGaleSimplex2D_points :
    centeredGaleSimplex2D.points = centeredGaleVertices2D := by
  rfl

/-- `centeredGaleSimplex2D` is equilateral with edge length $\sqrt{3}$. -/
theorem equilateral_centeredGaleSimplex2D : centeredGaleSimplex2D.Equilateral := by
  refine ⟨Real.sqrt 3, fun i j hij ↦ ?_⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hsq : dist (centeredGaleSimplex2D.points i) (centeredGaleSimplex2D.points j) ^ 2 = 3 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    all_goals try exact (hij rfl).elim
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        centeredGaleSimplex2D_points, centeredGaleVertices2D_zero, centeredGaleVertices2D_one,
        centeredGaleVertices2D_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
      nlinarith [h3]
  rw [← Real.sqrt_sq dist_nonneg, hsq]

/-- The longest edge length of `centeredGaleSimplex2D` equals $\sqrt{3}$. -/
@[simp, grind =]
theorem maxEdgeLength_centeredGaleSimplex2D :
    centeredGaleSimplex2D.maxEdgeLength = Real.sqrt 3 := by
  rw [← equilateral_centeredGaleSimplex2D.dist_eq_maxEdgeLength (by decide : (0 : Fin 3) ≠ 1)]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hsq : dist (centeredGaleSimplex2D.points 0) (centeredGaleSimplex2D.points 1) ^ 2 = 3 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, centeredGaleSimplex2D_points, centeredGaleVertices2D_zero,
      centeredGaleVertices2D_one, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    nlinarith [h3]
  rw [← Real.sqrt_sq dist_nonneg, hsq]

/-- The inradius of `centeredGaleSimplex2D` equals $1/2$. -/
@[simp, grind =]
theorem inradius_centeredGaleSimplex2D : centeredGaleSimplex2D.inradius = 1 / 2 := by
  rw [equilateral_centeredGaleSimplex2D.inradius_eq, maxEdgeLength_centeredGaleSimplex2D]
  simp only [Nat.cast_ofNat]
  have h12 : Real.sqrt (2 * (2 : ℝ) * ((2 : ℝ) + 1)) = 2 * Real.sqrt 3 := by
    rw [show (2 : ℝ) * 2 * (2 + 1) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [h12]
  field_simp [h3]

/-- The circumradius of `centeredGaleSimplex2D` equals $1$. -/
@[simp, grind =]
theorem circumradius_centeredGaleSimplex2D : centeredGaleSimplex2D.circumradius = 1 := by
  rw [equilateral_centeredGaleSimplex2D.circumradius_eq, maxEdgeLength_centeredGaleSimplex2D]
  simp only [Nat.cast_ofNat]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h23 : Real.sqrt ((2 : ℝ) / (2 * 2 + 2)) = (Real.sqrt 3)⁻¹ := by
    rw [show (2 : ℝ) / (2 * 2 + 2) = (3 : ℝ)⁻¹ by norm_num, Real.sqrt_inv]
  rw [h23]
  exact inv_mul_cancel₀ h3

/-- The closed unit-diameter disk $\overline{B}(0, 1/2)$ in $\mathbb{R}^2$ is inscribed in
`centeredGaleSimplex2D`. -/
theorem closedBall_isInscribedInSimplex_centeredGaleSimplex2D :
    Set.IsInscribedInSimplex (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))
      centeredGaleSimplex2D := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have h3' : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  have hcoords : ∀ x : EuclideanSpace ℝ (Fin 2),
      let α₀ : ℝ := (1 + 2 * x 1) / 3
      let α₁ : ℝ := (1 + Real.sqrt 3 * x 0 - x 1) / 3
      let α₂ : ℝ := (1 - Real.sqrt 3 * x 0 - x 1) / 3
      α₀ + α₁ + α₂ = 1 ∧
        α₀ • centeredGaleSimplex2D.points 0 + α₁ • centeredGaleSimplex2D.points 1 +
          α₂ • centeredGaleSimplex2D.points 2 = x := by
    intro x α₀ α₁ α₂
    refine ⟨by dsimp [α₀, α₁, α₂]; ring, ?_⟩
    ext k
    fin_cases k
    · simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        centeredGaleSimplex2D_points, centeredGaleVertices2D_zero, centeredGaleVertices2D_one,
        centeredGaleVertices2D_two]
      dsimp [α₀, α₁, α₂]
      ring_nf
      rw [h3]
      ring
    · simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        centeredGaleSimplex2D_points, centeredGaleVertices2D_zero, centeredGaleVertices2D_one,
        centeredGaleVertices2D_two]
      dsimp [α₀, α₁, α₂]
      ring
  refine ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
  · have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 2) ^ 2 := by
      have h := Metric.mem_closedBall.mp hx
      rw [dist_zero_right] at h
      have hsq : ‖x‖ ^ 2 ≤ (1 / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) h 2
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs] at hsq
    have hx1 : 0 ≤ 1 + 2 * x 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (2 * x 1 + 1)]
    have hcs1 : (Real.sqrt 3 * x 0 - x 1) ^ 2 ≤ 1 := by
      have h1 : (Real.sqrt 3 * x 0 - x 1) ^ 2 ≤ (3 + 1) * (x 0 ^ 2 + x 1 ^ 2) := by
        nlinarith [sq_nonneg (x 0 + Real.sqrt 3 * x 1), h3]
      linarith
    have hcs2 : (Real.sqrt 3 * x 0 + x 1) ^ 2 ≤ 1 := by
      have h1 : (Real.sqrt 3 * x 0 + x 1) ^ 2 ≤ (3 + 1) * (x 0 ^ 2 + x 1 ^ 2) := by
        nlinarith [sq_nonneg (x 0 - Real.sqrt 3 * x 1), h3]
      linarith
    have hα0 : 0 ≤ (1 + 2 * x 1) / 3 := by linarith
    have hα1 : 0 ≤ (1 + Real.sqrt 3 * x 0 - x 1) / 3 := by nlinarith
    have hα2 : 0 ≤ (1 - Real.sqrt 3 * x 0 - x 1) / 3 := by nlinarith
    obtain ⟨hsum, hcomb⟩ := hcoords x
    refine centeredGaleSimplex2D.mem_closedSimplex_iff.mpr
      ⟨![(1 + 2 * x 1) / 3, (1 + Real.sqrt 3 * x 0 - x 1) / 3,
          (1 - Real.sqrt 3 * x 0 - x 1) / 3], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> assumption
    · rw [Fin.sum_univ_three]; exact hsum
    · rw [Fin.sum_univ_three]; exact hcomb
  · have hpt_mem : ∀ p : EuclideanSpace ℝ (Fin 2),
        p 0 ^ 2 + p 1 ^ 2 = (1 / 2) ^ 2 →
        p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg p),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, hp, Real.sqrt_sq (by norm_num)]
    simp_rw [← centeredGaleSimplex2D.faceOpposite_closedSimplex]
    fin_cases i <;> dsimp only
    · refine ⟨!₂[0, -(1 / 2)], hpt_mem _ (by simp), ?_⟩
      rw [Affine.Simplex.mem_closedSimplex_iff]
      refine ⟨![1 / 2, 1 / 2], fun j ↦ by fin_cases j <;> norm_num,
        by simp [Fin.sum_univ_two]; norm_num, ?_⟩
      ext k
      fin_cases k <;>
        simp [Fin.sum_univ_two, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
          Fin.succAbove]; ring
    · refine ⟨!₂[-(Real.sqrt 3 / 4), 1 / 4], hpt_mem _ (by simp; nlinarith [h3]), ?_⟩
      rw [Affine.Simplex.mem_closedSimplex_iff]
      refine ⟨![1 / 2, 1 / 2], fun j ↦ by fin_cases j <;> norm_num,
        by simp [Fin.sum_univ_two]; norm_num, ?_⟩
      ext k
      fin_cases k <;>
        simp [Fin.sum_univ_two, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
          Fin.succAbove] <;> ring
    · refine ⟨!₂[Real.sqrt 3 / 4, 1 / 4], hpt_mem _ (by simp; nlinarith [h3]), ?_⟩
      rw [Affine.Simplex.mem_closedSimplex_iff]
      refine ⟨![1 / 2, 1 / 2], fun j ↦ by fin_cases j <;> norm_num,
        by simp [Fin.sum_univ_two]; norm_num, ?_⟩
      ext k
      fin_cases k <;>
        simp [Fin.sum_univ_two, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
          Fin.succAbove] <;> ring

/-- Negative witness: the singleton `{0}` in $\mathbb{R}^2$ is not inscribed in
`centeredGaleSimplex2D`. -/
theorem not_singleton_isInscribedInSimplex_centeredGaleSimplex2D :
    ¬ Set.IsInscribedInSimplex {(0 : EuclideanSpace ℝ (Fin 2))} centeredGaleSimplex2D := by
  intro h
  obtain ⟨x, hx0, hxf⟩ := h.2 0
  rw [mem_singleton_iff] at hx0
  subst hx0
  rw [← centeredGaleSimplex2D.faceOpposite_closedSimplex 0,
    (centeredGaleSimplex2D.faceOpposite 0).mem_closedSimplex_iff] at hxf
  obtain ⟨α, _, hα1, hsum⟩ := hxf
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
  simp only [Affine.Simplex.faceOpposite_point_eq_point_succAbove,
    centeredGaleSimplex2D_points] at hc1
  simp [Fin.sum_univ_two, Fin.succAbove] at hc1
  rw [Fin.sum_univ_two] at hα1
  linarith

/-- The longest edge length of `PaperLib.Affine.Triangle.equilateralTriangle2D` equals $1$. -/
@[simp, grind =]
theorem equilateralTriangle2D_maxEdgeLength :
    PaperLib.Affine.Triangle.equilateralTriangle2D.maxEdgeLength = 1 := by
  have h01 : dist (PaperLib.Affine.Triangle.equilateralTriangle2D.points 0)
      (PaperLib.Affine.Triangle.equilateralTriangle2D.points 1) = 1 := by
    rw [← Real.sqrt_sq dist_nonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq]
  rw [← PaperLib.Affine.Triangle.equilateral_equilateralTriangle2D.dist_eq_maxEdgeLength
    (by decide : (0 : Fin 3) ≠ 1), h01]

/-- The inradius of `PaperLib.Affine.Triangle.equilateralTriangle2D` equals $1 / (2 \sqrt{3})$. -/
@[simp, grind =]
theorem equilateralTriangle2D_inradius :
    PaperLib.Affine.Triangle.equilateralTriangle2D.inradius = 1 / (2 * Real.sqrt 3) := by
  rw [PaperLib.Affine.Triangle.equilateral_equilateralTriangle2D.inradius_eq,
    equilateralTriangle2D_maxEdgeLength]
  simp only [Nat.cast_ofNat]
  have h12 : Real.sqrt (2 * (2 : ℝ) * ((2 : ℝ) + 1)) = 2 * Real.sqrt 3 := by
    rw [show (2 : ℝ) * 2 * (2 + 1) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [h12]

/-- The circumradius of `PaperLib.Affine.Triangle.equilateralTriangle2D` equals $1 / \sqrt{3}$. -/
@[simp, grind =]
theorem equilateralTriangle2D_circumradius :
    PaperLib.Affine.Triangle.equilateralTriangle2D.circumradius = 1 / Real.sqrt 3 := by
  rw [PaperLib.Affine.Triangle.equilateral_equilateralTriangle2D.circumradius_eq,
    equilateralTriangle2D_maxEdgeLength, mul_one]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) / (2 * 2 + 2) = (3 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, one_div]

/-- Enclosing witness for Gale's enclosing theorem: the unit-diameter closed disk
$\overline{B}(0, 1/2)$ translates into the circumcircle ball of `equilateralTriangle2D`. -/
theorem exists_vadd_closedBall_subset_equilateralTriangle2D :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      (v +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) ⊆
        Metric.closedBall PaperLib.Affine.Triangle.equilateralTriangle2D.circumcenter
          PaperLib.Affine.Triangle.equilateralTriangle2D.circumradius := by
  have hdiam : Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) = 1 := by
    refine le_antisymm ?_ ?_
    · exact (Metric.diam_closedBall (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by norm_num)
    · have hp : (!₂[-(1 / 2), 0] : EuclideanSpace ℝ (Fin 2)) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp
      have hq : (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp
      have hdist : dist (!₂[-(1 / 2), 0] : EuclideanSpace ℝ (Fin 2)) !₂[1 / 2, 0] = 1 := by
        rw [← Real.sqrt_sq dist_nonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp [Real.dist_eq]
        norm_num
      calc
        (1 : ℝ) = dist (!₂[-(1 / 2), 0] : EuclideanSpace ℝ (Fin 2)) !₂[1 / 2, 0] := hdist.symm
        _ ≤ Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :=
          Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hp hq
  exact (Set.exists_vadd_subset_closedBall_equilateral Metric.isBounded_closedBall hdiam
    finrank_euclideanSpace_fin.symm PaperLib.Affine.Triangle.equilateralTriangle2D
    PaperLib.Affine.Triangle.equilateral_equilateralTriangle2D
    equilateralTriangle2D_maxEdgeLength).2

/-- Sharpness witness for the Blumenthal–Wahlin threshold in $\mathbb{R}^2$: every two vertices of
`equilateralTriangle2D` lie in a closed ball of radius $1/2$, whereas no closed ball of radius
$1/2$ contains all three vertices. -/
theorem equilateralTriangle2D_range_pair_subset_closedBall_and_not_all :
    (∀ i j : Fin 3, ∃ c : EuclideanSpace ℝ (Fin 2),
      ({PaperLib.Affine.Triangle.equilateralTriangle2D.points i,
        PaperLib.Affine.Triangle.equilateralTriangle2D.points j} :
          Set (EuclideanSpace ℝ (Fin 2))) ⊆
        Metric.closedBall c (1 / 2)) ∧
      ¬ ∃ c : EuclideanSpace ℝ (Fin 2),
        Set.range PaperLib.Affine.Triangle.equilateralTriangle2D.points ⊆
          Metric.closedBall c (1 / 2) := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · refine ⟨midpoint ℝ (PaperLib.Affine.Triangle.equilateralTriangle2D.points i)
      (PaperLib.Affine.Triangle.equilateralTriangle2D.points j), ?_⟩
    have hdist_ij : dist (PaperLib.Affine.Triangle.equilateralTriangle2D.points i)
        (PaperLib.Affine.Triangle.equilateralTriangle2D.points j) ≤ 1 := by
      rw [← equilateralTriangle2D_maxEdgeLength]
      exact PaperLib.Affine.Triangle.equilateralTriangle2D.dist_points_le_maxEdgeLength i j
    rintro x (rfl | rfl) <;> rw [Metric.mem_closedBall]
    · rw [dist_left_midpoint]
      simp only [PaperLib.Affine.Triangle.equilateralTriangle2D_points] at hdist_ij
      norm_num
      linarith
    · rw [dist_right_midpoint]
      simp only [PaperLib.Affine.Triangle.equilateralTriangle2D_points] at hdist_ij
      norm_num
      linarith
  · rintro ⟨c, hc⟩
    have hsum_ball :
        ∑ i : Fin 3, dist (PaperLib.Affine.Triangle.equilateralTriangle2D.points i) c ^ 2 ≤
          3 * (1 / 2 : ℝ) ^ 2 := by
      have hle : ∀ i : Fin 3,
          dist (PaperLib.Affine.Triangle.equilateralTriangle2D.points i) c ^ 2 ≤
            (1 / 2 : ℝ) ^ 2 := by
        intro i
        have hi : dist (PaperLib.Affine.Triangle.equilateralTriangle2D.points i) c ≤ 1 / 2 :=
          Metric.mem_closedBall.mp (hc (Set.mem_range_self i))
        exact pow_le_pow_left₀ dist_nonneg hi 2
      exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq (by norm_num)
    have hsum_huygens :
        ∑ i : Fin 3, dist (PaperLib.Affine.Triangle.equilateralTriangle2D.points i) c ^ 2 =
          3 * dist PaperLib.Affine.Triangle.equilateralTriangle2D.centroid c ^ 2 +
            ∑ i : Fin 3, dist (PaperLib.Affine.Triangle.equilateralTriangle2D.points i)
              PaperLib.Affine.Triangle.equilateralTriangle2D.centroid ^ 2 := by
      let G := PaperLib.Affine.Triangle.equilateralTriangle2D.centroid
      have hG : ∑ i : Fin 3, (PaperLib.Affine.Triangle.equilateralTriangle2D.points i -ᵥ G) = 0 :=
        PaperLib.Affine.Triangle.equilateralTriangle2D.centroid_weighted_vsub_eq_zero
      have hexp : ∀ i : Fin 3,
          dist (PaperLib.Affine.Triangle.equilateralTriangle2D.points i) c ^ 2 =
            dist (PaperLib.Affine.Triangle.equilateralTriangle2D.points i) G ^ 2 +
              2 * ⟪PaperLib.Affine.Triangle.equilateralTriangle2D.points i -ᵥ G, G -ᵥ c⟫ +
              dist G c ^ 2 := by
        intro i
        rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
          ← vsub_add_vsub_cancel (PaperLib.Affine.Triangle.equilateralTriangle2D.points i) G c,
          norm_add_sq_real, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
          dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))]
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, hG, inner_zero_left, mul_zero, add_zero]
      ring
    have hR : ∀ i : Fin 3, dist (PaperLib.Affine.Triangle.equilateralTriangle2D.points i)
        PaperLib.Affine.Triangle.equilateralTriangle2D.centroid ^ 2 = 1 / 3 := by
      intro i
      rw [PaperLib.Affine.Triangle.equilateral_equilateralTriangle2D.dist_point_centroid_eq i,
        equilateralTriangle2D_maxEdgeLength, mul_one]
      simp only [Nat.cast_ofNat]
      rw [show (2 : ℝ) / (2 * 2 + 2) = (3 : ℝ)⁻¹ by norm_num, Real.sq_sqrt (by norm_num)]
      norm_num
    simp_rw [hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_huygens
    nlinarith [sq_nonneg (dist PaperLib.Affine.Triangle.equilateralTriangle2D.centroid c)]

end EuclideanGeometry
