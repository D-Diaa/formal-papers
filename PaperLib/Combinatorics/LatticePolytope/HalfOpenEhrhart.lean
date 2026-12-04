module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Combinatorics.LatticePolytope.IntegralEquiv
public import PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Interior Lattice Enumeration and Half-Open Simplicial Ehrhart Theory

This module develops interior lattice-point enumeration, barycentric coordinate functionals on
lattice simplices, half-open simplices $\Delta(S, B)$, $B$-masked fundamental parallelepipeds
$\Pi(S, B)$, parallelepiped duality, and simplicial Ehrhart–Macdonald reciprocity under standard
Lean axioms:

1. **Interior enumeration**: `LatticePolytope.interiorLatticeSet`,
   `LatticePolytope.interiorLatticeCount`, `LatticePolytope.interiorLatticeSeries`.
2. **Simplex barycentric coordinates**: `LatticePolytope.simplexCoord`,
   `LatticePolytope.simplexCoord_vertex_self`, `LatticePolytope.simplexCoord_vertex_of_ne`,
   `LatticePolytope.sum_simplexCoord_eq_one`, `LatticePolytope.sum_simplexCoord_smul_eq_self`,
   `LatticePolytope.simplexCoord_eq_weight`.
3. **Half-open simplices and reciprocity**: `LatticePolytope.halfOpenSimplex`,
   `LatticePolytope.maskedParallelepiped`, `LatticePolytope.maskedParallelepipedDualEquiv`,
   `LatticePolytope.maskedSimplexLatticeEquiv`, `LatticePolytope.halfOpenSeries`,
   `LatticePolytope.reflect_maskedParallelepiped_sum`,
   `LatticePolytope.ehrhartReciprocity_of_interiorSeries`,
   `LatticePolytope.ehrhartReciprocity_simplex`.
-/

public section

open scoped Pointwise Polynomial
open PaperLib.LatticePolytope (ehrhartPoly natDegree_ehrhartPoly_le eval_ehrhartPoly)

namespace LatticePolytope

/-! ### Interior lattice enumeration -/

section InteriorLattice

/-- Integer lattice points in $q\,\mathrm{relint}(P) \subseteq \mathbb{R}^\iota$. -/
@[expose] def interiorLatticeSet {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) : Set (ι → ℤ) :=
  latticeSet (intrinsicInterior ℝ P) q

/-- Definitional characterization of `LatticePolytope.interiorLatticeSet`. -/
theorem interiorLatticeSet_def {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) :
    interiorLatticeSet P q = latticeSet (intrinsicInterior ℝ P) q := rfl

/-- Membership characterization for `LatticePolytope.interiorLatticeSet`. -/
@[simp, grind =] lemma mem_interiorLatticeSet {ι : Type*} {P : Set (ι → ℝ)} {q : ℕ}
    {z : ι → ℤ} :
    z ∈ interiorLatticeSet P q ↔ intCast z ∈ (q : ℝ) • intrinsicInterior ℝ P := Iff.rfl

/-- Every lattice point in $q\,\mathrm{relint}(P)$ lies in $qP \cap \mathbb{Z}^\iota$. -/
theorem interiorLatticeSet_subset_latticeSet {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) :
    interiorLatticeSet P q ⊆ latticeSet P q := fun _ hz ↦
  mem_latticeSet.mpr (Set.smul_set_mono intrinsicInterior_subset (mem_interiorLatticeSet.mp hz))

/-- For nonempty convex $P$ ($\iota$ finite), `interiorLatticeSet P 0 = {0}`. -/
theorem interiorLatticeSet_zero_of_nonempty {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hConv : Convex ℝ P) (hP : P.Nonempty) : interiorLatticeSet P 0 = {0} := by
  have := Fintype.ofFinite ι; exact latticeSet_zero_of_nonempty (hP.intrinsicInterior hConv)

/-- Any integer dilation of $\mathrm{relint}(P)$ for bounded $P$ ($\iota$ finite) is finite. -/
theorem finite_interiorLatticeSet_of_isBounded {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) (q : ℕ) : (interiorLatticeSet P q).Finite :=
  (finite_latticeSet_of_isBounded hP q).subset (interiorLatticeSet_subset_latticeSet P q)

/-- For full-dimensional $P \subseteq \mathbb{R}^\iota$, `interiorLatticeSet` uses `interior`. -/
theorem interiorLatticeSet_eq_latticeSet_interior {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hdim : affineDim P = Fintype.card ι) (q : ℕ) :
    interiorLatticeSet P q = latticeSet (interior P) q := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [interiorLatticeSet_def]
  · have hdir : (affineSpan ℝ P).direction = ⊤ := direction_affineSpan ℝ P ▸
      Submodule.eq_top_of_finrank_eq
        (by rw [← affineDim_def, hdim, Module.finrank_fintype_fun_eq_card])
    have hspan : affineSpan ℝ P = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction
        (hdir ▸ trivial : y -ᵥ x₀ ∈ (affineSpan ℝ P).direction) (subset_affineSpan ℝ P hx₀)
    rw [interiorLatticeSet_def, show intrinsicInterior ℝ P = interior P from by
      ext x; rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds]
      simp [hspan]]

/-- The interior Ehrhart lattice-point count $|q\,\mathrm{relint}(P) \cap \mathbb{Z}^\iota|$. -/
@[expose] noncomputable def interiorLatticeCount {ι : Type*} (P : Set (ι → ℝ))
    (q : ℕ) : ℕ :=
  Set.ncard (interiorLatticeSet P q)

/-- Definitional characterization of `LatticePolytope.interiorLatticeCount`. -/
theorem interiorLatticeCount_def {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) :
    interiorLatticeCount P q = Set.ncard (interiorLatticeSet P q) := rfl

/-- The interior lattice count never exceeds `LatticePolytope.ehrCount` for bounded sets. -/
theorem interiorLatticeCount_le_ehrCount {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) (q : ℕ) : interiorLatticeCount P q ≤ ehrCount P q :=
  Set.ncard_le_ncard (interiorLatticeSet_subset_latticeSet P q)
    (finite_latticeSet_of_isBounded hP q)

/-- Any nonempty convex subset ($\iota$ finite) satisfies `interiorLatticeCount P 0 = 1`. -/
theorem interiorLatticeCount_zero_of_convex {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hConv : Convex ℝ P) (hP : P.Nonempty) : interiorLatticeCount P 0 = 1 := by
  rw [interiorLatticeCount_def, interiorLatticeSet_zero_of_nonempty hConv hP, Set.ncard_singleton]

/-- For full-dimensional $P$, `interiorLatticeCount P q = Set.ncard (latticeSet (interior P) q)`.
-/
theorem interiorLatticeCount_eq_ncard_interior {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hdim : affineDim P = Fintype.card ι) (q : ℕ) :
    interiorLatticeCount P q = Set.ncard (latticeSet (interior P) q) := by
  rw [interiorLatticeCount_def, interiorLatticeSet_eq_latticeSet_interior hdim q]

/-- Unimodular affine equivalences preserve `LatticePolytope.interiorLatticeCount`. -/
theorem IsUnimodularAffineEquiv.interiorLatticeCount_eq {ι κ : Type*} [Finite ι] [Finite κ]
    {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)} (hf : IsUnimodularAffineEquiv f) (P : Set (ι → ℝ)) (q : ℕ) :
    interiorLatticeCount (f '' P) q = interiorLatticeCount P q := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  rw [interiorLatticeCount_def, interiorLatticeSet_def, AffineEquiv.intrinsicInterior_image,
    ← ehrCount_def, ehrCount_image_affineEquiv hf, ehrCount_def, ← interiorLatticeSet_def,
    ← interiorLatticeCount_def]

/-- Interior Ehrhart series $\sum_{q \ge 1} \mathrm{ehr}_{\mathrm{relint}(P)}(q)\, X^q$. -/
@[expose] noncomputable def interiorLatticeSeries {ι : Type*} (P : Set (ι → ℝ)) : PowerSeries ℝ :=
  PowerSeries.mk fun q ↦ if q = 0 then 0 else (interiorLatticeCount P q : ℝ)

/-- Definitional characterization of `LatticePolytope.interiorLatticeSeries`. -/
theorem interiorLatticeSeries_def {ι : Type*} (P : Set (ι → ℝ)) :
    interiorLatticeSeries P =
      PowerSeries.mk fun q ↦ if q = 0 then 0 else (interiorLatticeCount P q : ℝ) := rfl

/-- Coefficient evaluation for `LatticePolytope.interiorLatticeSeries`. -/
@[simp, grind =] lemma coeff_interiorLatticeSeries {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) :
    PowerSeries.coeff q (interiorLatticeSeries P) =
      if q = 0 then 0 else (interiorLatticeCount P q : ℝ) := by
  rw [interiorLatticeSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `LatticePolytope.interiorLatticeSeries` is zero. -/
theorem coeff_interiorLatticeSeries_zero {ι : Type*} (P : Set (ι → ℝ)) :
    PowerSeries.coeff 0 (interiorLatticeSeries P) = 0 := by simp

/-- For $q > 0$, `PowerSeries.coeff q (interiorLatticeSeries P) = interiorLatticeCount P q`. -/
theorem coeff_interiorLatticeSeries_of_pos {ι : Type*} (P : Set (ι → ℝ)) {q : ℕ} (hq : 0 < q) :
    PowerSeries.coeff q (interiorLatticeSeries P) = (interiorLatticeCount P q : ℝ) := by
  simp [hq.ne']

end InteriorLattice

/-! ### Barycentric coordinates, half-open simplices, and masked parallelepipeds -/

section HalfOpenSimplex

private lemma mk_card_antidiagonalTuple_eq_invOneSubPow (k : ℕ) :
    PowerSeries.mk (fun m ↦ ((Finset.Nat.antidiagonalTuple k m).card : ℝ)) =
      (PowerSeries.invOneSubPow ℝ k).val := by
  induction k with
  | zero => ext m; cases m <;> simp [Finset.Nat.antidiagonalTuple_zero_zero,
      Finset.Nat.antidiagonalTuple_zero_succ, PowerSeries.invOneSubPow_zero]
  | succ k ih =>
    have h1 : (PowerSeries.invOneSubPow ℝ 1).val = PowerSeries.mk (fun _ ↦ (1 : ℝ)) := by
      rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]; ext m; simp
    have hcard : ∀ m : ℕ, (Finset.Nat.antidiagonalTuple (k + 1) m).card =
        ∑ uv ∈ Finset.antidiagonal m, (Finset.Nat.antidiagonalTuple k uv.2).card := fun m ↦ by
      let f : (Σ uv : Finset.antidiagonal m, Finset.Nat.antidiagonalTuple k uv.1.2) ≃
          Finset.Nat.antidiagonalTuple (k + 1) m :=
        { toFun := fun ⟨⟨uv, huv⟩, ⟨t, ht⟩⟩ ↦ ⟨Fin.cons uv.1 t, Finset.Nat.mem_antidiagonalTuple.mpr
            <| by rw [Fin.sum_cons, Finset.Nat.mem_antidiagonalTuple.mp ht,
              Finset.mem_antidiagonal.mp huv]⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨⟨(x 0, ∑ i : Fin k, x i.succ), Finset.mem_antidiagonal.mpr <|
              by simpa [Fin.sum_univ_succ] using Finset.Nat.mem_antidiagonalTuple.mp hx⟩,
            ⟨Fin.tail x, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩⟩
          left_inv := fun ⟨⟨_, _⟩, ⟨_, ht⟩⟩ ↦ Sigma.subtype_ext
            (Subtype.ext (Prod.ext rfl (by simp [Finset.Nat.mem_antidiagonalTuple.mp ht])))
            (by ext i; simp)
          right_inv := fun ⟨x, _⟩ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
      rw [← Fintype.card_coe, ← Fintype.card_congr f, Fintype.card_sigma,
        Finset.sum_coe_sort (Finset.antidiagonal m)
          fun uv ↦ Fintype.card (Finset.Nat.antidiagonalTuple k uv.2)]
      exact Finset.sum_congr rfl fun _ _ ↦ Fintype.card_coe _
    rw [show (PowerSeries.invOneSubPow ℝ (k + 1)).val =
      (PowerSeries.invOneSubPow ℝ 1).val * (PowerSeries.invOneSubPow ℝ k).val by
        rw [Nat.add_comm k 1, PowerSeries.invOneSubPow_add, Units.val_mul], ← ih, h1]
    ext m; rw [PowerSeries.coeff_mk, hcard m, Nat.cast_sum, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma affineCombination_mem_affineSpan {ι : Type*} {S : Finset (ι → ℤ)}
    (v₀ : S) (c : S → ℝ) (hc : ∑ v : S, c v = 1) :
    ∑ v : S, c v • intCast v.1 ∈ affineSpan ℝ (latticePolytope S) := by
  rw [show ∑ v : S, c v • intCast v.1 =
      (∑ v : S, c v • (intCast v.1 - intCast v₀.1)) +ᵥ intCast v₀.1 by
    simp only [vadd_eq_add, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc, one_smul,
      sub_add_cancel]]
  exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.sum_mem _ fun v _ ↦
    Submodule.smul_mem _ _ (direction_affineSpan ℝ (latticePolytope S) ▸
      vsub_mem_vectorSpan ℝ (intCast_mem_latticePolytope v.2)
        (intCast_mem_latticePolytope v₀.2)))
    (subset_affineSpan ℝ (latticePolytope S) (intCast_mem_latticePolytope v₀.2))

private lemma exists_simplexCoordCoeffs {ι : Type*} {S : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) (v₀ : S) :
    ∃ c : Option ι →₀ ℝ,
      (by classical
        exact c.sum (fun o r ↦ r • (fun v : S ↦ (intCast (simplexConeVec v.1) o : ℝ)))
          = Pi.single v₀ (1 : ℝ)) := by
  classical
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp <|
    (span_flip_eq_top_iff_linearIndependent.mpr
      (linearIndependent_simplexConeVec_of_affineIndependent hAff)) ▸ Submodule.mem_top

/-- Affine barycentric coordinate functional extending the vertex indicator $\delta_{v_0}$ from an
affinely independent lattice simplex $S$ to the ambient space $\mathbb{R}^\iota$. -/
noncomputable def simplexCoord {ι : Type*} {S : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) (v₀ : S) : (ι → ℝ) →ᵃ[ℝ] ℝ :=
  let c := (exists_simplexCoordCoeffs hAff v₀).choose
  { toFun := fun x ↦ c.sum fun o r ↦ r * Option.elim' 1 x o
    linear :=
      { toFun := fun x ↦ c.sum fun o r ↦ r * Option.elim' 0 x o
        map_add' := fun _ _ ↦ by
          simp only [Finsupp.sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun o _ ↦ by cases o <;> simp [mul_add]
        map_smul' := fun _ _ ↦ by
          simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun o _ ↦ by cases o <;> simp [mul_left_comm] }
    map_vadd' := fun _ _ ↦ by
      simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ ↦ by cases o <;> simp [mul_add] }

private lemma continuous_simplexCoord {ι : Type*} {S : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) (v₀ : S) :
    Continuous (simplexCoord hAff v₀) := by
  classical
  dsimp only [simplexCoord, AffineMap.coe_mk, Finsupp.sum]
  exact continuous_finsetSum _ fun o _ ↦ by
    cases o <;> [simpa using continuous_const; exact continuous_const.mul (continuous_apply _)]

/-- Evaluating `LatticePolytope.simplexCoord hAff v₀` at vertex $v_0$ yields $1$. -/
theorem simplexCoord_vertex_self {ι : Type*} {S : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) (v₀ : S) :
    simplexCoord hAff v₀ (intCast v₀.1) = 1 := by
  classical
  have hc := congrFun (exists_simplexCoordCoeffs hAff v₀).choose_spec v₀
  rw [Finsupp.sum, Finset.sum_apply] at hc
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at hc
  dsimp only [simplexCoord, AffineMap.coe_mk]
  rw [Finsupp.sum]
  exact (Finset.sum_congr rfl fun o _ ↦ by cases o <;> simp [intCast_apply]).trans hc

/-- Evaluating `LatticePolytope.simplexCoord hAff v₀` at any vertex $u \ne v_0$ yields $0$. -/
theorem simplexCoord_vertex_of_ne {ι : Type*} {S : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) {v₀ u : S} (huv : u ≠ v₀) :
    simplexCoord hAff v₀ (intCast u.1) = 0 := by
  classical
  have hc := congrFun (exists_simplexCoordCoeffs hAff v₀).choose_spec u
  rw [Finsupp.sum, Finset.sum_apply] at hc
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne huv] at hc
  dsimp only [simplexCoord, AffineMap.coe_mk]
  rw [Finsupp.sum]
  exact (Finset.sum_congr rfl fun o _ ↦ by cases o <;> simp [intCast_apply]).trans hc

/-- On the affine span of an affinely independent lattice simplex, the barycentric coordinates sum
to $1$. -/
theorem sum_simplexCoord_eq_one {ι : Type*} {S : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) {x : ι → ℝ}
    (hx : x ∈ affineSpan ℝ (latticePolytope S)) : ∑ v : S, simplexCoord hAff v x = 1 := by
  classical
  rw [latticePolytope_def, affineSpan_convexHull] at hx
  refine AffineMap.eqOn_affineSpan (s := intCast '' (S : Set (ι → ℤ)))
    (f := { toFun := fun y ↦ ∑ v : S, simplexCoord hAff v y
            linear := ∑ v : S, (simplexCoord hAff v).linear
            map_vadd' := fun p v ↦ by
              simp only [vadd_eq_add, LinearMap.sum_apply, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun w _ ↦ (simplexCoord hAff w).map_vadd p v })
    (g := AffineMap.const ℝ (ι → ℝ) (1 : ℝ)) ?_ hx
  rintro y ⟨z, hzS, rfl⟩
  dsimp only [AffineMap.coe_mk, AffineMap.const_apply]
  rw [Finset.sum_eq_single ⟨z, hzS⟩]
  · exact simplexCoord_vertex_self hAff ⟨z, hzS⟩
  · intro v _ hne
    exact simplexCoord_vertex_of_ne hAff hne.symm
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every point in the affine span of an affinely independent lattice simplex is recovered by its
barycentric coordinate combination. -/
theorem sum_simplexCoord_smul_eq_self {ι : Type*} {S : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) {x : ι → ℝ}
    (hx : x ∈ affineSpan ℝ (latticePolytope S)) :
    ∑ v : S, simplexCoord hAff v x • intCast v.1 = x := by
  classical
  rw [latticePolytope_def, affineSpan_convexHull] at hx
  refine AffineMap.eqOn_affineSpan (s := intCast '' (S : Set (ι → ℤ)))
    (f := { toFun := fun y ↦ ∑ v : S, simplexCoord hAff v y • intCast v.1
            linear :=
              { toFun := fun d ↦ ∑ v : S, (simplexCoord hAff v).linear d • intCast v.1
                map_add' := fun _ _ ↦ by simp only [map_add, add_smul, Finset.sum_add_distrib]
                map_smul' := fun _ _ ↦ by
                  simp only [map_smul, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply] }
            map_vadd' := fun p v ↦ by
              simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun w _ ↦ by
                have h := (simplexCoord hAff w).map_vadd p v
                simp only [vadd_eq_add] at h; rw [h, add_smul] })
    (g := AffineMap.id ℝ (ι → ℝ)) ?_ hx
  rintro y ⟨z, hzS, rfl⟩
  dsimp only [AffineMap.coe_mk, AffineMap.id_apply]
  rw [Finset.sum_eq_single ⟨z, hzS⟩]
  · rw [simplexCoord_vertex_self hAff ⟨z, hzS⟩, one_smul]
  · intro v _ hne
    rw [simplexCoord_vertex_of_ne hAff hne.symm, zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `LatticePolytope.simplexCoord` recovers affine combination weights uniquely. -/
theorem simplexCoord_eq_weight {ι : Type*} {S : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) {c : S → ℝ}
    (hcsum : ∑ v : S, c v = 1) (v₀ : S) :
    simplexCoord hAff v₀ (∑ v : S, c v • intCast v.1) = c v₀ := by
  have hmem := affineCombination_mem_affineSpan v₀ c hcsum
  have h0 : ∑ v : S, (simplexCoord hAff v (∑ u : S, c u • intCast u.1) - c v) = 0 := by
    simp only [Finset.sum_sub_distrib, sum_simplexCoord_eq_one hAff hmem, hcsum, sub_self]
  have h1 : ∑ v : S,
      (simplexCoord hAff v (∑ u : S, c u • intCast u.1) - c v) • intCast v.1 = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, sum_simplexCoord_smul_eq_self hAff hmem,
      sub_self]
  exact sub_eq_zero.mp (hAff.eq_zero_of_sum_eq_zero h0 h1 v₀ (Finset.mem_univ v₀))

/-- Half-open lattice simplex $\Delta(S, B)$ with strictly positive weights on $S \cap B$. -/
@[expose] def halfOpenSimplex {ι : Type*} (S B : Finset (ι → ℤ)) : Set (ι → ℝ) :=
  {x | ∃ c : S → ℝ, (∀ v, 0 ≤ c v) ∧ (∀ v : S, v.1 ∈ B → 0 < c v) ∧
    ∑ v : S, c v = 1 ∧ x = ∑ v : S, c v • intCast v.1}

/-- Definitional characterization of `LatticePolytope.halfOpenSimplex`. -/
theorem halfOpenSimplex_def {ι : Type*} (S B : Finset (ι → ℤ)) :
    halfOpenSimplex S B = {x | ∃ c : S → ℝ, (∀ v, 0 ≤ c v) ∧ (∀ v : S, v.1 ∈ B → 0 < c v) ∧
      ∑ v : S, c v = 1 ∧ x = ∑ v : S, c v • intCast v.1} := rfl

/-- Membership characterization for `LatticePolytope.halfOpenSimplex`. -/
@[simp, grind =] lemma mem_halfOpenSimplex {ι : Type*} {S B : Finset (ι → ℤ)} {x : ι → ℝ} :
    x ∈ halfOpenSimplex S B ↔ ∃ c : S → ℝ, (∀ v, 0 ≤ c v) ∧ (∀ v : S, v.1 ∈ B → 0 < c v) ∧
      ∑ v : S, c v = 1 ∧ x = ∑ v : S, c v • intCast v.1 := Iff.rfl

/-- Every half-open simplex $\Delta(S, B)$ is contained in `latticePolytope S`. -/
theorem halfOpenSimplex_subset_latticePolytope {ι : Type*} (S B : Finset (ι → ℤ)) :
    halfOpenSimplex S B ⊆ latticePolytope S := fun _ ⟨c, hc0, _, hcsum, hxeq⟩ ↦
  mem_latticePolytope_iff_exists_weights.mpr ⟨c, hc0, hcsum, hxeq⟩

/-- With an empty mask $B = \emptyset$, `halfOpenSimplex S ∅` equals `latticePolytope S`. -/
@[simp] theorem halfOpenSimplex_empty {ι : Type*} (S : Finset (ι → ℤ)) :
    halfOpenSimplex S ∅ = latticePolytope S := by
  ext x; rw [mem_halfOpenSimplex, mem_latticePolytope_iff_exists_weights]
  exact ⟨fun ⟨c, hc0, _, hcsum, hxeq⟩ ↦ ⟨c, hc0, hcsum, hxeq⟩,
    fun ⟨c, hc0, hcsum, hxeq⟩ ↦ ⟨c, hc0, fun _ hv ↦ (Finset.notMem_empty _ hv).elim, hcsum, hxeq⟩⟩

/-- For any nonempty $S$ and any mask $B$, `halfOpenSimplex S B` is nonempty. -/
theorem halfOpenSimplex_nonempty {ι : Type*} {S : Finset (ι → ℤ)} (hS : S.Nonempty)
    (B : Finset (ι → ℤ)) : (halfOpenSimplex S B).Nonempty := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  exact ⟨∑ v : S, (S.card : ℝ)⁻¹ • intCast v.1, fun _ ↦ (S.card : ℝ)⁻¹,
    fun _ ↦ inv_nonneg.mpr hpos.le, fun _ _ ↦ inv_pos.mpr hpos,
    by simp [Finset.sum_const, mul_inv_cancel₀ hpos.ne'], rfl⟩

/-- `halfOpenSimplex S` is antitone in the strictness mask $B$. -/
theorem halfOpenSimplex_mono {ι : Type*} (S : Finset (ι → ℤ)) {B₁ B₂ : Finset (ι → ℤ)}
    (hB : B₁ ⊆ B₂) : halfOpenSimplex S B₂ ⊆ halfOpenSimplex S B₁ :=
  fun _ ⟨c, hc0, hcpos, hcsum, hxeq⟩ ↦ ⟨c, hc0, fun v hv ↦ hcpos v (hB hv), hcsum, hxeq⟩

/-- For nonempty affinely independent $S$, `halfOpenSimplex S S` is the intrinsic interior. -/
theorem halfOpenSimplex_self_eq_intrinsicInterior {ι : Type*} {S : Finset (ι → ℤ)}
    (_hS : S.Nonempty) (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) :
    halfOpenSimplex S S = intrinsicInterior ℝ (latticePolytope S) := by
  classical
  let P := latticePolytope S; ext x; constructor
  · rintro ⟨c, _, hcpos, hcsum, rfl⟩
    refine ⟨⟨_, subset_affineSpan ℝ P (halfOpenSimplex_subset_latticePolytope S S
      ⟨c, fun v ↦ (hcpos v v.2).le, hcpos, hcsum, rfl⟩)⟩, mem_interior_iff_mem_nhds.mpr
      (mem_nhds_iff.mpr ⟨⋂ v : S, {y : affineSpan ℝ P | 0 < simplexCoord hAff v y.1},
        fun y hyU ↦ mem_latticePolytope_iff_exists_weights.mpr ⟨fun v ↦ simplexCoord hAff v y.1,
          fun v ↦ (Set.mem_iInter.mp hyU v).le, sum_simplexCoord_eq_one hAff y.2,
          (sum_simplexCoord_smul_eq_self hAff y.2).symm⟩, isOpen_iInter_of_finite fun v ↦
          isOpen_lt continuous_const ((continuous_simplexCoord hAff v).comp continuous_subtype_val),
        Set.mem_iInter.mpr fun v ↦ by
          change 0 < simplexCoord hAff v _
          rw [simplexCoord_eq_weight hAff hcsum v]; exact hcpos v v.2⟩), rfl⟩
  · intro hxint; obtain ⟨c, hc0, hcsum, hxeq⟩ :=
      mem_latticePolytope_iff_exists_weights.mp (intrinsicInterior_subset hxint)
    refine ⟨c, hc0, fun v₀ _ ↦ lt_of_le_of_ne (hc0 v₀) fun hzero ↦ ?_, hcsum, hxeq⟩
    obtain ⟨hxA, hev⟩ := TauCeti.mem_intrinsicInterior_iff_eventually.mp hxint
    have hdir : x - intCast v₀.1 ∈ (affineSpan ℝ P).direction := direction_affineSpan ℝ P ▸
      vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hxint) (intCast_mem_latticePolytope v₀.2)
    have hcont : Continuous (fun ε : ℝ ↦ x + ε • (x - intCast v₀.1)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem0 : Filter.Tendsto (fun ε : ℝ ↦ x + ε • (x - intCast v₀.1)) (nhds 0) (nhds x) := by
      simpa only [zero_smul, add_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hmem0 hev)
    have hε_pos : 0 < δ / 2 := half_pos hδ_pos
    have hyA : x + (δ / 2) • (x - intCast v₀.1) ∈ affineSpan ℝ P := by
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ (δ / 2) hdir) hxA
    obtain ⟨d, hd0, hdsum, hdy⟩ := mem_latticePolytope_iff_exists_weights.mp <| hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos)
      hyA
    dsimp only at hdy
    have hgd : simplexCoord hAff v₀ (x + (δ / 2) • (x - intCast v₀.1)) = d v₀ := by
      rw [hdy, simplexCoord_eq_weight hAff hdsum v₀]
    have hgx : simplexCoord hAff v₀ x = 0 := by
      rw [hxeq, simplexCoord_eq_weight hAff hcsum v₀, ← hzero]
    have haff : simplexCoord hAff v₀ (x + (δ / 2) • (x - intCast v₀.1)) = -(δ / 2) := by
      have h1 := (simplexCoord hAff v₀).map_vadd x ((δ / 2) • (x - intCast v₀.1))
      have h2 := (simplexCoord hAff v₀).linear_apply_vsub x (intCast v₀.1)
      simp only [vadd_eq_add, vsub_eq_sub, add_comm] at h1 h2; change simplexCoord hAff v₀ _ = _
      rw [h1, map_smul, smul_eq_mul, h2, hgx, simplexCoord_vertex_self]; ring
    linarith [hd0 v₀, hε_pos]

/-- The $B$-masked half-open fundamental parallelepiped $\Pi(S, B)$ of $S$. -/
@[expose] def maskedParallelepiped {ι : Type*} (S B : Finset (ι → ℤ)) :
    Set (Option ι → ℤ) :=
  {p | ∃ a : S → ℝ,
    (∀ v : S, (v.1 ∈ B → 0 < a v ∧ a v ≤ 1) ∧ (v.1 ∉ B → 0 ≤ a v ∧ a v < 1)) ∧
    intCast p = ∑ v : S, a v • intCast (simplexConeVec v.1)}

/-- Definitional characterization of `LatticePolytope.maskedParallelepiped`. -/
theorem maskedParallelepiped_def {ι : Type*} (S B : Finset (ι → ℤ)) :
    maskedParallelepiped S B = {p | ∃ a : S → ℝ,
      (∀ v : S, (v.1 ∈ B → 0 < a v ∧ a v ≤ 1) ∧ (v.1 ∉ B → 0 ≤ a v ∧ a v < 1)) ∧
      intCast p = ∑ v : S, a v • intCast (simplexConeVec v.1)} := rfl

/-- Membership characterization for `LatticePolytope.maskedParallelepiped`. -/
@[simp, grind =] lemma mem_maskedParallelepiped {ι : Type*} {S B : Finset (ι → ℤ)}
    {p : Option ι → ℤ} : p ∈ maskedParallelepiped S B ↔ ∃ a : S → ℝ,
      (∀ v : S, (v.1 ∈ B → 0 < a v ∧ a v ≤ 1) ∧ (v.1 ∉ B → 0 ≤ a v ∧ a v < 1)) ∧
      intCast p = ∑ v : S, a v • intCast (simplexConeVec v.1) := Iff.rfl

/-- With $B = \emptyset$, `maskedParallelepiped S ∅` equals `halfOpenParallelepiped S`. -/
@[simp] theorem maskedParallelepiped_empty {ι : Type*} (S : Finset (ι → ℤ)) :
    maskedParallelepiped S ∅ = halfOpenParallelepiped S := by
  ext p; simp only [mem_maskedParallelepiped, mem_halfOpenParallelepiped, Finset.notMem_empty,
    IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and]

private lemma masked_bounds {ι : Type*} {S B : Finset (ι → ℤ)} {a : S → ℝ}
    (ha : ∀ v : S, (v.1 ∈ B → 0 < a v ∧ a v ≤ 1) ∧ (v.1 ∉ B → 0 ≤ a v ∧ a v < 1))
    (v : S) : 0 ≤ a v ∧ a v ≤ 1 := by
  by_cases hv : v.1 ∈ B
  · exact ⟨((ha v).1 hv).1.le, ((ha v).1 hv).2⟩
  · exact ⟨((ha v).2 hv).1, ((ha v).2 hv).2.le⟩

private lemma masked_height_eq {ι : Type*} {S : Finset (ι → ℤ)} {p : Option ι → ℤ} {a : S → ℝ}
    (hpeq : intCast p = ∑ v : S, a v • intCast (simplexConeVec v.1)) :
    (p none : ℝ) = ∑ v : S, a v := by
  simpa [intCast_apply, simplexConeVec_none] using congrFun hpeq none

/-- Every point $p \in \Pi(S, B)$ has nonnegative height $0 \le p(\mathrm{none})$. -/
theorem height_nonneg_of_mem_maskedParallelepiped {ι : Type*} {S B : Finset (ι → ℤ)}
    {p : Option ι → ℤ} (hp : p ∈ maskedParallelepiped S B) : 0 ≤ p none := by
  rcases hp with ⟨a, ha, hpeq⟩
  exact_mod_cast (masked_height_eq hpeq).symm ▸ Finset.sum_nonneg fun v _ ↦ (masked_bounds ha v).1

/-- Whenever $S \cap B$ is nonempty, every point $p \in \Pi(S, B)$ has positive height. -/
theorem height_pos_of_mem_maskedParallelepiped {ι : Type*} {S B : Finset (ι → ℤ)}
    (hSB : ∃ v ∈ S, v ∈ B) {p : Option ι → ℤ} (hp : p ∈ maskedParallelepiped S B) :
    0 < p none := by
  rcases hSB with ⟨v₀, hv₀S, hv₀B⟩; rcases hp with ⟨a, ha, hpeq⟩
  exact_mod_cast ((masked_height_eq hpeq).symm ▸ lt_of_lt_of_le ((ha ⟨v₀, hv₀S⟩).1 hv₀B).1
    (Finset.single_le_sum (fun v _ ↦ (masked_bounds ha v).1) (Finset.mem_univ (⟨v₀, hv₀S⟩ : S))) :
    (0 : ℝ) < p none)

/-- Every point $p \in \Pi(S, B)$ has height at most $|S|$. -/
theorem height_le_card_of_mem_maskedParallelepiped {ι : Type*} {S B : Finset (ι → ℤ)}
    {p : Option ι → ℤ} (hp : p ∈ maskedParallelepiped S B) : p none ≤ (S.card : ℤ) := by
  rcases hp with ⟨a, ha, hpeq⟩; exact_mod_cast (show (p none : ℝ) ≤ S.card by
    rw [masked_height_eq hpeq]; exact (Finset.sum_le_sum fun v _ ↦ (masked_bounds ha v).2).trans
      (by simp))

/-- Whenever $S \setminus B$ is nonempty, every point $p \in \Pi(S, B)$ has height $< |S|$. -/
theorem height_lt_card_of_mem_maskedParallelepiped {ι : Type*} {S B : Finset (ι → ℤ)}
    (hSB : ∃ v ∈ S, v ∉ B) {p : Option ι → ℤ} (hp : p ∈ maskedParallelepiped S B) :
    p none < (S.card : ℤ) := by
  rcases hSB with ⟨v₀, hv₀S, hv₀B⟩; rcases hp with ⟨a, ha, hpeq⟩
  exact_mod_cast (show (p none : ℝ) < S.card by
    rw [masked_height_eq hpeq, ← Fintype.card_coe S]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_lt_sum (fun v _ ↦ (masked_bounds ha v).2)
        ⟨⟨v₀, hv₀S⟩, Finset.mem_univ _, ((ha ⟨v₀, hv₀S⟩).2 hv₀B).2⟩)

/-- When $\iota$ is finite, `maskedParallelepiped S B` is finite. -/
theorem finite_maskedParallelepiped {ι : Type*} [Finite ι] (S B : Finset (ι → ℤ)) :
    (maskedParallelepiped S B).Finite := by
  let M : Option ι → ℤ := fun o ↦ ∑ v : S, |simplexConeVec v.1 o|
  refine (Set.Finite.pi fun o : Option ι ↦ Set.finite_Icc (-M o) (M o)).subset fun p hp o _ ↦ ?_
  rcases hp with ⟨a, ha, hpeq⟩; have hpo := congrFun hpeq o
  simp only [intCast_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpo
  have habs : |(p o : ℝ)| ≤ (M o : ℝ) := by
    rw [hpo]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [M, Int.cast_sum, Int.cast_abs]; refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (masked_bounds ha v).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (masked_bounds ha v).2
  exact ⟨by exact_mod_cast (abs_le.mp habs).1, by exact_mod_cast (abs_le.mp habs).2⟩

private lemma dual_mem_maskedParallelepiped {ι : Type*}
    {S B B' : Finset (ι → ℤ)} (hB' : ∀ v ∈ S, v ∈ B' ↔ v ∉ B)
    {p : Option ι → ℤ} (hp : p ∈ maskedParallelepiped S B) :
    (∑ v : S, simplexConeVec v.1) - p ∈ maskedParallelepiped S B' := by
  rcases hp with ⟨a, ha, hpeq⟩
  refine ⟨fun v ↦ 1 - a v, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩, ?_⟩
  · have hvB := (hB' v.1 v.2).mp hv
    exact ⟨sub_pos.mpr ((ha v).2 hvB).2, sub_le_self 1 ((ha v).2 hvB).1⟩
  · have hvB : v.1 ∈ B := by_contra fun hnot ↦ hv ((hB' v.1 v.2).mpr hnot)
    exact ⟨sub_nonneg.mpr ((ha v).1 hvB).2, sub_lt_self 1 ((ha v).1 hvB).1⟩
  · rw [intCast_sub, hpeq]; funext o; simp [intCast_apply, sub_smul, Finset.sum_sub_distrib]

/-- Duality involution $p \mapsto \sum_{v \in S} \widetilde{v} - p$ mapping
$\Pi(S, B) \xrightarrow{\sim} \Pi(S, B')$ for any complementary mask $B'$ with
$\forall v \in S,\ v \in B' \leftrightarrow v \notin B$ (e.g.\ $B' = S \setminus B$). -/
noncomputable def maskedParallelepipedDualEquiv {ι : Type*}
    (S B B' : Finset (ι → ℤ)) (hB' : ∀ v ∈ S, v ∈ B' ↔ v ∉ B) :
    maskedParallelepiped S B ≃ maskedParallelepiped S B' where
  toFun p := ⟨(∑ v : S, simplexConeVec v.1) - p.1, dual_mem_maskedParallelepiped hB' p.2⟩
  invFun q := ⟨(∑ v : S, simplexConeVec v.1) - q.1,
    dual_mem_maskedParallelepiped (fun v hv ↦
      ⟨fun hvB hvB' ↦ ((hB' v hv).mp hvB') hvB,
       fun hvB' ↦ by_contra fun hvB ↦ hvB' ((hB' v hv).mpr hvB)⟩) q.2⟩
  left_inv p := Subtype.ext (sub_sub_cancel _ p.1)
  right_inv q := Subtype.ext (sub_sub_cancel _ q.1)

/-- Height reflection under `LatticePolytope.maskedParallelepipedDualEquiv`. -/
@[simp] theorem maskedParallelepipedDualEquiv_apply_none {ι : Type*}
    (S B B' : Finset (ι → ℤ)) (hB' : ∀ v ∈ S, v ∈ B' ↔ v ∉ B)
    (p : maskedParallelepiped S B) :
    (maskedParallelepipedDualEquiv S B B' hB' p).1 none = (S.card : ℤ) - p.1 none := by
  change ((∑ v : S, simplexConeVec v.1) - p.1) none = (S.card : ℤ) - p.1 none; simp

private lemma mem_latticeSet_halfOpenSimplex_iff_cone {ι : Type*} {S B : Finset (ι → ℤ)}
    {q : ℕ} (hq : 0 < q) {z : ι → ℤ} :
    z ∈ latticeSet (halfOpenSimplex S B) q ↔
      ∃ w : S → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v : S, v.1 ∈ B → 0 < w v) ∧
        intCast (Option.elim' (q : ℤ) z) = ∑ v : S, w v • intCast (simplexConeVec v.1) := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq; rw [mem_latticeSet, Set.mem_smul_set]
  refine ⟨fun ⟨x, hx, hqx⟩ ↦ ?_, fun ⟨w, hw0, hwpos, hweq⟩ ↦ ?_⟩
  · rcases mem_halfOpenSimplex.mp hx with ⟨c, hc0, hcpos, hcsum, rfl⟩
    refine ⟨fun v ↦ (q : ℝ) * c v, fun v ↦ mul_nonneg hqpos.le (hc0 v),
      fun v hv ↦ mul_pos hqpos (hcpos v hv), funext fun o ↦ ?_⟩
    cases o with
    | none =>
      simp only [intCast_apply, Option.elim'_none, Int.cast_natCast, Finset.sum_apply,
        Pi.smul_apply, simplexConeVec_none, Int.cast_one, smul_eq_mul, mul_one]
      rw [← Finset.mul_sum, hcsum, mul_one]
    | some i => simpa [intCast_apply, Finset.mul_sum, mul_assoc] using (congrFun hqx i).symm
  · have hnone : (q : ℝ) = ∑ v : S, w v := by
      simpa [intCast_apply, simplexConeVec_none] using congrFun hweq none
    refine ⟨∑ v : S, (w v / q) • intCast v.1, mem_halfOpenSimplex.mpr ⟨fun v ↦ w v / q,
      fun v ↦ div_nonneg (hw0 v) hqpos.le, fun v hv ↦ div_pos (hwpos v hv) hqpos,
      by rw [← Finset.sum_div, ← hnone, div_self hqpos.ne'], rfl⟩, funext fun i ↦ ?_⟩
    have hsome := congrFun hweq (some i)
    simp only [Option.elim'_some, intCast_apply, Finset.sum_apply, Pi.smul_apply,
      simplexConeVec_some, smul_eq_mul] at hsome
    simp only [Pi.smul_apply, Finset.sum_apply, intCast_apply, smul_eq_mul, Finset.mul_sum, hsome]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hqpos.ne']

private lemma intCast_add_sum_simplexConeVec' {ι : Type*} {S : Finset (ι → ℤ)}
    {p : Option ι → ℤ} {a : S → ℝ}
    (hpeq : intCast p = ∑ v : S, a v • intCast (simplexConeVec v.1)) (n : S → ℕ) :
    intCast (p + ∑ v : S, (n v : ℤ) • simplexConeVec v.1) =
      ∑ v : S, (a v + (n v : ℝ)) • intCast (simplexConeVec v.1) := by
  funext o; have ho := congrFun hpeq o
  simp only [intCast_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ho
  simp [intCast_apply, add_mul, Finset.sum_add_distrib, ho]

private lemma floor_frac_add_nat' {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    ⌊a + (n : ℝ)⌋₊ = n :=
  (Nat.floor_eq_iff (add_nonneg ha0 (Nat.cast_nonneg n))).mpr ⟨by linarith, by linarith⟩

private lemma ceil_sub_one_add_nat {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (n : ℕ) :
    ⌈a + (n : ℝ)⌉₊ - 1 = n := by
  have hceil : ⌈a + (n : ℝ)⌉₊ = n + 1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero n)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  omega

private def maskedConeAssemble {ι : Type*} {S B : Finset (ι → ℤ)} (q : ℕ) (hq : 0 < q)
    (pn : {pn : maskedParallelepiped S B × (S → ℕ) //
      (pn.1.1 none).toNat + ∑ v : S, pn.2 v = q}) : latticeSet (halfOpenSimplex S B) q :=
  ⟨fun i ↦ pn.1.1.1 (some i) + ∑ v : S, (pn.1.2 v : ℤ) * v.1 i, by
    rcases pn with ⟨⟨⟨p, hp⟩, n⟩, hqeq⟩
    have hp0 := height_nonneg_of_mem_maskedParallelepiped hp; rcases hp with ⟨a, ha, hpeq⟩
    refine (mem_latticeSet_halfOpenSimplex_iff_cone hq).mpr
      ⟨fun v ↦ a v + n v, fun v ↦ add_nonneg (masked_bounds ha v).1 (Nat.cast_nonneg _),
       fun v hv ↦ add_pos_of_pos_of_nonneg ((ha v).1 hv).1 (Nat.cast_nonneg _), ?_⟩
    rw [← intCast_add_sum_simplexConeVec' hpeq n]; congr 1; funext o; cases o with
    | none => simpa [Int.toNat_of_nonneg hp0] using (congrArg Int.ofNat hqeq).symm
    | some i => simp⟩

private lemma maskedConeAssemble_bijective {ι : Type*} {S B : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) (q : ℕ) (hq : 0 < q) :
    Function.Bijective (maskedConeAssemble (S := S) (B := B) q hq) := by
  classical
  have hLin := linearIndependent_simplexConeVec_of_affineIndependent hAff; constructor
  · rintro ⟨⟨⟨p₁, hp₁⟩, n₁⟩, hq₁⟩ ⟨⟨⟨p₂, hp₂⟩, n₂⟩, hq₂⟩ heq
    have hsum : ∀ {p : Option ι → ℤ} {n : S → ℕ}, p ∈ maskedParallelepiped S B →
        (p none).toNat + ∑ v : S, n v = q → p none + ∑ v : S, (n v : ℤ) = q := fun hp hq' ↦ by
      simpa [Int.toNat_of_nonneg (height_nonneg_of_mem_maskedParallelepiped hp)] using
        congrArg Int.ofNat hq'
    have hcone_eq : (p₁ + ∑ v : S, (n₁ v : ℤ) • simplexConeVec v.1 : Option ι → ℤ) =
        p₂ + ∑ v : S, (n₂ v : ℤ) • simplexConeVec v.1 := by
      funext o; cases o with
      | none => simpa using (hsum hp₁ hq₁).trans (hsum hp₂ hq₂).symm
      | some i => simpa [maskedConeAssemble] using congrFun (congrArg Subtype.val heq) i
    rcases hp₁ with ⟨a₁, ha₁, hp₁eq⟩; rcases hp₂ with ⟨a₂, ha₂, hp₂eq⟩
    have hreal_eq := (intCast_add_sum_simplexConeVec' hp₁eq n₁).symm.trans
      ((congrArg intCast hcone_eq).trans (intCast_add_sum_simplexConeVec' hp₂eq n₂))
    have hn_eq : n₁ = n₂ := funext fun v ↦ by
      have hdiff : ∑ u : S, (a₁ u + n₁ u - (a₂ u + n₂ u)) • intCast (simplexConeVec u.1) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, hreal_eq, sub_self]
      have hcv := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hLin _ hdiff v)
      by_cases hv : v.1 ∈ B
      · rw [← ceil_sub_one_add_nat ((ha₁ v).1 hv).1 ((ha₁ v).1 hv).2 (n₁ v), hcv,
          ceil_sub_one_add_nat ((ha₂ v).1 hv).1 ((ha₂ v).1 hv).2 (n₂ v)]
      · rw [← floor_frac_add_nat' ((ha₁ v).2 hv).1 ((ha₁ v).2 hv).2 (n₁ v), hcv,
          floor_frac_add_nat' ((ha₂ v).2 hv).1 ((ha₂ v).2 hv).2 (n₂ v)]
    subst hn_eq; exact Subtype.ext (Prod.ext (Subtype.ext (add_right_cancel hcone_eq)) rfl)
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw0, hwpos, hweq⟩ := (mem_latticeSet_halfOpenSimplex_iff_cone hq).mp hz
    let n : S → ℕ := fun v ↦ if v.1 ∈ B then ⌈w v⌉₊ - 1 else ⌊w v⌋₊
    let p : Option ι → ℤ := Option.elim' (q : ℤ) z - ∑ v : S, (n v : ℤ) • simplexConeVec v.1
    have hp_mem : p ∈ maskedParallelepiped S B := by
      refine ⟨fun v ↦ w v - n v, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩, funext fun o ↦ ?_⟩
      · simp only [n, hv, ↓reduceIte]; have hc_pos := Nat.ceil_pos.mpr (hwpos v hv)
        have hlt : ((⌈w v⌉₊ - 1 : ℕ) : ℝ) < w v := by
          by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega
        rw [Nat.cast_sub hc_pos, Nat.cast_one] at hlt ⊢
        exact ⟨sub_pos.mpr hlt, by linarith [Nat.le_ceil (w v)]⟩
      · simp only [n, hv, ↓reduceIte]
        exact ⟨sub_nonneg.mpr (Nat.floor_le (hw0 v)),
          sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (w v))⟩
      · have ho := congrFun hweq o
        simp only [intCast_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ho
        simp [p, intCast_apply, sub_mul, Finset.sum_sub_distrib, ho]
    have hp0 := height_nonneg_of_mem_maskedParallelepiped hp_mem
    refine ⟨⟨⟨⟨p, hp_mem⟩, n⟩, (Nat.cast_inj (R := ℤ)).mp
      (by rw [Nat.cast_add, Int.toNat_of_nonneg hp0, Nat.cast_sum]; simp [p])⟩,
      Subtype.ext (funext fun i ↦ by simp [maskedConeAssemble, p])⟩

/-- Floor/ceil cone bijection at positive dilation $q > 0$ for a half-open lattice simplex. -/
noncomputable def maskedSimplexLatticeEquiv {ι : Type*} {S : Finset (ι → ℤ)}
    (B : Finset (ι → ℤ)) (_hS : S.Nonempty)
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) (q : ℕ) (hq : 0 < q) :
    {pn : maskedParallelepiped S B × (S → ℕ) // (pn.1.1 none).toNat + ∑ v : S, pn.2 v = q} ≃
      latticeSet (halfOpenSimplex S B) q :=
  Equiv.ofBijective (maskedConeAssemble q hq) (maskedConeAssemble_bijective hAff q hq)

/-- Generating series of $\Delta(S, B)$, with constant term $\mathbf{1}_{S \cap B = \emptyset}$. -/
@[expose] noncomputable def halfOpenSeries {ι : Type*}
    (S B : Finset (ι → ℤ)) : PowerSeries ℝ :=
  PowerSeries.mk fun q ↦
    if q = 0 then Set.indicator {B' : Finset (ι → ℤ) | Disjoint S B'} (fun _ ↦ (1 : ℝ)) B
    else (Set.ncard (latticeSet (halfOpenSimplex S B) q) : ℝ)

/-- Definitional characterization of `LatticePolytope.halfOpenSeries`. -/
theorem halfOpenSeries_def {ι : Type*} (S B : Finset (ι → ℤ)) :
    halfOpenSeries S B = PowerSeries.mk fun q ↦
      if q = 0 then Set.indicator {B' : Finset (ι → ℤ) | Disjoint S B'} (fun _ ↦ (1 : ℝ)) B
      else (Set.ncard (latticeSet (halfOpenSimplex S B) q) : ℝ) := rfl

/-- Constant coefficient of `LatticePolytope.halfOpenSeries` when $S$ and $B$ are disjoint. -/
theorem coeff_halfOpenSeries_zero_of_disjoint {ι : Type*} {S B : Finset (ι → ℤ)}
    (h : Disjoint S B) : PowerSeries.coeff 0 (halfOpenSeries S B) = 1 := by
  rw [halfOpenSeries_def, PowerSeries.coeff_mk]; simp [h]

/-- Constant coefficient of `LatticePolytope.halfOpenSeries` when $S$ and $B$ meet. -/
theorem coeff_halfOpenSeries_zero_of_not_disjoint {ι : Type*} {S B : Finset (ι → ℤ)}
    (h : ¬ Disjoint S B) : PowerSeries.coeff 0 (halfOpenSeries S B) = 0 := by
  rw [halfOpenSeries_def, PowerSeries.coeff_mk]; simp [h]

/-- Positive-degree coefficient evaluation for `LatticePolytope.halfOpenSeries`. -/
@[simp] theorem coeff_halfOpenSeries_of_pos {ι : Type*} (S B : Finset (ι → ℤ))
    {q : ℕ} (hq : 0 < q) :
    PowerSeries.coeff q (halfOpenSeries S B) =
      (Set.ncard (latticeSet (halfOpenSimplex S B) q) : ℝ) := by
  rw [halfOpenSeries_def, PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun h ↦ (hq.ne' h).elim]

/-- Half-open simplicial Ehrhart identity for $(1 - X)^{|S|} \mathrm{Ehr}_{\Delta(S, B)}(X)$. -/
theorem one_sub_X_pow_mul_halfOpenSeries_simplex {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (B : Finset (ι → ℤ)) (hS : S.Nonempty)
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ S.card * halfOpenSeries S B =
      ((∑ p ∈ (finite_maskedParallelepiped S B).toFinset,
        Polynomial.X ^ (p none).toNat : ℝ[X]) : PowerSeries ℝ) := by
  classical
  let Pfin := (finite_maskedParallelepiped S B).toFinset
  let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (Equiv.cast (by rw [Fintype.card_coe]))
  have hp_zero_eq : ∀ p ∈ Pfin, (p none).toNat = 0 ↔ p = 0 := fun p hp ↦ by
    have hp_mem := (finite_maskedParallelepiped S B).mem_toFinset.mp hp
    refine ⟨fun hp0 ↦ ?_, fun h ↦ by subst h; simp⟩
    have hpnone0 : p none = 0 := by have := height_nonneg_of_mem_maskedParallelepiped hp_mem; omega
    rcases hp_mem with ⟨a, ha, hpeq⟩
    have ha_zero := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ (masked_bounds ha v).1).mp
      ((masked_height_eq hpeq).symm.trans (by simp [hpnone0]))
    exact intCast_injective ((hpeq.trans (Finset.sum_eq_zero fun v hv ↦ by
      rw [ha_zero v hv, zero_smul])).trans intCast_zero.symm)
  have hzero_mem : (0 : Option ι → ℤ) ∈ Pfin ↔ Disjoint S B := by
    rw [Set.Finite.mem_toFinset, mem_maskedParallelepiped, Finset.disjoint_left]
    refine ⟨fun ⟨a, ha, h0⟩ z hzS hzB ↦ ?_, fun hDisj ↦ ⟨0, fun v ↦ ⟨fun hv ↦
      absurd hv (hDisj v.2), fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩, by simp⟩⟩
    have hcv := Fintype.linearIndependent_iff.mp
      (linearIndependent_simplexConeVec_of_affineIndependent hAff) a
      (by simpa [intCast_zero] using h0.symm) ⟨z, hzS⟩
    linarith [((ha ⟨z, hzS⟩).1 hzB).1]
  have hcoeff : ∀ q : ℕ, PowerSeries.coeff q (halfOpenSeries S B) = ∑ p ∈ Pfin,
      if (p none).toNat ≤ q then
        ((Finset.Nat.antidiagonalTuple S.card (q - (p none).toNat)).card : ℝ) else 0 := fun q ↦ by
    by_cases hq : q = 0
    · subst hq
      have hterm : ∑ p ∈ Pfin, (if (p none).toNat = 0 then
          ((Finset.Nat.antidiagonalTuple S.card (0 - (p none).toNat)).card : ℝ) else 0) =
          ∑ p ∈ Pfin, if p = 0 then (1 : ℝ) else 0 := Finset.sum_congr rfl fun p hp ↦ by
        by_cases hp0 : (p none).toNat = 0
        · simp [(hp_zero_eq p hp).mp hp0, Finset.Nat.antidiagonalTuple_zero_right]
        · simp [hp0, show p ≠ 0 from fun h ↦ hp0 ((hp_zero_eq p hp).mpr h)]
      simp only [nonpos_iff_eq_zero, hterm, Finset.sum_ite_eq']
      by_cases hdisj : Disjoint S B
      · rw [coeff_halfOpenSeries_zero_of_disjoint hdisj,
          ite_eq_left_iff.mpr fun h ↦ (h (hzero_mem.mpr hdisj)).elim]
      · rw [coeff_halfOpenSeries_zero_of_not_disjoint hdisj,
          ite_eq_right_iff.mpr fun h ↦ (hdisj (hzero_mem.mp h)).elim]
    · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
      rw [coeff_halfOpenSeries_of_pos S B hqpos]
      let cnt : (Option ι → ℤ) → ℕ := fun p ↦ if (p none).toNat ≤ q then
        (Finset.Nat.antidiagonalTuple S.card (q - (p none).toNat)).card else 0
      have hfib : ∀ p : Option ι → ℤ,
          {x : Fin S.card → ℕ // (p none).toNat + ∑ i, x i = q} ≃ Fin (cnt p) := fun p ↦ by
        dsimp only [cnt]; split_ifs with hle
        · exact ({ toFun := fun ⟨x, _⟩ ↦ ⟨x, Finset.Nat.mem_antidiagonalTuple.mpr (by omega)⟩
                   invFun := fun ⟨x, hx⟩ ↦
                     ⟨x, by have := Finset.Nat.mem_antidiagonalTuple.mp hx; omega⟩
                   left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
              _ ≃ Finset.Nat.antidiagonalTuple S.card (q - (p none).toNat)).trans
            ((Fintype.equivFin _).trans (Equiv.cast (by rw [Fintype.card_coe])))
        · exact @Equiv.equivOfIsEmpty _ _ ⟨fun ⟨_, _⟩ ↦ by omega⟩ _
      let hbij0 : {pn : maskedParallelepiped S B × (S → ℕ) //
          (pn.1.1 none).toNat + ∑ v : S, pn.2 v = q} ≃
          Σ p : Pfin, {x : Fin S.card → ℕ // (p.1 none).toNat + ∑ i, x i = q} :=
        { toFun := fun ⟨⟨⟨p, hp⟩, n⟩, _⟩ ↦
            ⟨⟨p, (finite_maskedParallelepiped S B).mem_toFinset.mpr hp⟩,
             ⟨n ∘ e.symm, by have h := Equiv.sum_comp e.symm n; rwa [Function.comp_def, h]⟩⟩
          invFun := fun ⟨⟨p, hp⟩, ⟨x, _⟩⟩ ↦
            ⟨⟨⟨p, (finite_maskedParallelepiped S B).mem_toFinset.mp hp⟩, x ∘ e⟩,
             by have h := Equiv.sum_comp e x; rwa [Function.comp_def, h]⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ by ext v <;> simp
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Sigma.subtype_ext rfl (by ext i; simp) }
      have := (finite_latticeSet_of_isBounded (isBounded_latticePolytope S) q).subset fun _ hz ↦
        mem_latticeSet.mpr (Set.smul_set_mono (halfOpenSimplex_subset_latticePolytope S B)
          (mem_latticeSet.mp hz))
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr (maskedSimplexLatticeEquiv B hS hAff q hqpos),
        Nat.card_congr (hbij0.trans (Equiv.sigmaCongrRight fun p ↦ hfib p.1)),
        Nat.card_eq_fintype_card, Fintype.card_sigma,
        Finset.sum_coe_sort Pfin (fun p ↦ Fintype.card (Fin (cnt p))), Nat.cast_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [Fintype.card_fin]; dsimp only [cnt]; split_ifs <;> simp
  let H : ℝ[X] := ∑ p ∈ Pfin, Polynomial.X ^ (p none).toNat
  have hser_eq : halfOpenSeries S B =
      (H : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ S.card).val := by
    rw [← mk_card_antidiagonalTuple_eq_invOneSubPow S.card, show (H : PowerSeries ℝ) =
        ∑ p ∈ Pfin, PowerSeries.X ^ (p none).toNat from by
      ext k; simp [H], Finset.sum_mul]
    ext q; rw [hcoeff q, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [PowerSeries.coeff_X_pow_mul']; split_ifs <;> simp
  rw [hser_eq, ← mul_assoc, mul_comm ((1 - PowerSeries.X : PowerSeries ℝ) ^ S.card),
    mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ S.card, Units.inv_val, mul_one]

private lemma reflect_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (N : ℕ) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  ext k; simp

/-- Duality reflection identity relating the height generating polynomial of
`maskedParallelepiped S B'` to `Polynomial.reflect` of `maskedParallelepiped S B` for any
complementary mask $B'$ with $\forall v \in S,\ v \in B' \leftrightarrow v \notin B$
(e.g.\ $B' = S \setminus B$). -/
theorem reflect_maskedParallelepiped_sum {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (B B' : Finset (ι → ℤ)) (hB' : ∀ v ∈ S, v ∈ B' ↔ v ∉ B)
    (hSB : ∃ v ∈ S, v ∉ B) (d : ℕ) (hd : d + 1 = S.card) :
    ∑ p ∈ (finite_maskedParallelepiped S B').toFinset, Polynomial.X ^ (p none).toNat =
      Polynomial.X * (∑ p ∈ (finite_maskedParallelepiped S B).toFinset,
        (Polynomial.X : ℝ[X]) ^ (p none).toNat).reflect d := by
  classical
  let e := maskedParallelepipedDualEquiv S B B' hB'
  let f : (Option ι → ℤ) → (Option ι → ℤ) := fun p ↦ (∑ v : S, simplexConeVec v.1) - p
  have hf_mem : ∀ p ∈ (finite_maskedParallelepiped S B').toFinset,
      f p ∈ (finite_maskedParallelepiped S B).toFinset := fun p hp ↦
    (finite_maskedParallelepiped S B).mem_toFinset.mpr
      (e.symm ⟨p, (finite_maskedParallelepiped S B').mem_toFinset.mp hp⟩).2
  rw [reflect_finsetSum, Finset.mul_sum]
  refine Finset.sum_bij (fun p _ ↦ f p) hf_mem (fun _ _ _ _ h ↦ sub_right_inj.mp h)
    (fun q hq ↦ ⟨f q, (finite_maskedParallelepiped S B').mem_toFinset.mpr
      (dual_mem_maskedParallelepiped hB' ((finite_maskedParallelepiped S B).mem_toFinset.mp hq)),
      sub_sub_cancel _ q⟩) fun p hp ↦ ?_
  have hq_mem := (finite_maskedParallelepiped S B).mem_toFinset.mp (hf_mem p hp)
  have := height_nonneg_of_mem_maskedParallelepiped hq_mem
  have := height_lt_card_of_mem_maskedParallelepiped hSB hq_mem
  have hp_none : p none = (S.card : ℤ) - (f p) none := by simp [f]
  have hq_nat : ((f p) none).toNat ≤ d := by omega
  rw [Polynomial.reflect_monomial, Polynomial.revAt_le hq_nat,
    show (p none).toNat = 1 + (d - ((f p) none).toNat) by omega, pow_add, pow_one]

/-- Ehrhart–Macdonald reciprocity deduced from a reflected $h^*$-polynomial interior series
identity and rationality of the ordinary Ehrhart series. -/
theorem ehrhartReciprocity_of_interiorSeries {ι : Type*} {P : Set (ι → ℝ)}
    (hPrat : HasEhrhartRationalSeries P)
    (hIntSer : (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim P + 1) *
        interiorLatticeSeries P =
      ((Polynomial.X * (hStarPoly P).reflect (affineDim P) : ℝ[X]) : PowerSeries ℝ))
    {q : ℕ} (hq : 0 < q) :
    (interiorLatticeCount P q : ℝ) = (-1 : ℝ) ^ affineDim P * (ehrhartPoly P).eval (-(q : ℝ)) := by
  let d := affineDim P
  have hehr_ser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      PowerSeries.mk (fun n : ℕ ↦ (ehrhartPoly P).eval (n : ℝ)) =
        (hStarPoly P : PowerSeries ℝ) := by
    rw [show PowerSeries.mk (fun n : ℕ ↦ (ehrhartPoly P).eval (n : ℝ)) = ehrhartSeries P from by
      ext n; rw [PowerSeries.coeff_mk, coeff_ehrhartSeries, eval_ehrhartPoly hPrat n]]
    exact hasEhrhartRationalSeries_iff.mp hPrat
  have hneg := one_sub_X_pow_mul_neg_eval_series (natDegree_ehrhartPoly_le P) hehr_ser
  have hrhs : PowerSeries.C ((-1 : ℝ) ^ (d + 1)) *
      ((Polynomial.X * (hStarPoly P).reflect d : ℝ[X]) : PowerSeries ℝ) =
      (((-1 : ℝ) ^ (d + 1) • (Polynomial.X * (hStarPoly P).reflect d) : ℝ[X]) : PowerSeries ℝ) := by
    ext k; rw [PowerSeries.coeff_C_mul, Polynomial.coeff_coe, Polynomial.coeff_coe,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  have hcancel := congrArg ((PowerSeries.invOneSubPow ℝ (d + 1)).val * ·)
    ((by rw [mul_left_comm, hIntSer, hrhs] : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      (PowerSeries.C ((-1 : ℝ) ^ (d + 1)) * interiorLatticeSeries P) = _).trans hneg.symm)
  have hinv : (PowerSeries.invOneSubPow ℝ (d + 1)).val *
      (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1)]
    exact (PowerSeries.invOneSubPow ℝ (d + 1)).val_inv
  change (PowerSeries.invOneSubPow ℝ (d + 1)).val *
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) * _) =
    (PowerSeries.invOneSubPow ℝ (d + 1)).val *
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) * _) at hcancel
  rw [← mul_assoc, hinv, one_mul, ← mul_assoc, hinv, one_mul] at hcancel
  have hqcoeff := congrArg (PowerSeries.coeff q) hcancel
  rw [PowerSeries.coeff_C_mul, coeff_interiorLatticeSeries_of_pos P hq, PowerSeries.coeff_mk,
    ite_eq_right hq.ne'] at hqcoeff
  have hsq : (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (interiorLatticeCount P q : ℝ)
      = (-1 : ℝ) ^ (d + 1) * ((-1 : ℝ) ^ (d + 1) * (interiorLatticeCount P q : ℝ)) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℝ) ^ d * (ehrhartPoly P).eval (-(q : ℝ)) :=
      (congrArg ((-1 : ℝ) ^ (d + 1) * ·) hqcoeff).trans (by rw [pow_succ']; ring)

/-- Simplicial interior Ehrhart series identity for
$(1 - X)^{d + 1} \mathrm{Ehr}_{\mathrm{relint}(\mathrm{conv}(S))}(X)$. -/
theorem one_sub_X_pow_mul_interiorLatticeSeries_simplex {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (hS : S.Nonempty)
    (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim (latticePolytope S) + 1) *
        interiorLatticeSeries (latticePolytope S) =
      ((Polynomial.X * (hStarPoly (latticePolytope S)).reflect
        (affineDim (latticePolytope S)) : ℝ[X]) : PowerSeries ℝ) := by
  classical
  have hdim := affineDim_latticePolytope_of_affineIndependent hS hAff
  have hser_eq : interiorLatticeSeries (latticePolytope S) = halfOpenSeries S S := by
    ext q; by_cases hq : q = 0
    · subst hq
      have hne : ¬ Disjoint S S := fun h ↦
        let ⟨v, hv⟩ := hS; Finset.disjoint_left.mp h hv hv
      rw [coeff_interiorLatticeSeries_zero, coeff_halfOpenSeries_zero_of_not_disjoint hne]
    · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
      rw [coeff_interiorLatticeSeries_of_pos _ hqpos, coeff_halfOpenSeries_of_pos _ _ hqpos,
        interiorLatticeCount_def, interiorLatticeSet_def,
        halfOpenSimplex_self_eq_intrinsicInterior hS hAff]
  have hsum_eq : ∑ p ∈ (finite_halfOpenParallelepiped S).toFinset,
      (Polynomial.X : ℝ[X]) ^ (p none).toNat =
      ∑ p ∈ (finite_maskedParallelepiped S ∅).toFinset, Polynomial.X ^ (p none).toNat :=
    Finset.sum_congr (by ext p; simp) fun _ _ ↦ rfl
  rw [hdim, hser_eq, one_sub_X_pow_mul_halfOpenSeries_simplex S hS hAff]; congr 1
  rw [reflect_maskedParallelepiped_sum (S := S) ∅ S (fun _ hv ↦ by simp [hv])
    (let ⟨v, hv⟩ := hS; ⟨v, hv, Finset.notMem_empty v⟩)
    (affineDim (latticePolytope S)) hdim, ← hsum_eq,
    ← hStarPoly_latticePolytope_of_affineIndependent hS hAff]

/-- **Simplicial Ehrhart–Macdonald Reciprocity**:
$\mathrm{ehr}_{\mathrm{relint}(\mathrm{conv}(S))}(q) = (-1)^d L_{\mathrm{conv}(S)}(-q)$
for $q \ge 1$. -/
theorem ehrhartReciprocity_simplex {ι : Type*} [Finite ι] {S : Finset (ι → ℤ)}
    (hS : S.Nonempty) (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1))
    {q : ℕ} (hq : 0 < q) :
    (interiorLatticeCount (latticePolytope S) q : ℝ) =
      (-1 : ℝ) ^ affineDim (latticePolytope S) *
        (ehrhartPoly (latticePolytope S)).eval (-(q : ℝ)) :=
  ehrhartReciprocity_of_interiorSeries (hasEhrhartRationalSeries_of_affineIndependent hS hAff)
    (one_sub_X_pow_mul_interiorLatticeSeries_simplex hS hAff) hq

end HalfOpenSimplex

end LatticePolytope
