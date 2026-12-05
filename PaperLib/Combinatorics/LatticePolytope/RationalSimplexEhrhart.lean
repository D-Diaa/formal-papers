module

public import PaperLib.Combinatorics.LatticePolytope.RationalPolytope
public import PaperLib.Combinatorics.LatticePolytope.ShiftedPolytope
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.RingTheory.Polynomial.HilbertPoly

import PaperLib.Combinatorics.LatticePolytope.NormalizedVolume
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Open Ehrhart Counts and Simplicial Rational Ehrhart–Macdonald Reciprocity

This module defines open-interior lattice-point counts `LatticePolytope.openEhrCount`,
integer-extended quasi-polynomial evaluations `LatticePolytope.quasiPolyEval`, and proves
rational Ehrhart quasi-polynomiality and Ehrhart–Macdonald reciprocity for arbitrary rational
simplices $P = \mathrm{conv}(\mathrm{ratCast}(S)) \subseteq \mathbb{R}^\iota$ (`[Finite ι]` /
`[Fintype ι]`):

- **Open Ehrhart lattice counts**: `LatticePolytope.openLatticeSet` and
  `LatticePolytope.openEhrCount` counting $\mathbb{Z}^\iota \cap q\,\mathrm{relint}(P)$, with
  finiteness, monotonicity `openEhrCount_le_ehrCount`, and $0$-dilation normalization.
- **Quasi-polynomial integer extension**: `LatticePolytope.quasiPolyEval` extending
  `Fin T → ℝ[X]` to $\mathbb{Z}$ via `intModFin`.
- **Rational simplex Ehrhart theory and reciprocity**: half-open vs. open fundamental box
  bijection (`ratHalfOpenBox` / `ratOpenBox` and inversion $p \mapsto V - p$), explicit
  binomial-basis constituent polynomials `simplexEhrConstituents` of period `D` and degree
  $\le |S| - 1$, `isQuasiPolynomialOfPeriod_ehrCount_simplex`,
  `isQuasiPolynomialOfPeriod_openEhrCount_simplex`, and negative-integer evaluation
  reciprocity `ehrhart_macdonald_simplex`.
-/

public section

open scoped Pointwise Polynomial BigOperators

namespace LatticePolytope

/-! ### Open Ehrhart counts and integer-extended quasi-polynomials -/

section OpenEhrAndQuasiPoly

/-- Integer lattice points in the relative interior dilation $q \cdot \mathrm{relint}(P)$ of
$P \subseteq \mathbb{R}^\iota$. -/
def openLatticeSet {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) : Set (ι → ℤ) :=
  {z : ι → ℤ | intCast z ∈ (q : ℝ) • intrinsicInterior ℝ P}

/-- Definitional unfolding of `LatticePolytope.openLatticeSet`. -/
theorem openLatticeSet_def {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) :
    openLatticeSet P q = {z : ι → ℤ | intCast z ∈ (q : ℝ) • intrinsicInterior ℝ P} := by rfl

/-- Membership characterization for `LatticePolytope.openLatticeSet`. -/
@[simp, grind =] theorem mem_openLatticeSet {ι : Type*} {P : Set (ι → ℝ)} {q : ℕ} {z : ι → ℤ} :
    z ∈ openLatticeSet P q ↔ intCast z ∈ (q : ℝ) • intrinsicInterior ℝ P := by rfl

/-- Every open lattice set of $P \subseteq \mathbb{R}^\iota$ is contained in `latticeSet P q`. -/
theorem openLatticeSet_subset_latticeSet {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) :
    openLatticeSet P q ⊆ latticeSet P q :=
  fun _ hz ↦ Set.smul_set_mono intrinsicInterior_subset (mem_openLatticeSet.mp hz)

/-- For bounded $P \subseteq \mathbb{R}^\iota$ (`[Finite ι]`), `openLatticeSet P q` is finite. -/
theorem finite_openLatticeSet_of_isBounded {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) (q : ℕ) : (openLatticeSet P q).Finite :=
  (finite_latticeSet_of_isBounded hP q).subset (openLatticeSet_subset_latticeSet P q)

/-- At $q = 0$, for any nonempty convex $P \subseteq \mathbb{R}^\iota$ (`[Finite ι]`),
`openLatticeSet P 0 = {0}`. -/
theorem openLatticeSet_zero_of_nonempty {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hPne : P.Nonempty) (hPconv : Convex ℝ P) : openLatticeSet P 0 = {0} := by
  have := Fintype.ofFinite ι
  exact latticeSet_zero_of_nonempty (hPne.intrinsicInterior hPconv)

/-- Number of integer lattice points in $q \cdot \mathrm{relint}(P)$. -/
noncomputable def openEhrCount {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) : ℕ :=
  Set.ncard (openLatticeSet P q)

/-- Definitional unfolding of `LatticePolytope.openEhrCount`. -/
theorem openEhrCount_def {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) :
    openEhrCount P q = Set.ncard (openLatticeSet P q) := by rfl

/-- At $q = 0$, any nonempty convex $P \subseteq \mathbb{R}^\iota$ (`[Finite ι]`) has
`openEhrCount P 0 = 1`. -/
theorem openEhrCount_zero {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hPne : P.Nonempty) (hPconv : Convex ℝ P) : openEhrCount P 0 = 1 := by
  rw [openEhrCount_def, openLatticeSet_zero_of_nonempty hPne hPconv, Set.ncard_singleton]

/-- For bounded $P \subseteq \mathbb{R}^\iota$ (`[Finite ι]`), `openEhrCount P q ≤ ehrCount P q`.
-/
theorem openEhrCount_le_ehrCount {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) (q : ℕ) : openEhrCount P q ≤ ehrCount P q :=
  Set.ncard_le_ncard (openLatticeSet_subset_latticeSet P q) (finite_latticeSet_of_isBounded hP q)

/-- Extension of a period-`T` (`0 < T`) polynomial tuple `C : Fin T → ℝ[X]` to all integers
$t \in \mathbb{Z}$ via `intModFin t hT`. -/
noncomputable def quasiPolyEval {T : ℕ} (hT : 0 < T) (C : Fin T → ℝ[X]) (t : ℤ) : ℝ :=
  (C (intModFin t hT)).eval (t : ℝ)

/-- Definitional unfolding of `LatticePolytope.quasiPolyEval`. -/
theorem quasiPolyEval_def {T : ℕ} (hT : 0 < T) (C : Fin T → ℝ[X]) (t : ℤ) :
    quasiPolyEval hT C t = (C (intModFin t hT)).eval (t : ℝ) := by rfl

/-- On nonnegative integers $q \in \mathbb{N}$, `quasiPolyEval` evaluates `C (q % T)` at `q`. -/
@[simp] theorem quasiPolyEval_natCast {T : ℕ} (hT : 0 < T) (C : Fin T → ℝ[X]) (q : ℕ) :
    quasiPolyEval hT C (q : ℤ) = (C ⟨q % T, Nat.mod_lt q hT⟩).eval (q : ℝ) := by
  rw [quasiPolyEval_def, intModFin_natCast, Int.cast_natCast]

end OpenEhrAndQuasiPoly

/-! ### Simplicial rational Ehrhart theory and half-open box reciprocity -/

section RationalSimplex

private lemma card_antidiagonalTuple_eq_choose (k m : ℕ) (hk : 1 ≤ k) :
    (Finset.Nat.antidiagonalTuple k m).card = (m + (k - 1)).choose (k - 1) := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_self, Nat.add_zero, Nat.choose_zero_right]
      refine Finset.card_eq_one.mpr ⟨fun _ ↦ m, ?_⟩
      ext x; simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton]
      exact ⟨fun hx ↦ funext fun i ↦ Fin.eq_zero i ▸ hx, fun hx ↦ hx ▸ rfl⟩
    | succ k' =>
      have hk' : 1 ≤ k' + 1 := Nat.succ_pos _
      let e : Finset.Nat.antidiagonalTuple (k' + 2) m ≃
          Σ u : Fin (m + 1), Finset.Nat.antidiagonalTuple (k' + 1) (m - u.1) :=
        { toFun := fun ⟨x, hx⟩ ↦
            let hx' := Finset.Nat.mem_antidiagonalTuple.mp hx
            ⟨⟨x 0, by rw [Fin.sum_univ_succ] at hx'; omega⟩,
             ⟨Fin.tail x, Finset.Nat.mem_antidiagonalTuple.mpr (by
               rw [Fin.sum_univ_succ] at hx'; simp only [Fin.tail]; omega)⟩⟩
          invFun := fun ⟨u, ⟨t, ht⟩⟩ ↦
            ⟨Fin.cons u.1 t, Finset.Nat.mem_antidiagonalTuple.mpr (by
              rw [Fin.sum_cons, Finset.Nat.mem_antidiagonalTuple.mp ht]
              have := u.isLt; omega)⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by
            ext i; refine Fin.cases rfl (fun _ ↦ rfl) i)
          right_inv := fun ⟨u, ⟨t, _⟩⟩ ↦ by
            refine Sigma.subtype_ext rfl ?_
            ext i; simp [Fin.tail] }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
      have hsub : ∀ u : Fin (m + 1),
          Fintype.card (Finset.Nat.antidiagonalTuple (k' + 1) (m - u.1)) =
            (m - u.1 + k').choose k' := fun u ↦ by
        simpa [Fintype.card_coe] using ih (m - u.1) hk'
      simp_rw [hsub]
      clear e ih hsub
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero]
        have hshift : ∑ i : Fin (m + 1), (m + 1 - i.succ.val + k').choose k' =
            ∑ i : Fin (m + 1), (m - i.val + k').choose k' :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub]
        rw [hshift]
        simp only [show k' + 1 + 1 - 1 = k' + 1 by omega] at ihm ⊢
        rw [ihm, add_comm, show m + 1 + (k' + 1) = (m + k' + 1).succ by omega,
          Nat.choose_succ_succ (m + k' + 1) k', show m + (k' + 1) = m + k' + 1 by omega,
          show m + 1 + k' = m + k' + 1 by omega, show k'.succ = k' + 1 from rfl, add_comm]

private lemma mem_rationalPolytope_iff_exists_weights {ι : Type*} {S : Finset (ι → ℚ)}
    {x : ι → ℝ} :
    x ∈ rationalPolytope S ↔
      ∃ c : S → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v : S, c v = 1 ∧ x = ∑ v : S, c v • ratCast v.1 := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc0, hcsum, hxeq⟩ ↦ hxeq ▸
    (convex_rationalPolytope S).sum_mem (fun v _ ↦ hc0 v) hcsum
      fun v _ ↦ ratCast_mem_rationalPolytope v.2⟩
  rw [rationalPolytope_def] at hx
  have hWconv : Convex ℝ
      {y | ∃ c : S → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v : S, c v = 1 ∧ y = ∑ v : S, c v • ratCast v.1} := by
    rintro _ ⟨c₁, hc₁0, hc₁1, rfl⟩ _ ⟨c₂, hc₂0, hc₂1, rfl⟩ a b ha hb hab
    exact ⟨fun v ↦ a * c₁ v + b * c₂ v,
      fun v ↦ add_nonneg (mul_nonneg ha (hc₁0 v)) (mul_nonneg hb (hc₂0 v)),
      by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hc₁1, hc₂1, mul_one, hab],
      by simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, add_smul]⟩
  refine convexHull_min (fun y hy ↦ ?_) hWconv hx
  classical
  rcases hy with ⟨q, hqS, rfl⟩; let v₀ : S := ⟨q, hqS⟩
  refine ⟨fun v ↦ if v = v₀ then 1 else 0,
    fun v ↦ by dsimp only; split_ifs <;> norm_num, by simp, ?_⟩
  rw [Finset.sum_eq_single v₀]
  · simp [v₀]
  · intro v _ hv; simp [hv]
  · intro hm; exact False.elim (hm (Finset.mem_univ v₀))

private lemma rationalPolytope_eq_image_simplex {ι : Type*} {S : Finset (ι → ℚ)} :
    rationalPolytope S = convexHull ℝ (Set.range fun v : S ↦ ratCast v.1) := by
  rw [rationalPolytope_def]; congr 1; ext x; simp

private lemma mem_intrinsicInterior_rationalPolytope_iff {ι : Type*} [Finite ι]
    {S : Finset (ι → ℚ)} (hAff : AffineIndependent ℝ (fun v : S ↦ ratCast v.1)) {x : ι → ℝ} :
    x ∈ intrinsicInterior ℝ (rationalPolytope S) ↔
      ∃ c : S → ℝ, (∀ v, 0 < c v) ∧ ∑ v : S, c v = 1 ∧ x = ∑ v : S, c v • ratCast v.1 := by
  have := Fintype.ofFinite ι
  rw [rationalPolytope_eq_image_simplex,
    AffineIndependent.mem_intrinsicInterior_convexHull_iff hAff]
  refine ⟨fun ⟨w, hw0, hw1, hweq⟩ ↦ ⟨w, hw0, hw1, ?_⟩, fun ⟨w, hw0, hw1, hweq⟩ ↦ ⟨w, hw0, hw1, ?_⟩⟩
  · rw [← hweq, Finset.univ.affineCombination_eq_linear_combination _ _ hw1]
  · rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1]; exact hweq.symm

private lemma affineDim_rationalPolytope_of_affineIndependent {ι : Type*}
    {S : Finset (ι → ℚ)} (hS : S.Nonempty)
    (hAff : AffineIndependent ℝ (fun v : S ↦ ratCast v.1)) :
    affineDim (rationalPolytope S) + 1 = S.card := by
  have : Nonempty S := hS.coe_sort
  rw [affineDim_def, rationalPolytope_eq_image_simplex, ← direction_affineSpan,
    affineSpan_convexHull, direction_affineSpan,
    AffineIndependent.finrank_vectorSpan_add_one hAff, Fintype.card_coe]

private noncomputable def simplexRatConeVec {ι : Type*} (q : ι → ℚ) : Option ι → ℚ :=
  Option.elim' 1 q

private lemma simplexRatConeVec_none {ι : Type*} (q : ι → ℚ) : simplexRatConeVec q none = 1 := rfl

private lemma simplexRatConeVec_some {ι : Type*} (q : ι → ℚ) (i : ι) :
    simplexRatConeVec q (some i) = q i := rfl

private lemma linearIndependent_simplexRatConeVec {ι : Type*} {S : Finset (ι → ℚ)}
    (hAff : AffineIndependent ℝ (fun v : S ↦ ratCast v.1)) :
    LinearIndependent ℝ (fun v : S ↦ ratCast (simplexRatConeVec v.1)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc v₀
  have hsum : ∑ v : S, c v = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, ratCast_apply, simplexRatConeVec_none,
      Rat.cast_one, smul_eq_mul, mul_one, Pi.zero_apply] using congrFun hc none
  have hvec : ∑ v : S, c v • ratCast v.1 = 0 := funext fun i ↦ by
    simpa only [Finset.sum_apply, Pi.smul_apply, ratCast_apply, simplexRatConeVec_some,
      Pi.zero_apply] using congrFun hc (some i)
  exact hAff.eq_zero_of_sum_eq_zero hsum hvec v₀ (Finset.mem_univ v₀)

private lemma mem_latticeSet_rationalPolytope_iff_cone {ι : Type*} {S : Finset (ι → ℚ)}
    (hS : S.Nonempty) {q : ℕ} {z : ι → ℤ} :
    z ∈ latticeSet (rationalPolytope S) q ↔ ∃ w : S → ℝ, (∀ v, 0 ≤ w v) ∧
      intCast (Option.elim' (q : ℤ) z) = ∑ v : S, w v • ratCast (simplexRatConeVec v.1) := by
  by_cases hq : q = 0
  · subst hq
    rw [latticeSet_zero_of_nonempty (rationalPolytope_nonempty_iff.mpr hS), Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ⟨0, fun _ ↦ le_rfl, by subst hz; funext o; cases o <;> simp [intCast_apply]⟩,
      fun ⟨w, hw0, hweq⟩ ↦ ?_⟩
    have hnone := congrFun hweq none
    simp only [intCast_apply, Option.elim'_none, Nat.cast_zero, Int.cast_zero, Finset.sum_apply,
      Pi.smul_apply, ratCast_apply, simplexRatConeVec_none, Rat.cast_one, smul_eq_mul,
      mul_one] at hnone
    have hw_zero := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hw0 v).mp hnone.symm
    funext i; have hsome := congrFun hweq (some i)
    simp only [Option.elim'_some, intCast_apply, Finset.sum_apply, Pi.smul_apply, ratCast_apply,
      simplexRatConeVec_some, smul_eq_mul] at hsome
    exact Int.cast_eq_zero.mp (hsome.trans
      (Finset.sum_eq_zero fun v hv ↦ by rw [hw_zero v hv, zero_mul]))
  · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    rw [mem_latticeSet, Set.mem_smul_set]
    refine ⟨fun ⟨x, hx, hqx⟩ ↦ ?_, fun ⟨w, hw0, hweq⟩ ↦ ?_⟩
    · rcases mem_rationalPolytope_iff_exists_weights.mp hx with ⟨c, hc0, hcsum, rfl⟩
      refine ⟨fun v ↦ (q : ℝ) * c v, fun v ↦ mul_nonneg hqpos.le (hc0 v), funext fun o ↦ ?_⟩
      cases o with
      | none =>
        simp only [intCast_apply, Option.elim'_none, Int.cast_natCast, Finset.sum_apply,
          Pi.smul_apply, ratCast_apply, simplexRatConeVec_none, Rat.cast_one, smul_eq_mul, mul_one]
        rw [← Finset.mul_sum, hcsum, mul_one]
      | some i =>
        have hi := congrFun hqx i
        simp only [Pi.smul_apply, Finset.sum_apply, ratCast_apply, smul_eq_mul, Finset.mul_sum]
          at hi
        simpa [intCast_apply, ratCast_apply, simplexRatConeVec_some, mul_assoc] using hi.symm
    · have hnone := congrFun hweq none
      simp only [intCast_apply, Option.elim'_none, Int.cast_natCast, Finset.sum_apply,
        Pi.smul_apply, ratCast_apply, simplexRatConeVec_none, Rat.cast_one, smul_eq_mul,
        mul_one] at hnone
      refine ⟨∑ v : S, (w v / (q : ℝ)) • ratCast v.1,
        mem_rationalPolytope_iff_exists_weights.mpr ⟨fun v ↦ w v / (q : ℝ),
          fun v ↦ div_nonneg (hw0 v) hqpos.le,
          by rw [← Finset.sum_div, hnone.symm, div_self hqpos.ne'], rfl⟩, funext fun i ↦ ?_⟩
      have hsome := congrFun hweq (some i)
      simp only [Option.elim'_some, intCast_apply, Finset.sum_apply, Pi.smul_apply, ratCast_apply,
        simplexRatConeVec_some, smul_eq_mul] at hsome
      simp only [Pi.smul_apply, Finset.sum_apply, ratCast_apply, smul_eq_mul, Finset.mul_sum]
      rw [hsome]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [← mul_assoc, mul_div_cancel₀ _ hqpos.ne']

private lemma mem_openLatticeSet_rationalPolytope_iff_cone {ι : Type*} [Finite ι]
    {S : Finset (ι → ℚ)} (hAff : AffineIndependent ℝ (fun v : S ↦ ratCast v.1))
    {q : ℕ} (hq : 0 < q) {z : ι → ℤ} :
    z ∈ openLatticeSet (rationalPolytope S) q ↔ ∃ w : S → ℝ, (∀ v, 0 < w v) ∧
      intCast (Option.elim' (q : ℤ) z) = ∑ v : S, w v • ratCast (simplexRatConeVec v.1) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [mem_openLatticeSet, Set.mem_smul_set]
  refine ⟨fun ⟨x, hx, hqx⟩ ↦ ?_, fun ⟨w, hw0, hweq⟩ ↦ ?_⟩
  · rcases (mem_intrinsicInterior_rationalPolytope_iff hAff).mp hx with ⟨c, hc0, hcsum, rfl⟩
    refine ⟨fun v ↦ (q : ℝ) * c v, fun v ↦ mul_pos hqpos (hc0 v), funext fun o ↦ ?_⟩
    cases o with
    | none =>
      simp only [intCast_apply, Option.elim'_none, Int.cast_natCast, Finset.sum_apply,
        Pi.smul_apply, ratCast_apply, simplexRatConeVec_none, Rat.cast_one, smul_eq_mul, mul_one]
      rw [← Finset.mul_sum, hcsum, mul_one]
    | some i =>
      have hi := congrFun hqx i
      simp only [Pi.smul_apply, Finset.sum_apply, ratCast_apply, smul_eq_mul, Finset.mul_sum]
        at hi
      simpa [intCast_apply, ratCast_apply, simplexRatConeVec_some, mul_assoc] using hi.symm
  · have hnone := congrFun hweq none
    simp only [intCast_apply, Option.elim'_none, Int.cast_natCast, Finset.sum_apply,
      Pi.smul_apply, ratCast_apply, simplexRatConeVec_none, Rat.cast_one, smul_eq_mul,
      mul_one] at hnone
    refine ⟨∑ v : S, (w v / (q : ℝ)) • ratCast v.1,
      (mem_intrinsicInterior_rationalPolytope_iff hAff).mpr ⟨fun v ↦ w v / (q : ℝ),
        fun v ↦ div_pos (hw0 v) hqpos,
        by rw [← Finset.sum_div, hnone.symm, div_self hqpos.ne'], rfl⟩, funext fun i ↦ ?_⟩
    have hsome := congrFun hweq (some i)
    simp only [Option.elim'_some, intCast_apply, Finset.sum_apply, Pi.smul_apply, ratCast_apply,
      simplexRatConeVec_some, smul_eq_mul] at hsome
    simp only [Pi.smul_apply, Finset.sum_apply, ratCast_apply, smul_eq_mul, Finset.mul_sum,
      intCast_apply]
    rw [hsome]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [← mul_assoc, mul_div_cancel₀ _ hqpos.ne']

/-- Half-open fundamental parallelepiped box $\Pi_D^{\mathrm{half}}(S) \subseteq
\mathbb{Z}^{\mathrm{Option}\,\iota}$ spanned by the lifted generators $(1, v)$ for $v \in S$. -/
def ratHalfOpenBox {ι : Type*} (S : Finset (ι → ℚ)) (D : ℕ) : Set (Option ι → ℤ) :=
  {p | ∃ a : S → ℝ, (∀ v, 0 ≤ a v ∧ a v < 1) ∧
    intCast p = ∑ v : S, (a v * (D : ℝ)) • ratCast (Option.elim' 1 v.1)}

/-- Membership characterization for `LatticePolytope.ratHalfOpenBox`. -/
theorem mem_ratHalfOpenBox {ι : Type*} {S : Finset (ι → ℚ)} {D : ℕ} {p : Option ι → ℤ} :
    p ∈ ratHalfOpenBox S D ↔ ∃ a : S → ℝ, (∀ v, 0 ≤ a v ∧ a v < 1) ∧
      intCast p = ∑ v : S, (a v * (D : ℝ)) • ratCast (Option.elim' 1 v.1) := by rfl

private def ratOpenBox {ι : Type*} (S : Finset (ι → ℚ)) (D : ℕ) : Set (Option ι → ℤ) :=
  {p | ∃ a : S → ℝ, (∀ v, 0 < a v ∧ a v ≤ 1) ∧
    intCast p = ∑ v : S, (a v * (D : ℝ)) • ratCast (simplexRatConeVec v.1)}

/-- Finiteness of the half-open fundamental box `ratHalfOpenBox S D` when `ι` is finite. -/
theorem finite_ratHalfOpenBox {ι : Type*} [Finite ι] (S : Finset (ι → ℚ)) (D : ℕ) :
    (ratHalfOpenBox S D).Finite := by
  let M : Option ι → ℝ := fun o ↦ ∑ v : S, (D : ℝ) * |(simplexRatConeVec v.1 o : ℝ)|
  refine (Set.Finite.pi fun o : Option ι ↦ Set.finite_Icc (-⌈M o⌉) ⌈M o⌉).subset fun p hp o _ ↦ ?_
  rcases hp with ⟨a, ha, hpeq⟩
  have hpo := congrFun hpeq o
  simp only [intCast_apply, Finset.sum_apply, Pi.smul_apply, ratCast_apply, smul_eq_mul] at hpo
  have habs : |(p o : ℝ)| ≤ M o := by
    rw [hpo]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (ha v).1, abs_of_nonneg (Nat.cast_nonneg D)]
    have hterm : a v * (D : ℝ) * |(simplexRatConeVec v.1 o : ℝ)| ≤
        (D : ℝ) * |(simplexRatConeVec v.1 o : ℝ)| := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (abs_nonneg (simplexRatConeVec v.1 o : ℝ))
      nlinarith [(ha v).2]
    exact hterm
  have hceil : M o ≤ (⌈M o⌉ : ℝ) := Int.le_ceil (M o)
  have hle := abs_le.mp (habs.trans hceil)
  exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩

private lemma finite_ratOpenBox {ι : Type*} [Finite ι] (S : Finset (ι → ℚ)) (D : ℕ) :
    (ratOpenBox S D).Finite := by
  let M : Option ι → ℝ := fun o ↦ ∑ v : S, (D : ℝ) * |(simplexRatConeVec v.1 o : ℝ)|
  refine (Set.Finite.pi fun o : Option ι ↦ Set.finite_Icc (-⌈M o⌉) ⌈M o⌉).subset fun p hp o _ ↦ ?_
  rcases hp with ⟨a, ha, hpeq⟩
  have hpo := congrFun hpeq o
  simp only [intCast_apply, Finset.sum_apply, Pi.smul_apply, ratCast_apply, smul_eq_mul] at hpo
  have habs : |(p o : ℝ)| ≤ M o := by
    rw [hpo]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [abs_mul, abs_mul, abs_of_pos (ha v).1, abs_of_nonneg (Nat.cast_nonneg D)]
    have hterm : a v * (D : ℝ) * |(simplexRatConeVec v.1 o : ℝ)| ≤
        (D : ℝ) * |(simplexRatConeVec v.1 o : ℝ)| := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (abs_nonneg (simplexRatConeVec v.1 o : ℝ))
      nlinarith [(ha v).2]
    exact hterm
  have hceil : M o ≤ (⌈M o⌉ : ℝ) := Int.le_ceil (M o)
  have hle := abs_le.mp (habs.trans hceil)
  exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩

private noncomputable def ratOpenBoxEquiv {ι : Type*} {S : Finset (ι → ℚ)} {D : ℕ}
    (hD : ∀ v : S, ∃ w : ι → ℤ, (D : ℝ) • ratCast v.1 = intCast w) :
    ratHalfOpenBox S D ≃ ratOpenBox S D :=
  let wvec : S → (ι → ℤ) := fun v ↦ (hD v).choose
  let V_sum : Option ι → ℤ := ∑ v : S, Option.elim' (D : ℤ) (wvec v)
  have hVsum_real : intCast V_sum = ∑ v : S, (D : ℝ) • ratCast (simplexRatConeVec v.1) := by
    funext o; simp only [V_sum, intCast_apply, Finset.sum_apply, Int.cast_sum, Pi.smul_apply,
      ratCast_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases o with
    | none => simp [simplexRatConeVec_none]
    | some i =>
      have hi := congrFun (hD v).choose_spec i
      simpa [wvec, simplexRatConeVec_some, Pi.smul_apply, ratCast_apply, intCast_apply,
        smul_eq_mul] using hi.symm
  { toFun := fun p ↦ ⟨V_sum - p.1, by
      rcases p.2 with ⟨a, ha, hpeq⟩
      refine ⟨fun v ↦ 1 - a v, fun v ↦ ⟨sub_pos.mpr (ha v).2, sub_le_self 1 (ha v).1⟩, ?_⟩
      rw [intCast_sub, hVsum_real, hpeq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by
        funext o; simp only [Pi.sub_apply, Pi.smul_apply, ratCast_apply, smul_eq_mul,
          simplexRatConeVec]; ring⟩
    invFun := fun p ↦ ⟨V_sum - p.1, by
      rcases p.2 with ⟨a, ha, hpeq⟩
      refine ⟨fun v ↦ 1 - a v, fun v ↦ ⟨sub_nonneg.mpr (ha v).2, sub_lt_self 1 (ha v).1⟩, ?_⟩
      rw [intCast_sub, hVsum_real, hpeq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by
        funext o; simp only [Pi.sub_apply, Pi.smul_apply, ratCast_apply, smul_eq_mul,
          simplexRatConeVec]; ring⟩
    left_inv := fun p ↦ Subtype.ext (sub_sub_cancel _ _)
    right_inv := fun p ↦ Subtype.ext (sub_sub_cancel _ _) }

private lemma ratOpenBoxEquiv_apply_none {ι : Type*} {S : Finset (ι → ℚ)} {D : ℕ}
    (hD : ∀ v : S, ∃ w : ι → ℤ, (D : ℝ) • ratCast v.1 = intCast w) (p : ratHalfOpenBox S D) :
    (ratOpenBoxEquiv hD p).1 none = (S.card : ℤ) * (D : ℤ) - p.1 none := by
  change (∑ v : S, Option.elim' (D : ℤ) (fun i ↦ (hD v).choose i) - p.1) none = _
  simp [Finset.sum_apply]

private lemma height_bounds_ratHalfOpenBox {ι : Type*} {S : Finset (ι → ℚ)} (hS : S.Nonempty)
    {D : ℕ} (hD : 0 < D) {p : Option ι → ℤ} (hp : p ∈ ratHalfOpenBox S D) :
    0 ≤ p none ∧ p none < (S.card * D : ℤ) := by
  have : Nonempty S := hS.coe_sort
  rcases hp with ⟨a, ha, hpeq⟩
  have hnone := congrFun hpeq none
  simp only [intCast_apply, Finset.sum_apply, Pi.smul_apply, ratCast_apply, Option.elim'_none,
    Rat.cast_one, smul_eq_mul, mul_one] at hnone
  have hp0 : 0 ≤ p none := by
    exact_mod_cast (hnone ▸ Finset.sum_nonneg fun v _ ↦ mul_nonneg (ha v).1 (Nat.cast_nonneg D) :
      (0 : ℝ) ≤ (p none : ℝ))
  have hplt : (p none : ℝ) < ((S.card * D : ℕ) : ℝ) := by
    rw [hnone, Nat.cast_mul, ← Fintype.card_coe S]
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (f := fun v : S ↦ a v * (D : ℝ)) (g := fun _ : S ↦ (D : ℝ))
        fun v _ ↦ (mul_lt_iff_lt_one_left hD_pos).mpr (ha v).2
  exact ⟨hp0, by exact_mod_cast hplt⟩

private lemma height_bounds_ratOpenBox {ι : Type*} {S : Finset (ι → ℚ)} (hS : S.Nonempty)
    {D : ℕ} (hD : 0 < D) {p : Option ι → ℤ} (hp : p ∈ ratOpenBox S D) :
    0 < p none ∧ p none ≤ (S.card * D : ℤ) := by
  have : Nonempty S := hS.coe_sort
  rcases hp with ⟨a, ha, hpeq⟩
  have hnone := congrFun hpeq none
  simp only [intCast_apply, Finset.sum_apply, Pi.smul_apply, ratCast_apply, simplexRatConeVec_none,
    Rat.cast_one, smul_eq_mul, mul_one] at hnone
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hp0 : 0 < p none := by
    exact_mod_cast (hnone ▸ Finset.sum_pos (fun v _ ↦ mul_pos (ha v).1 hD_pos)
      Finset.univ_nonempty : (0 : ℝ) < (p none : ℝ))
  have hple : (p none : ℝ) ≤ ((S.card * D : ℕ) : ℝ) := by
    rw [hnone, Nat.cast_mul, ← Fintype.card_coe S]
    have hsum : ∑ _v : S, (D : ℝ) = (Fintype.card S : ℝ) * (D : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hsum]
    exact Finset.sum_le_sum fun v _ ↦ mul_le_of_le_one_left hD_pos.le (ha v).2
  exact ⟨hp0, by exact_mod_cast hple⟩

private lemma ehrCount_rationalSimplex_eq_sum {ι : Type*} [Finite ι] {S : Finset (ι → ℚ)}
    (hS : S.Nonempty) (hAff : AffineIndependent ℝ (fun v : S ↦ ratCast v.1))
    {D : ℕ} (hD_pos : 0 < D) (hD : ∀ v : S, ∃ w : ι → ℤ, (D : ℝ) • ratCast v.1 = intCast w)
    (r : Fin D) (m : ℕ) :
    (ehrCount (rationalPolytope S) (m * D + r.val) : ℝ) =
      ∑ p ∈ (finite_ratHalfOpenBox S D).toFinset,
        if (p none).toNat % D = r.val ∧ (p none).toNat / D ≤ m then
          ((m - (p none).toNat / D + (S.card - 1)).choose (S.card - 1) : ℝ) else 0 := by
  classical
  have hLin := linearIndependent_simplexRatConeVec hAff
  have hD_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  choose wvec hwvec using hD
  let q := m * D + r.val
  let Pfin := (finite_ratHalfOpenBox S D).toFinset
  let toPair : latticeSet (rationalPolytope S) q →
      {pk : Pfin × (S → ℕ) // (pk.1.1 none).toNat + D * ∑ v : S, pk.2 v = q} := fun ⟨z, hz⟩ ↦
    let hcone := (mem_latticeSet_rationalPolytope_iff_cone hS).mp hz
    let w := hcone.choose
    let hw0 := hcone.choose_spec.1
    let hweq := hcone.choose_spec.2
    let k : S → ℕ := fun v ↦ ⌊w v / (D : ℝ)⌋₊
    let a : S → ℝ := fun v ↦ w v / (D : ℝ) - (k v : ℝ)
    let p : Option ι → ℤ :=
      Option.elim' (q : ℤ) z - ∑ v : S, (k v : ℤ) • Option.elim' (D : ℤ) (wvec v)
    have ha_bounds : ∀ v, 0 ≤ a v ∧ a v < 1 := fun v ↦
      ⟨sub_nonneg.mpr (Nat.floor_le (div_nonneg (hw0 v) hD_real.le)),
       sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
    have hp_real : intCast p = ∑ v : S, (a v * (D : ℝ)) • ratCast (simplexRatConeVec v.1) := by
      funext o; have ho := congrFun hweq o
      simp only [p, intCast_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ratCast_apply] at ho ⊢
      have hvw : ∀ v : S, ((Option.elim' (D : ℤ) (wvec v) o : ℤ) : ℝ) =
          (D : ℝ) * (simplexRatConeVec v.1 o : ℝ) := fun v ↦ by
        cases o with
        | none => simp [simplexRatConeVec_none]
        | some i =>
          have hi := congrFun (hwvec v) i
          simpa [simplexRatConeVec_some, Pi.smul_apply, ratCast_apply, intCast_apply,
            smul_eq_mul] using hi.symm
      simp_rw [hvw, ho, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [a]; field_simp [hD_real.ne']; ring
    have hp_mem : p ∈ Pfin := (finite_ratHalfOpenBox S D).mem_toFinset.mpr ⟨a, ha_bounds, hp_real⟩
    have hp_none : p none + (∑ v : S, (k v : ℤ)) * (D : ℤ) = (q : ℤ) := by
      simp only [p, Pi.sub_apply, Option.elim'_none, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_mul]; ring
    have hp0 : 0 ≤ p none :=
      (height_bounds_ratHalfOpenBox hS hD_pos
        ((finite_ratHalfOpenBox S D).mem_toFinset.mp hp_mem)).1
    have hq_nat : (p none).toNat + D * ∑ v : S, k v = q := (Nat.cast_inj (R := ℤ)).mp <| by
      rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp0, Nat.cast_sum]; linarith
    ⟨⟨⟨p, hp_mem⟩, k⟩, hq_nat⟩
  let fromPair : {pk : Pfin × (S → ℕ) // (pk.1.1 none).toNat + D * ∑ v : S, pk.2 v = q} →
      latticeSet (rationalPolytope S) q := fun ⟨⟨⟨p, hp⟩, k⟩, hq_eq⟩ ↦
    ⟨fun i ↦ p (some i) + ∑ v : S, (k v : ℤ) * wvec v i, by
      rcases (finite_ratHalfOpenBox S D).mem_toFinset.mp hp with ⟨a, ha, hpeq⟩
      have hp0 := (height_bounds_ratHalfOpenBox hS hD_pos
        ((finite_ratHalfOpenBox S D).mem_toFinset.mp hp)).1
      refine (mem_latticeSet_rationalPolytope_iff_cone hS).mpr
        ⟨fun v ↦ (a v + (k v : ℝ)) * (D : ℝ),
         fun v ↦ mul_nonneg (add_nonneg (ha v).1 (Nat.cast_nonneg _)) hD_real.le, funext fun o ↦ ?_⟩
      cases o with
      | none =>
        have hnone := congrFun hpeq none
        simp only [intCast_apply, Option.elim'_none, Finset.sum_apply, Pi.smul_apply, ratCast_apply,
          simplexRatConeVec_none, Rat.cast_one, smul_eq_mul, mul_one] at hnone ⊢
        have h1 : (p none : ℝ) + (D : ℝ) * ∑ v : S, (k v : ℝ) = (q : ℝ) := by
          have hqZ := congrArg (Nat.cast (R := ℤ)) hq_eq
          rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp0, Nat.cast_sum] at hqZ
          exact_mod_cast hqZ
        rw [Finset.sum_congr rfl fun v _ ↦ add_mul _ _ _, Finset.sum_add_distrib, ← hnone,
          ← Finset.sum_mul]
        push_cast at h1 ⊢; rw [mul_comm (D : ℝ)] at h1; linarith
      | some i =>
        have hsome := congrFun hpeq (some i)
        simp only [Option.elim'_some, intCast_apply, Finset.sum_apply, Pi.smul_apply, ratCast_apply,
          simplexRatConeVec_some, smul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_mul,
          Int.cast_natCast] at hsome ⊢
        have hvw : ∀ v : S, (wvec v i : ℝ) = (D : ℝ) * (v.1 i : ℝ) := fun v ↦ by
          simpa [intCast_apply, Pi.smul_apply, ratCast_apply, smul_eq_mul] using
            (congrFun (hwvec v) i).symm
        simp_rw [hvw, add_mul, Finset.sum_add_distrib, ← hsome]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun v _ ↦ by ring)⟩
  have hbij : Function.Bijective fromPair := by
    refine ⟨?_, fun z ↦ ⟨toPair z, ?_⟩⟩
    · rintro ⟨⟨⟨p₁, hp₁⟩, k₁⟩, hq₁⟩ ⟨⟨⟨p₂, hp₂⟩, k₂⟩, hq₂⟩ heq
      have hcone_eq :
          (p₁ + ∑ v : S, (k₁ v : ℤ) • Option.elim' (D : ℤ) (wvec v) : Option ι → ℤ) =
            p₂ + ∑ v : S, (k₂ v : ℤ) • Option.elim' (D : ℤ) (wvec v) := funext fun o ↦ by
        cases o with
        | none =>
          have hp₁0 := (height_bounds_ratHalfOpenBox hS hD_pos
            ((finite_ratHalfOpenBox S D).mem_toFinset.mp hp₁)).1
          have hp₂0 := (height_bounds_ratHalfOpenBox hS hD_pos
            ((finite_ratHalfOpenBox S D).mem_toFinset.mp hp₂)).1
          have h1 : (p₁ none : ℤ) + ∑ v : S, (k₁ v : ℤ) * (D : ℤ) = (q : ℤ) := by
            have hqZ := congrArg (Nat.cast (R := ℤ)) hq₁
            rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp₁0, Nat.cast_sum] at hqZ
            linarith [Finset.sum_mul (Finset.univ : Finset S) (fun v : S ↦ (k₁ v : ℤ)) (D : ℤ)]
          have h2 : (p₂ none : ℤ) + ∑ v : S, (k₂ v : ℤ) * (D : ℤ) = (q : ℤ) := by
            have hqZ := congrArg (Nat.cast (R := ℤ)) hq₂
            rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp₂0, Nat.cast_sum] at hqZ
            linarith [Finset.sum_mul (Finset.univ : Finset S) (fun v : S ↦ (k₂ v : ℤ)) (D : ℤ)]
          simpa [Finset.sum_apply] using h1.trans h2.symm
        | some i => simpa [fromPair] using congrFun (congrArg Subtype.val heq) i
      rcases (finite_ratHalfOpenBox S D).mem_toFinset.mp hp₁ with ⟨a₁, ha₁, hp₁eq⟩
      rcases (finite_ratHalfOpenBox S D).mem_toFinset.mp hp₂ with ⟨a₂, ha₂, hp₂eq⟩
      have expand : ∀ (p : Option ι → ℤ) (a : S → ℝ) (k : S → ℕ),
          intCast p = ∑ v : S, (a v * (D : ℝ)) • ratCast (simplexRatConeVec v.1) →
          intCast (p + ∑ v : S, (k v : ℤ) • Option.elim' (D : ℤ) (wvec v)) =
            ∑ v : S, ((a v + (k v : ℝ)) * (D : ℝ)) • ratCast (simplexRatConeVec v.1) :=
        fun p a k hpeq ↦ funext fun o ↦ by
          have ho := congrFun hpeq o
          simp only [intCast_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ratCast_apply] at ho ⊢
          have hvw : ∀ v : S, ((Option.elim' (D : ℤ) (wvec v) o : ℤ) : ℝ) =
              (D : ℝ) * (simplexRatConeVec v.1 o : ℝ) := fun v ↦ by
            cases o with
            | none => simp [simplexRatConeVec_none]
            | some i =>
              have hi := congrFun (hwvec v) i
              simpa [simplexRatConeVec_some, Pi.smul_apply, ratCast_apply, intCast_apply,
                smul_eq_mul] using hi.symm
          simp_rw [hvw, ho, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
      have hreal_eq := (expand p₁ a₁ k₁ hp₁eq).symm.trans
        ((congrArg intCast hcone_eq).trans (expand p₂ a₂ k₂ hp₂eq))
      have hk_eq : k₁ = k₂ := funext fun v ↦ by
        have hdiff : ∑ u : S, ((a₁ u + (k₁ u : ℝ)) * (D : ℝ) - (a₂ u + (k₂ u : ℝ)) * (D : ℝ)) •
            ratCast (simplexRatConeVec u.1) = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, hreal_eq, sub_self]
        have hcv := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hLin _ hdiff v)
        have hdiv : a₁ v + (k₁ v : ℝ) = a₂ v + (k₂ v : ℝ) := mul_right_cancel₀ hD_real.ne' hcv
        have hfl : ∀ {a : ℝ} {k : ℕ}, 0 ≤ a → a < 1 → ⌊a + (k : ℝ)⌋₊ = k := fun ha0 ha1 ↦
          (Nat.floor_eq_iff (add_nonneg ha0 (Nat.cast_nonneg _))).mpr ⟨by linarith, by linarith⟩
        rw [← hfl (k := k₁ v) (ha₁ v).1 (ha₁ v).2, hdiv, hfl (k := k₂ v) (ha₂ v).1 (ha₂ v).2]
      subst hk_eq; have hp_eq : p₁ = p₂ := add_right_cancel hcone_eq; subst hp_eq; rfl
    · exact Subtype.ext (funext fun i ↦ by simp [fromPair, toPair])
  let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (Equiv.cast (by rw [Fintype.card_coe]))
  let cnt : (Option ι → ℤ) → ℕ := fun p ↦
    if (p none).toNat % D = r.val ∧ (p none).toNat / D ≤ m then
      (m - (p none).toNat / D + (S.card - 1)).choose (S.card - 1) else 0
  have hfib_equiv : ∀ p : Option ι → ℤ,
      {k : Fin S.card → ℕ // (p none).toNat + D * ∑ i, k i = q} ≃ Fin (cnt p) := fun p ↦ by
    dsimp only [cnt]; split_ifs with hc
    · have hsum_eq : ∀ k : Fin S.card → ℕ,
          ((p none).toNat + D * ∑ i, k i = q) ↔ ∑ i, k i = m - (p none).toNat / D := fun k ↦ by
        have hmod := Nat.div_add_mod (p none).toNat D
        have hr_lt := r.isLt
        have h_m : (p none).toNat / D ≤ m := hc.2
        have h_mod : (p none).toNat % D = r.val := hc.1
        constructor
        · intro h
          have h2 : D * ∑ i, k i = D * (m - (p none).toNat / D) := by
            rw [Nat.mul_sub_left_distrib]
            have hle1 : D * ((p none).toNat / D) ≤ D * m := Nat.mul_le_mul_left D h_m
            dsimp [q] at h; rw [Nat.mul_comm m D] at h
            zify [hle1]; zify at h hmod; linarith
          exact Nat.eq_of_mul_eq_mul_left hD_pos h2
        · intro h
          rw [h, Nat.mul_sub_left_distrib]
          have hle1 : D * ((p none).toNat / D) ≤ D * m := Nat.mul_le_mul_left D h_m
          dsimp [q]; rw [Nat.mul_comm m D]
          zify [hle1]; zify at hmod; linarith
      refine (Equiv.subtypeEquivRight hsum_eq).trans <|
        ({ toFun := fun ⟨k, hk⟩ ↦ ⟨k, Finset.Nat.mem_antidiagonalTuple.mpr hk⟩
           invFun := fun ⟨k, hk⟩ ↦ ⟨k, Finset.Nat.mem_antidiagonalTuple.mp hk⟩
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
          {k : Fin S.card → ℕ // ∑ i, k i = m - (p none).toNat / D} ≃
            Finset.Nat.antidiagonalTuple S.card (m - (p none).toNat / D)).trans <|
        ((Fintype.equivFin _).trans (Equiv.cast <| by
          rw [Fintype.card_coe, card_antidiagonalTuple_eq_choose S.card _ hS.card_pos]))
    · have : IsEmpty {k : Fin S.card → ℕ // (p none).toNat + D * ∑ i, k i = q} := by
        refine ⟨fun ⟨k, hk⟩ ↦ hc ⟨?_, ?_⟩⟩
        · have : ((p none).toNat + D * ∑ i, k i) % D = q % D := congrArg (· % D) hk
          rw [Nat.add_mul_mod_self_left, show q % D = r.val from by
            dsimp [q]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]] at this
          exact this
        · have hdiv := Nat.div_add_mod (p none).toNat D
          have hr_lt := r.isLt
          by_contra hgt; push Not at hgt
          have h_ge : m + 1 ≤ (p none).toNat / D := hgt
          have hmul : D * (m + 1) ≤ D * ((p none).toNat / D) := Nat.mul_le_mul_left D h_ge
          dsimp [q] at hk; rw [Nat.mul_comm m D] at hk
          rw [Nat.mul_add, Nat.mul_one] at hmul
          zify at hk hdiv hr_lt hmul
          have h0 : (0 : ℤ) ≤ (D : ℤ) * ∑ i, (k i : ℤ) :=
            mul_nonneg (Int.natCast_nonneg D) (Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _)
          have hmod0 : (0 : ℤ) ≤ ((p none).toNat : ℤ) % (D : ℤ) :=
            Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hD_pos.ne')
          linarith
      exact Equiv.equivOfIsEmpty _ _
  let hbij0 : {pk : Pfin × (S → ℕ) // (pk.1.1 none).toNat + D * ∑ v : S, pk.2 v = q} ≃
      Σ p : Pfin, {x : Fin S.card → ℕ // (p.1 none).toNat + D * ∑ i, x i = q} :=
    { toFun := fun ⟨⟨p, k⟩, hk⟩ ↦
        ⟨p, ⟨k ∘ e.symm, by have hsum := Equiv.sum_comp e.symm k; rwa [Function.comp_def, hsum]⟩⟩
      invFun := fun ⟨p, ⟨x, hx⟩⟩ ↦
        ⟨⟨p, x ∘ e⟩, by have hsum := Equiv.sum_comp e x; rwa [Function.comp_def, hsum]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ Sigma.subtype_ext rfl (by ext i; simp) }
  have := finite_latticeSet_of_isBounded (isBounded_rationalPolytope S) q
  rw [ehrCount_def, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (Equiv.ofBijective fromPair hbij),
    Nat.card_congr (hbij0.trans (Equiv.sigmaCongrRight fun p ↦ hfib_equiv p.1)),
    Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_coe_sort Pfin (fun p ↦ Fintype.card (Fin (cnt p))), Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.card_fin]; dsimp only [cnt]; split_ifs <;> simp

private lemma openEhrCount_rationalSimplex_eq_sum {ι : Type*} [Finite ι] {S : Finset (ι → ℚ)}
    (hS : S.Nonempty) (hAff : AffineIndependent ℝ (fun v : S ↦ ratCast v.1))
    {D : ℕ} (hD_pos : 0 < D) (hD : ∀ v : S, ∃ w : ι → ℤ, (D : ℝ) • ratCast v.1 = intCast w)
    (r : Fin D) (m : ℕ) (hmr : 0 < m * D + r.val) :
    (openEhrCount (rationalPolytope S) (m * D + r.val) : ℝ) =
      ∑ p ∈ (finite_ratOpenBox S D).toFinset,
        if (p none).toNat % D = r.val ∧ (p none).toNat / D ≤ m then
          ((m - (p none).toNat / D + (S.card - 1)).choose (S.card - 1) : ℝ) else 0 := by
  classical
  have hLin := linearIndependent_simplexRatConeVec hAff
  have hD_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  choose wvec hwvec using hD
  let q := m * D + r.val
  let Pfin := (finite_ratOpenBox S D).toFinset
  have hdiv_lt_one : ∀ a : ℝ, 0 < a → a - (⌈a⌉₊ - 1 : ℕ) ≤ 1 ∧ 0 < a - (⌈a⌉₊ - 1 : ℕ) := by
    intro a ha
    have hceil_ge : 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.mpr ha
    have h1 : (⌈a⌉₊ : ℝ) - 1 < a := by
      by_contra hle; push Not at hle
      have h_le_nat : ⌈a⌉₊ ≤ ⌈a⌉₊ - 1 :=
        Nat.ceil_le.mpr (by rw [Nat.cast_sub hceil_ge, Nat.cast_one]; linarith)
      omega
    have h2 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
    rw [Nat.cast_sub hceil_ge, Nat.cast_one]
    exact ⟨by linarith, by linarith⟩
  let toPair : openLatticeSet (rationalPolytope S) q →
      {pk : Pfin × (S → ℕ) // (pk.1.1 none).toNat + D * ∑ v : S, pk.2 v = q} := fun ⟨z, hz⟩ ↦
    let hcone := (mem_openLatticeSet_rationalPolytope_iff_cone hAff hmr).mp hz
    let w := hcone.choose
    let hw0 := hcone.choose_spec.1
    let hweq := hcone.choose_spec.2
    let k : S → ℕ := fun v ↦ ⌈w v / (D : ℝ)⌉₊ - 1
    let a : S → ℝ := fun v ↦ w v / (D : ℝ) - (k v : ℝ)
    let p : Option ι → ℤ :=
      Option.elim' (q : ℤ) z - ∑ v : S, (k v : ℤ) • Option.elim' (D : ℤ) (wvec v)
    have ha_bounds : ∀ v, 0 < a v ∧ a v ≤ 1 := fun v ↦
      let hb := hdiv_lt_one (w v / (D : ℝ)) (div_pos (hw0 v) hD_real)
      ⟨hb.2, hb.1⟩
    have hp_real : intCast p = ∑ v : S, (a v * (D : ℝ)) • ratCast (simplexRatConeVec v.1) := by
      funext o; have ho := congrFun hweq o
      simp only [p, intCast_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ratCast_apply] at ho ⊢
      have hvw : ∀ v : S, ((Option.elim' (D : ℤ) (wvec v) o : ℤ) : ℝ) =
          (D : ℝ) * (simplexRatConeVec v.1 o : ℝ) := fun v ↦ by
        cases o with
        | none => simp [simplexRatConeVec_none]
        | some i =>
          have hi := congrFun (hwvec v) i
          simpa [simplexRatConeVec_some, Pi.smul_apply, ratCast_apply, intCast_apply,
            smul_eq_mul] using hi.symm
      rw [ho]; simp_rw [hvw, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [a]; field_simp [hD_real.ne']; ring
    have hp_mem : p ∈ Pfin := (finite_ratOpenBox S D).mem_toFinset.mpr ⟨a, ha_bounds, hp_real⟩
    have hp_none : p none + (∑ v : S, (k v : ℤ)) * (D : ℤ) = (q : ℤ) := by
      simp only [p, Pi.sub_apply, Option.elim'_none, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_mul]; ring
    have hp0 : 0 < p none :=
      (height_bounds_ratOpenBox hS hD_pos ((finite_ratOpenBox S D).mem_toFinset.mp hp_mem)).1
    have hq_nat : (p none).toNat + D * ∑ v : S, k v = q := (Nat.cast_inj (R := ℤ)).mp <| by
      rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp0.le, Nat.cast_sum]; linarith
    ⟨⟨⟨p, hp_mem⟩, k⟩, hq_nat⟩
  let fromPair : {pk : Pfin × (S → ℕ) // (pk.1.1 none).toNat + D * ∑ v : S, pk.2 v = q} →
      openLatticeSet (rationalPolytope S) q := fun ⟨⟨⟨p, hp⟩, k⟩, hq_eq⟩ ↦
    ⟨fun i ↦ p (some i) + ∑ v : S, (k v : ℤ) * wvec v i, by
      rcases (finite_ratOpenBox S D).mem_toFinset.mp hp with ⟨a, ha, hpeq⟩
      have hp0 := (height_bounds_ratOpenBox hS hD_pos
        ((finite_ratOpenBox S D).mem_toFinset.mp hp)).1
      refine (mem_openLatticeSet_rationalPolytope_iff_cone hAff hmr).mpr
        ⟨fun v ↦ (a v + (k v : ℝ)) * (D : ℝ),
         fun v ↦ mul_pos (add_pos_of_pos_of_nonneg (ha v).1 (Nat.cast_nonneg _)) hD_real,
         funext fun o ↦ ?_⟩
      cases o with
      | none =>
        have hnone := congrFun hpeq none
        simp only [intCast_apply, Option.elim'_none, Finset.sum_apply, Pi.smul_apply, ratCast_apply,
          simplexRatConeVec_none, Rat.cast_one, smul_eq_mul, mul_one] at hnone ⊢
        have h1 : (p none : ℝ) + (D : ℝ) * ∑ v : S, (k v : ℝ) = (q : ℝ) := by
          have hqZ := congrArg (Nat.cast (R := ℤ)) hq_eq
          rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp0.le, Nat.cast_sum] at hqZ
          exact_mod_cast hqZ
        dsimp only [q] at h1
        rw [Finset.sum_congr rfl fun v _ ↦ add_mul _ _ _, Finset.sum_add_distrib, ← hnone,
          ← Finset.sum_mul]
        push_cast at h1 ⊢; rw [mul_comm (D : ℝ)] at h1; linarith
      | some i =>
        have hsome := congrFun hpeq (some i)
        simp only [Option.elim'_some, intCast_apply, Finset.sum_apply, Pi.smul_apply, ratCast_apply,
          simplexRatConeVec_some, smul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_mul,
          Int.cast_natCast] at hsome ⊢
        have hvw : ∀ v : S, (wvec v i : ℝ) = (D : ℝ) * (v.1 i : ℝ) := fun v ↦ by
          simpa [intCast_apply, Pi.smul_apply, ratCast_apply, smul_eq_mul] using
            (congrFun (hwvec v) i).symm
        simp_rw [hvw, add_mul, Finset.sum_add_distrib, ← hsome]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun v _ ↦ by ring)⟩
  have hbij : Function.Bijective fromPair := by
    refine ⟨?_, fun z ↦ ⟨toPair z, ?_⟩⟩
    · rintro ⟨⟨⟨p₁, hp₁⟩, k₁⟩, hq₁⟩ ⟨⟨⟨p₂, hp₂⟩, k₂⟩, hq₂⟩ heq
      have hcone_eq :
          (p₁ + ∑ v : S, (k₁ v : ℤ) • Option.elim' (D : ℤ) (wvec v) : Option ι → ℤ) =
            p₂ + ∑ v : S, (k₂ v : ℤ) • Option.elim' (D : ℤ) (wvec v) := funext fun o ↦ by
        cases o with
        | none =>
          have hp₁0 := (height_bounds_ratOpenBox hS hD_pos
            ((finite_ratOpenBox S D).mem_toFinset.mp hp₁)).1
          have hp₂0 := (height_bounds_ratOpenBox hS hD_pos
            ((finite_ratOpenBox S D).mem_toFinset.mp hp₂)).1
          have h1 : (p₁ none : ℤ) + ∑ v : S, (k₁ v : ℤ) * (D : ℤ) = (q : ℤ) := by
            have hqZ := congrArg (Nat.cast (R := ℤ)) hq₁
            rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp₁0.le, Nat.cast_sum] at hqZ
            linarith [Finset.sum_mul (Finset.univ : Finset S) (fun v : S ↦ (k₁ v : ℤ)) (D : ℤ)]
          have h2 : (p₂ none : ℤ) + ∑ v : S, (k₂ v : ℤ) * (D : ℤ) = (q : ℤ) := by
            have hqZ := congrArg (Nat.cast (R := ℤ)) hq₂
            rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp₂0.le, Nat.cast_sum] at hqZ
            linarith [Finset.sum_mul (Finset.univ : Finset S) (fun v : S ↦ (k₂ v : ℤ)) (D : ℤ)]
          simpa [Finset.sum_apply] using h1.trans h2.symm
        | some i => simpa [fromPair] using congrFun (congrArg Subtype.val heq) i
      rcases (finite_ratOpenBox S D).mem_toFinset.mp hp₁ with ⟨a₁, ha₁, hp₁eq⟩
      rcases (finite_ratOpenBox S D).mem_toFinset.mp hp₂ with ⟨a₂, ha₂, hp₂eq⟩
      have expand : ∀ (p : Option ι → ℤ) (a : S → ℝ) (k : S → ℕ),
          intCast p = ∑ v : S, (a v * (D : ℝ)) • ratCast (simplexRatConeVec v.1) →
          intCast (p + ∑ v : S, (k v : ℤ) • Option.elim' (D : ℤ) (wvec v)) =
            ∑ v : S, ((a v + (k v : ℝ)) * (D : ℝ)) • ratCast (simplexRatConeVec v.1) :=
        fun p a k hpeq ↦ funext fun o ↦ by
          have ho := congrFun hpeq o
          simp only [intCast_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ratCast_apply] at ho ⊢
          have hvw : ∀ v : S, ((Option.elim' (D : ℤ) (wvec v) o : ℤ) : ℝ) =
              (D : ℝ) * (simplexRatConeVec v.1 o : ℝ) := fun v ↦ by
            cases o with
            | none => simp [simplexRatConeVec_none]
            | some i =>
              have hi := congrFun (hwvec v) i
              simpa [simplexRatConeVec_some, Pi.smul_apply, ratCast_apply, intCast_apply,
                smul_eq_mul] using hi.symm
          simp_rw [hvw, ho, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
      have hreal_eq := (expand p₁ a₁ k₁ hp₁eq).symm.trans
        ((congrArg intCast hcone_eq).trans (expand p₂ a₂ k₂ hp₂eq))
      have hk_eq : k₁ = k₂ := funext fun v ↦ by
        have hdiff : ∑ u : S, ((a₁ u + (k₁ u : ℝ)) * (D : ℝ) - (a₂ u + (k₂ u : ℝ)) * (D : ℝ)) •
            ratCast (simplexRatConeVec u.1) = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, hreal_eq, sub_self]
        have hcv := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hLin _ hdiff v)
        have hdiv : a₁ v + (k₁ v : ℝ) = a₂ v + (k₂ v : ℝ) := mul_right_cancel₀ hD_real.ne' hcv
        have hce : ∀ {a : ℝ} {k : ℕ}, 0 < a → a ≤ 1 → ⌈a + (k : ℝ)⌉₊ - 1 = k := by
          intro a' k' ha0 ha1
          have hc : ⌈a' + (k' : ℝ)⌉₊ = k' + 1 := Nat.ceil_eq_iff (Nat.succ_ne_zero k') |>.mpr
            ⟨by push_cast; linarith, by push_cast; linarith⟩
          omega
        rw [← hce (k := k₁ v) (ha₁ v).1 (ha₁ v).2, hdiv, hce (k := k₂ v) (ha₂ v).1 (ha₂ v).2]
      subst hk_eq; have hp_eq : p₁ = p₂ := add_right_cancel hcone_eq; subst hp_eq; rfl
    · exact Subtype.ext (funext fun i ↦ by simp [fromPair, toPair])
  let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (Equiv.cast (by rw [Fintype.card_coe]))
  let cnt : (Option ι → ℤ) → ℕ := fun p ↦
    if (p none).toNat % D = r.val ∧ (p none).toNat / D ≤ m then
      (m - (p none).toNat / D + (S.card - 1)).choose (S.card - 1) else 0
  have hfib_equiv : ∀ p : Option ι → ℤ,
      {k : Fin S.card → ℕ // (p none).toNat + D * ∑ i, k i = q} ≃ Fin (cnt p) := fun p ↦ by
    dsimp only [cnt]; split_ifs with hc
    · have hsum_eq : ∀ k : Fin S.card → ℕ,
          ((p none).toNat + D * ∑ i, k i = q) ↔ ∑ i, k i = m - (p none).toNat / D := fun k ↦ by
        have h_m : (p none).toNat / D ≤ m := hc.2
        have h_mod : (p none).toNat % D = r.val := hc.1
        have hdiv := Nat.div_add_mod (p none).toNat D
        constructor
        · intro h
          have h2 : D * ∑ i, k i = D * (m - (p none).toNat / D) := by
            rw [Nat.mul_sub_left_distrib]
            have hle1 : D * ((p none).toNat / D) ≤ D * m := Nat.mul_le_mul_left D h_m
            dsimp [q] at h; rw [Nat.mul_comm m D] at h
            zify [hle1]; zify at h hdiv; linarith
          exact Nat.eq_of_mul_eq_mul_left hD_pos h2
        · intro h
          rw [h, Nat.mul_sub_left_distrib]
          have hle1 : D * ((p none).toNat / D) ≤ D * m := Nat.mul_le_mul_left D h_m
          dsimp [q]; rw [Nat.mul_comm m D]
          zify [hle1]; zify at hdiv; linarith
      refine (Equiv.subtypeEquivRight hsum_eq).trans <|
        ({ toFun := fun ⟨k, hk⟩ ↦ ⟨k, Finset.Nat.mem_antidiagonalTuple.mpr hk⟩
           invFun := fun ⟨k, hk⟩ ↦ ⟨k, Finset.Nat.mem_antidiagonalTuple.mp hk⟩
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
          {k : Fin S.card → ℕ // ∑ i, k i = m - (p none).toNat / D} ≃
            Finset.Nat.antidiagonalTuple S.card (m - (p none).toNat / D)).trans <|
        ((Fintype.equivFin _).trans (Equiv.cast <| by
          rw [Fintype.card_coe, card_antidiagonalTuple_eq_choose S.card _ hS.card_pos]))
    · have : IsEmpty {k : Fin S.card → ℕ // (p none).toNat + D * ∑ i, k i = q} := by
        refine ⟨fun ⟨k, hk⟩ ↦ hc ⟨?_, ?_⟩⟩
        · have : ((p none).toNat + D * ∑ i, k i) % D = q % D := congrArg (· % D) hk
          rw [Nat.add_mul_mod_self_left, show q % D = r.val from by
            dsimp [q]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]] at this
          exact this
        · have hdiv := Nat.div_add_mod (p none).toNat D
          have hr_lt := r.isLt
          by_contra hgt; push Not at hgt
          have h_ge : m + 1 ≤ (p none).toNat / D := hgt
          have hmul : D * (m + 1) ≤ D * ((p none).toNat / D) := Nat.mul_le_mul_left D h_ge
          dsimp [q] at hk; rw [Nat.mul_comm m D] at hk
          rw [Nat.mul_add, Nat.mul_one] at hmul
          zify at hk hdiv hr_lt hmul
          have h0 : (0 : ℤ) ≤ (D : ℤ) * ∑ i, (k i : ℤ) :=
            mul_nonneg (Int.natCast_nonneg D) (Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _)
          have hmod0 : (0 : ℤ) ≤ ((p none).toNat : ℤ) % (D : ℤ) :=
            Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hD_pos.ne')
          linarith
      exact Equiv.equivOfIsEmpty _ _
  let hbij0 : {pk : Pfin × (S → ℕ) // (pk.1.1 none).toNat + D * ∑ v : S, pk.2 v = q} ≃
      Σ p : Pfin, {x : Fin S.card → ℕ // (p.1 none).toNat + D * ∑ i, x i = q} :=
    { toFun := fun ⟨⟨p, k⟩, hk⟩ ↦
        ⟨p, ⟨k ∘ e.symm, by have hsum := Equiv.sum_comp e.symm k; rwa [Function.comp_def, hsum]⟩⟩
      invFun := fun ⟨p, ⟨x, hx⟩⟩ ↦
        ⟨⟨p, x ∘ e⟩, by have hsum := Equiv.sum_comp e x; rwa [Function.comp_def, hsum]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ Sigma.subtype_ext rfl (by ext i; simp) }
  have := finite_openLatticeSet_of_isBounded (isBounded_rationalPolytope S) q
  rw [openEhrCount_def, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (Equiv.ofBijective fromPair hbij),
    Nat.card_congr (hbij0.trans (Equiv.sigmaCongrRight fun p ↦ hfib_equiv p.1)),
    Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_coe_sort Pfin (fun p ↦ Fintype.card (Fin (cnt p))), Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.card_fin]; dsimp only [cnt]; split_ifs <;> simp

private lemma neg_natCast_emod_toNat (q : ℕ) {D : ℕ} (hD : 0 < D) :
    (-(q : ℤ) % (D : ℤ)).toNat = (D - q % D) % D := by
  have hD_posZ : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD
  by_cases hr0 : q % D = 0
  · have hdvd : (D : ℤ) ∣ -(q : ℤ) :=
      Int.dvd_neg.mpr (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hr0))
    rw [Int.emod_eq_zero_of_dvd hdvd, hr0, Nat.sub_zero, Nat.mod_self]; rfl
  · have hdecomp :
        (-(q : ℤ)) = ((D - q % D : ℕ) : ℤ) + (-((q / D : ℕ) : ℤ) - 1) * (D : ℤ) := by
      have hqdiv := Nat.div_add_mod q D
      have hr_lt : q % D ≤ D := (Nat.mod_lt q hD).le
      zify [hr_lt] at hqdiv ⊢; linarith
    have heq : -(q : ℤ) % (D : ℤ) = ((D - q % D : ℕ) : ℤ) := by
      rw [hdecomp, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity)
        (by have := Nat.mod_lt q hD; omega)]
    have hlt : D - q % D < D := by have := Nat.mod_lt q hD; omega
    rw [heq, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]

private lemma eval_ascPochhammer_eq_prod (d : ℕ) (x : ℝ) :
    (ascPochhammer ℝ d).eval x = ∏ i ∈ Finset.range d, (x + i) := by
  induction d with
  | zero => simp [ascPochhammer_zero]
  | succ d ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Finset.prod_range_succ, ih]

private lemma preHilbertPoly_zero_eval_nat_add_choose (d m : ℕ) :
    (Polynomial.preHilbertPoly ℝ d 0).eval (m : ℝ) = ((m + d).choose d : ℝ) := by
  simpa using Polynomial.preHilbertPoly_eq_choose_add_sub ℝ d (Nat.zero_le (m + d))

private lemma preHilbertPoly_zero_eval_Ioc_neg (d : ℕ) {n : ℤ}
    (hn0 : -((d : ℤ)) ≤ n) (hn1 : n ≤ -1) :
    (Polynomial.preHilbertPoly ℝ d 0).eval (n : ℝ) = 0 := by
  rw [Polynomial.preHilbertPoly, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Nat.cast_zero, sub_zero,
    eval_ascPochhammer_eq_prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
    (Finset.mem_range.mpr (show (-n - 1).toNat < d by omega)) ?_)
  have : ((-n - 1).toNat : ℝ) = -((n : ℝ)) - 1 := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [this]; ring

private lemma preHilbertPoly_zero_eval_neg_eq_choose {d : ℕ} (z : ℤ) (hz : z ≤ -(d : ℤ) - 1) :
    (-1 : ℝ) ^ d * (Polynomial.preHilbertPoly ℝ d 0).eval (z : ℝ) =
      (((-z - 1).toNat).choose d : ℝ) := by
  have hd_ne : (d.factorial : ℝ) ≠ 0 := by positivity
  let m : ℕ := (-z).toNat
  have hm_pos : 0 < m := by omega
  have hz_eq : z = -(m : ℤ) := by omega
  have hm_sub : ((-z - 1).toNat) = m - 1 := by omega
  rw [hm_sub, hz_eq, Int.cast_neg, Int.cast_natCast, Polynomial.preHilbertPoly,
    Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one, Nat.cast_zero, sub_zero]
  have harg : -(m : ℝ) + 1 = -(((m - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hm_pos, Nat.cast_one]; ring
  rw [harg, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp [hd_ne]
  rw [← pow_mul, mul_comm d 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Explicit period-`D` constituent polynomials for a rational simplex `rationalPolytope S`
whenever `D > 0` clears all vertex denominators of `S`. -/
noncomputable def simplexEhrConstituents {ι : Type*} [Finite ι] (S : Finset (ι → ℚ))
    (D : ℕ) (r : Fin D) : ℝ[X] :=
  let d := S.card - 1
  ∑ p ∈ (finite_ratHalfOpenBox S D).toFinset,
    if (p none).toNat % D = r.val then
      (Polynomial.preHilbertPoly ℝ d 0).comp
        (Polynomial.C ((D : ℝ)⁻¹) * (Polynomial.X - Polynomial.C (((p none).toNat : ℝ))))
    else 0

/-- Definitional unfolding of `LatticePolytope.simplexEhrConstituents`. -/
theorem simplexEhrConstituents_def {ι : Type*} [Finite ι] (S : Finset (ι → ℚ))
    (D : ℕ) (r : Fin D) :
    simplexEhrConstituents S D r =
      ∑ p ∈ (finite_ratHalfOpenBox S D).toFinset,
        if (p none).toNat % D = r.val then
          (Polynomial.preHilbertPoly ℝ (S.card - 1) 0).comp
            (Polynomial.C ((D : ℝ)⁻¹) * (Polynomial.X - Polynomial.C (((p none).toNat : ℝ))))
        else 0 := by rfl

/-- Degree bound for `simplexEhrConstituents S D r`: at most `S.card - 1`. -/
theorem simplexEhrConstituents_natDegree_le {ι : Type*} [Finite ι] (S : Finset (ι → ℚ))
    (D : ℕ) (r : Fin D) :
    (simplexEhrConstituents S D r).natDegree ≤ S.card - 1 := by
  rw [simplexEhrConstituents_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_
  split_ifs
  · have hdeg1 : (Polynomial.C ((D : ℝ)⁻¹) *
        (Polynomial.X - Polynomial.C (((p none).toNat : ℝ)))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le Polynomial.natDegree_X_le ((Polynomial.natDegree_C _).le.trans (Nat.zero_le _)))
    exact Polynomial.natDegree_comp_le.trans
      (by nlinarith [Polynomial.natDegree_preHilbertPoly ℝ (S.card - 1) 0])
  · simp

private lemma eval_preHilbertPoly_shift {d : ℕ} {D : ℕ} (_hD : 0 < D) (h₀ : ℕ) (t : ℤ) :
    ((Polynomial.preHilbertPoly ℝ d 0).comp
        (Polynomial.C ((D : ℝ)⁻¹) * (Polynomial.X - Polynomial.C (h₀ : ℝ)))).eval (t : ℝ) =
      (Polynomial.preHilbertPoly ℝ d 0).eval (((t - (h₀ : ℤ)) : ℤ) / (D : ℝ)) := by
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  push_cast; ring_nf

/-- Evaluation of `simplexEhrConstituents` at any $q \in \mathbb{N}$ equals `ehrCount`. -/
theorem ehrCount_simplex_eq_eval {ι : Type*} [Finite ι] {S : Finset (ι → ℚ)}
    (hS : S.Nonempty) (hAff : AffineIndependent ℝ (fun v : S ↦ ratCast v.1))
    {D : ℕ} (hD_pos : 0 < D) (hD : ∀ v : S, ∃ w : ι → ℤ, (D : ℝ) • ratCast v.1 = intCast w)
    (q : ℕ) :
    (ehrCount (rationalPolytope S) q : ℝ) =
      (simplexEhrConstituents S D ⟨q % D, Nat.mod_lt q hD_pos⟩).eval (q : ℝ) := by
  let m : ℕ := q / D
  let r : Fin D := ⟨q % D, Nat.mod_lt q hD_pos⟩
  have hq_decomp : m * D + r.val = q := by
    dsimp [m, r]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hD_ne : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD_pos).ne'
  have hr_mod : (⟨(m * D + r.val) % D, Nat.mod_lt _ hD_pos⟩ : Fin D) = r :=
    Fin.ext (by dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt])
  rw [← hq_decomp, ehrCount_rationalSimplex_eq_sum hS hAff hD_pos hD r m, hr_mod,
    simplexEhrConstituents_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_mem := (finite_ratHalfOpenBox S D).mem_toFinset.mp hp
  have hp_bd := height_bounds_ratHalfOpenBox hS hD_pos hp_mem
  by_cases hmod : (p none).toNat % D = r.val
  · simp only [hmod, ↓reduceIte]
    rw [show ((m * D + r.val : ℕ) : ℝ) = (((m * D + r.val : ℕ) : ℤ) : ℝ) by norm_cast,
      eval_preHilbertPoly_shift hD_pos (p none).toNat]
    have hdiv_mod := Nat.div_add_mod (p none).toNat D
    rw [hmod] at hdiv_mod
    have hp_div_lt : (p none).toNat / D < S.card := by
      have hcard_pos : (p none).toNat < S.card * D := by omega
      exact Nat.div_lt_of_lt_mul (Nat.mul_comm S.card D ▸ hcard_pos)
    by_cases hmle : (p none).toNat / D ≤ m
    · simp only [hmle, and_self, ↓reduceIte]
      have harg : (((((m * D + r.val : ℕ) : ℤ) - ((p none).toNat : ℤ)) : ℤ) / (D : ℝ)) =
          ((m - (p none).toNat / D : ℕ) : ℝ) := by
        have hsub : ((m * D + r.val : ℕ) : ℤ) - ((p none).toNat : ℤ) =
            ((m - (p none).toNat / D : ℕ) : ℤ) * (D : ℤ) := by
          rw [Nat.cast_sub hmle]; push_cast; linarith
        rw [hsub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_div_cancel_right₀ _ hD_ne]
      rw [harg, preHilbertPoly_zero_eval_nat_add_choose]
    · simp only [hmle, and_false, ↓reduceIte]
      have hgt : m + 1 ≤ (p none).toNat / D := by omega
      have hdiff_neg : ((m * D + r.val : ℕ) : ℤ) - ((p none).toNat : ℤ) =
          -(((p none).toNat / D - m : ℕ) : ℤ) * (D : ℤ) := by
        rw [Nat.cast_sub (by omega : m ≤ (p none).toNat / D)]; push_cast; linarith
      have harg : (((((m * D + r.val : ℕ) : ℤ) - ((p none).toNat : ℤ)) : ℤ) / (D : ℝ)) =
          -(((p none).toNat / D - m : ℕ) : ℝ) := by
        rw [hdiff_neg, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
          mul_div_cancel_right₀ _ hD_ne]
      have hsub1 : 1 ≤ (p none).toNat / D - m := Nat.sub_pos_of_lt (not_le.mp hmle)
      have hsub2 : (p none).toNat / D - m ≤ S.card - 1 :=
        (Nat.sub_le _ _).trans (Nat.le_sub_one_of_lt hp_div_lt)
      rw [harg, ← Int.cast_natCast ((p none).toNat / D - m), ← Int.cast_neg]
      symm
      exact preHilbertPoly_zero_eval_Ioc_neg (S.card - 1) (by omega) (by omega)
  · simp only [hmod, false_and, ↓reduceIte, Polynomial.eval_zero]

/-- **Rational Simplex Ehrhart Theorem**: `ehrCount` of `rationalPolytope S` is a
quasi-polynomial of period `D` whenever `D > 0` clears all vertices of `S`. -/
theorem isQuasiPolynomialOfPeriod_ehrCount_simplex {ι : Type*} [Finite ι] {S : Finset (ι → ℚ)}
    (hS : S.Nonempty) (hAff : AffineIndependent ℝ (fun v : S ↦ ratCast v.1))
    {D : ℕ} (hD_pos : 0 < D) (hD : ∀ v : S, ∃ w : ι → ℤ, (D : ℝ) • ratCast v.1 = intCast w) :
    IsQuasiPolynomialOfPeriod ℝ D (fun q ↦ (ehrCount (rationalPolytope S) q : ℝ)) :=
  ⟨hD_pos, simplexEhrConstituents S D, ehrCount_simplex_eq_eval hS hAff hD_pos hD⟩

/-- **Simplicial Rational Ehrhart–Macdonald Reciprocity**: for a nonempty rational simplex
`rationalPolytope S` and denominator `D > 0` clearing its vertices, negative integer evaluations
of `simplexEhrConstituents S D` recover `openEhrCount`:
$(-1)^{\dim(S)} \mathrm{ehr}^{\mathrm{qp}}_S(-q) = \mathrm{openEhr}_S(q)$ for all $q > 0$. -/
theorem ehrhart_macdonald_simplex {ι : Type*} [Finite ι] {S : Finset (ι → ℚ)}
    (hS : S.Nonempty) (hAff : AffineIndependent ℝ (fun v : S ↦ ratCast v.1))
    {D : ℕ} (hD_pos : 0 < D) (hD : ∀ v : S, ∃ w : ι → ℤ, (D : ℝ) • ratCast v.1 = intCast w)
    {q : ℕ} (hq : 0 < q) :
    (-1 : ℝ) ^ (S.card - 1) * quasiPolyEval hD_pos (simplexEhrConstituents S D) (-(q : ℤ)) =
      (openEhrCount (rationalPolytope S) q : ℝ) := by
  let d : ℕ := S.card - 1
  let m : ℕ := q / D
  let r : Fin D := ⟨q % D, Nat.mod_lt q hD_pos⟩
  have hq_decomp : m * D + r.val = q := by dsimp [m, r]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hD_ne : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD_pos).ne'
  rw [← hq_decomp, openEhrCount_rationalSimplex_eq_sum hS hAff hD_pos hD r m (hq_decomp ▸ hq)]
  let eBox := ratOpenBoxEquiv hD
  have hsum_box :
      ∑ p ∈ (finite_ratOpenBox S D).toFinset,
        (if (p none).toNat % D = r.val ∧ (p none).toNat / D ≤ m then
          ((m - (p none).toNat / D + d).choose d : ℝ) else 0) =
      ∑ p ∈ (finite_ratHalfOpenBox S D).toFinset,
        if (S.card * D - (p none).toNat) % D = r.val ∧
            (S.card * D - (p none).toNat) / D ≤ m then
          ((m - (S.card * D - (p none).toNat) / D + d).choose d : ℝ) else 0 := by
    symm
    refine Finset.sum_bij
      (fun p hp ↦ (eBox ⟨p, (finite_ratHalfOpenBox S D).mem_toFinset.mp hp⟩).1)
      (fun p hp ↦ (finite_ratOpenBox S D).mem_toFinset.mpr
        (eBox ⟨p, (finite_ratHalfOpenBox S D).mem_toFinset.mp hp⟩).2)
      (fun p₁ hp₁ p₂ hp₂ h ↦ congrArg Subtype.val (eBox.injective (Subtype.ext h)))
      (fun y hy ↦
        let x := eBox.symm ⟨y, (finite_ratOpenBox S D).mem_toFinset.mp hy⟩
        ⟨x.1, (finite_ratHalfOpenBox S D).mem_toFinset.mpr x.2,
          congrArg Subtype.val (eBox.apply_symm_apply _)⟩)
      (fun p hp ↦ ?_)
    have hp_mem := (finite_ratHalfOpenBox S D).mem_toFinset.mp hp
    have hp_bd := height_bounds_ratHalfOpenBox hS hD_pos hp_mem
    have hnone_val : ((eBox ⟨p, hp_mem⟩).1 none).toNat = S.card * D - (p none).toNat := by
      have he0 := (height_bounds_ratOpenBox hS hD_pos (eBox ⟨p, hp_mem⟩).2).1
      have h_eq := ratOpenBoxEquiv_apply_none hD ⟨p, hp_mem⟩
      have hp_nat : ((p none).toNat : ℤ) = p none := Int.toNat_of_nonneg hp_bd.1
      have he_nat : (((eBox ⟨p, hp_mem⟩).1 none).toNat : ℤ) = (eBox ⟨p, hp_mem⟩).1 none :=
        Int.toNat_of_nonneg he0.le
      have hle : (p none).toNat ≤ S.card * D := by omega
      zify [hle]; linarith
    rw [hnone_val]
  have hmod_val : (intModFin (-((m * D + r.val : ℕ) : ℤ)) hD_pos).val = (D - r.val) % D := by
    rw [intModFin_val, hq_decomp]
    exact (neg_natCast_emod_toNat q hD_pos).trans (by dsimp [r])
  rw [hsum_box, quasiPolyEval_def, simplexEhrConstituents_def, Polynomial.eval_finsetSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_mem := (finite_ratHalfOpenBox S D).mem_toFinset.mp hp
  have hp_bd := height_bounds_ratHalfOpenBox hS hD_pos hp_mem
  have h_dual_mod : ((S.card * D - (p none).toNat) % D = r.val) ↔
      ((p none).toNat % D = (D - r.val) % D) := by
    have hdiv_p := Nat.div_add_mod (p none).toNat D
    have hr_lt := r.isLt
    by_cases hp0 : (p none).toNat % D = 0
    · have hmul_p : (p none).toNat = ((p none).toNat / D) * D := by
        rw [Nat.mul_comm]; omega
      have hsub_mul : (S.card * D - (p none).toNat) % D = 0 := by
        rw [hmul_p, ← Nat.sub_mul, Nat.mul_mod_left]
      rw [hsub_mul, hp0]
      constructor
      · intro hr0; rw [← hr0, Nat.sub_zero, Nat.mod_self]
      · intro h0; by_contra hrne
        have hlt2 : D - r.val < D := by omega
        rw [Nat.mod_eq_of_lt hlt2] at h0; omega
    · have hp_div_lt : (p none).toNat / D < S.card :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hp_mod_lt := Nat.mod_lt (p none).toNat hD_pos
      have hsub_eq : S.card * D - (p none).toNat =
          (S.card - 1 - (p none).toNat / D) * D + (D - (p none).toNat % D) := by
        zify [show (p none).toNat ≤ S.card * D by omega,
          show (p none).toNat / D ≤ S.card - 1 by omega,
          show (p none).toNat % D ≤ D by omega, hS.card_pos]
        have : ((p none).toNat : ℤ) =
            D * ((p none).toNat / D : ℕ) + ((p none).toNat % D : ℕ) := by
          exact_mod_cast hdiv_p.symm
        ring_nf; linarith
      rw [hsub_eq, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (show D - (p none).toNat % D < D by omega)]
      constructor
      · intro h
        have hr_eq : r.val = D - (p none).toNat % D := h.symm
        rw [hr_eq, show D - (D - (p none).toNat % D) = (p none).toNat % D by omega,
          Nat.mod_eq_of_lt hp_mod_lt]
      · intro h
        have : (D - r.val) % D = (p none).toNat % D := h.symm
        by_cases hr0 : r.val = 0
        · rw [hr0, Nat.sub_zero, Nat.mod_self] at this; exact False.elim (hp0 this.symm)
        · rw [Nat.mod_eq_of_lt (show D - r.val < D by omega)] at this; omega
  rw [hmod_val]
  by_cases hr_dual : (S.card * D - (p none).toNat) % D = r.val
  · have hmod_p : (p none).toNat % D = (D - r.val) % D := h_dual_mod.mp hr_dual
    by_cases hmle : (S.card * D - (p none).toNat) / D ≤ m
    · simp only [hmod_p, hr_dual, hmle, and_self, ↓reduceIte]
      rw [eval_preHilbertPoly_shift hD_pos (p none).toNat (-((m * D + r.val : ℕ) : ℤ))]
      have hdiv_dual := Nat.div_add_mod (S.card * D - (p none).toNat) D
      rw [hr_dual] at hdiv_dual
      have hsum_div : ((p none).toNat : ℤ) + (r.val : ℤ) =
          ((S.card : ℤ) - (((S.card * D - (p none).toNat) / D : ℕ) : ℤ)) * (D : ℤ) := by
        zify [show (p none).toNat ≤ S.card * D by omega] at hdiv_dual ⊢; linarith
      have hsubZ : (-((m * D + r.val : ℕ) : ℤ) - ((p none).toNat : ℤ) : ℤ) =
          -((m - (S.card * D - (p none).toNat) / D + S.card : ℕ) : ℤ) * (D : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hmle]; linarith
      have hneg_div :
          (((-((m * D + r.val : ℕ) : ℤ) : ℤ) - ((p none).toNat : ℤ)) : ℤ) / (D : ℝ) =
            -((m - (S.card * D - (p none).toNat) / D + S.card : ℕ) : ℝ) := by
        have : ((((-((m * D + r.val : ℕ) : ℤ) : ℤ) - ((p none).toNat : ℤ)) : ℤ) : ℝ) / (D : ℝ) =
            (-((m - (S.card * D - (p none).toNat) / D + S.card : ℕ) : ℝ)) * (D : ℝ) / (D : ℝ) := by
          exact_mod_cast congrArg (fun x : ℤ ↦ (x : ℝ) / (D : ℝ)) hsubZ
        rw [this, mul_div_cancel_right₀ _ hD_ne]
      have hle_z : (-(((m - (S.card * D - (p none).toNat) / D + S.card : ℕ) : ℤ)) : ℤ) ≤
          -(d : ℤ) - 1 := by
        dsimp [d]; have := hS.card_pos; omega
      rw [hneg_div, ← Int.cast_natCast (m - (S.card * D - (p none).toNat) / D + S.card),
        ← Int.cast_neg, preHilbertPoly_zero_eval_neg_eq_choose _ hle_z]
      congr 2; dsimp [d]; have := hS.card_pos; omega
    · simp only [hmod_p, hr_dual, hmle, and_false, ↓reduceIte]
      rw [eval_preHilbertPoly_shift hD_pos (p none).toNat (-((m * D + r.val : ℕ) : ℤ))]
      have hgt : m + 1 ≤ (S.card * D - (p none).toNat) / D := not_le.mp hmle
      have hdiv_dual := Nat.div_add_mod (S.card * D - (p none).toNat) D
      rw [hr_dual] at hdiv_dual
      have hdiv_le : (S.card * D - (p none).toNat) / D ≤ S.card :=
        Nat.div_le_of_le_mul (Nat.mul_comm S.card D ▸ Nat.sub_le (S.card * D) _)
      have hneg_div :
          (((-((m * D + r.val : ℕ) : ℤ) : ℤ) - ((p none).toNat : ℤ)) : ℤ) / (D : ℝ) =
            -((S.card - ((S.card * D - (p none).toNat) / D - m) : ℕ) : ℝ) := by
        have hdiv_lt : (S.card * D - (p none).toNat) / D - m ≤ S.card :=
          (Nat.sub_le _ m).trans hdiv_le
        have hsubZ : (-((m * D + r.val : ℕ) : ℤ) - ((p none).toNat : ℤ) : ℤ) =
            -((S.card - ((S.card * D - (p none).toNat) / D - m) : ℕ) : ℤ) * (D : ℤ) := by
          rw [Nat.cast_sub hdiv_lt,
            Nat.cast_sub (Nat.le_of_succ_le hgt)]
          zify [show (p none).toNat ≤ S.card * D by omega] at hdiv_dual ⊢; linarith
        have : ((((-((m * D + r.val : ℕ) : ℤ) : ℤ) - ((p none).toNat : ℤ)) : ℤ) : ℝ) / (D : ℝ) =
            (-((S.card - ((S.card * D - (p none).toNat) / D - m) : ℕ) : ℝ)) * (D : ℝ) /
              (D : ℝ) := by
          exact_mod_cast congrArg (fun x : ℤ ↦ (x : ℝ) / (D : ℝ)) hsubZ
        rw [this, mul_div_cancel_right₀ _ hD_ne]
      have hsub_ge1 : 1 ≤ (S.card * D - (p none).toNat) / D - m :=
        Nat.sub_pos_of_lt (not_le.mp hmle)
      have : 1 ≤ S.card - ((S.card * D - (p none).toNat) / D - m) ∧
          S.card - ((S.card * D - (p none).toNat) / D - m) ≤ d := by
        have hge1 : 1 ≤ S.card - ((S.card * D - (p none).toNat) / D - m) := by
          by_cases hp0 : (p none).toNat = 0
          · rw [hp0, Nat.sub_zero, Nat.mul_div_left _ hD_pos]
            have hr0 : r.val = 0 := hr_dual ▸ (by rw [hp0, Nat.sub_zero, Nat.mul_mod_left])
            have hq_pos : 0 < m * D + r.val := hq_decomp ▸ hq
            rw [hr0, add_zero] at hq_pos
            have hm_pos : 0 < m := Nat.pos_of_mul_pos_right hq_pos
            exact Nat.sub_pos_of_lt (Nat.sub_lt hS.card_pos hm_pos)
          · have hpos : 0 < (p none).toNat := Nat.pos_of_ne_zero hp0
            have hlt_sub : S.card * D - (p none).toNat < D * S.card := by
              rw [Nat.mul_comm S.card D]
              exact Nat.sub_lt (Nat.mul_pos hD_pos hS.card_pos) hpos
            have hlt : (S.card * D - (p none).toNat) / D < S.card :=
              Nat.div_lt_of_lt_mul hlt_sub
            exact Nat.sub_pos_of_lt ((Nat.sub_le _ m).trans_lt hlt)
        exact ⟨hge1, Nat.sub_le_sub_left hsub_ge1 S.card⟩
      rw [hneg_div, ← Int.cast_natCast (S.card - ((S.card * D - (p none).toNat) / D - m)),
        ← Int.cast_neg, preHilbertPoly_zero_eval_Ioc_neg d (by omega) (by omega), mul_zero]
  · have hn1 : ¬ ((p none).toNat % D = (D - r.val) % D) := mt h_dual_mod.mpr hr_dual
    simp only [hn1, hr_dual, false_and, ↓reduceIte, Polynomial.eval_zero, mul_zero]

/-- If `rationalPolytope S` is a rational simplex and `D > 0` clears its vertices,
`openEhrCount (rationalPolytope S)` is eventually a quasi-polynomial of period `D` (for all
$q \ge 1$). -/
theorem isQuasiPolynomialOfPeriod_openEhrCount_simplex {ι : Type*} [Finite ι]
    {S : Finset (ι → ℚ)} (hS : S.Nonempty)
    (hAff : AffineIndependent ℝ (fun v : S ↦ ratCast v.1)) {D : ℕ} (hD_pos : 0 < D)
    (hD : ∀ v : S, ∃ w : ι → ℤ, (D : ℝ) • ratCast v.1 = intCast w) :
    EventuallyIsQuasiPolynomialOfPeriod ℝ D
      (fun q ↦ (openEhrCount (rationalPolytope S) q : ℝ)) := by
  let Q : Fin D → ℝ[X] := fun r ↦
    (-1 : ℝ) ^ (S.card - 1) •
      (simplexEhrConstituents S D ⟨(D - r.val) % D, Nat.mod_lt _ hD_pos⟩).comp (-Polynomial.X)
  refine ⟨hD_pos, 1, Q, fun q hq ↦ ?_⟩
  have hrec := ehrhart_macdonald_simplex hS hAff hD_pos hD hq
  dsimp only
  rw [← hrec, quasiPolyEval_def]
  have hmod : intModFin (-(q : ℤ)) hD_pos = ⟨(D - q % D) % D, Nat.mod_lt _ hD_pos⟩ := by
    rw [Fin.ext_iff, intModFin_val]
    exact neg_natCast_emod_toNat q hD_pos
  rw [hmod]
  simp only [Q, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Int.cast_neg,
    Int.cast_natCast]

end RationalSimplex

end LatticePolytope
