module

public import PaperLib.RingTheory.Noetherian.Equivariant
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

import PaperLib.RingTheory.Groebner.MinimalBasis
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.RingTheory.Nullstellensatz

/-!
# Shape Position and the Shape Lemma for Zero-Dimensional Radical Ideals

An ideal `I` of `K[X_0, X_1, ..., X_m]` is in *shape position* if its reduced Gröbner basis with
respect to the ascending lexicographic (colexicographic) monomial order
`PaperLib.MonomialOrder.colex` (where `X_0 ≺ X_1 ≺ ⋯ ≺ X_m`) has the triangular
univariate-parametrized form `{w(X_0), X_1 - u_0(X_0), ..., X_m - u_{m-1}(X_0)}` with `w` monic
and `deg(u_j) < deg(w)`. In this position, the `L`-valued zero locus of `I` in any field extension
`L/K` is parametrized bijectively by the roots of `w` via `t ↦ (t, u_0(t), ..., u_{m-1}(t))`.

The classical *Shape Lemma* (Gianni–Mora, 1989; Becker–Weispfenning, 1993) asserts that over a
perfect field `K`, every nonempty zero-dimensional radical ideal `I ⊆ K[X_0, ..., X_m]` whose
geometric zeros in an algebraically closed extension `L/K` have pairwise distinct `X_0`-coordinates
admits a unique shape basis `(w, u)`, and `deg(w)` equals the cardinality of the zero locus.

## Main declarations

- `MonomialOrder.IsShapeBasis`, `MonomialOrder.isShapeBasis_def`, `MonomialOrder.isShapeBasis_iff`:
  definition and unfolding API for shape position with respect to `PaperLib.MonomialOrder.colex`.
- `MonomialOrder.IsShapeBasis.monic`, `MonomialOrder.IsShapeBasis.degree_lt`,
  `MonomialOrder.IsShapeBasis.isReducedGroebnerBasis`, `MonomialOrder.IsShapeBasis.isGroebnerBasis`,
  `MonomialOrder.IsShapeBasis.ideal_eq_span`, `MonomialOrder.IsShapeBasis.zeroLocus_eq`,
  `MonomialOrder.IsShapeBasis.zeroLocus_finite`, `MonomialOrder.IsShapeBasis.injOn_zeroLocus`,
  `MonomialOrder.IsShapeBasis.squarefree`,
  `MonomialOrder.IsShapeBasis.natDegree_eq_ncard_zeroLocus`,
  `MonomialOrder.IsShapeBasis.eq_of_isShapeBasis`: structural invariants, zero-locus recovery,
  degree-cardinality formula, and uniqueness of shape bases.
- `MonomialOrder.exists_isShapeBasis_of_isRadical`,
  `MonomialOrder.exists_isShapeBasis_of_isRadical_of_ne_top`,
  `MonomialOrder.exists_isShapeBasis_of_isRadical_algebraicClosure`,
  `MonomialOrder.exists_isShapeBasis_of_isRadical_real`,
  `MonomialOrder.exists_isShapeBasis_of_isRadical_rat`: the Shape Lemma over a general perfect
  field `K` and specializations to algebraically closed fields, `ℝ`, and `ℚ`.
- `MonomialOrder.isShapeBasis_witness_quadratic_line`,
  `MonomialOrder.not_exists_isShapeBasis_witness_four_points`,
  `MonomialOrder.not_exists_isShapeBasis_witness_nonradical`: non-vacuity and hypothesis-sharpness
  witnesses over `ℚ`.
-/

public section

open scoped MonomialOrder

namespace MonomialOrder

open MvPolynomial

/-! ### 1. Shape position and reduced colexicographic Gröbner bases -/

section ShapeBasisDef

variable {m : ℕ} {K : Type*} [Field K]

/-- A monic univariate polynomial `w : Polynomial K` and a tuple `u : Fin m → Polynomial K` form a
*shape basis* for an ideal `I : Ideal (MvPolynomial (Fin (m + 1)) K)` if `deg(u j) < deg(w)` for all
`j : Fin m` and `{w(X_0), X_1 - u_0(X_0), ..., X_m - u_{m-1}(X_0)}` is the reduced Gröbner basis
of `I` with respect to `PaperLib.MonomialOrder.colex` (`X_0 ≺ X_1 ≺ ⋯ ≺ X_m`). -/
def IsShapeBasis (w : Polynomial K) (u : Fin m → Polynomial K)
    (I : Ideal (MvPolynomial (Fin (m + 1)) K)) : Prop :=
  w.Monic ∧ (∀ j, (u j).degree < w.degree) ∧
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).IsReducedGroebnerBasis
      (insert (Polynomial.aeval (X 0) w)
        (Set.range fun j : Fin m ↦ X (Fin.succ j) - Polynomial.aeval (X 0) (u j))) I

/-- Unfolding lemma for `MonomialOrder.IsShapeBasis`. -/
theorem isShapeBasis_def (w : Polynomial K) (u : Fin m → Polynomial K)
    (I : Ideal (MvPolynomial (Fin (m + 1)) K)) :
    IsShapeBasis w u I ↔ w.Monic ∧ (∀ j, (u j).degree < w.degree) ∧
      (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).IsReducedGroebnerBasis
        (insert (Polynomial.aeval (X 0) w)
          (Set.range fun j : Fin m ↦ X (Fin.succ j) - Polynomial.aeval (X 0) (u j))) I :=
  Iff.rfl

/-- Unfolding characterization of `MonomialOrder.IsShapeBasis`. -/
theorem isShapeBasis_iff (w : Polynomial K) (u : Fin m → Polynomial K)
    (I : Ideal (MvPolynomial (Fin (m + 1)) K)) :
    IsShapeBasis w u I ↔ w.Monic ∧ (∀ j, (u j).degree < w.degree) ∧
      (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).IsReducedGroebnerBasis
        (insert (Polynomial.aeval (X 0) w)
          (Set.range fun j : Fin m ↦ X (Fin.succ j) - Polynomial.aeval (X 0) (u j))) I :=
  Iff.rfl

variable {w : Polynomial K} {u : Fin m → Polynomial K} {I : Ideal (MvPolynomial (Fin (m + 1)) K)}

/-- The univariate polynomial `w` in a shape basis is monic. -/
theorem IsShapeBasis.monic (h : IsShapeBasis w u I) : w.Monic := h.1

/-- Each parametrizing polynomial `u j` in a shape basis has degree strictly below `w.degree`. -/
theorem IsShapeBasis.degree_lt (h : IsShapeBasis w u I) (j : Fin m) :
    (u j).degree < w.degree :=
  h.2.1 j

/-- The shape-basis generators form a reduced Gröbner basis of `I` for
`PaperLib.MonomialOrder.colex`. -/
theorem IsShapeBasis.isReducedGroebnerBasis (h : IsShapeBasis w u I) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).IsReducedGroebnerBasis
      (insert (Polynomial.aeval (X 0) w)
        (Set.range fun j : Fin m ↦ X (Fin.succ j) - Polynomial.aeval (X 0) (u j))) I :=
  h.2.2

/-- The shape-basis generators form a Gröbner basis of `I` for `PaperLib.MonomialOrder.colex`. -/
theorem IsShapeBasis.isGroebnerBasis (h : IsShapeBasis w u I) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).IsGroebnerBasis
      (insert (Polynomial.aeval (X 0) w)
        (Set.range fun j : Fin m ↦ X (Fin.succ j) - Polynomial.aeval (X 0) (u j))) I :=
  h.isReducedGroebnerBasis.isGroebnerBasis

/-- An ideal in shape position is generated by `w(X_0)` and `X_{j+1} - u_j(X_0)`. -/
theorem IsShapeBasis.ideal_eq_span (h : IsShapeBasis w u I) :
    I = Ideal.span (insert (Polynomial.aeval (X 0) w)
      (Set.range fun j : Fin m ↦ X (Fin.succ j) - Polynomial.aeval (X 0) (u j))) :=
  h.isGroebnerBasis.ideal_eq_span

end ShapeBasisDef

/-! ### 2. Leading monomials of shape-basis generators under `colex` -/

section LeadingMonomials

private theorem aeval_aeval_X_eq {σ K L : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
    (x : σ → L) (i : σ) (p : Polynomial K) :
    MvPolynomial.aeval x (Polynomial.aeval (X i : MvPolynomial σ K) p) =
      Polynomial.aeval (x i) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a => simp

private theorem aeval_X_zero_eq_sum {m : ℕ} {R : Type*} [CommSemiring R] (p : Polynomial R) :
    Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R) p =
      ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 k) (p.coeff k) := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
    C_mul_X_pow_eq_monomial]

private theorem coeff_aeval_X_zero {m : ℕ} {R : Type*} [CommSemiring R] (p : Polynomial R)
    (α : Fin (m + 1) →₀ ℕ) :
    (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R) p).coeff α =
      if α = Finsupp.single 0 (α 0) then p.coeff (α 0) else 0 := by
  classical
  rw [aeval_X_zero_eq_sum, coeff_sum]
  simp_rw [coeff_monomial]
  split_ifs with hα
  · rw [hα]
    simp only [Finsupp.single_eq_same]
    have hsing : ∀ x : ℕ, (Finsupp.single (0 : Fin (m + 1)) x = Finsupp.single 0 (α 0)) ↔
        x = α 0 := fun x ↦ (Finsupp.single_injective 0).eq_iff
    simp_rw [hsing, Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · exact (Polynomial.notMem_support_iff.1 hk).symm
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with hb
    · exfalso
      apply hα
      subst hb
      simp
    · rfl

private theorem mem_support_aeval_X_zero {m : ℕ} {R : Type*} [CommSemiring R] (p : Polynomial R)
    (α : Fin (m + 1) →₀ ℕ) :
    α ∈ (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R) p).support ↔
      ∃ k ∈ p.support, α = Finsupp.single 0 k := by
  classical
  rw [mem_support_iff, coeff_aeval_X_zero]
  split_ifs with hα
  · simp only [ne_eq, ← Polynomial.mem_support_iff]
    refine ⟨fun hk ↦ ⟨α 0, hk, hα⟩, ?_⟩
    rintro ⟨k, hk, hEq⟩
    have h0 : α 0 = k := by simpa using congrArg (fun d : Fin (m + 1) →₀ ℕ ↦ d 0) hEq
    rwa [h0]
  · simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro k _ hEq
    apply hα
    subst hEq; simp

private theorem colex_degree_aeval_X_zero {m : ℕ} {R : Type*} [CommSemiring R] (p : Polynomial R) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).degree
        (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R) p) =
      Finsupp.single 0 p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  apply (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).toSyn.injective
  refine le_antisymm ((PaperLib.MonomialOrder.colex.degree_le_iff).2 fun α hα ↦ ?_)
    (PaperLib.MonomialOrder.colex.le_degree ?_)
  · obtain ⟨k, hk, rfl⟩ := (mem_support_aeval_X_zero p α).1 hα
    exact PaperLib.MonomialOrder.colex.toSyn_monotone
      (Finsupp.single_mono (Polynomial.le_natDegree_of_mem_supp k hk))
  · exact (mem_support_aeval_X_zero p _).2
      ⟨p.natDegree, Polynomial.natDegree_mem_support_of_ne_zero hp, rfl⟩

private theorem colex_leadingCoeff_aeval_X_zero {m : ℕ} {R : Type*} [CommSemiring R]
    (p : Polynomial R) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).leadingCoeff
        (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R) p) =
      p.leadingCoeff := by
  rw [leadingCoeff, colex_degree_aeval_X_zero, coeff_aeval_X_zero]
  simp only [Finsupp.single_eq_same, ite_true]
  rfl

private theorem colex_lt_single_succ_of_mem_support_aeval_X_zero {m : ℕ} {R : Type*}
    [CommSemiring R] (u : Polynomial R) (j : Fin m) {α : Fin (m + 1) →₀ ℕ}
    (hα : α ∈ (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R) u).support) :
    α ≺[PaperLib.MonomialOrder.colex] Finsupp.single (Fin.succ j) 1 := by
  obtain ⟨k, _, rfl⟩ := (mem_support_aeval_X_zero u α).1 hα
  rw [PaperLib.MonomialOrder.colex_lt_iff]
  refine ⟨Fin.succ j, fun y hy ↦ ?_, ?_⟩
  · have h0y : (0 : Fin (m + 1)) ≠ y := (Fin.zero_le _ |>.trans_lt hy).ne
    simp [h0y, hy.ne']
  · rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), Finsupp.single_eq_same]
    exact Nat.zero_lt_one

private theorem colex_degree_X_succ_sub_aeval {m : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (u : Polynomial R) (j : Fin m) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).degree
        (X (Fin.succ j) - Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) u) =
      Finsupp.single (Fin.succ j) 1 := by
  set g : MvPolynomial (Fin (m + 1)) R :=
    X (Fin.succ j) - Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) u
  have hnot : Finsupp.single (Fin.succ j) 1 ∉
      (Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) u).support := fun hmem ↦
    lt_irrefl _ (colex_lt_single_succ_of_mem_support_aeval_X_zero u j hmem)
  have hcoeff : g.coeff (Finsupp.single (Fin.succ j) 1) = 1 := by
    simp [g, coeff_X, notMem_support_iff.1 hnot]
  have hmem : Finsupp.single (Fin.succ j) 1 ∈ g.support :=
    mem_support_iff.2 (by rw [hcoeff]; exact one_ne_zero)
  apply (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).toSyn.injective
  refine le_antisymm ((PaperLib.MonomialOrder.colex.degree_le_iff).2 fun α hα ↦ ?_)
    (PaperLib.MonomialOrder.colex.le_degree hmem)
  have hsub := Finset.mem_union.1
    (MvPolynomial.support_sub (Fin (m + 1)) (X (Fin.succ j))
      (Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) u) hα)
  rcases hsub with hX | hu
  · rw [support_X, Finset.mem_singleton] at hX
    subst hX; exact le_rfl
  · exact (colex_lt_single_succ_of_mem_support_aeval_X_zero u j hu).le

private theorem colex_leadingCoeff_X_succ_sub_aeval {m : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (u : Polynomial R) (j : Fin m) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).leadingCoeff
      (X (Fin.succ j) - Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) u) = 1 := by
  rw [leadingCoeff, colex_degree_X_succ_sub_aeval]
  have hnot : Finsupp.single (Fin.succ j) 1 ∉
      (Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) u).support := fun hmem ↦
    lt_irrefl _ (colex_lt_single_succ_of_mem_support_aeval_X_zero u j hmem)
  simp [coeff_X, notMem_support_iff.1 hnot]

private theorem isShapeBasis_of_ideal_eq_span {m : ℕ} {K : Type*} [Field K]
    {w : Polynomial K} {u : Fin m → Polynomial K} {I : Ideal (MvPolynomial (Fin (m + 1)) K)}
    (hw : w.Monic) (hwpos : 1 ≤ w.natDegree) (hu : ∀ j, (u j).degree < w.degree)
    (hspan : I = Ideal.span (insert (Polynomial.aeval (X 0) w)
      (Set.range fun j : Fin m ↦ X (Fin.succ j) - Polynomial.aeval (X 0) (u j)))) :
    IsShapeBasis w u I := by
  set gw : MvPolynomial (Fin (m + 1)) K := Polynomial.aeval (X 0) w
  set gu : Fin m → MvPolynomial (Fin (m + 1)) K :=
    fun j ↦ X (Fin.succ j) - Polynomial.aeval (X 0) (u j)
  set G : Set (MvPolynomial (Fin (m + 1)) K) := insert gw (Set.range gu)
  have hlc_w : (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).leadingCoeff gw =
    1 := by
    rw [colex_leadingCoeff_aeval_X_zero, hw.leadingCoeff]
  have hlc_u (j : Fin m) :
      (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).leadingCoeff (gu j) = 1 :=
    colex_leadingCoeff_X_succ_sub_aeval (u j) j
  have hne_w : gw ≠ 0 := fun h0 ↦ by simp [h0] at hlc_w
  have hne_u (j : Fin m) : gu j ≠ 0 := fun h0 ↦ by
    have h1 := hlc_u j
    rw [h0, leadingCoeff_zero] at h1
    exact zero_ne_one h1
  have hdeg_w :
      (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).degree gw =
        Finsupp.single 0 w.natDegree :=
    colex_degree_aeval_X_zero w
  have hdeg_u (j : Fin m) :
      (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).degree (gu j) =
        Finsupp.single (Fin.succ j) 1 :=
    colex_degree_X_succ_sub_aeval (u j) j
  have hmonic : ∀ g ∈ G, g ≠ 0 ∧
      (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).leadingCoeff g = 1 := by
    rintro g (rfl | ⟨j, rfl⟩)
    · exact ⟨hne_w, hlc_w⟩
    · exact ⟨hne_u j, hlc_u j⟩
  have hdisj_single {a b : Fin (m + 1)} {k l : ℕ} (hab : a ≠ b) :
      Disjoint (Finsupp.single a k).support (Finsupp.single b l).support :=
    Finset.disjoint_left.2 fun x hx₁ hx₂ ↦
      hab ((Finset.mem_singleton.1 (Finsupp.support_single_subset hx₁)).symm.trans
        (Finset.mem_singleton.1 (Finsupp.support_single_subset hx₂)))
  have hgb : (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).IsGroebnerBasis G I := by
    rw [hspan]
    refine isGroebnerBasis_span_of_pairwise_disjoint_support
      (fun g hg _ ↦ (hmonic g hg).2 ▸ isUnit_one) ?_
    rintro g₁ (rfl | ⟨j₁, rfl⟩) g₂ (rfl | ⟨j₂, rfl⟩) hne
    · exact absurd rfl hne
    · rw [hdeg_w, hdeg_u]
      exact hdisj_single (Fin.succ_ne_zero j₂).symm
    · rw [hdeg_u, hdeg_w]
      exact hdisj_single (Fin.succ_ne_zero j₁)
    · rw [hdeg_u, hdeg_u]
      exact hdisj_single (Fin.succ_inj.ne.2 fun h ↦ hne (congrArg gu h))
  refine ⟨hw, hu, hgb, fun g hg ↦ (hmonic g hg).1, fun g hg ↦ (hmonic g hg).2, ?_⟩
  intro g hg c hc h hh hne
  rcases hg with rfl | ⟨j, rfl⟩
  · obtain ⟨k, _, rfl⟩ := (mem_support_aeval_X_zero w c).1 hc
    rcases hh with rfl | ⟨l, rfl⟩
    · exact absurd rfl hne
    · intro hle
      have h1 := hle (Fin.succ l)
      rw [hdeg_u, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Fin.succ_ne_zero l)] at h1
      omega
  · rcases hh with rfl | ⟨l, rfl⟩
    · intro hle
      have h0 := hle 0
      rw [hdeg_w, Finsupp.single_eq_same] at h0
      rcases Finset.mem_union.1
          (MvPolynomial.support_sub (Fin (m + 1)) (X (Fin.succ j))
            (Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) K) (u j)) hc) with hX | hu_supp
      · rw [support_X, Finset.mem_singleton] at hX
        subst hX
        rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j).symm] at h0
        omega
      · obtain ⟨k, hk, rfl⟩ := (mem_support_aeval_X_zero (u j) c).1 hu_supp
        rw [Finsupp.single_eq_same] at h0
        have hk_lt : k < w.natDegree := by
          have huj : u j ≠ 0 := fun h0 ↦ by simp [h0] at hk
          have hdeg_lt := hu j
          rw [Polynomial.degree_eq_natDegree hw.ne_zero,
            Polynomial.degree_eq_natDegree huj] at hdeg_lt
          exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk)
            (WithBot.coe_lt_coe.1 hdeg_lt)
        omega
    · have hjl : j ≠ l := fun h ↦ hne (congrArg gu h.symm)
      intro hle
      have hl := hle (Fin.succ l)
      rw [hdeg_u, Finsupp.single_eq_same] at hl
      rcases Finset.mem_union.1
          (MvPolynomial.support_sub (Fin (m + 1)) (X (Fin.succ j))
            (Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) K) (u j)) hc) with hX | hu_supp
      · rw [support_X, Finset.mem_singleton] at hX
        subst hX
        rw [Finsupp.single_eq_of_ne (Fin.succ_inj.ne.2 hjl).symm] at hl
        omega
      · obtain ⟨k, _, rfl⟩ := (mem_support_aeval_X_zero (u j) c).1 hu_supp
        rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero l)] at hl
        omega

end LeadingMonomials

/-! ### 3. Zero-locus parametrization and uniqueness of shape bases -/

section ZeroLocusAndUniqueness

variable {m : ℕ} {K : Type*} [Field K] {w : Polynomial K} {u : Fin m → Polynomial K}
  {I : Ideal (MvPolynomial (Fin (m + 1)) K)}

/-- Over any field extension `L/K`, the `L`-valued zero locus of an ideal in shape position is
parametrized by the roots `t ∈ L` of `w` via `t ↦ (t, u_0(t), ..., u_{m-1}(t))`. -/
theorem IsShapeBasis.zeroLocus_eq {L : Type*} [Field L] [Algebra K L] (h : IsShapeBasis w u I) :
    MvPolynomial.zeroLocus L I =
      {fun i ↦ Fin.cases t (fun j ↦ Polynomial.aeval t (u j)) i |
        (t : L) (_ht : Polynomial.aeval t w = 0)} := by
  ext x
  simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_ofPred_eq]
  constructor
  · intro hx
    refine ⟨x 0, ?_, ?_⟩
    · rw [← aeval_aeval_X_eq x 0 w]
      exact hx _ (h.isGroebnerBasis.subset (Set.mem_insert _ _))
    · ext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      have hmem : X (Fin.succ j) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) K) (u j) ∈ I :=
        h.isGroebnerBasis.subset (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
      have hev := hx _ hmem
      simp only [map_sub, aeval_X, aeval_aeval_X_eq, sub_eq_zero] at hev
      exact hev.symm
  · rintro ⟨t, ht, rfl⟩
    have hker : I ≤ RingHom.ker (MvPolynomial.aeval
        (fun i : Fin (m + 1) ↦ (Fin.cases t (fun j ↦ Polynomial.aeval t (u j)) i : L))) := by
      rw [h.ideal_eq_span, Ideal.span_le]
      rintro g (rfl | ⟨j, rfl⟩)
      · simp [aeval_aeval_X_eq, ht]
      · simp [aeval_aeval_X_eq]
    exact fun p hp ↦ hker hp

/-- Over any field extension `L/K`, the `L`-valued zero locus of an ideal in shape position is
finite. -/
theorem IsShapeBasis.zeroLocus_finite {L : Type*} [Field L] [Algebra K L] (h : IsShapeBasis w u I) :
    (MvPolynomial.zeroLocus L I).Finite := by
  classical
  rw [h.zeroLocus_eq]
  have hw0 : w.map (algebraMap K L) ≠ 0 := (h.monic.map (algebraMap K L)).ne_zero
  have hsub : {fun i : Fin (m + 1) ↦
        (Fin.cases t (fun j ↦ Polynomial.aeval t (u j)) i : L) |
        (t : L) (_ht : Polynomial.aeval t w = 0)} ⊆
      (fun t : L ↦
        (fun i : Fin (m + 1) ↦ (Fin.cases t (fun j ↦ Polynomial.aeval t (u j)) i : L))) ''
        ((w.map (algebraMap K L)).roots.toFinset : Set L) := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hw0,
      Polynomial.IsRoot, Polynomial.eval_map]
    exact ht
  exact ((w.map (algebraMap K L)).roots.toFinset.finite_toSet.image _).subset hsub

/-- Over any field extension `L/K`, projection onto the `0`-th coordinate is injective on the
`L`-valued zero locus of an ideal in shape position. -/
theorem IsShapeBasis.injOn_zeroLocus {L : Type*} [Field L] [Algebra K L] (h : IsShapeBasis w u I) :
    Set.InjOn (fun x : Fin (m + 1) → L ↦ x 0) (MvPolynomial.zeroLocus L I) := by
  rw [h.zeroLocus_eq]
  rintro _ ⟨tx, _, rfl⟩ _ ⟨ty, _, rfl⟩ hxy
  have h0 : tx = ty := by simpa using hxy
  subst h0
  rfl

/-- For a radical ideal `I`, the univariate polynomial `w` in a shape basis is squarefree. -/
theorem IsShapeBasis.squarefree (h : IsShapeBasis w u I) (hI : I.IsRadical) :
    Squarefree w := by
  rw [Squarefree]
  rintro f ⟨g, rfl⟩
  by_contra hnu
  have hf0 : f ≠ 0 := fun h0 ↦ h.monic.ne_zero (by simp [h0])
  have hg0 : g ≠ 0 := fun h0 ↦ h.monic.ne_zero (by simp [h0])
  have hfg0 : f * g ≠ 0 := mul_ne_zero hf0 hg0
  have hsq : (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K)
      (f * g)) ^ 2 ∈ I := by
    refine Ideal.mem_of_dvd (I := I) ?_
      (h.ideal_eq_span ▸ Ideal.subset_span (Set.mem_insert _ _))
    refine ⟨Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) K) g, ?_⟩
    rw [← map_pow, ← map_mul]
    congr 1
    ring
  have hmem : Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K)
      (f * g) ∈ I := hI ⟨2, hsq⟩
  have hne : Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K)
      (f * g) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin (m + 1)) K ↦
      p.coeff (Finsupp.single 0 (f * g).natDegree)) h0
    rw [coeff_aeval_X_zero] at hcoeff
    simp only [Finsupp.single_eq_same, ite_true, AddMonoidAlgebra.coeff_zero,
      Polynomial.coeff_natDegree] at hcoeff
    exact hfg0 (Polynomial.leadingCoeff_eq_zero.1 hcoeff)
  obtain ⟨d, hdG, _, hd_le⟩ := h.isGroebnerBasis.exists_degree_le_degree hmem hne
  rw [colex_degree_aeval_X_zero] at hd_le
  rcases hdG with rfl | ⟨j, rfl⟩
  · rw [colex_degree_aeval_X_zero] at hd_le
    have hw_le : (f * f * g).natDegree ≤ (f * g).natDegree := by
      simpa using hd_le 0
    have hf_pos : 1 ≤ f.natDegree := by
      by_contra hlt
      have hf0' : f.natDegree = 0 := by omega
      have hfc0 : f.coeff 0 ≠ 0 := fun hc ↦
        hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hf0', hc, map_zero])
      exact hnu (Polynomial.eq_C_of_natDegree_eq_zero hf0' ▸
        isUnit_iff_exists_inv.2 ⟨Polynomial.C (f.coeff 0)⁻¹,
          by rw [← map_mul, mul_inv_cancel₀ hfc0, map_one]⟩)
    rw [Polynomial.natDegree_mul (mul_ne_zero hf0 hf0) hg0,
      Polynomial.natDegree_mul hf0 hf0, Polynomial.natDegree_mul hf0 hg0] at hw_le
    omega
  · rw [colex_degree_X_succ_sub_aeval] at hd_le
    have h1 := hd_le (Fin.succ j)
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)] at h1
    omega

/-- Over a perfect field `K` and any algebraically closed extension `L/K`, the degree of `w` in a
shape basis of a radical ideal `I` equals the cardinality of the `L`-valued zero locus of `I`. -/
theorem IsShapeBasis.natDegree_eq_ncard_zeroLocus [PerfectField K] {L : Type*} [Field L]
    [IsAlgClosed L] [Algebra K L] (h : IsShapeBasis w u I) (hI : I.IsRadical) :
    w.natDegree = (MvPolynomial.zeroLocus L I).ncard := by
  classical
  have hw_map_monic : (w.map (algebraMap K L)).Monic := h.monic.map (algebraMap K L)
  have hw_sep : (w.map (algebraMap K L)).Separable :=
    (PerfectField.separable_iff_squarefree.2 (h.squarefree hI)).map
  have hw_nodup : (w.map (algebraMap K L)).roots.Nodup := Polynomial.nodup_roots hw_sep
  have hw_splits : (w.map (algebraMap K L)).Splits := IsAlgClosed.splits _
  have hw_card : (w.map (algebraMap K L)).roots.toFinset.card = w.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hw_nodup,
      ← Polynomial.Splits.natDegree_eq_card_roots hw_splits, Polynomial.natDegree_map]
  let φ : L → (Fin (m + 1) → L) :=
    fun t i ↦ Fin.cases t (fun j ↦ Polynomial.aeval t (u j)) i
  have hφ_inj : Function.Injective φ := fun t₁ t₂ ht ↦ by
    simpa [φ] using congrFun ht 0
  have himg : MvPolynomial.zeroLocus L I =
      φ '' ((w.map (algebraMap K L)).roots.toFinset : Set L) := by
    ext x
    rw [h.zeroLocus_eq]
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hw_map_monic.ne_zero, Polynomial.IsRoot, Polynomial.eval_map, φ]
    exact ⟨fun ⟨t, ht, htx⟩ ↦ ⟨t, ht, htx⟩, fun ⟨t, ht, htx⟩ ↦ ⟨t, ht, htx⟩⟩
  rw [himg, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_coe_finset, hw_card]

private theorem aeval_X_zero_injective {m : ℕ} {R : Type*} [CommSemiring R] :
    Function.Injective (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R) :
      Polynomial R →ₐ[R] MvPolynomial (Fin (m + 1)) R) := by
  intro p q hpq
  ext k
  have hk := congrArg (fun f : MvPolynomial (Fin (m + 1)) R ↦ f.coeff (Finsupp.single 0 k)) hpq
  simpa [coeff_aeval_X_zero] using hk

/-- Any two shape bases `(w, u)` and `(w', u')` for the same ideal `I` are identical. -/
theorem IsShapeBasis.eq_of_isShapeBasis {w' : Polynomial K} {u' : Fin m → Polynomial K}
    (h : IsShapeBasis w u I) (h' : IsShapeBasis w' u' I) : w = w' ∧ u = u' := by
  have hG_eq := h.isReducedGroebnerBasis.eq h'.isReducedGroebnerBasis
  have hw : w = w' := by
    have hw_mem : Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) w ∈
        insert (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) w')
          (Set.range fun j : Fin m ↦
            X (Fin.succ j) -
              Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) (u' j)) := by
      rw [← hG_eq]
      exact Set.mem_insert _ _
    rcases hw_mem with hw_eq | ⟨j, hj_eq⟩
    · exact aeval_X_zero_injective hw_eq
    · exfalso
      have hdeg := congrArg (fun p : MvPolynomial (Fin (m + 1)) K ↦
        (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).degree p (Fin.succ j)) hj_eq
      rw [colex_degree_aeval_X_zero, colex_degree_X_succ_sub_aeval,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), Finsupp.single_eq_same] at hdeg
      omega
  refine ⟨hw, funext fun j ↦ ?_⟩
  have hu_mem : X (Fin.succ j) -
      Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) (u j) ∈
      insert (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) w')
        (Set.range fun l : Fin m ↦
          X (Fin.succ l) -
            Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) (u' l)) := by
    rw [← hG_eq]
    exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
  rcases hu_mem with hu_w | ⟨l, hl_eq⟩
  · exfalso
    have hdeg := congrArg (fun p : MvPolynomial (Fin (m + 1)) K ↦
      (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).degree p (Fin.succ j)) hu_w
    rw [colex_degree_X_succ_sub_aeval, colex_degree_aeval_X_zero,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)] at hdeg
    omega
  · have hjl : j = l := by
      have hdeg := congrArg (fun p : MvPolynomial (Fin (m + 1)) K ↦
        (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).degree p (Fin.succ j)) hl_eq
      rw [colex_degree_X_succ_sub_aeval, colex_degree_X_succ_sub_aeval,
        Finsupp.single_eq_same] at hdeg
      by_contra hne
      rw [Finsupp.single_eq_of_ne (Fin.succ_inj.ne.2 hne)] at hdeg
      omega
    subst hjl
    have heq : Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) (u j) =
        Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) (u' j) :=
      sub_right_injective hl_eq.symm
    exact aeval_X_zero_injective heq

end ZeroLocusAndUniqueness

/-! ### 4. The Shape Lemma over perfect fields -/

section ShapeLemmaTheorem

private theorem isRadical_shape_span {m : ℕ} {L : Type*} [Field L]
    (S₀ : Finset L) (u : Fin m → Polynomial L) :
    (Ideal.span (insert
      (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) L)
        (∏ t ∈ S₀, (Polynomial.X - Polynomial.C t)))
      (Set.range fun j : Fin m ↦
        X (Fin.succ j) -
          Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) L)
            (u j)))).IsRadical := by
  classical
  set w : Polynomial L := ∏ t ∈ S₀, (Polynomial.X - Polynomial.C t)
  set J : Ideal (MvPolynomial (Fin (m + 1)) L) :=
    Ideal.span (insert (Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) L) w)
      (Set.range fun j : Fin m ↦
        X (Fin.succ j) - Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) L) (u j)))
  let φ : MvPolynomial (Fin (m + 1)) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval (fun i : Fin (m + 1) ↦ Fin.cases Polynomial.X (fun j ↦ u j) i)
  have hφ_aeval (q : Polynomial L) :
      φ (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) L) q) = q := by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | monomial n a => simp [φ, Polynomial.C_mul_X_pow_eq_monomial]
  have hsub_mem (p : MvPolynomial (Fin (m + 1)) L) :
      p - Polynomial.aeval (X (0 : Fin (m + 1))) (φ p) ∈ J := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp [φ]
    | add p q hp hq =>
      have heq : (p + q) - Polynomial.aeval (X (0 : Fin (m + 1))) (φ (p + q)) =
          (p - Polynomial.aeval (X 0) (φ p)) + (q - Polynomial.aeval (X 0) (φ q)) := by
        simp only [map_add]
        ring
      rw [heq]
      exact J.add_mem hp hq
    | mul_X p i hp =>
      have hi : X i - Polynomial.aeval (X (0 : Fin (m + 1))) (φ (X i)) ∈ J := by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [φ]
        · have hj : X (Fin.succ j) - Polynomial.aeval (X (0 : Fin (m + 1)) :
              MvPolynomial (Fin (m + 1)) L) (u j) ∈ J :=
            Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
          simpa [φ] using hj
      have heq : p * X i - Polynomial.aeval (X (0 : Fin (m + 1))) (φ (p * X i)) =
          (p - Polynomial.aeval (X 0) (φ p)) * X i +
            Polynomial.aeval (X 0) (φ p) * (X i - Polynomial.aeval (X 0) (φ (X i))) := by
        simp only [map_mul]
        ring
      rw [heq]
      exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ hi)
  have hdvd_of_mem : ∀ {q : MvPolynomial (Fin (m + 1)) L}, q ∈ J → w ∣ φ q := by
    have hle : J ≤ Ideal.comap φ.toRingHom (Ideal.span {w}) := by
      rw [Ideal.span_le]
      rintro g (rfl | ⟨j, rfl⟩)
      · simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, hφ_aeval, Ideal.mem_span_singleton]
        exact dvd_rfl
      · simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, map_sub, aeval_X, φ, Fin.cases_succ, hφ_aeval, sub_self,
          Ideal.zero_mem]
    intro q hq
    exact Ideal.mem_span_singleton.1 (hle hq)
  rintro p ⟨n, hpn⟩
  have hdvd_pow : w ∣ (φ p) ^ n := by
    rw [← map_pow]
    exact hdvd_of_mem hpn
  have hdvd : w ∣ φ p := by
    have hprod : ∀ S : Finset L, (∏ t ∈ S, (Polynomial.X - Polynomial.C t)) ∣ w →
        (∏ t ∈ S, (Polynomial.X - Polynomial.C t)) ∣ φ p := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; exact one_dvd _
      | @insert t S ht ih =>
        intro hS
        rw [Finset.prod_insert ht] at hS ⊢
        have ht_dvd : (Polynomial.X - Polynomial.C t) ∣ φ p :=
          (Polynomial.prime_X_sub_C t).dvd_of_dvd_pow
            ((dvd_mul_right _ _).trans (hS.trans hdvd_pow))
        have hS_dvd : (∏ s ∈ S, (Polynomial.X - Polynomial.C s)) ∣ φ p :=
          ih ((dvd_mul_left _ _).trans hS)
        have hcop : IsCoprime (Polynomial.X - Polynomial.C t)
            (∏ s ∈ S, (Polynomial.X - Polynomial.C s)) := by
          refine IsCoprime.prod_right fun s hs ↦ ?_
          have hts : t ≠ s := fun h ↦ ht (h ▸ hs)
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hts))
        exact hcop.mul_dvd ht_dvd hS_dvd
    exact hprod S₀ dvd_rfl
  obtain ⟨q, hq⟩ := hdvd
  have hq_mem : Polynomial.aeval (X (0 : Fin (m + 1))) (φ p) ∈ J := by
    rw [hq, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  have hsum := J.add_mem (hsub_mem p) hq_mem
  simpa using hsum

private theorem map_aeval_X_zero {m : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : Polynomial R) :
    MvPolynomial.map φ
        (Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R) p) =
      Polynomial.aeval (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) S) (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow,
      MvPolynomial.map_X, algebraMap_eq, MvPolynomial.map_C]

private theorem map_isReducedGroebnerBasis {m : ℕ} {L : Type*} [Field L]
    (σ : L ≃+* L) {G : Set (MvPolynomial (Fin (m + 1)) L)}
    {J : Ideal (MvPolynomial (Fin (m + 1)) L)}
    (hG : (PaperLib.MonomialOrder.colex :
      MonomialOrder (Fin (m + 1))).IsReducedGroebnerBasis G J) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).IsReducedGroebnerBasis
      ((MvPolynomial.map σ.toRingHom) '' G) (J.map (MvPolynomial.map σ.toRingHom)) := by
  have hsurj : Function.Surjective (MvPolynomial.map σ.toRingHom :
      MvPolynomial (Fin (m + 1)) L →+* MvPolynomial (Fin (m + 1)) L) := fun q ↦
    ⟨MvPolynomial.map σ.symm.toRingHom q, by
      rw [MvPolynomial.map_map]
      have hcomp : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id L := by ext x; simp
      rw [hcomp, MvPolynomial.map_id]⟩
  have hinj : Function.Injective (MvPolynomial.map σ.toRingHom :
      MvPolynomial (Fin (m + 1)) L →+* MvPolynomial (Fin (m + 1)) L) := by
    intro a b hab
    have hab' := congrArg (MvPolynomial.map σ.symm.toRingHom) hab
    rw [MvPolynomial.map_map, MvPolynomial.map_map] at hab'
    have hcomp : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id L := by ext x; simp
    rwa [hcomp, MvPolynomial.map_id, MvPolynomial.map_id] at hab'
  have hsupp (f : MvPolynomial (Fin (m + 1)) L) :
      (MvPolynomial.map σ.toRingHom f).support = f.support := by
    ext α
    simp [MvPolynomial.coeff_map]
  have hdeg (f : MvPolynomial (Fin (m + 1)) L) :
      (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).degree
          (MvPolynomial.map σ.toRingHom f) =
        (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).degree f := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    apply (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).toSyn.injective
    refine le_antisymm ((PaperLib.MonomialOrder.colex.degree_le_iff).2 fun α hα ↦ ?_)
      (PaperLib.MonomialOrder.colex.le_degree ?_)
    · rw [hsupp] at hα
      exact PaperLib.MonomialOrder.colex.le_degree hα
    · rw [hsupp]
      exact PaperLib.MonomialOrder.colex.degree_mem_support hf
  have hlc (f : MvPolynomial (Fin (m + 1)) L) :
      (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).leadingCoeff
          (MvPolynomial.map σ.toRingHom f) =
        σ ((PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).leadingCoeff f) := by
    rw [leadingCoeff, leadingCoeff, hdeg, MvPolynomial.coeff_map]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (isGroebnerBasis_iff_forall_exists_degree_le_degree ?_).2 ⟨?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩ _
      rw [hlc, (hG.monic g hg).leadingCoeff_eq_one, map_one]
      exact isUnit_one
    · rintro _ ⟨g, hg, rfl⟩
      exact Ideal.mem_map_of_mem _ (hG.isGroebnerBasis.subset hg)
    · intro p hp hp0
      rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hp
      obtain ⟨f, hf, hfp⟩ := hp
      have hf0 : f ≠ 0 := fun h0 ↦ hp0 (by rw [← hfp, h0, map_zero])
      obtain ⟨g, hg, hg0, hdgf⟩ := hG.isGroebnerBasis.exists_degree_le_degree hf hf0
      refine ⟨MvPolynomial.map σ.toRingHom g, ⟨g, hg, rfl⟩,
        fun h0 ↦ hg0 (hinj (by simpa using h0)), ?_⟩
      rw [← hfp, hdeg, hdeg]
      exact hdgf
  · rintro _ ⟨g, hg, rfl⟩ h0
    exact hG.ne_zero g hg (hinj (by simpa using h0))
  · rintro _ ⟨g, hg, rfl⟩
    rw [MonomialOrder.Monic, hlc, (hG.monic g hg).leadingCoeff_eq_one, map_one]
  · rintro _ ⟨g, hg, rfl⟩ c hc _ ⟨h, hh, rfl⟩ hne
    rw [hsupp] at hc
    rw [hdeg]
    exact hG.not_degree_le g hg c hc h hh fun hEq ↦ hne (congrArg _ hEq)

private theorem mem_range_algebraMap_of_forall_algEquiv_eq {K : Type*} [Field K] [PerfectField K]
    (c : AlgebraicClosure K)
    (hc : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ c = c) :
    c ∈ Set.range (algebraMap K (AlgebraicClosure K)) := by
  let L := AlgebraicClosure K
  have hcalg : IsIntegral K c := Algebra.IsIntegral.isIntegral c
  let K₁ : IntermediateField K L := IntermediateField.adjoin K ({c} : Set L)
  have : FiniteDimensional K K₁ := IntermediateField.adjoin.finiteDimensional hcalg
  let E : IntermediateField K L := IntermediateField.normalClosure K K₁ L
  have : FiniteDimensional K E := normalClosure.is_finiteDimensional K K₁ L
  have : Algebra.IsSeparable K K₁ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois K E := IsGalois.normalClosure_of_isSeparable K K₁ L
  have hcE : c ∈ E := IntermediateField.le_normalClosure K₁
    (IntermediateField.subset_adjoin K ({c} : Set L) (Set.mem_singleton c))
  let cE : E := ⟨c, hcE⟩
  have hfixE : ∀ τ : E ≃ₐ[K] E, τ cE = cE := by
    intro τ
    let σ : L ≃ₐ[K] L := AlgEquiv.liftNormal τ L
    have hσ := AlgEquiv.liftNormal_commutes τ L cE
    ext
    simpa [σ, hc σ, cE] using hσ.symm
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed cE).2 hfixE
  exact ⟨a, congrArg Subtype.val ha⟩

private theorem comap_map_algebraMap_eq {m : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]
    (I₀ : Ideal (MvPolynomial (Fin (m + 1)) K)) :
    (I₀.map (MvPolynomial.map (algebraMap K L))).comap
      (MvPolynomial.map (algebraMap K L)) = I₀ := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (RingHom.injective (algebraMap K L)))
  have hπ_alg (r : K) : π (algebraMap K L r) = r := by
    simpa using LinearMap.congr_fun hπ r
  let π_poly (p : MvPolynomial (Fin (m + 1)) L) : MvPolynomial (Fin (m + 1)) K :=
    ∑ α ∈ p.support, MvPolynomial.monomial α (π (p.coeff α))
  have coeff_π_poly (p : MvPolynomial (Fin (m + 1)) L) (β : Fin (m + 1) →₀ ℕ) :
      (π_poly p).coeff β = π (p.coeff β) := by
    classical
    simp only [π_poly, MvPolynomial.coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · simp [notMem_support_iff.1 h]
  have hπ_poly_add (p q : MvPolynomial (Fin (m + 1)) L) :
      π_poly (p + q) = π_poly p + π_poly q := by
    ext β
    simp only [coeff_π_poly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  have hπ_poly_mono (α : Fin (m + 1) →₀ ℕ) (y : L) :
      π_poly (MvPolynomial.monomial α y) = MvPolynomial.monomial α (π y) := by
    ext β
    simp only [coeff_π_poly, coeff_monomial]
    split_ifs <;> simp
  have hπ_poly_map (a : MvPolynomial (Fin (m + 1)) K) :
      π_poly (MvPolynomial.map (algebraMap K L) a) = a := by
    ext α
    simp [coeff_π_poly, MvPolynomial.coeff_map, hπ_alg]
  have hπ_poly_mul (c : MvPolynomial (Fin (m + 1)) L) (a : MvPolynomial (Fin (m + 1)) K) :
      π_poly (c * MvPolynomial.map (algebraMap K L) a) = π_poly c * a := by
    induction c using MvPolynomial.induction_on' with
    | monomial α y =>
      ext β
      rw [hπ_poly_mono, coeff_π_poly, coeff_monomial_mul', coeff_monomial_mul']
      split_ifs with h
      · rw [MvPolynomial.coeff_map]
        have hsmul : y * algebraMap K L (a.coeff (β - α)) = a.coeff (β - α) • y := by
          rw [Algebra.smul_def, mul_comm]
        rw [hsmul, map_smul, smul_eq_mul, mul_comm]
      · simp
    | add c₁ c₂ hc₁ hc₂ =>
      rw [add_mul, hπ_poly_add, hπ_poly_add, hc₁, hc₂, add_mul]
  refine le_antisymm ?_ Ideal.le_comap_map
  intro a ha
  change MvPolynomial.map (algebraMap K L) a ∈ I₀.map (MvPolynomial.map (algebraMap K L)) at ha
  rw [Ideal.map, Ideal.span] at ha
  obtain ⟨g, t, ht_sub, _, hg_sum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 ha
  have hmem_sum : π_poly (∑ s ∈ t, g s • s) ∈ I₀ := by
    classical
    have hsum_add : ∀ (u : Finset (MvPolynomial (Fin (m + 1)) L)),
        (∀ s ∈ u, s ∈ (MvPolynomial.map (algebraMap K L)) '' (I₀ : Set _)) →
          π_poly (∑ s ∈ u, g s • s) ∈ I₀ := by
      intro u hu
      induction u using Finset.induction with
      | empty =>
        have hz : π_poly 0 = 0 := by ext β; simp [coeff_π_poly]
        simp [hz]
      | @insert s u hs ih =>
        rw [Finset.sum_insert hs, hπ_poly_add]
        refine I₀.add_mem ?_ (ih fun s' hs' ↦ hu s' (Finset.mem_insert_of_mem hs'))
        obtain ⟨b, hb, hsb⟩ := hu s (Finset.mem_insert_self s u)
        rw [← hsb, smul_eq_mul, hπ_poly_mul]
        exact I₀.mul_mem_left _ hb
    exact hsum_add t ht_sub
  rw [hg_sum, hπ_poly_map] at hmem_sum
  exact hmem_sum

/-- **The Shape Lemma.** Over a perfect field `K`, let `I ⊆ K[X_0, ..., X_m]` be a radical ideal
whose `AlgebraicClosure K`-valued zero locus `Z` is nonempty and finite, and such that projection
onto the `0`-th coordinate is injective on `Z`. Then `I` admits a shape basis `(w, u)` with respect
to `PaperLib.MonomialOrder.colex`, and `w.natDegree = Z.ncard`. -/
theorem exists_isShapeBasis_of_isRadical {m : ℕ} {K : Type*} [Field K] [PerfectField K]
    (I : Ideal (MvPolynomial (Fin (m + 1)) K)) (hI : I.IsRadical)
    (hne : (MvPolynomial.zeroLocus (AlgebraicClosure K) I).Nonempty)
    (hfin : (MvPolynomial.zeroLocus (AlgebraicClosure K) I).Finite)
    (hinj : Set.InjOn (fun x : Fin (m + 1) → AlgebraicClosure K ↦ x 0)
      (MvPolynomial.zeroLocus (AlgebraicClosure K) I)) :
    ∃ (w : Polynomial K) (u : Fin m → Polynomial K),
      IsShapeBasis w u I ∧ w.natDegree = (MvPolynomial.zeroLocus (AlgebraicClosure K) I).ncard := by
  classical
  let L := AlgebraicClosure K
  let Z : Set (Fin (m + 1) → L) := MvPolynomial.zeroLocus L I
  let Z_fin : Finset (Fin (m + 1) → L) := hfin.toFinset
  have hZ_coe : (Z_fin : Set (Fin (m + 1) → L)) = Z := hfin.coe_toFinset
  have hZ_ne : Z_fin.Nonempty := hfin.toFinset_nonempty.2 hne
  let S₀ : Finset L := Z_fin.image (fun x ↦ x 0)
  have hS₀_ne : S₀.Nonempty := hZ_ne.image _
  have hinj_fin : Set.InjOn (fun x : Fin (m + 1) → L ↦ x 0) (Z_fin : Set (Fin (m + 1) → L)) := by
    rwa [hZ_coe]
  have hS₀_card : S₀.card = Z_fin.card := Finset.card_image_of_injOn hinj_fin
  let w_L : Polynomial L := ∏ t ∈ S₀, (Polynomial.X - Polynomial.C t)
  have hw_L_monic : w_L.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun t _ ↦ Polynomial.monic_X_sub_C t
  have hw_L_natDeg : w_L.natDegree = S₀.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ ↦ Polynomial.monic_X_sub_C t]
    simp
  have hw_L_eval_zero {t : L} : Polynomial.eval t w_L = 0 ↔ t ∈ S₀ := by
    simp [w_L, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  let u_L : Fin m → Polynomial L :=
    fun j ↦ Lagrange.interpolate Z_fin (fun x ↦ x 0) (fun x ↦ x (Fin.succ j))
  have hu_L_deg (j : Fin m) : (u_L j).degree < w_L.degree := by
    rw [Polynomial.degree_eq_natDegree hw_L_monic.ne_zero, hw_L_natDeg, hS₀_card]
    exact Lagrange.degree_interpolate_lt _ hinj_fin
  have hu_L_eval {x : Fin (m + 1) → L} (hx : x ∈ Z_fin) (j : Fin m) :
      Polynomial.eval (x 0) (u_L j) = x (Fin.succ j) :=
    Lagrange.eval_interpolate_at_node _ hinj_fin hx
  let G_L : Set (MvPolynomial (Fin (m + 1)) L) :=
    insert (Polynomial.aeval (X 0) w_L)
      (Set.range fun j : Fin m ↦ X (Fin.succ j) - Polynomial.aeval (X 0) (u_L j))
  let J_L : Ideal (MvPolynomial (Fin (m + 1)) L) := Ideal.span G_L
  have hJ_shape : IsShapeBasis w_L u_L J_L :=
    isShapeBasis_of_ideal_eq_span hw_L_monic
      (hw_L_natDeg ▸ Finset.one_le_card.2 hS₀_ne) hu_L_deg rfl
  have hJ_rad : J_L.IsRadical := isRadical_shape_span S₀ u_L
  have hZ_eq : MvPolynomial.zeroLocus L J_L = Z := by
    ext x
    rw [hJ_shape.zeroLocus_eq]
    simp only [Set.mem_ofPred_eq, Polynomial.coe_aeval_eq_eval]
    constructor
    · rintro ⟨t, htS₀, rfl⟩
      rw [hw_L_eval_zero] at htS₀
      obtain ⟨y, hyZ, rfl⟩ := Finset.mem_image.1 htS₀
      have heq : (fun i : Fin (m + 1) ↦
          Fin.cases (y 0) (fun j ↦ Polynomial.eval (y 0) (u_L j)) i) = y := by
        ext i
        refine Fin.cases rfl (fun j ↦ hu_L_eval hyZ j) i
      rw [heq]
      exact (hfin.mem_toFinset).1 hyZ
    · intro hxZ
      have hxZ' : x ∈ Z_fin := (hfin.mem_toFinset).2 hxZ
      refine ⟨x 0, hw_L_eval_zero.2 (Finset.mem_image_of_mem _ hxZ'), ?_⟩
      ext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      simp only [Fin.cases_succ]
      exact hu_L_eval hxZ' j
  have hzero_map : MvPolynomial.zeroLocus L (I.map (MvPolynomial.map (algebraMap K L))) = Z := by
    ext x
    simp only [MvPolynomial.mem_zeroLocus_iff, Z]
    constructor
    · intro hx p hp
      have hmap := hx _ (Ideal.mem_map_of_mem _ hp)
      simpa [MvPolynomial.aeval_map_algebraMap] using hmap
    · intro hx q hq
      rw [Ideal.map, Ideal.span] at hq
      obtain ⟨g, t, ht_sub, _, hg_sum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 hq
      rw [← hg_sum, map_sum]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      obtain ⟨p, hp, rfl⟩ := ht_sub hs
      rw [smul_eq_mul, map_mul, MvPolynomial.aeval_map_algebraMap, hx p hp, mul_zero]
  have hJ_eq_rad : J_L = (I.map (MvPolynomial.map (algebraMap K L))).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := L), hzero_map, ← hZ_eq,
      MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := L), hJ_rad.radical]
  have hgal_fix : ∀ σ : L ≃ₐ[K] L, w_L.map σ.toRingHom = w_L ∧
      ∀ j : Fin m, (u_L j).map σ.toRingHom = u_L j := by
    intro σ
    have hmap_I : (I.map (MvPolynomial.map (algebraMap K L))).map (MvPolynomial.map σ.toRingHom) =
        I.map (MvPolynomial.map (algebraMap K L)) := by
      rw [Ideal.map_map]
      have hcomp : (MvPolynomial.map σ.toRingHom :
          MvPolynomial (Fin (m + 1)) L →+* MvPolynomial (Fin (m + 1)) L).comp
          (MvPolynomial.map (algebraMap K L)) =
          MvPolynomial.map (algebraMap K L) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [σ.commutes]
        · intro i; simp
      rw [hcomp]
    have hmap_J : J_L.map (MvPolynomial.map σ.toRingHom) = J_L := by
      rw [hJ_eq_rad]
      have hsurj : Function.Surjective (MvPolynomial.map σ.toRingHom :
          MvPolynomial (Fin (m + 1)) L →+* MvPolynomial (Fin (m + 1)) L) := fun q ↦
        ⟨MvPolynomial.map σ.symm.toRingHom q, by
          rw [MvPolynomial.map_map]
          have hcomp : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id L := by
            ext x; simp
          rw [hcomp, MvPolynomial.map_id]⟩
      have hker : RingHom.ker (MvPolynomial.map σ.toRingHom :
          MvPolynomial (Fin (m + 1)) L →+* MvPolynomial (Fin (m + 1)) L) ≤
          I.map (MvPolynomial.map (algebraMap K L)) := by
        rw [(RingHom.ker_eq_bot_iff_eq_zero _).2 fun x hx ↦ ?_]
        · exact bot_le
        · have hx' := congrArg (MvPolynomial.map σ.symm.toRingHom) hx
          rw [MvPolynomial.map_map, map_zero] at hx'
          have hcomp : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id L := by
            ext y; simp
          rwa [hcomp, MvPolynomial.map_id] at hx'
      rw [Ideal.map_radical_of_surjective hsurj hker, hmap_I]
    have hG_map : (MvPolynomial.map σ.toRingHom) '' G_L =
        insert (Polynomial.aeval (X (0 : Fin (m + 1))) (w_L.map σ.toRingHom))
          (Set.range fun j : Fin m ↦
            X (Fin.succ j) - Polynomial.aeval (X 0) ((u_L j).map σ.toRingHom)) := by
      ext f
      simp only [G_L, Set.mem_image, Set.mem_insert_iff, Set.mem_range]
      constructor
      · rintro ⟨g, rfl | ⟨j, rfl⟩, rfl⟩
        · left
          exact map_aeval_X_zero σ.toRingHom w_L
        · right
          refine ⟨j, ?_⟩
          simp only [map_sub, MvPolynomial.map_X, map_aeval_X_zero]
      · rintro (rfl | ⟨j, rfl⟩)
        · refine ⟨Polynomial.aeval (X 0) w_L, Or.inl rfl, ?_⟩
          exact map_aeval_X_zero σ.toRingHom w_L
        · refine ⟨X (Fin.succ j) - Polynomial.aeval (X 0) (u_L j), Or.inr ⟨j, rfl⟩, ?_⟩
          simp only [map_sub, MvPolynomial.map_X, map_aeval_X_zero]
    have hshape_σ : IsShapeBasis (w_L.map σ.toRingHom) (fun j ↦ (u_L j).map σ.toRingHom) J_L := by
      refine ⟨hw_L_monic.map σ.toRingHom, fun j ↦ ?_, ?_⟩
      · rw [Polynomial.degree_map, Polynomial.degree_map]
        exact hu_L_deg j
      · have hred := map_isReducedGroebnerBasis σ.toRingEquiv hJ_shape.isReducedGroebnerBasis
        change (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (m + 1))).IsReducedGroebnerBasis
          ((MvPolynomial.map σ.toRingHom) '' G_L)
          (J_L.map (MvPolynomial.map σ.toRingHom)) at hred
        rw [hG_map, hmap_J] at hred
        exact hred
    obtain ⟨hw_eq, hu_eq⟩ := hshape_σ.eq_of_isShapeBasis hJ_shape
    exact ⟨hw_eq, fun j ↦ congrFun hu_eq j⟩
  have hw_desc : ∀ k : ℕ, ∃ a : K, algebraMap K L a = w_L.coeff k := by
    intro k
    refine mem_range_algebraMap_of_forall_algEquiv_eq (w_L.coeff k) fun σ ↦ ?_
    have hk := congrArg (fun p : Polynomial L ↦ p.coeff k) (hgal_fix σ).1
    simpa [Polynomial.coeff_map] using hk
  have hu_desc : ∀ (j : Fin m) (k : ℕ), ∃ a : K, algebraMap K L a = (u_L j).coeff k := by
    intro j k
    refine mem_range_algebraMap_of_forall_algEquiv_eq ((u_L j).coeff k) fun σ ↦ ?_
    have hk := congrArg (fun p : Polynomial L ↦ p.coeff k) ((hgal_fix σ).2 j)
    simpa [Polynomial.coeff_map] using hk
  have coeff_finset_sum (s : Finset ℕ) (f : ℕ → Polynomial K) (k : ℕ) :
      (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  let w : Polynomial K :=
    ∑ k ∈ Finset.range (w_L.natDegree + 1),
      Polynomial.C (Classical.choose (hw_desc k)) * Polynomial.X ^ k
  let u : Fin m → Polynomial K := fun j ↦
    ∑ k ∈ Finset.range ((u_L j).natDegree + 1),
      Polynomial.C (Classical.choose (hu_desc j k)) * Polynomial.X ^ k
  have hw_map : w.map (algebraMap K L) = w_L := by
    ext k
    simp only [w, Polynomial.coeff_map, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rw [Classical.choose_spec (hw_desc k)]
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hu_map (j : Fin m) : (u j).map (algebraMap K L) = u_L j := by
    ext k
    simp only [u, Polynomial.coeff_map, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rw [Classical.choose_spec (hu_desc j k)]
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hw_monic : w.Monic :=
    (Polynomial.monic_map_iff (f := algebraMap K L)).1 (hw_map ▸ hw_L_monic)
  have hu_deg (j : Fin m) : (u j).degree < w.degree := by
    rw [← Polynomial.degree_map (u j) (algebraMap K L),
      ← Polynomial.degree_map (p := w) (algebraMap K L), hu_map, hw_map]
    exact hu_L_deg j
  let G : Set (MvPolynomial (Fin (m + 1)) K) :=
    insert (Polynomial.aeval (X 0) w)
      (Set.range fun j : Fin m ↦ X (Fin.succ j) - Polynomial.aeval (X 0) (u j))
  let I₀ : Ideal (MvPolynomial (Fin (m + 1)) K) := Ideal.span G
  have hI₀_map : I₀.map (MvPolynomial.map (algebraMap K L)) = J_L := by
    rw [Ideal.map_span]
    congr 1
    ext f
    simp only [G, G_L, Set.mem_image, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨g, rfl | ⟨j, rfl⟩, rfl⟩
      · left
        rw [map_aeval_X_zero, hw_map]
      · right
        refine ⟨j, ?_⟩
        simp only [map_sub, MvPolynomial.map_X, map_aeval_X_zero, hu_map]
    · rintro (rfl | ⟨j, rfl⟩)
      · refine ⟨Polynomial.aeval (X 0) w, Or.inl rfl, ?_⟩
        rw [map_aeval_X_zero, hw_map]
      · refine ⟨X (Fin.succ j) - Polynomial.aeval (X 0) (u j), Or.inr ⟨j, rfl⟩, ?_⟩
        simp only [map_sub, MvPolynomial.map_X, map_aeval_X_zero, hu_map]
  have hI_eq_I₀ : I = I₀ := by
    refine le_antisymm ?_ ?_
    · rw [← comap_map_algebraMap_eq (L := L) I₀]
      intro p hp
      change MvPolynomial.map (algebraMap K L) p ∈ I₀.map (MvPolynomial.map (algebraMap K L))
      rw [hI₀_map, hJ_eq_rad]
      exact Ideal.le_radical (Ideal.mem_map_of_mem _ hp)
    · rw [Ideal.span_le]
      intro g hg
      have hg_map : MvPolynomial.map (algebraMap K L) g ∈
          (I.map (MvPolynomial.map (algebraMap K L))).radical := by
        rw [← hJ_eq_rad, ← hI₀_map]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span hg)
      obtain ⟨n, hn⟩ := hg_map
      rw [← map_pow] at hn
      have hgn : g ^ n ∈ I := by
        rw [← comap_map_algebraMap_eq (L := L) I]
        exact hn
      exact hI ⟨n, hgn⟩
  have hw_natDeg : w.natDegree = Z.ncard := by
    rw [← Polynomial.natDegree_map (algebraMap K L), hw_map, hw_L_natDeg, hS₀_card,
      ← Set.ncard_coe_finset, hZ_coe]
  have hshape : IsShapeBasis w u I :=
    isShapeBasis_of_ideal_eq_span hw_monic
      (by rw [hw_natDeg, ← hZ_coe, Set.ncard_coe_finset]; exact Finset.one_le_card.2 hZ_ne)
      hu_deg hI_eq_I₀
  exact ⟨w, u, hshape, hw_natDeg⟩

/-- **The Shape Lemma (proper-ideal form).** Over a perfect field `K`, every proper radical ideal
`I ≠ ⊤` of `K[X_0, ..., X_m]` whose `AlgebraicClosure K`-valued zero locus `Z` is finite and
injects under `x ↦ x 0` admits a unique shape basis `(w, u)` with `w.natDegree = Z.ncard`. -/
theorem exists_isShapeBasis_of_isRadical_of_ne_top {m : ℕ} {K : Type*} [Field K] [PerfectField K]
    (I : Ideal (MvPolynomial (Fin (m + 1)) K)) (hI : I.IsRadical) (hne_top : I ≠ ⊤)
    (hfin : (MvPolynomial.zeroLocus (AlgebraicClosure K) I).Finite)
    (hinj : Set.InjOn (fun x : Fin (m + 1) → AlgebraicClosure K ↦ x 0)
      (MvPolynomial.zeroLocus (AlgebraicClosure K) I)) :
    ∃ (w : Polynomial K) (u : Fin m → Polynomial K),
      IsShapeBasis w u I ∧ w.natDegree = (MvPolynomial.zeroLocus (AlgebraicClosure K) I).ncard := by
  have hne : (MvPolynomial.zeroLocus (AlgebraicClosure K) I).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, ne_eq, MvPolynomial.zeroLocus_eq_empty_iff]
    exact hne_top
  exact exists_isShapeBasis_of_isRadical I hI hne hfin hinj

/-- **The Shape Lemma over an algebraically closed field.** Over an algebraically closed field
`L`, every radical ideal `I ⊆ L[X_0, ..., X_m]` whose `L`-valued zero locus `Z` is nonempty and
finite and injects under `x ↦ x 0` admits a shape basis `(w, u)` with `w.natDegree = Z.ncard`. -/
theorem exists_isShapeBasis_of_isRadical_algebraicClosure {m : ℕ} {L : Type*} [Field L]
    [IsAlgClosed L] (I : Ideal (MvPolynomial (Fin (m + 1)) L)) (hI : I.IsRadical)
    (hne : (MvPolynomial.zeroLocus L I).Nonempty)
    (hfin : (MvPolynomial.zeroLocus L I).Finite)
    (hinj : Set.InjOn (fun x : Fin (m + 1) → L ↦ x 0) (MvPolynomial.zeroLocus L I)) :
    ∃ (w : Polynomial L) (u : Fin m → Polynomial L),
      IsShapeBasis w u I ∧ w.natDegree = (MvPolynomial.zeroLocus L I).ncard := by
  have : PerfectField L := IsAlgClosed.perfectField (k := L)
  let e : L ≃ₐ[L] AlgebraicClosure L := IsAlgClosure.equiv L L (AlgebraicClosure L)
  let φ : (Fin (m + 1) → L) ≃ (Fin (m + 1) → AlgebraicClosure L) :=
    Equiv.piCongrRight fun _ ↦ e.toEquiv
  have hzero : MvPolynomial.zeroLocus (AlgebraicClosure L) I = φ '' MvPolynomial.zeroLocus L I := by
    ext y
    simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_image]
    constructor
    · intro hy
      refine ⟨φ.symm y, fun p hp ↦ ?_, φ.apply_symm_apply y⟩
      have h1 := hy p hp
      have hcomp : (fun i ↦ e (φ.symm y i)) = y := funext fun i ↦ e.apply_symm_apply (y i)
      have haev : MvPolynomial.aeval y p = e (MvPolynomial.aeval (φ.symm y) p) := by
        conv_lhs => rw [← hcomp]
        exact (MvPolynomial.comp_aeval_apply (φ.symm y) e.toAlgHom p).symm
      rw [haev] at h1
      exact e.injective (by simpa using h1)
    · rintro ⟨x, hx, rfl⟩ p hp
      have haev : MvPolynomial.aeval (φ x) p = e (MvPolynomial.aeval x p) := by
        change MvPolynomial.aeval (fun i ↦ e (x i)) p = e (MvPolynomial.aeval x p)
        exact (MvPolynomial.comp_aeval_apply x e.toAlgHom p).symm
      rw [haev, hx p hp, map_zero]
  have hne' : (MvPolynomial.zeroLocus (AlgebraicClosure L) I).Nonempty := by
    rw [hzero]
    exact hne.image φ
  have hfin' : (MvPolynomial.zeroLocus (AlgebraicClosure L) I).Finite := by
    rw [hzero]
    exact hfin.image φ
  have hinj' : Set.InjOn (fun y : Fin (m + 1) → AlgebraicClosure L ↦ y 0)
      (MvPolynomial.zeroLocus (AlgebraicClosure L) I) := by
    rw [hzero]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hxy
    have hx0 : x₁ 0 = x₂ 0 := e.injective (by simpa [φ] using hxy)
    rw [hinj hx₁ hx₂ hx0]
  obtain ⟨w, u, hshape, hdeg⟩ := exists_isShapeBasis_of_isRadical I hI hne' hfin' hinj'
  refine ⟨w, u, hshape, ?_⟩
  rw [hdeg, hzero, Set.ncard_image_of_injective _ φ.injective]

/-- **The Shape Lemma over `ℝ`.** Over `ℝ`, every radical ideal `I ⊆ ℝ[X_0, ..., X_m]` whose
complex zero locus `Z ⊆ ℂ^{m+1}` is nonempty and finite and injects under `x ↦ x 0` admits a
shape basis `(w, u)` over `ℝ` with `w.natDegree = Z.ncard`. -/
theorem exists_isShapeBasis_of_isRadical_real {m : ℕ}
    (I : Ideal (MvPolynomial (Fin (m + 1)) ℝ)) (hI : I.IsRadical)
    (hne : (MvPolynomial.zeroLocus ℂ I).Nonempty)
    (hfin : (MvPolynomial.zeroLocus ℂ I).Finite)
    (hinj : Set.InjOn (fun x : Fin (m + 1) → ℂ ↦ x 0) (MvPolynomial.zeroLocus ℂ I)) :
    ∃ (w : Polynomial ℝ) (u : Fin m → Polynomial ℝ),
      IsShapeBasis w u I ∧ w.natDegree = (MvPolynomial.zeroLocus ℂ I).ncard := by
  have : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  let e : ℂ ≃ₐ[ℝ] AlgebraicClosure ℝ := IsAlgClosure.equiv ℝ ℂ (AlgebraicClosure ℝ)
  let φ : (Fin (m + 1) → ℂ) ≃ (Fin (m + 1) → AlgebraicClosure ℝ) :=
    Equiv.piCongrRight fun _ ↦ e.toEquiv
  have hzero : MvPolynomial.zeroLocus (AlgebraicClosure ℝ) I = φ '' MvPolynomial.zeroLocus ℂ I := by
    ext y
    simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_image]
    constructor
    · intro hy
      refine ⟨φ.symm y, fun p hp ↦ ?_, φ.apply_symm_apply y⟩
      have h1 := hy p hp
      have haev : MvPolynomial.aeval y p = e (MvPolynomial.aeval (φ.symm y) p) := by
        have hcomp : (e.toAlgHom.comp (MvPolynomial.aeval (φ.symm y))) = MvPolynomial.aeval y := by
          ext i
          simp [φ]
        exact AlgHom.congr_fun hcomp.symm p
      rw [haev] at h1
      exact e.injective (by simpa using h1)
    · rintro ⟨x, hx, rfl⟩ p hp
      have haev : MvPolynomial.aeval (φ x) p = e (MvPolynomial.aeval x p) := by
        have hcomp : (e.toAlgHom.comp (MvPolynomial.aeval x)) = MvPolynomial.aeval (φ x) := by
          ext i
          simp [φ]
        exact (AlgHom.congr_fun hcomp p).symm
      rw [haev, hx p hp, map_zero]
  have hne' : (MvPolynomial.zeroLocus (AlgebraicClosure ℝ) I).Nonempty := by
    rw [hzero]
    exact hne.image φ
  have hfin' : (MvPolynomial.zeroLocus (AlgebraicClosure ℝ) I).Finite := by
    rw [hzero]
    exact hfin.image φ
  have hinj' : Set.InjOn (fun y : Fin (m + 1) → AlgebraicClosure ℝ ↦ y 0)
      (MvPolynomial.zeroLocus (AlgebraicClosure ℝ) I) := by
    rw [hzero]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hxy
    have hx0 : x₁ 0 = x₂ 0 := e.injective (by simpa [φ] using hxy)
    rw [hinj hx₁ hx₂ hx0]
  obtain ⟨w, u, hshape, hdeg⟩ := exists_isShapeBasis_of_isRadical I hI hne' hfin' hinj'
  refine ⟨w, u, hshape, ?_⟩
  rw [hdeg, hzero, Set.ncard_image_of_injective _ φ.injective]

/-- **The Shape Lemma over `ℚ`.** Over `ℚ`, every radical ideal `I ⊆ ℚ[X_0, ..., X_m]` whose
`AlgebraicClosure ℚ`-valued zero locus `Z` is nonempty and finite and injects under `x ↦ x 0`
admits a shape basis `(w, u)` over `ℚ` with `w.natDegree = Z.ncard`. -/
theorem exists_isShapeBasis_of_isRadical_rat {m : ℕ}
    (I : Ideal (MvPolynomial (Fin (m + 1)) ℚ)) (hI : I.IsRadical)
    (hne : (MvPolynomial.zeroLocus (AlgebraicClosure ℚ) I).Nonempty)
    (hfin : (MvPolynomial.zeroLocus (AlgebraicClosure ℚ) I).Finite)
    (hinj : Set.InjOn (fun x : Fin (m + 1) → AlgebraicClosure ℚ ↦ x 0)
      (MvPolynomial.zeroLocus (AlgebraicClosure ℚ) I)) :
    ∃ (w : Polynomial ℚ) (u : Fin m → Polynomial ℚ),
      IsShapeBasis w u I ∧ w.natDegree = (MvPolynomial.zeroLocus (AlgebraicClosure ℚ) I).ncard :=
  exists_isShapeBasis_of_isRadical I hI hne hfin hinj

end ShapeLemmaTheorem

/-! ### 5. Non-vacuity and sharpness witnesses over `ℚ` -/

section Witnesses

/-- **Non-vacuity witness.** In `ℚ[X_0, X_1]`, the radical ideal `⟨X_0^2 - 1, X_1 - (X_0 + 1)⟩`
admits the shape basis `w(X_0) = X_0^2 - 1`, `u_0(X_0) = X_0 + 1`. -/
theorem isShapeBasis_witness_quadratic_line :
    IsShapeBasis (Polynomial.X ^ 2 - 1 : Polynomial ℚ) ![Polynomial.X + 1]
      (Ideal.span ({X (0 : Fin 2) ^ 2 - 1, X 1 - (X 0 + 1)} : Set (MvPolynomial (Fin 2) ℚ))) := by
  refine isShapeBasis_of_ideal_eq_span ?_ ?_ ?_ ?_
  · exact Polynomial.monic_X_pow_sub_C 1 (by norm_num)
  · rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
    norm_num
  · intro j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Matrix.cons_val_zero]
    rw [← Polynomial.C_1, Polynomial.degree_X_add_C,
      Polynomial.degree_X_pow_sub_C (by norm_num)]
    norm_num
  · congr 1
    ext f
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_one,
      Fin.succ_zero_eq_one, Matrix.cons_val_zero, map_sub, map_pow, map_add, Polynomial.aeval_X,
      map_one]
    tauto

/-- **Separating-coordinate sharpness witness.** The radical ideal `⟨X_0^2 - 1, X_1^2 - 1⟩` in
`ℚ[X_0, X_1]` has four zeros `(±1, ±1)` with colliding `X_0`-coordinates and therefore admits no
shape basis. -/
theorem not_exists_isShapeBasis_witness_four_points :
    ¬ ∃ (w : Polynomial ℚ) (u : Fin 1 → Polynomial ℚ),
      IsShapeBasis w u
        (Ideal.span ({X (0 : Fin 2) ^ 2 - 1, X 1 ^ 2 - 1} : Set (MvPolynomial (Fin 2) ℚ))) := by
  rintro ⟨w, u, h⟩
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span ({X (0 : Fin 2) ^ 2 - 1, X 1 ^ 2 - 1} : Set (MvPolynomial (Fin 2) ℚ))
  have hx : (![1, 1] : Fin 2 → ℚ) ∈ MvPolynomial.zeroLocus ℚ I := by
    rw [MvPolynomial.zeroLocus_span]
    rintro p (rfl | rfl) <;> simp
  have hy : (![1, -1] : Fin 2 → ℚ) ∈ MvPolynomial.zeroLocus ℚ I := by
    rw [MvPolynomial.zeroLocus_span]
    rintro p (rfl | rfl) <;> simp
  have heq := h.injOn_zeroLocus hx hy (by simp)
  have h1 := congrFun heq 1
  simp at h1
  norm_num at h1

/-- **Radicality sharpness witness.** The non-radical ideal `⟨X_0^2, X_0 X_1, X_1^2⟩` in
`ℚ[X_0, X_1]` has a single zero `(0, 0)` (so coordinate projection is injective on its zero locus)
yet admits no shape basis. -/
theorem not_exists_isShapeBasis_witness_nonradical :
    ¬ ∃ (w : Polynomial ℚ) (u : Fin 1 → Polynomial ℚ),
      IsShapeBasis w u
        (Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))) := by
  rintro ⟨w, u, h⟩
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))
  have hmem : X (1 : Fin 2) - Polynomial.aeval (X 0) (u 0) ∈ I :=
    h.isGroebnerBasis.subset (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hcoeff_zero : ∀ p ∈ I, p.coeff (Finsupp.single 1 1) = 0 := by
    intro p hp
    change p ∈ Submodule.span (MvPolynomial (Fin 2) ℚ)
      ({X (0 : Fin 2) ^ 2, X 0 * X 1, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) at hp
    rw [Submodule.mem_span_set] at hp
    obtain ⟨g, hg_supp, hg_sum⟩ := hp
    rw [← hg_sum, Finsupp.sum, coeff_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_mem := hg_supp hs
    rw [smul_eq_mul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs_mem
    rcases hs_mem with rfl | rfl | rfl
    · rw [sq, ← mul_assoc, coeff_mul_X']
      simp
    · rw [← mul_assoc, coeff_mul_X']
      split_ifs with h1
      · rw [tsub_self, coeff_mul_X']
        simp
      · rfl
    · rw [sq, ← mul_assoc, coeff_mul_X']
      split_ifs with h1
      · rw [tsub_self, coeff_mul_X']
        simp
      · rfl
  have h1 := hcoeff_zero _ hmem
  have hne : Finsupp.single (1 : Fin 2) 1 ≠
      Finsupp.single 0 ((Finsupp.single (1 : Fin 2) 1) 0) := by
    intro h0
    have h01 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h0
    simp at h01
  simp only [coeff_sub, coeff_X, ite_true, coeff_aeval_X_zero, hne, ite_false, sub_zero,
    one_ne_zero] at h1

end Witnesses

end MonomialOrder
