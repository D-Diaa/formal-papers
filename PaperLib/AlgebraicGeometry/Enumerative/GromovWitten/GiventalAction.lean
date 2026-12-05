module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.WittenKontsevich
public import PaperLib.AlgebraicGeometry.Moduli.StableCurve
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Rev

/-!
# Givental--Teleman Semisimple CohFT Graph-Sum Action and Gauge Rescaling

Formalization of the Givental--Teleman graph-sum action on semisimple cohomological field theories
over an arbitrary commutative $\mathbb{Q}$-algebra `R`, finite semisimple basis index type `B`, and
finite marking index type `ι`, following
(`\label{sec:ag-gw-givental-action}`).

## Main declarations

* `PaperLib.AlgebraicGeometry.GiventalFlag`, `PaperLib.AlgebraicGeometry.giventalFlagVertex`,
  `PaperLib.AlgebraicGeometry.vertexFlags`, `PaperLib.AlgebraicGeometry.vertexModuliDim`,
  `PaperLib.AlgebraicGeometry.card_vertexFlags`,
  `PaperLib.AlgebraicGeometry.sum_card_vertexFlags`,
  `PaperLib.AlgebraicGeometry.sum_eulerChar_eq`,
  `PaperLib.AlgebraicGeometry.sum_moduliDim_add_card_edge`,
  `PaperLib.AlgebraicGeometry.sum_vertexModuliDim_add_card_edge`,
  `PaperLib.AlgebraicGeometry.sum_vertexEulerChar_of_isStable`,
  `PaperLib.AlgebraicGeometry.card_halfEdgeAut_eq_one_of_card_vertex_eq_one_of_card_edge_eq_zero`
* `PaperLib.AlgebraicGeometry.IsSymplecticRMatrix`,
  `PaperLib.AlgebraicGeometry.giventalEdgeCoeff`,
  `PaperLib.AlgebraicGeometry.giventalEdgeSeries`,
  `PaperLib.AlgebraicGeometry.giventalEdgeCoeff_mul_add_coeff`,
  `PaperLib.AlgebraicGeometry.giventalEdgeSeries_mul_add`,
  `PaperLib.AlgebraicGeometry.giventalEdgeCoeff_symm`,
  `PaperLib.AlgebraicGeometry.map_giventalEdgeCoeff`
* `PaperLib.AlgebraicGeometry.GiventalAction`, `PaperLib.AlgebraicGeometry.GiventalAction.map`,
  `PaperLib.AlgebraicGeometry.GiventalAction.ofRMatrix`,
  `PaperLib.AlgebraicGeometry.giventalVertexContTrunc`,
  `PaperLib.AlgebraicGeometry.giventalVertexCont`,
  `PaperLib.AlgebraicGeometry.giventalVertexCont_eq_trunc`,
  `PaperLib.AlgebraicGeometry.giventalVertexCont_eq_zero_of_sum_gt`,
  `PaperLib.AlgebraicGeometry.giventalVertexCont_eq_zero_of_unstable`,
  `PaperLib.AlgebraicGeometry.giventalFlagBox`,
  `PaperLib.AlgebraicGeometry.giventalGraphFlagCont`,
  `PaperLib.AlgebraicGeometry.giventalGraphFlagSupport_finite`,
  `PaperLib.AlgebraicGeometry.giventalGraphCont`,
  `PaperLib.AlgebraicGeometry.giventalGraphCont_eq_of_le`,
  `PaperLib.AlgebraicGeometry.giventalGraphCont_eq_of_uniform_bound`,
  `PaperLib.AlgebraicGeometry.giventalGraphCont_of_not_isStable`,
  `PaperLib.AlgebraicGeometry.giventalSumGraphCont`
* `PaperLib.AlgebraicGeometry.map_giventalGraphCont`,
  `PaperLib.AlgebraicGeometry.map_giventalSumGraphCont`,
  `PaperLib.AlgebraicGeometry.giventalGraphCont_eq_of_iso`,
  `PaperLib.AlgebraicGeometry.giventalSumGraphCont_eq_of_iso`,
  `PaperLib.AlgebraicGeometry.mul_pow_giventalVertexCont_rescale`,
  `PaperLib.AlgebraicGeometry.giventalGraphFlagCont_rescale`,
  `PaperLib.AlgebraicGeometry.giventalGraphCont_rescale`,
  `PaperLib.AlgebraicGeometry.giventalSumGraphCont_rescale`,
  `PaperLib.AlgebraicGeometry.giventalGraphCont_rescale_of_sq_eq_neg_one`,
  `PaperLib.AlgebraicGeometry.giventalGraphCont_mem_subalgebra`,
  `PaperLib.AlgebraicGeometry.giventalSumGraphCont_mem_subalgebra`,
  `PaperLib.AlgebraicGeometry.giventalGraphCont_singleVertex_zero_three`,
  `PaperLib.AlgebraicGeometry.giventalGraphCont_singleVertex_one_one`
-/

public section

open scoped Matrix

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Decorated dual-graph flags and Euler--dimension identities -/

section FlagsAndEuler

variable {ι : Type*}

/-- Full set of **flags (external legs and edge half-edges)** of `G : TauCeti.DualGraph ι`. -/
abbrev GiventalFlag (G : TauCeti.DualGraph ι) : Type _ := ι ⊕ (G.Edge × Fin 2)

/-- The vertex incident to a flag of a dual graph `G`. -/
@[expose] def giventalFlagVertex (G : TauCeti.DualGraph ι) : GiventalFlag G → G.Vertex
  | .inl i => G.marking i
  | .inr (e, s) => G.endpoint e s

@[simp, grind =] theorem giventalFlagVertex_inl (G : TauCeti.DualGraph ι) (i : ι) :
    giventalFlagVertex G (.inl i) = G.marking i := rfl

@[simp, grind =] theorem giventalFlagVertex_inr (G : TauCeti.DualGraph ι) (e : G.Edge) (s : Fin 2) :
    giventalFlagVertex G (.inr (e, s)) = G.endpoint e s := rfl

variable [Fintype ι]

/-- Finite set of flags of `G` incident to a vertex `v : G.Vertex`. -/
@[expose] def vertexFlags (G : TauCeti.DualGraph ι) (v : G.Vertex) : Finset (GiventalFlag G) :=
  Finset.univ.filter fun f ↦ giventalFlagVertex G f = v

lemma vertexFlags_def (G : TauCeti.DualGraph ι) (v : G.Vertex) :
    vertexFlags G v = Finset.univ.filter fun f ↦ giventalFlagVertex G f = v := rfl

@[simp, grind =] theorem mem_vertexFlags {G : TauCeti.DualGraph ι} {v : G.Vertex}
    {f : GiventalFlag G} : f ∈ vertexFlags G v ↔ giventalFlagVertex G f = v := by
  simp [vertexFlags_def]

/-- Total flag valence of `v`: `(vertexFlags G v).card = G.valence v + G.numMarkings v`. -/
theorem card_vertexFlags (G : TauCeti.DualGraph ι) (v : G.Vertex) :
    (vertexFlags G v).card = G.valence v + G.numMarkings v := by
  rw [vertexFlags_def, G.valence_def, G.numMarkings_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, Fintype.sum_sum_type, add_comm]; rfl

/-- Total number of flags across all vertices: `∑ v, n(v) = 2 * |E| + |ι|`. -/
theorem sum_card_vertexFlags (G : TauCeti.DualGraph ι) :
    ∑ v : G.Vertex, (vertexFlags G v).card = 2 * Fintype.card G.Edge + Fintype.card ι := by
  simp_rw [card_vertexFlags, Finset.sum_add_distrib, G.sum_valence, G.sum_numMarkings]

/-- Partitioning a product over all flags of `G` by their incident vertices. -/
theorem prod_giventalFlag_eq_prod_vertexFlags {M : Type*} [CommMonoid M]
    (G : TauCeti.DualGraph ι) (φ : GiventalFlag G → M) :
    ∏ f : GiventalFlag G, φ f = ∏ v : G.Vertex, ∏ f ∈ vertexFlags G v, φ f := by
  simpa only [vertexFlags_def] using
    (Finset.prod_fiberwise (s := (Finset.univ : Finset (GiventalFlag G)))
      (g := giventalFlagVertex G) (f := φ)).symm

/-- Expected moduli dimension `3 * g(v) + n(v) - 3` of the component at vertex `v`. -/
@[expose] def vertexModuliDim (G : TauCeti.DualGraph ι) (v : G.Vertex) : ℕ :=
  3 * G.genus v + (vertexFlags G v).card - 3

lemma vertexModuliDim_def (G : TauCeti.DualGraph ι) (v : G.Vertex) :
    vertexModuliDim G v = 3 * G.genus v + (vertexFlags G v).card - 3 := rfl

/-- **Graph Euler-characteristic identity** (in `ℤ`, unconditional). -/
theorem sum_eulerChar_eq (G : TauCeti.DualGraph ι) :
    ∑ v : G.Vertex, (2 * (G.genus v : ℤ) - 2 + ((vertexFlags G v).card : ℤ)) =
      2 * (G.arithmeticGenus : ℤ) - 2 + (Fintype.card ι : ℤ) := by
  have hterm : ∀ v : G.Vertex,
      (2 * (G.genus v : ℤ) - 2 + ((vertexFlags G v).card : ℤ)) = G.logCanonicalDegree v :=
    fun v ↦ by rw [G.logCanonicalDegree_def, card_vertexFlags, Nat.cast_add]; ring
  simp_rw [hterm]; exact G.sum_logCanonicalDegree

/-- **Graph moduli-dimension identity** (in `ℤ`, unconditional). -/
theorem sum_moduliDim_add_card_edge (G : TauCeti.DualGraph ι) :
    ∑ v : G.Vertex, (3 * (G.genus v : ℤ) - 3 + ((vertexFlags G v).card : ℤ)) +
        (Fintype.card G.Edge : ℤ) =
      3 * (G.arithmeticGenus : ℤ) - 3 + (Fintype.card ι : ℤ) := by
  have hflags : (∑ v : G.Vertex, ((vertexFlags G v).card : ℤ)) =
      2 * (Fintype.card G.Edge : ℤ) + (Fintype.card ι : ℤ) := by
    exact_mod_cast sum_card_vertexFlags G
  have hgenus : (G.arithmeticGenus : ℤ) + (Fintype.card G.Vertex : ℤ) =
      (∑ v : G.Vertex, (G.genus v : ℤ)) + (Fintype.card G.Edge : ℤ) + 1 := by
    exact_mod_cast G.arithmeticGenus_add_card_vertex
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; linarith

/-- On every dual graph `G`, `∑ v, vertexModuliDim G v = G.stratumDim`. -/
theorem sum_vertexModuliDim_eq_stratumDim (G : TauCeti.DualGraph ι) :
    ∑ v : G.Vertex, vertexModuliDim G v = G.stratumDim := by
  rw [G.stratumDim_def]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [vertexModuliDim_def, card_vertexFlags, add_assoc]

/-- **Natural-number moduli-dimension identity** on a stable dual graph. -/
theorem sum_vertexModuliDim_add_card_edge {G : TauCeti.DualGraph ι} (hG : G.IsStable) :
    ∑ v : G.Vertex, vertexModuliDim G v + Fintype.card G.Edge =
      3 * G.arithmeticGenus + Fintype.card ι - 3 := by
  rw [sum_vertexModuliDim_eq_stratumDim]; have := hG.stratumDim_add_card_edge_add_three; omega

/-- **Natural-number Euler-characteristic identity** on a stable dual graph. -/
theorem sum_vertexEulerChar_of_isStable {G : TauCeti.DualGraph ι} (hG : G.IsStable) :
    ∑ v : G.Vertex, (2 * G.genus v + (vertexFlags G v).card - 2) =
      2 * G.arithmeticGenus + Fintype.card ι - 2 := by
  have hz := sum_eulerChar_eq G
  have hpos := hG.two_mul_arithmeticGenus_sub_two_add_card_pos
  have hcast : ((∑ v : G.Vertex, (2 * G.genus v + (vertexFlags G v).card - 2) : ℕ) : ℤ) =
      ∑ v : G.Vertex, (2 * (G.genus v : ℤ) - 2 + ((vertexFlags G v).card : ℤ)) := by
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv := G.isStable_iff.mp hG v; rw [G.logCanonicalDegree_def] at hv
    rw [card_vertexFlags]; omega
  omega

/-- Any dual graph with one vertex and no edges has trivial half-edge automorphism group. -/
theorem card_halfEdgeAut_eq_one_of_card_vertex_eq_one_of_card_edge_eq_zero
    {G : TauCeti.DualGraph ι} (hV : Fintype.card G.Vertex = 1) (hE : Fintype.card G.Edge = 0) :
    Fintype.card (TauCeti.DualGraph.HalfEdgeAut G) = 1 := by
  have hsubV : Subsingleton G.Vertex := Fintype.card_le_one_iff_subsingleton.mp hV.le
  have hempE : IsEmpty G.Edge := Fintype.card_eq_zero_iff.mp hE
  refine Fintype.card_eq_one_iff.mpr ⟨1, fun φ ↦ ?_⟩
  ext x; exacts [Subsingleton.elim _ _, hempE.elim x, hempE.elim x]

end FlagsAndEuler

/-! ### 2. Symplectic $R$-matrices and Givental edge-bivector constructor -/

section EdgeBivector

variable {R : Type*} [CommRing R] {B : Type*} [Fintype B]

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← mul_pow]; simp

private lemma neg_one_pow_mul_eq_sub {n k : ℕ} (h : k ≤ n) :
    (-1 : R) ^ n * (-1 : R) ^ k = (-1 : R) ^ (n - k) := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, neg_one_pow_mul_self, mul_one, Nat.add_sub_cancel]

/-- Canonical **Givental edge-bivector coefficient** $V^{p_1, p_2}_{b_1, b_2}$ for `Rinv`. -/
@[expose] noncomputable def giventalEdgeCoeff (Rinv : Matrix B B (PowerSeries R))
    (p₁ p₂ : B) (b₁ b₂ : ℕ) : R :=
  ∑ j ∈ Finset.range (b₂ + 1), (-1 : R) ^ (j + 1) *
    ∑ r : B, PowerSeries.coeff (b₁ + j + 1) (Rinv p₁ r) *
      PowerSeries.coeff (b₂ - j) (Rinv p₂ r)

lemma giventalEdgeCoeff_def (Rinv : Matrix B B (PowerSeries R)) (p₁ p₂ : B) (b₁ b₂ : ℕ) :
    giventalEdgeCoeff Rinv p₁ p₂ b₁ b₂ = ∑ j ∈ Finset.range (b₂ + 1), (-1 : R) ^ (j + 1) *
      ∑ r : B, PowerSeries.coeff (b₁ + j + 1) (Rinv p₁ r) *
        PowerSeries.coeff (b₂ - j) (Rinv p₂ r) := rfl

/-- Bivariate generating series of `giventalEdgeCoeff` in `PowerSeries (PowerSeries R)`. -/
@[expose] noncomputable def giventalEdgeSeries (Rinv : Matrix B B (PowerSeries R)) (p₁ p₂ : B) :
    PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun b₂ ↦ PowerSeries.mk fun b₁ ↦ giventalEdgeCoeff Rinv p₁ p₂ b₁ b₂

lemma giventalEdgeSeries_def (Rinv : Matrix B B (PowerSeries R)) (p₁ p₂ : B) :
    giventalEdgeSeries Rinv p₁ p₂ =
      PowerSeries.mk fun b₂ ↦ PowerSeries.mk fun b₁ ↦ giventalEdgeCoeff Rinv p₁ p₂ b₁ b₂ := rfl

@[simp, grind =] theorem coeff_coeff_giventalEdgeSeries (Rinv : Matrix B B (PowerSeries R))
    (p₁ p₂ : B) (b₁ b₂ : ℕ) :
    PowerSeries.coeff b₁ (PowerSeries.coeff b₂ (giventalEdgeSeries Rinv p₁ p₂)) =
      giventalEdgeCoeff Rinv p₁ p₂ b₁ b₂ := by simp [giventalEdgeSeries_def]

/-- Functoriality of `giventalEdgeCoeff` under any ring homomorphism `φ : R →+* S`. -/
theorem map_giventalEdgeCoeff {S : Type*} [CommRing S] (φ : R →+* S)
    (Rinv : Matrix B B (PowerSeries R)) (p₁ p₂ : B) (b₁ b₂ : ℕ) :
    φ (giventalEdgeCoeff Rinv p₁ p₂ b₁ b₂) =
      giventalEdgeCoeff (Rinv.map (PowerSeries.map φ)) p₁ p₂ b₁ b₂ := by
  rw [giventalEdgeCoeff_def, giventalEdgeCoeff_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, map_sum]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [map_mul, Matrix.map_apply, Matrix.map_apply, PowerSeries.coeff_map, PowerSeries.coeff_map]

variable [DecidableEq B]

/-- A formal matrix series $R^{-1}(z) \in M_B(R\llbracket z \rrbracket)$ satisfies the
**Givental symplectic condition** when $R^{-1}(z) (R^{-1}(-z))^{\mathsf{T}} = I_B$. -/
@[expose] def IsSymplecticRMatrix (Rinv : Matrix B B (PowerSeries R)) : Prop :=
  Rinv * (Rinv.map PowerSeries.evalNegHom)ᵀ = 1

@[simp, grind =] theorem isSymplecticRMatrix_iff (Rinv : Matrix B B (PowerSeries R)) :
    IsSymplecticRMatrix Rinv ↔ Rinv * (Rinv.map PowerSeries.evalNegHom)ᵀ = 1 := Iff.rfl

private lemma symplectic_alt_sum {Rinv : Matrix B B (PowerSeries R)}
    (hR : IsSymplecticRMatrix Rinv) (p₁ p₂ : B) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k *
        ∑ r : B, PowerSeries.coeff k (Rinv p₁ r) * PowerSeries.coeff (n - k) (Rinv p₂ r) =
      if n = 0 then (if p₁ = p₂ then 1 else 0) else 0 := by
  have hentry := congrArg (fun M : Matrix B B (PowerSeries R) ↦ PowerSeries.coeff n (M p₁ p₂)) hR
  rw [Matrix.mul_apply, map_sum] at hentry
  have h1 : PowerSeries.coeff n ((1 : Matrix B B (PowerSeries R)) p₁ p₂) =
      if n = 0 then (if p₁ = p₂ then 1 else 0) else 0 := by
    by_cases hp : p₁ = p₂
    · subst hp; simp [PowerSeries.coeff_one]
    · simp [Matrix.one_apply_ne hp, hp]
  rw [h1] at hentry
  have hcoeff : ∀ r : B,
      PowerSeries.coeff n (Rinv p₁ r * (Rinv.map PowerSeries.evalNegHom)ᵀ r p₂) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (Rinv p₁ r) *
          ((-1 : R) ^ (n - k) * PowerSeries.coeff (n - k) (Rinv p₂ r)) := fun r ↦ by
    rw [Matrix.transpose_apply, Matrix.map_apply, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ PowerSeries.coeff a (Rinv p₁ r) *
        PowerSeries.coeff b (PowerSeries.evalNegHom (Rinv p₂ r)))]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
  have hsum : ∑ r : B, PowerSeries.coeff n (Rinv p₁ r * (Rinv.map PowerSeries.evalNegHom)ᵀ r p₂) =
      (-1 : R) ^ n * ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k *
        ∑ r : B, PowerSeries.coeff k (Rinv p₁ r) * PowerSeries.coeff (n - k) (Rinv p₂ r) := by
    simp_rw [hcoeff]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [neg_one_pow_mul_eq_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
  rw [hsum] at hentry
  have hmul := congrArg (fun x : R ↦ (-1 : R) ^ n * x) hentry
  rw [← mul_assoc, neg_one_pow_mul_self, one_mul] at hmul
  rw [hmul]; split_ifs with hn0 <;> simp [hn0]

/-- **Exact coefficientwise generating-series division identity**. -/
theorem giventalEdgeCoeff_mul_add_coeff {Rinv : Matrix B B (PowerSeries R)}
    (hR : IsSymplecticRMatrix Rinv) (p₁ p₂ : B) (m n : ℕ) :
    (if 1 ≤ m then giventalEdgeCoeff Rinv p₁ p₂ (m - 1) n else 0) +
        (if 1 ≤ n then giventalEdgeCoeff Rinv p₁ p₂ m (n - 1) else 0) =
      (if m = 0 ∧ n = 0 then (if p₁ = p₂ then (1 : R) else 0) else 0) -
        ∑ r : B, PowerSeries.coeff m (Rinv p₁ r) * PowerSeries.coeff n (Rinv p₂ r) := by
  let c : ℕ → ℕ → R := fun a b ↦
    ∑ r : B, PowerSeries.coeff a (Rinv p₁ r) * PowerSeries.coeff b (Rinv p₂ r)
  have h01 : ¬ (1 ≤ 0) := by omega
  cases m with
  | zero =>
    cases n with
    | zero =>
      have h0 := symplectic_alt_sum hR p₁ p₂ 0; rw [Finset.sum_range_one] at h0
      simp only [pow_zero, one_mul, Nat.sub_zero, ↓reduceIte] at h0
      simp only [h01, ↓reduceIte, add_zero, and_self]; rw [← h0, sub_self]
    | succ b =>
      have hb := symplectic_alt_sum hR p₁ p₂ (b + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hb; rw [Finset.sum_range_succ'] at hb
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at hb
      simp only [h01, ↓reduceIte, zero_add, Nat.le_add_left, Nat.add_sub_cancel,
        Nat.succ_ne_zero, and_false, zero_sub, giventalEdgeCoeff_def]
      exact eq_neg_of_add_eq_zero_left hb
  | succ a =>
    cases n with
    | zero =>
      simp [h01, giventalEdgeCoeff_def]
    | succ b =>
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero, false_and,
        zero_sub]
      rw [giventalEdgeCoeff_def, giventalEdgeCoeff_def, Finset.sum_range_succ']
      have hcancel : (∑ j ∈ Finset.range (b + 1),
            (-1 : R) ^ (j + 1 + 1) * c (a + (j + 1) + 1) (b + 1 - (j + 1))) +
          ∑ j ∈ Finset.range (b + 1), (-1 : R) ^ (j + 1) * c (a + 1 + j + 1) (b - j) = 0 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j _ ↦ by
          rw [show a + (j + 1) + 1 = a + 1 + j + 1 by omega,
            show b + 1 - (j + 1) = b - j by omega, pow_succ]; ring
      change (∑ j ∈ Finset.range (b + 1),
            (-1 : R) ^ (j + 1 + 1) * c (a + (j + 1) + 1) (b + 1 - (j + 1))) +
          (-1 : R) ^ (0 + 1) * c (a + 0 + 1) (b + 1 - 0) +
          ∑ j ∈ Finset.range (b + 1), (-1 : R) ^ (j + 1) * c (a + 1 + j + 1) (b - j) =
        -c (a + 1) (b + 1)
      rw [add_right_comm, hcancel, zero_add]; simp

/-- **Exact bivariate generating-series division identity** in `PowerSeries (PowerSeries R)`. -/
theorem giventalEdgeSeries_mul_add {Rinv : Matrix B B (PowerSeries R)}
    (hR : IsSymplecticRMatrix Rinv) (p₁ p₂ : B) :
    (PowerSeries.C PowerSeries.X + PowerSeries.X) * giventalEdgeSeries Rinv p₁ p₂ =
      PowerSeries.C (PowerSeries.C (if p₁ = p₂ then (1 : R) else 0)) -
        ∑ r : B, PowerSeries.C (Rinv p₁ r) * (Rinv p₂ r).map PowerSeries.C := by
  ext n m; rw [add_mul, map_add, map_add, map_sub, map_sub, map_sum, map_sum]
  have h1 : PowerSeries.coeff m (PowerSeries.coeff n
      (PowerSeries.C PowerSeries.X * giventalEdgeSeries Rinv p₁ p₂)) =
      if 1 ≤ m then giventalEdgeCoeff Rinv p₁ p₂ (m - 1) n else 0 := by
    rw [PowerSeries.coeff_C_mul]
    cases m <;> simp [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul]
  have h2 : PowerSeries.coeff m (PowerSeries.coeff n
      (PowerSeries.X * giventalEdgeSeries Rinv p₁ p₂)) =
      if 1 ≤ n then giventalEdgeCoeff Rinv p₁ p₂ m (n - 1) else 0 := by
    cases n <;> simp [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul]
  have h3 : PowerSeries.coeff m (PowerSeries.coeff n
      (PowerSeries.C (PowerSeries.C (if p₁ = p₂ then (1 : R) else 0)))) =
      if m = 0 ∧ n = 0 then (if p₁ = p₂ then (1 : R) else 0) else 0 := by
    by_cases hp : p₁ = p₂ <;> cases n <;> cases m <;> simp [hp]
  have h4 : ∀ r : B, PowerSeries.coeff m (PowerSeries.coeff n
      (PowerSeries.C (Rinv p₁ r) * (Rinv p₂ r).map PowerSeries.C)) =
      PowerSeries.coeff m (Rinv p₁ r) * PowerSeries.coeff n (Rinv p₂ r) := fun r ↦ by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mul_C]
  rw [h1, h2, h3]; simp_rw [h4]; exact giventalEdgeCoeff_mul_add_coeff hR p₁ p₂ m n

/-- **Symmetry of the Givental edge bivector**:
$V^{p_1, p_2}_{b_1, b_2} = V^{p_2, p_1}_{b_2, b_1}$ for any symplectic matrix series `Rinv`. -/
theorem giventalEdgeCoeff_symm {Rinv : Matrix B B (PowerSeries R)}
    (hR : IsSymplecticRMatrix Rinv) (p₁ p₂ : B) (b₁ b₂ : ℕ) :
    giventalEdgeCoeff Rinv p₁ p₂ b₁ b₂ = giventalEdgeCoeff Rinv p₂ p₁ b₂ b₁ := by
  let c : ℕ → ℕ → R := fun a b ↦
    ∑ r : B, PowerSeries.coeff a (Rinv p₁ r) * PowerSeries.coeff b (Rinv p₂ r)
  have hsym := symplectic_alt_sum hR p₁ p₂ (b₁ + b₂ + 1)
  simp only [Nat.succ_ne_zero, ↓reduceIte] at hsym
  rw [show b₁ + b₂ + 1 + 1 = (b₁ + 1) + (b₂ + 1) by omega, Finset.sum_range_add] at hsym
  have hlow : (-1 : R) ^ b₁ * ∑ k ∈ Finset.range (b₁ + 1),
        (-1 : R) ^ k * c k (b₁ + b₂ + 1 - k) = -giventalEdgeCoeff Rinv p₂ p₁ b₂ b₁ := by
    rw [giventalEdgeCoeff_def, ← Finset.sum_range_reflect
      (fun k ↦ (-1 : R) ^ k * c k (b₁ + b₂ + 1 - k)) (b₁ + 1), Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hib : i ≤ b₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show b₁ + 1 - 1 - i = b₁ - i by omega,
      show b₁ + b₂ + 1 - (b₁ - i) = b₂ + i + 1 by omega,
      show c (b₁ - i) (b₂ + i + 1) = ∑ r : B, PowerSeries.coeff (b₂ + i + 1) (Rinv p₂ r) *
        PowerSeries.coeff (b₁ - i) (Rinv p₁ r) from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      ← mul_assoc, neg_one_pow_mul_eq_sub (Nat.sub_le b₁ i), Nat.sub_sub_self hib,
      show (-1 : R) ^ i = -((-1 : R) ^ (i + 1)) by rw [pow_succ]; ring]; ring
  have hhigh : (-1 : R) ^ b₁ * ∑ j ∈ Finset.range (b₂ + 1),
        (-1 : R) ^ (b₁ + 1 + j) * c (b₁ + 1 + j) (b₁ + b₂ + 1 - (b₁ + 1 + j)) =
      giventalEdgeCoeff Rinv p₁ p₂ b₁ b₂ := by
    rw [giventalEdgeCoeff_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show b₁ + 1 + j = b₁ + j + 1 by omega, show b₁ + b₂ + 1 - (b₁ + j + 1) = b₂ - j by omega,
      ← mul_assoc, show (-1 : R) ^ b₁ * (-1 : R) ^ (b₁ + j + 1) = (-1 : R) ^ (j + 1) by
        rw [add_assoc, pow_add, ← mul_assoc, neg_one_pow_mul_self, one_mul]]
  have hmul : (-1 : R) ^ b₁ *
      ((∑ k ∈ Finset.range (b₁ + 1), (-1 : R) ^ k * c k (b₁ + b₂ + 1 - k)) +
        ∑ j ∈ Finset.range (b₂ + 1),
          (-1 : R) ^ (b₁ + 1 + j) * c (b₁ + 1 + j) (b₁ + b₂ + 1 - (b₁ + 1 + j))) = 0 := by
    simpa [c] using congrArg (fun x : R ↦ (-1 : R) ^ b₁ * x) hsym
  rw [mul_add, hlow, hhigh] at hmul
  exact eq_of_sub_eq_zero (by rw [sub_eq_neg_add]; exact hmul)

/-- `[Nontrivial]` positive and negative witnesses for `IsSymplecticRMatrix` on `Fin 2` over `ℚ`. -/
private theorem exists_isSymplecticRMatrix_witness :
    (∃ M : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ), M ≠ 1 ∧ IsSymplecticRMatrix M) ∧
    (∃ M : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ), ¬ IsSymplecticRMatrix M) := by
  refine ⟨⟨Matrix.of ![![0, (1 : PowerSeries ℚ)], ![1, 0]], ?_, ?_⟩,
    ⟨Matrix.of ![![1 + PowerSeries.X, (0 : PowerSeries ℚ)], ![0, 1]], ?_⟩⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ) ↦ M 0 0) h; simp at h00
  · rw [isSymplecticRMatrix_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h; rw [isSymplecticRMatrix_iff] at h
    have h00 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ) ↦ PowerSeries.coeff 2 (M 0 0)) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_one,
      PowerSeries.evalNegHom_X, map_zero, mul_zero, add_zero, Matrix.one_apply_eq,
      PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte] at h00
    rw [show (1 + PowerSeries.X) * (1 + -PowerSeries.X : PowerSeries ℚ) =
        1 - PowerSeries.X ^ 2 by ring,
      map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow] at h00
    norm_num at h00

end EdgeBivector

/-! ### 3. Givental--Teleman action, finite-sum vertex and graph contributions -/

/-- Coefficient specification of a **Givental--Teleman semisimple CohFT graph-sum action** over
a ring `R` with semisimple basis index type `B`. -/
@[ext]
structure GiventalAction (R : Type*) (B : Type*) where
  /-- Inverse square-root idempotent norm $\Delta_p^{-1/2}$ at basis label `p`. -/
  normFactor : B → R
  /-- Translation vector coefficient $T_{p, i}$ at basis label `p` and descendant degree `i`. -/
  transCoeff : B → ℕ → R
  /-- Edge bivector coefficient $V^{p_1, p_2}_{b_1, b_2}$. -/
  edgeCoeff : B → B → ℕ → ℕ → R
  /-- Leg insertion coefficient $L_{c, p}^a$ for input label `c`, vertex label `p`, degree `a`. -/
  legCoeff : B → B → ℕ → R

namespace GiventalAction

variable {R S B : Type*}

/-- Pushforward of a `GiventalAction` along a coefficient map `φ : R → S`. -/
@[expose] def map (data : GiventalAction R B) (φ : R → S) : GiventalAction S B :=
  ⟨fun p ↦ φ (data.normFactor p), fun p i ↦ φ (data.transCoeff p i),
    fun p₁ p₂ b₁ b₂ ↦ φ (data.edgeCoeff p₁ p₂ b₁ b₂), fun c p a ↦ φ (data.legCoeff c p a)⟩

@[simp, grind =] theorem map_normFactor (d : GiventalAction R B) (φ : R → S) (p : B) :
    (d.map φ).normFactor p = φ (d.normFactor p) := rfl

@[simp, grind =] theorem map_transCoeff (d : GiventalAction R B) (φ : R → S) (p : B) (i : ℕ) :
    (d.map φ).transCoeff p i = φ (d.transCoeff p i) := rfl

@[simp, grind =] theorem map_edgeCoeff (d : GiventalAction R B) (φ : R → S) (p₁ p₂ : B)
    (b₁ b₂ : ℕ) : (d.map φ).edgeCoeff p₁ p₂ b₁ b₂ = φ (d.edgeCoeff p₁ p₂ b₁ b₂) := rfl

@[simp, grind =] theorem map_legCoeff (d : GiventalAction R B) (φ : R → S) (c p : B) (a : ℕ) :
    (d.map φ).legCoeff c p a = φ (d.legCoeff c p a) := rfl

section OfRMatrix

variable [CommRing R] [Fintype B] (nF : B → R) (tC : B → ℕ → R) (Rinv : Matrix B B (PowerSeries R))

/-- Construct a `GiventalAction` from a formal matrix series `Rinv : Matrix B B (PowerSeries R)`
using `giventalEdgeCoeff Rinv` on edges and `PowerSeries.coeff a (Rinv p c)` on legs. -/
@[expose] noncomputable def ofRMatrix : GiventalAction R B :=
  ⟨nF, tC, giventalEdgeCoeff Rinv, fun c p a ↦ PowerSeries.coeff a (Rinv p c)⟩

@[simp, grind =] theorem ofRMatrix_normFactor (p : B) :
    (ofRMatrix nF tC Rinv).normFactor p = nF p := rfl

@[simp, grind =] theorem ofRMatrix_transCoeff (p : B) (i : ℕ) :
    (ofRMatrix nF tC Rinv).transCoeff p i = tC p i := rfl

@[simp, grind =] theorem ofRMatrix_edgeCoeff (p₁ p₂ : B) (b₁ b₂ : ℕ) :
    (ofRMatrix nF tC Rinv).edgeCoeff p₁ p₂ b₁ b₂ = giventalEdgeCoeff Rinv p₁ p₂ b₁ b₂ := rfl

@[simp, grind =] theorem ofRMatrix_legCoeff (c p : B) (a : ℕ) :
    (ofRMatrix nF tC Rinv).legCoeff c p a = PowerSeries.coeff a (Rinv p c) := rfl

end OfRMatrix

end GiventalAction

section GraphSum

variable {R : Type*} [CommRing R] [Algebra ℚ R] {B : Type*} {ι : Type*} [Fintype ι]

/-- Truncated Givental--Teleman **vertex contribution** at vertex `v` summing $0 \le k \le K$
translation insertions with $2 \le i_j < I_{\max}$. -/
@[expose] def giventalVertexContTrunc (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (v : G.Vertex) (p : B) (A : GiventalFlag G → ℕ) (K Imax : ℕ) : R :=
  ∑ k ∈ Finset.range (K + 1), algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
    data.normFactor p ^ (2 * G.genus v + (vertexFlags G v).card + k - 2) *
    ∑ i ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Ico 2 Imax),
      (∏ j : Fin k, data.transCoeff p (i j)) *
        algebraMap ℚ R (wittenKontsevichPsiFun (G.genus v)
          (Sum.elim (fun f : {f // f ∈ vertexFlags G v} ↦ A f.1) i))

lemma giventalVertexContTrunc_def (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (v : G.Vertex) (p : B) (A : GiventalFlag G → ℕ) (K Imax : ℕ) :
    giventalVertexContTrunc data G v p A K Imax =
      ∑ k ∈ Finset.range (K + 1), algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        data.normFactor p ^ (2 * G.genus v + (vertexFlags G v).card + k - 2) *
        ∑ i ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Ico 2 Imax),
          (∏ j : Fin k, data.transCoeff p (i j)) *
            algebraMap ℚ R (wittenKontsevichPsiFun (G.genus v)
              (Sum.elim (fun f : {f // f ∈ vertexFlags G v} ↦ A f.1) i)) := rfl

/-- Canonical finite-sum Givental--Teleman **vertex contribution** at vertex `v`. -/
@[expose] def giventalVertexCont (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (v : G.Vertex) (p : B) (A : GiventalFlag G → ℕ) : R :=
  giventalVertexContTrunc data G v p A (vertexModuliDim G v) (vertexModuliDim G v + 2)

lemma giventalVertexCont_def (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (v : G.Vertex) (p : B) (A : GiventalFlag G → ℕ) :
    giventalVertexCont data G v p A =
      giventalVertexContTrunc data G v p A (vertexModuliDim G v) (vertexModuliDim G v + 2) := rfl

private lemma vertexPsi_bounds_of_ne_zero (G : TauCeti.DualGraph ι) (v : G.Vertex)
    (A : GiventalFlag G → ℕ) {k : ℕ} {i : Fin k → ℕ} (hi : ∀ j : Fin k, 2 ≤ i j)
    (hne : wittenKontsevichPsiFun (G.genus v)
      (Sum.elim (fun f : {f // f ∈ vertexFlags G v} ↦ A f.1) i) ≠ 0) :
    3 ≤ 2 * G.genus v + (vertexFlags G v).card ∧
      (∑ f ∈ vertexFlags G v, A f) + (∑ j : Fin k, i j) + 3 =
        3 * G.genus v + (vertexFlags G v).card + k ∧
      k ≤ vertexModuliDim G v ∧ (∑ f ∈ vertexFlags G v, A f) ≤ vertexModuliDim G v ∧
      ∀ j : Fin k, i j < vertexModuliDim G v + 2 := by
  have hcard : Fintype.card ({f // f ∈ vertexFlags G v} ⊕ Fin k) = (vertexFlags G v).card + k := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  have hstab : ¬ (2 * G.genus v + ((vertexFlags G v).card + k) ≤ 2) := fun h ↦
    hne (wittenKontsevichPsiFun_of_unstable (by rwa [hcard]) _)
  have hsum_eq : ∑ x : {f // f ∈ vertexFlags G v} ⊕ Fin k,
      Sum.elim (fun f : {f // f ∈ vertexFlags G v} ↦ A f.1) i x =
      (∑ f ∈ vertexFlags G v, A f) + ∑ j : Fin k, i j := by
    rw [Fintype.sum_sum_type]; simp [Finset.sum_attach]
  have hdim : (∑ f ∈ vertexFlags G v, A f) + (∑ j : Fin k, i j) + 3 =
      3 * G.genus v + (vertexFlags G v).card + k := by
    by_contra hne_dim; exact hne (wittenKontsevichPsiFun_of_sum_ne (by rw [hsum_eq, hcard]; omega))
  have h2k : 2 * k ≤ ∑ j : Fin k, i j :=
    calc 2 * k = ∑ _ : Fin k, 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin k, i j := Finset.sum_le_sum fun j _ ↦ hi j
  have h3le : 3 ≤ 2 * G.genus v + (vertexFlags G v).card := by
    by_contra hlt; by_cases hg0 : G.genus v = 0
    · omega
    · have : G.genus v = 1 := by omega
      have : (vertexFlags G v).card = 0 := by omega
      omega
  refine ⟨h3le, hdim, by rw [vertexModuliDim_def]; omega, by rw [vertexModuliDim_def]; omega,
    fun j₀ ↦ ?_⟩
  have hsplit := (Finset.add_sum_erase Finset.univ i (Finset.mem_univ j₀)).symm
  have her : 2 * (k - 1) ≤ ∑ j ∈ Finset.univ.erase j₀, i j :=
    calc 2 * (k - 1) = ∑ _ ∈ Finset.univ.erase j₀, 2 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ j₀), mul_comm]
      _ ≤ ∑ j ∈ Finset.univ.erase j₀, i j := Finset.sum_le_sum fun j _ ↦ hi j
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (Fin.pos j₀).ne'
  rw [vertexModuliDim_def]; omega

private lemma giventalVertexCont_eq_zero_of_forall_psi_zero (data : GiventalAction R B)
    (G : TauCeti.DualGraph ι) (v : G.Vertex) (p : B) (A : GiventalFlag G → ℕ)
    (hpsi : ∀ (k : ℕ) (i : Fin k → ℕ), (∀ j, 2 ≤ i j) →
      wittenKontsevichPsiFun (G.genus v)
        (Sum.elim (fun f : {f // f ∈ vertexFlags G v} ↦ A f.1) i) = 0) :
    giventalVertexCont data G v p A = 0 := by
  rw [giventalVertexCont_def, giventalVertexContTrunc_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Finset.sum_eq_zero fun i hi ↦ by
    rw [hpsi k i fun j ↦ (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hi) j)).1,
      map_zero, mul_zero], mul_zero]

/-- **Exact truncation / finiteness theorem for vertex contributions**. -/
theorem giventalVertexCont_eq_trunc (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (v : G.Vertex) (p : B) (A : GiventalFlag G → ℕ) {K Imax : ℕ}
    (hK : vertexModuliDim G v ≤ K) (hI : vertexModuliDim G v + 2 ≤ Imax) :
    giventalVertexContTrunc data G v p A K Imax = giventalVertexCont data G v p A := by
  rw [giventalVertexCont_def, giventalVertexContTrunc_def, giventalVertexContTrunc_def]; symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.succ_le_succ hK)) ?_ ?_
  · intro k hk
    have hkgt : vertexModuliDim G v < k := by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk; omega
    rw [Finset.sum_eq_zero fun i hi ↦ by
      have hi2 : ∀ j : Fin k, 2 ≤ i j := fun j ↦
        (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hi) j)).1
      have hpsi0 : wittenKontsevichPsiFun (G.genus v)
          (Sum.elim (fun f : {f // f ∈ vertexFlags G v} ↦ A f.1) i) = 0 := by
        by_contra hne; have := (vertexPsi_bounds_of_ne_zero G v A hi2 hne).2.2.1; omega
      rw [hpsi0, map_zero, mul_zero], mul_zero]
  · intro k _; congr 1
    refine Finset.sum_subset_zero_on_sdiff (fun i hi ↦ Fintype.mem_piFinset.mpr fun j ↦
      Finset.Ico_subset_Ico_right hI (Fintype.mem_piFinset.mp hi j)) ?_ (fun _ _ ↦ rfl)
    intro i hi; rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hi
    have hi2 : ∀ j : Fin k, 2 ≤ i j := fun j ↦ (Finset.mem_Ico.mp (hi.1 j)).1
    have hpsi0 : wittenKontsevichPsiFun (G.genus v)
        (Sum.elim (fun f : {f // f ∈ vertexFlags G v} ↦ A f.1) i) = 0 := by
      by_contra hne; exact hi.2 fun j ↦ Finset.mem_Ico.mpr
        ⟨hi2 j, (vertexPsi_bounds_of_ne_zero G v A hi2 hne).2.2.2.2 j⟩
    rw [hpsi0, map_zero, mul_zero]

/-- **Degree-bound vanishing at a vertex**. -/
theorem giventalVertexCont_eq_zero_of_sum_gt (data : GiventalAction R B)
    (G : TauCeti.DualGraph ι) (v : G.Vertex) (p : B) {A : GiventalFlag G → ℕ}
    (hA : vertexModuliDim G v < ∑ f ∈ vertexFlags G v, A f) :
    giventalVertexCont data G v p A = 0 :=
  giventalVertexCont_eq_zero_of_forall_psi_zero data G v p A fun _ _ hi2 ↦ by
    by_contra hne; have := (vertexPsi_bounds_of_ne_zero G v A hi2 hne).2.2.2.1; omega

/-- **Unstable-vertex vanishing**. -/
theorem giventalVertexCont_eq_zero_of_unstable (data : GiventalAction R B)
    (G : TauCeti.DualGraph ι) (v : G.Vertex) (p : B) (A : GiventalFlag G → ℕ)
    (hu : 2 * G.genus v + (vertexFlags G v).card ≤ 2) :
    giventalVertexCont data G v p A = 0 :=
  giventalVertexCont_eq_zero_of_forall_psi_zero data G v p A fun _ _ hi2 ↦ by
    by_contra hne; have := (vertexPsi_bounds_of_ne_zero G v A hi2 hne).1; omega

/-- Flag-level Givental--Teleman **decorated graph contribution** at flag degrees `A`. -/
@[expose] def giventalGraphFlagCont (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (p : G.Vertex → B) (c : ι → B) (A : GiventalFlag G → ℕ) : R :=
  (∏ v : G.Vertex, giventalVertexCont data G v (p v) A) *
    (∏ e : G.Edge, data.edgeCoeff (p (G.endpoint e 0)) (p (G.endpoint e 1))
      (A (.inr (e, 0))) (A (.inr (e, 1)))) *
    (∏ i : ι, data.legCoeff (c i) (p (G.marking i)) (A (.inl i)))

lemma giventalGraphFlagCont_def (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (p : G.Vertex → B) (c : ι → B) (A : GiventalFlag G → ℕ) :
    giventalGraphFlagCont data G p c A =
      (∏ v : G.Vertex, giventalVertexCont data G v (p v) A) *
        (∏ e : G.Edge, data.edgeCoeff (p (G.endpoint e 0)) (p (G.endpoint e 1))
          (A (.inr (e, 0))) (A (.inr (e, 1)))) *
        (∏ i : ι, data.legCoeff (c i) (p (G.marking i)) (A (.inl i))) := rfl

/-- Vanishing of `giventalGraphFlagCont` whenever any flag exceeds its vertex moduli dimension. -/
theorem giventalGraphFlagCont_eq_zero_of_gt (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (p : G.Vertex → B) (c : ι → B) {A : GiventalFlag G → ℕ} {f : GiventalFlag G}
    (hf : vertexModuliDim G (giventalFlagVertex G f) < A f) :
    giventalGraphFlagCont data G p c A = 0 := by
  let v := giventalFlagVertex G f
  have hle : A f ≤ ∑ f' ∈ vertexFlags G v, A f' :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_vertexFlags.mpr rfl)
  rw [giventalGraphFlagCont_def, Finset.prod_eq_zero (Finset.mem_univ v)
    (giventalVertexCont_eq_zero_of_sum_gt data G v (p v) (lt_of_lt_of_le hf hle)),
    zero_mul, zero_mul]

/-- Any unstable dual graph has identically zero flag-level contribution. -/
theorem giventalGraphFlagCont_eq_zero_of_not_isStable (data : GiventalAction R B)
    {G : TauCeti.DualGraph ι} (hG : ¬ G.IsStable) (p : G.Vertex → B) (c : ι → B)
    (A : GiventalFlag G → ℕ) : giventalGraphFlagCont data G p c A = 0 := by
  rw [G.isStable_iff] at hG; push Not at hG; obtain ⟨v, hv⟩ := hG
  rw [G.logCanonicalDegree_def] at hv
  have hu : 2 * G.genus v + (vertexFlags G v).card ≤ 2 := by rw [card_vertexFlags]; omega
  rw [giventalGraphFlagCont_def, Finset.prod_eq_zero (Finset.mem_univ v)
    (giventalVertexCont_eq_zero_of_unstable data G v (p v) A hu), zero_mul, zero_mul]

/-- **Finite support theorem**: only finitely many flag assignments have nonzero contribution. -/
theorem giventalGraphFlagSupport_finite (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (p : G.Vertex → B) (c : ι → B) :
    (Function.support (giventalGraphFlagCont data G p c)).Finite := by
  classical
  refine (Fintype.piFinset fun f : GiventalFlag G ↦
      Finset.range (vertexModuliDim G (giventalFlagVertex G f) + 1)).finite_toSet.subset
    fun A hA ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro f; rw [Finset.mem_range, Nat.lt_succ_iff]; by_contra hgt
  exact hA (giventalGraphFlagCont_eq_zero_of_gt data G p c (Nat.lt_of_not_ge hgt))

section DecidableGraphSum

variable [DecidableEq ι]

/-- Finite box of flag-degree assignments `A : GiventalFlag G → ℕ` with `∀ f, A f ≤ bound f`. -/
@[expose] def giventalFlagBox (G : TauCeti.DualGraph ι) (bound : GiventalFlag G → ℕ) :
    Finset (GiventalFlag G → ℕ) :=
  Fintype.piFinset fun f ↦ Finset.range (bound f + 1)

lemma giventalFlagBox_def (G : TauCeti.DualGraph ι) (bound : GiventalFlag G → ℕ) :
    giventalFlagBox G bound = Fintype.piFinset fun f ↦ Finset.range (bound f + 1) := rfl

@[simp, grind =] theorem mem_giventalFlagBox {G : TauCeti.DualGraph ι}
    {bound : GiventalFlag G → ℕ} {A : GiventalFlag G → ℕ} :
    A ∈ giventalFlagBox G bound ↔ ∀ f : GiventalFlag G, A f ≤ bound f := by
  simp [giventalFlagBox_def]

/-- Total Givental--Teleman **decorated graph contribution** at fixed vertex decoration `p` and
leg insertion `c`, summed over the canonical support box and divided by `|HalfEdgeAut G|`. -/
@[expose] def giventalGraphCont (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (p : G.Vertex → B) (c : ι → B) : R :=
  algebraMap ℚ R ((Fintype.card (TauCeti.DualGraph.HalfEdgeAut G) : ℚ)⁻¹) *
    ∑ A ∈ giventalFlagBox G (fun f ↦ vertexModuliDim G (giventalFlagVertex G f)),
      giventalGraphFlagCont data G p c A

lemma giventalGraphCont_def (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (p : G.Vertex → B) (c : ι → B) :
    giventalGraphCont data G p c =
      algebraMap ℚ R ((Fintype.card (TauCeti.DualGraph.HalfEdgeAut G) : ℚ)⁻¹) *
        ∑ A ∈ giventalFlagBox G (fun f ↦ vertexModuliDim G (giventalFlagVertex G f)),
          giventalGraphFlagCont data G p c A := rfl

/-- **Box-independence theorem**: summing over any larger finite box yields `giventalGraphCont`. -/
theorem giventalGraphCont_eq_of_le (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (p : G.Vertex → B) (c : ι → B) {bound : GiventalFlag G → ℕ}
    (hbound : ∀ f : GiventalFlag G, vertexModuliDim G (giventalFlagVertex G f) ≤ bound f) :
    giventalGraphCont data G p c =
      algebraMap ℚ R ((Fintype.card (TauCeti.DualGraph.HalfEdgeAut G) : ℚ)⁻¹) *
        ∑ A ∈ giventalFlagBox G bound, giventalGraphFlagCont data G p c A := by
  rw [giventalGraphCont_def]; congr 1
  refine Finset.sum_subset (fun A hA ↦ ?_) (fun A _ hnot ↦ ?_)
  · rw [mem_giventalFlagBox] at hA ⊢; exact fun f ↦ le_trans (hA f) (hbound f)
  · rw [mem_giventalFlagBox] at hnot; push Not at hnot
    obtain ⟨f, hf⟩ := hnot; exact giventalGraphFlagCont_eq_zero_of_gt data G p c hf

/-- **Uniform-cutoff box-independence** on any stable dual graph. -/
theorem giventalGraphCont_eq_of_uniform_bound (data : GiventalAction R B)
    {G : TauCeti.DualGraph ι} (hG : G.IsStable) (p : G.Vertex → B) (c : ι → B) {M : ℕ}
    (hM : 3 * G.arithmeticGenus + Fintype.card ι - 3 ≤ M) :
    giventalGraphCont data G p c =
      algebraMap ℚ R ((Fintype.card (TauCeti.DualGraph.HalfEdgeAut G) : ℚ)⁻¹) *
        ∑ A ∈ giventalFlagBox G (fun _ ↦ M), giventalGraphFlagCont data G p c A := by
  refine giventalGraphCont_eq_of_le data G p c fun f ↦ ?_
  have hle : vertexModuliDim G (giventalFlagVertex G f) ≤ ∑ v : G.Vertex, vertexModuliDim G v :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have hsum := sum_vertexModuliDim_add_card_edge hG; omega

/-- Every unstable dual graph has zero Givental--Teleman graph contribution. -/
theorem giventalGraphCont_of_not_isStable (data : GiventalAction R B)
    {G : TauCeti.DualGraph ι} (hG : ¬ G.IsStable) (p : G.Vertex → B) (c : ι → B) :
    giventalGraphCont data G p c = 0 := by
  rw [giventalGraphCont_def,
    Finset.sum_eq_zero fun A _ ↦ giventalGraphFlagCont_eq_zero_of_not_isStable data hG p c A,
    mul_zero]

/-- Total Givental--Teleman **undecorated graph contribution**, summed over `p : G.Vertex → B`. -/
@[expose] def giventalSumGraphCont [Fintype B] (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (c : ι → B) : R :=
  ∑ p : G.Vertex → B, giventalGraphCont data G p c

lemma giventalSumGraphCont_def [Fintype B] (data : GiventalAction R B) (G : TauCeti.DualGraph ι)
    (c : ι → B) :
    giventalSumGraphCont data G c = ∑ p : G.Vertex → B, giventalGraphCont data G p c := rfl

end DecidableGraphSum

end GraphSum

/-! ### 4. Functoriality, isomorphism invariance, gauge rescaling, and subalgebra closure -/

section Functoriality

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  {B : Type*} {ι : Type*} [Fintype ι]

/-- Functoriality of `giventalVertexCont` along any `ℚ`-algebra homomorphism `φ : R →ₐ[ℚ] S`. -/
theorem map_giventalVertexCont (φ : R →ₐ[ℚ] S) (data : GiventalAction R B)
    (G : TauCeti.DualGraph ι) (v : G.Vertex) (p : B) (A : GiventalFlag G → ℕ) :
    φ (giventalVertexCont data G v p A) = giventalVertexCont (data.map φ) G v p A := by
  rw [giventalVertexCont_def, giventalVertexCont_def, giventalVertexContTrunc_def,
    giventalVertexContTrunc_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, φ.commutes, map_pow, map_sum]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_prod, φ.commutes]; rfl

/-- Functoriality of `giventalGraphFlagCont` along `φ : R →ₐ[ℚ] S`. -/
theorem map_giventalGraphFlagCont (φ : R →ₐ[ℚ] S) (data : GiventalAction R B)
    (G : TauCeti.DualGraph ι) (p : G.Vertex → B) (c : ι → B) (A : GiventalFlag G → ℕ) :
    φ (giventalGraphFlagCont data G p c A) = giventalGraphFlagCont (data.map φ) G p c A := by
  rw [giventalGraphFlagCont_def, giventalGraphFlagCont_def, map_mul, map_mul,
    map_prod, map_prod, map_prod]
  simp_rw [map_giventalVertexCont, GiventalAction.map_edgeCoeff, GiventalAction.map_legCoeff]

/-- **Ring-homomorphism functoriality** of `giventalGraphCont` along `φ : R →ₐ[ℚ] S`. -/
theorem map_giventalGraphCont [DecidableEq ι] (φ : R →ₐ[ℚ] S) (data : GiventalAction R B)
    (G : TauCeti.DualGraph ι) (p : G.Vertex → B) (c : ι → B) :
    φ (giventalGraphCont data G p c) = giventalGraphCont (data.map φ) G p c := by
  rw [giventalGraphCont_def, giventalGraphCont_def, map_mul, φ.commutes, map_sum]; congr 1
  exact Finset.sum_congr rfl fun A _ ↦ map_giventalGraphFlagCont φ data G p c A

/-- Ring-homomorphism functoriality of `giventalSumGraphCont` along `φ : R →ₐ[ℚ] S`. -/
theorem map_giventalSumGraphCont [DecidableEq ι] [Fintype B] (φ : R →ₐ[ℚ] S)
    (data : GiventalAction R B) (G : TauCeti.DualGraph ι) (c : ι → B) :
    φ (giventalSumGraphCont data G c) = giventalSumGraphCont (data.map φ) G c := by
  rw [giventalSumGraphCont_def, giventalSumGraphCont_def, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ map_giventalGraphCont φ data G p c

end Functoriality

section IsoInvariance

private lemma exists_isoBranchPerm {ι : Type*} {G H : TauCeti.DualGraph ι} (f : G.Iso H)
    (e : G.Edge) :
    ∃ τ : Equiv.Perm (Fin 2), (τ = 1 ∨ τ = Fin.revPerm) ∧
      ∀ s : Fin 2, H.endpoint (f.edgeEquiv e) (τ s) = f.vertexEquiv (G.endpoint e s) := by
  obtain ⟨j, hj0, hj1⟩ := f.exists_endpoint_edgeEquiv e 0
  fin_cases j
  · refine ⟨1, .inl rfl, fun s ↦ ?_⟩; fin_cases s; exacts [hj0, hj1]
  · refine ⟨Fin.revPerm, .inr rfl, fun s ↦ ?_⟩; fin_cases s; exacts [hj0, hj1]

private noncomputable def isoBranchPerm {ι : Type*} {G H : TauCeti.DualGraph ι} (f : G.Iso H)
    (e : G.Edge) : Equiv.Perm (Fin 2) := (exists_isoBranchPerm f e).choose

private lemma isoBranchPerm_dichotomy {ι : Type*} {G H : TauCeti.DualGraph ι} (f : G.Iso H)
    (e : G.Edge) : isoBranchPerm f e = 1 ∨ isoBranchPerm f e = Fin.revPerm :=
  (exists_isoBranchPerm f e).choose_spec.1

private lemma endpoint_isoBranchPerm {ι : Type*} {G H : TauCeti.DualGraph ι} (f : G.Iso H)
    (e : G.Edge) (s : Fin 2) :
    H.endpoint (f.edgeEquiv e) (isoBranchPerm f e s) = f.vertexEquiv (G.endpoint e s) :=
  (exists_isoBranchPerm f e).choose_spec.2 s

private noncomputable def isoFlagEquiv {ι : Type*} {G H : TauCeti.DualGraph ι} (f : G.Iso H) :
    GiventalFlag G ≃ GiventalFlag H where
  toFun | .inl i => .inl i | .inr (e, s) => .inr (f.edgeEquiv e, isoBranchPerm f e s)
  invFun
    | .inl i => .inl i
    | .inr (e', s') => .inr (f.edgeEquiv.symm e', (isoBranchPerm f (f.edgeEquiv.symm e')).symm s')
  left_inv | .inl _ => rfl | .inr _ => by simp
  right_inv | .inl _ => rfl | .inr _ => by simp

private lemma giventalFlagVertex_isoFlagEquiv {ι : Type*} {G H : TauCeti.DualGraph ι}
    (f : G.Iso H) (fl : GiventalFlag G) :
    giventalFlagVertex H (isoFlagEquiv f fl) = f.vertexEquiv (giventalFlagVertex G fl) := by
  cases fl with
  | inl i => exact (f.vertexEquiv_marking i).symm
  | inr es => exact endpoint_isoBranchPerm f es.1 es.2

private lemma card_vertexFlags_iso {ι : Type*} [Fintype ι] {G H : TauCeti.DualGraph ι}
    (f : G.Iso H) (v : G.Vertex) :
    (vertexFlags H (f.vertexEquiv v)).card = (vertexFlags G v).card := by
  rw [card_vertexFlags, card_vertexFlags, f.valence_vertexEquiv, f.numMarkings_vertexEquiv]

private lemma vertexModuliDim_iso {ι : Type*} [Fintype ι] {G H : TauCeti.DualGraph ι}
    (f : G.Iso H) (v : G.Vertex) :
    vertexModuliDim H (f.vertexEquiv v) = vertexModuliDim G v := by
  rw [vertexModuliDim_def, vertexModuliDim_def, f.genus_vertexEquiv, card_vertexFlags_iso]

private lemma card_halfEdgeAut_eq_of_iso {ι : Type*} [Fintype ι] {G H : TauCeti.DualGraph ι}
    (f : G.Iso H) :
    Fintype.card (TauCeti.DualGraph.HalfEdgeAut G) =
      Fintype.card (TauCeti.DualGraph.HalfEdgeAut H) := by
  have hloop : G.loopFinset.card = H.loopFinset.card := by
    rw [TauCeti.DualGraph.loopFinset_def, TauCeti.DualGraph.loopFinset_def,
      Finset.card_filter, Finset.card_filter, ← f.edgeEquiv.sum_comp]
    exact Finset.sum_congr rfl fun e _ ↦ by
      simp only [← TauCeti.DualGraph.isLoop_iff, f.isLoop_edgeEquiv_iff]
  have hiso : Nat.card (G.Iso G) = Nat.card (H.Iso H) :=
    Nat.card_congr ⟨fun g ↦ f.symm.trans (g.trans f), fun h ↦ f.trans (h.trans f.symm),
      fun g ↦ by ext <;> simp, fun h ↦ by ext <;> simp⟩
  have hG := TauCeti.DualGraph.card_halfEdgeAut G; have hH := TauCeti.DualGraph.card_halfEdgeAut H
  rw [Nat.card_eq_fintype_card] at hG hH; rw [hG, hH, hloop, hiso]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {B : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Dual-graph isomorphism invariance** of `giventalGraphCont` for any action with symmetric edge
bivector coefficients ($V^{p_1, p_2}_{b_1, b_2} = V^{p_2, p_1}_{b_2, b_1}$). -/
theorem giventalGraphCont_eq_of_iso (data : GiventalAction R B)
    (hsym : ∀ p₁ p₂ b₁ b₂, data.edgeCoeff p₁ p₂ b₁ b₂ = data.edgeCoeff p₂ p₁ b₂ b₁)
    {G H : TauCeti.DualGraph ι} (f : G.Iso H) (p : H.Vertex → B) (c : ι → B) :
    giventalGraphCont data G (p ∘ f.vertexEquiv) c = giventalGraphCont data H p c := by
  rw [giventalGraphCont_def, giventalGraphCont_def, card_halfEdgeAut_eq_of_iso f]; congr 1
  let eA : (GiventalFlag H → ℕ) ≃ (GiventalFlag G → ℕ) :=
    Equiv.arrowCongr (isoFlagEquiv f).symm (.refl ℕ)
  have hbox : giventalFlagBox G (fun fl ↦ vertexModuliDim G (giventalFlagVertex G fl)) =
      (giventalFlagBox H (fun fl ↦
        vertexModuliDim H (giventalFlagVertex H fl))).map eA.toEmbedding := by
    ext A; simp only [mem_giventalFlagBox, Finset.mem_map_equiv]
    refine ⟨fun h fl ↦ ?_, fun h fl ↦ ?_⟩
    · have hv := giventalFlagVertex_isoFlagEquiv f ((isoFlagEquiv f).symm fl)
      rw [Equiv.apply_symm_apply] at hv
      simpa [eA, Equiv.arrowCongr_symm, hv, vertexModuliDim_iso] using h ((isoFlagEquiv f).symm fl)
    · simpa [eA, Equiv.arrowCongr_symm, giventalFlagVertex_isoFlagEquiv, vertexModuliDim_iso] using
        h (isoFlagEquiv f fl)
  rw [hbox, Finset.sum_map]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [giventalGraphFlagCont_def, giventalGraphFlagCont_def]; congr 1
  · congr 1
    · rw [← f.vertexEquiv.prod_comp]; refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [giventalVertexCont_def, giventalVertexCont_def, vertexModuliDim_iso,
        giventalVertexContTrunc_def, giventalVertexContTrunc_def, f.genus_vertexEquiv,
        card_vertexFlags_iso]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2
      let ev : {fl // fl ∈ vertexFlags G v} ≃ {fl // fl ∈ vertexFlags H (f.vertexEquiv v)} :=
        (isoFlagEquiv f).subtypeEquiv fun fl ↦ by
          rw [mem_vertexFlags, mem_vertexFlags, giventalFlagVertex_isoFlagEquiv,
            f.vertexEquiv.injective.eq_iff]
      rw [← wittenKontsevichPsiFun_comp_equiv (G.genus v) (Equiv.sumCongr ev (Equiv.refl (Fin k)))]
      congr 1; ext x; cases x <;> rfl
    · rw [← f.edgeEquiv.prod_comp]; refine Finset.prod_congr rfl fun e _ ↦ ?_
      change data.edgeCoeff (p (f.vertexEquiv (G.endpoint e 0)))
          (p (f.vertexEquiv (G.endpoint e 1)))
          (A (.inr (f.edgeEquiv e, isoBranchPerm f e 0)))
          (A (.inr (f.edgeEquiv e, isoBranchPerm f e 1))) = _
      rw [← endpoint_isoBranchPerm f e 0, ← endpoint_isoBranchPerm f e 1]
      rcases isoBranchPerm_dichotomy f e with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; exact hsym _ _ _ _
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    change data.legCoeff (c i) (p (f.vertexEquiv (G.marking i))) (A (.inl i)) = _
    rw [f.vertexEquiv_marking]

/-- **Dual-graph isomorphism invariance** of the undecorated sum `giventalSumGraphCont`. -/
theorem giventalSumGraphCont_eq_of_iso [Fintype B] (data : GiventalAction R B)
    (hsym : ∀ p₁ p₂ b₁ b₂, data.edgeCoeff p₁ p₂ b₁ b₂ = data.edgeCoeff p₂ p₁ b₂ b₁)
    {G H : TauCeti.DualGraph ι} (f : G.Iso H) (c : ι → B) :
    giventalSumGraphCont data G c = giventalSumGraphCont data H c := by
  rw [giventalSumGraphCont_def, giventalSumGraphCont_def,
    ← (Equiv.arrowCongr f.vertexEquiv.symm (Equiv.refl B)).sum_comp]
  exact Finset.sum_congr rfl fun p _ ↦ giventalGraphCont_eq_of_iso data hsym f p c

end IsoInvariance

section Rescaling

variable {S : Type*} [CommRing S] [Algebra ℚ S] {B : Type*} {ι : Type*} [Fintype ι]
  (data₁ data₂ : GiventalAction S B) (α : Sˣ) (β : S)

/-- **Vertex-level gauge rescaling**: absorbing the incident flag powers
$\beta^{\sum_{f \in F(v)} A(f)}$ factors out
$(\alpha^{-1})^{2 g(v) + n(v) - 2} \beta^{\mathrm{vertexModuliDim}(v)}$ independently of `k, A`. -/
theorem mul_pow_giventalVertexCont_rescale
    (hnorm : ∀ b, data₁.normFactor b = (↑α⁻¹ : S) * data₂.normFactor b)
    (htrans : ∀ b i, 2 ≤ i → data₁.transCoeff b i = (α : S) * β ^ (i - 1) * data₂.transCoeff b i)
    (G : TauCeti.DualGraph ι) (v : G.Vertex) (p : B) (A : GiventalFlag G → ℕ) :
    β ^ (∑ f ∈ vertexFlags G v, A f) * giventalVertexCont data₁ G v p A =
      (↑α⁻¹ : S) ^ (2 * G.genus v + (vertexFlags G v).card - 2) *
        β ^ (vertexModuliDim G v) * giventalVertexCont data₂ G v p A := by
  rw [giventalVertexCont_def, giventalVertexCont_def, giventalVertexContTrunc_def,
    giventalVertexContTrunc_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : ∀ j : Fin k, 2 ≤ i j := fun j ↦
    (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hi) j)).1
  by_cases hpsi : wittenKontsevichPsiFun (G.genus v)
      (Sum.elim (fun f : {f // f ∈ vertexFlags G v} ↦ A f.1) i) = 0
  · simp [hpsi]
  · obtain ⟨h3le, hdim, -, -, -⟩ := vertexPsi_bounds_of_ne_zero G v A hi2 hpsi
    have hexp : 2 * G.genus v + (vertexFlags G v).card + k - 2 =
        (2 * G.genus v + (vertexFlags G v).card - 2) + k := by omega
    have hnorm_pow : data₁.normFactor p ^ (2 * G.genus v + (vertexFlags G v).card + k - 2) =
        (↑α⁻¹ : S) ^ (2 * G.genus v + (vertexFlags G v).card - 2) * (↑α⁻¹ : S) ^ k *
          data₂.normFactor p ^ (2 * G.genus v + (vertexFlags G v).card + k - 2) := by
      rw [hnorm p, mul_pow, hexp, pow_add, ← hexp]
    have htrans_prod : ∏ j : Fin k, data₁.transCoeff p (i j) =
        (α : S) ^ k * β ^ (∑ j : Fin k, (i j - 1)) * ∏ j : Fin k, data₂.transCoeff p (i j) := by
      rw [Finset.prod_congr rfl fun j _ ↦ htrans p (i j) (hi2 j)]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
    have hinv_cancel : (↑α⁻¹ : S) ^ k * (α : S) ^ k = 1 := by
      rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
    have hβ_exp : (∑ f ∈ vertexFlags G v, A f) + ∑ j : Fin k, (i j - 1) = vertexModuliDim G v := by
      have hsub : (∑ j : Fin k, (i j - 1)) + k = ∑ j : Fin k, i j := by
        calc (∑ j : Fin k, (i j - 1)) + k = ∑ j : Fin k, (i j - 1 + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one]
          _ = ∑ j : Fin k, i j :=
              Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (by have := hi2 j; omega)
      rw [vertexModuliDim_def]; omega
    rw [hnorm_pow, htrans_prod]
    calc β ^ (∑ f ∈ vertexFlags G v, A f) *
          (algebraMap ℚ S ((k.factorial : ℚ)⁻¹) *
            ((↑α⁻¹ : S) ^ (2 * G.genus v + (vertexFlags G v).card - 2) * (↑α⁻¹ : S) ^ k *
              data₂.normFactor p ^ (2 * G.genus v + (vertexFlags G v).card + k - 2)) *
            ((α : S) ^ k * β ^ (∑ j : Fin k, (i j - 1)) * (∏ j : Fin k, data₂.transCoeff p (i j)) *
              algebraMap ℚ S (wittenKontsevichPsiFun (G.genus v)
                (Sum.elim (fun f : {f // f ∈ vertexFlags G v} ↦ A f.1) i))))
        = ((↑α⁻¹ : S) ^ k * (α : S) ^ k) *
            (β ^ (∑ f ∈ vertexFlags G v, A f) * β ^ (∑ j : Fin k, (i j - 1))) *
            ((↑α⁻¹ : S) ^ (2 * G.genus v + (vertexFlags G v).card - 2) *
              (algebraMap ℚ S ((k.factorial : ℚ)⁻¹) *
                data₂.normFactor p ^ (2 * G.genus v + (vertexFlags G v).card + k - 2) *
                ((∏ j : Fin k, data₂.transCoeff p (i j)) *
                  algebraMap ℚ S (wittenKontsevichPsiFun (G.genus v)
                    (Sum.elim (fun f : {f // f ∈ vertexFlags G v} ↦ A f.1) i))))) := by ring
      _ = _ := by rw [hinv_cancel, one_mul, ← pow_add, hβ_exp]; ring

/-- **Flag-level gauge rescaling**: under a two-parameter gauge rescaling `(α, β)` relating `data₁`
and `data₂`, every decorated flag-level graph contribution transforms by
`α ^ (2 - 2 * g(G)) * β ^ (3 * g(G) + |ι| - 3)`. -/
theorem giventalGraphFlagCont_rescale
    (hnorm : ∀ b, data₁.normFactor b = (↑α⁻¹ : S) * data₂.normFactor b)
    (htrans : ∀ b i, 2 ≤ i → data₁.transCoeff b i = (α : S) * β ^ (i - 1) * data₂.transCoeff b i)
    (hedge : ∀ p₁ p₂ b₁ b₂,
      data₁.edgeCoeff p₁ p₂ b₁ b₂ = β ^ (b₁ + b₂ + 1) * data₂.edgeCoeff p₁ p₂ b₁ b₂)
    (hleg : ∀ c p a, data₁.legCoeff c p a = (α : S) * β ^ a * data₂.legCoeff c p a)
    (G : TauCeti.DualGraph ι) (p : G.Vertex → B) (c : ι → B) (A : GiventalFlag G → ℕ) :
    giventalGraphFlagCont data₁ G p c A =
      ((α ^ (2 - 2 * (G.arithmeticGenus : ℤ)) : Sˣ) : S) *
        β ^ (3 * G.arithmeticGenus + Fintype.card ι - 3) *
        giventalGraphFlagCont data₂ G p c A := by
  by_cases hG : G.IsStable
  · have hflags_prod :
        (∏ e : G.Edge, β ^ (A (.inr (e, 0)) + A (.inr (e, 1)))) * (∏ i : ι, β ^ (A (.inl i))) =
        ∏ v : G.Vertex, β ^ (∑ f ∈ vertexFlags G v, A f) := by
      have he : ∏ e : G.Edge, β ^ (A (.inr (e, 0)) + A (.inr (e, 1))) =
          ∏ x : G.Edge × Fin 2, β ^ (A (.inr x)) := by
        rw [Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun e _ ↦ by rw [Fin.prod_univ_two, pow_add]
      rw [he, mul_comm, ← Fintype.prod_sum_type (fun f : GiventalFlag G ↦ β ^ (A f)),
        prod_giventalFlag_eq_prod_vertexFlags]
      exact Finset.prod_congr rfl fun v _ ↦ Finset.prod_pow_eq_pow_sum _ _ _
    have hedge_prod :
        (∏ e : G.Edge, data₁.edgeCoeff (p (G.endpoint e 0)) (p (G.endpoint e 1))
            (A (.inr (e, 0))) (A (.inr (e, 1)))) =
        β ^ Fintype.card G.Edge * (∏ e : G.Edge, β ^ (A (.inr (e, 0)) + A (.inr (e, 1)))) *
          (∏ e : G.Edge, data₂.edgeCoeff (p (G.endpoint e 0)) (p (G.endpoint e 1))
              (A (.inr (e, 0))) (A (.inr (e, 1)))) := by
      rw [Finset.prod_congr rfl fun e _ ↦ by rw [hedge, pow_succ']]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hleg_prod : (∏ i : ι, data₁.legCoeff (c i) (p (G.marking i)) (A (.inl i))) =
        (α : S) ^ Fintype.card ι * (∏ i : ι, β ^ (A (.inl i))) *
          (∏ i : ι, data₂.legCoeff (c i) (p (G.marking i)) (A (.inl i))) := by
      rw [Finset.prod_congr rfl fun i _ ↦ hleg _ _ _]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hvert_prod :
        (∏ v : G.Vertex, β ^ (∑ f ∈ vertexFlags G v, A f)) *
          (∏ v : G.Vertex, giventalVertexCont data₁ G v (p v) A) =
        (↑α⁻¹ : S) ^ (2 * G.arithmeticGenus + Fintype.card ι - 2) *
          β ^ (∑ v : G.Vertex, vertexModuliDim G v) *
          (∏ v : G.Vertex, giventalVertexCont data₂ G v (p v) A) := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun v _ ↦
        mul_pow_giventalVertexCont_rescale data₁ data₂ α β hnorm htrans G v (p v) A]
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        sum_vertexEulerChar_of_isStable hG]
    have hα_comb : (α : S) ^ Fintype.card ι *
        (↑α⁻¹ : S) ^ (2 * G.arithmeticGenus + Fintype.card ι - 2) =
        ((α ^ (2 - 2 * (G.arithmeticGenus : ℤ)) : Sˣ) : S) := by
      have hpos := hG.two_mul_arithmeticGenus_sub_two_add_card_pos
      have hu : α ^ Fintype.card ι * (α⁻¹) ^ (2 * G.arithmeticGenus + Fintype.card ι - 2) =
          α ^ (2 - 2 * (G.arithmeticGenus : ℤ)) := by
        rw [← zpow_natCast α, ← zpow_natCast α⁻¹, inv_zpow, ← zpow_neg, ← zpow_add]; congr 1; omega
      exact_mod_cast hu
    have hβ_comb : β ^ (∑ v : G.Vertex, vertexModuliDim G v) * β ^ Fintype.card G.Edge =
        β ^ (3 * G.arithmeticGenus + Fintype.card ι - 3) := by
      rw [← pow_add, sum_vertexModuliDim_add_card_edge hG]
    rw [giventalGraphFlagCont_def, giventalGraphFlagCont_def, hedge_prod, hleg_prod]
    set P₁ := ∏ v : G.Vertex, giventalVertexCont data₁ G v (p v) A
    set P₂ := ∏ v : G.Vertex, giventalVertexCont data₂ G v (p v) A
    set E₂ := ∏ e : G.Edge, data₂.edgeCoeff (p (G.endpoint e 0)) (p (G.endpoint e 1))
        (A (.inr (e, 0))) (A (.inr (e, 1)))
    set L₂ := ∏ i : ι, data₂.legCoeff (c i) (p (G.marking i)) (A (.inl i))
    set Be := ∏ e : G.Edge, β ^ (A (.inr (e, 0)) + A (.inr (e, 1)))
    set Bl := ∏ i : ι, β ^ (A (.inl i))
    calc P₁ * (β ^ Fintype.card G.Edge * Be * E₂) * ((α : S) ^ Fintype.card ι * Bl * L₂)
        = (α : S) ^ Fintype.card ι * β ^ Fintype.card G.Edge * ((Be * Bl) * P₁) * E₂ * L₂ := by ring
      _ = ((α : S) ^ Fintype.card ι *
            (↑α⁻¹ : S) ^ (2 * G.arithmeticGenus + Fintype.card ι - 2)) *
          (β ^ (∑ v : G.Vertex, vertexModuliDim G v) * β ^ Fintype.card G.Edge) *
          (P₂ * E₂ * L₂) := by rw [hflags_prod, hvert_prod]; ring
      _ = _ := by rw [hα_comb, hβ_comb]
  · rw [giventalGraphFlagCont_eq_zero_of_not_isStable data₁ hG,
      giventalGraphFlagCont_eq_zero_of_not_isStable data₂ hG, mul_zero]

/-- **General Givental--Teleman gauge rescaling theorem**: under `(α, β)`-rescaling of the norm,
translation, edge, and leg coefficients, `giventalGraphCont` scales by
`α ^ (2 - 2 * g(G)) * β ^ (3 * g(G) + |ι| - 3)`. -/
theorem giventalGraphCont_rescale [DecidableEq ι]
    (hnorm : ∀ b, data₁.normFactor b = (↑α⁻¹ : S) * data₂.normFactor b)
    (htrans : ∀ b i, 2 ≤ i → data₁.transCoeff b i = (α : S) * β ^ (i - 1) * data₂.transCoeff b i)
    (hedge : ∀ p₁ p₂ b₁ b₂, data₁.edgeCoeff p₁ p₂ b₁ b₂ =
      β ^ (b₁ + b₂ + 1) * data₂.edgeCoeff p₁ p₂ b₁ b₂)
    (hleg : ∀ c p a, data₁.legCoeff c p a = (α : S) * β ^ a * data₂.legCoeff c p a)
    (G : TauCeti.DualGraph ι) (p : G.Vertex → B) (c : ι → B) :
    giventalGraphCont data₁ G p c = ((α ^ (2 - 2 * (G.arithmeticGenus : ℤ)) : Sˣ) : S) *
      β ^ (3 * G.arithmeticGenus + Fintype.card ι - 3) * giventalGraphCont data₂ G p c := by
  rw [giventalGraphCont_def, giventalGraphCont_def]
  simp_rw [giventalGraphFlagCont_rescale data₁ data₂ α β hnorm htrans hedge hleg G p c]
  rw [← Finset.mul_sum]; ring

/-- Undecorated sum version of the general Givental--Teleman gauge rescaling theorem. -/
theorem giventalSumGraphCont_rescale [DecidableEq ι] [Fintype B]
    (hnorm : ∀ b, data₁.normFactor b = (↑α⁻¹ : S) * data₂.normFactor b)
    (htrans : ∀ b i, 2 ≤ i → data₁.transCoeff b i = (α : S) * β ^ (i - 1) * data₂.transCoeff b i)
    (hedge : ∀ p₁ p₂ b₁ b₂, data₁.edgeCoeff p₁ p₂ b₁ b₂ =
      β ^ (b₁ + b₂ + 1) * data₂.edgeCoeff p₁ p₂ b₁ b₂)
    (hleg : ∀ c p a, data₁.legCoeff c p a = (α : S) * β ^ a * data₂.legCoeff c p a)
    (G : TauCeti.DualGraph ι) (c : ι → B) :
    giventalSumGraphCont data₁ G c = ((α ^ (2 - 2 * (G.arithmeticGenus : ℤ)) : Sˣ) : S) *
      β ^ (3 * G.arithmeticGenus + Fintype.card ι - 3) * giventalSumGraphCont data₂ G c := by
  rw [giventalSumGraphCont_def, giventalSumGraphCont_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    giventalGraphCont_rescale data₁ data₂ α β hnorm htrans hedge hleg G p c

/-- **Crepant-resolution sign specialization** ($\alpha^2 = -1$): when `(α : S) ^ 2 = -1`, the unit
factor $\alpha^{2 - 2 g(G)}$ simplifies to $(-1)^{g(G) + 1}$. -/
theorem giventalGraphCont_rescale_of_sq_eq_neg_one [DecidableEq ι]
    (hnorm : ∀ b, data₁.normFactor b = (↑α⁻¹ : S) * data₂.normFactor b)
    (htrans : ∀ b i, 2 ≤ i → data₁.transCoeff b i = (α : S) * β ^ (i - 1) * data₂.transCoeff b i)
    (hedge : ∀ p₁ p₂ b₁ b₂, data₁.edgeCoeff p₁ p₂ b₁ b₂ =
      β ^ (b₁ + b₂ + 1) * data₂.edgeCoeff p₁ p₂ b₁ b₂)
    (hleg : ∀ c p a, data₁.legCoeff c p a = (α : S) * β ^ a * data₂.legCoeff c p a)
    (hα : (α : S) ^ 2 = -1) (G : TauCeti.DualGraph ι) (p : G.Vertex → B) (c : ι → B) :
    giventalGraphCont data₁ G p c = (-1 : S) ^ (G.arithmeticGenus + 1) *
      β ^ (3 * G.arithmeticGenus + Fintype.card ι - 3) * giventalGraphCont data₂ G p c := by
  rw [giventalGraphCont_rescale data₁ data₂ α β hnorm htrans hedge hleg G p c]
  have hsq : α ^ (2 : ℤ) = (-1 : Sˣ) := Units.ext (by simpa using hα)
  have hpow : α ^ (2 - 2 * (G.arithmeticGenus : ℤ)) = (-1 : Sˣ) ^ (G.arithmeticGenus + 1) := by
    rw [show (2 - 2 * (G.arithmeticGenus : ℤ)) = 2 * (1 - (G.arithmeticGenus : ℤ)) by ring,
      zpow_mul, hsq, sub_eq_add_neg, zpow_add, zpow_one, zpow_neg, zpow_natCast, ← inv_pow,
      show (-1 : Sˣ)⁻¹ = -1 from inv_eq_of_mul_eq_one_right (by simp), ← pow_succ']
  rw [hpow]; simp

end Rescaling

section SubalgebraClosure

variable {R : Type*} [CommRing R] [Algebra ℚ R] {B : Type*} {ι : Type*} [Fintype ι]
  (data : GiventalAction R B) (A : Subalgebra ℚ R)

/-- **Subalgebra closure** for `giventalVertexCont`: if the norm and translation coefficients of
`data` belong to a `ℚ`-subalgebra `A`, then every vertex contribution lies in `A`. -/
theorem giventalVertexCont_mem_subalgebra
    (hnorm : ∀ b, data.normFactor b ∈ A) (htrans : ∀ b i, 2 ≤ i → data.transCoeff b i ∈ A)
    (G : TauCeti.DualGraph ι) (v : G.Vertex) (p : B) (deg : GiventalFlag G → ℕ) :
    giventalVertexCont data G v p deg ∈ A := by
  rw [giventalVertexCont_def, giventalVertexContTrunc_def]
  refine A.sum_mem fun k _ ↦ A.mul_mem (A.mul_mem (A.algebraMap_mem _) (A.pow_mem (hnorm p) _)) ?_
  exact A.sum_mem fun i hi ↦ A.mul_mem
    (A.prod_mem fun j _ ↦ htrans p (i j) (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hi) j)).1)
    (A.algebraMap_mem _)

/-- **Subalgebra closure** for `giventalGraphFlagCont` when all coefficients belong to `A`. -/
theorem giventalGraphFlagCont_mem_subalgebra
    (hnorm : ∀ b, data.normFactor b ∈ A) (htrans : ∀ b i, 2 ≤ i → data.transCoeff b i ∈ A)
    (hedge : ∀ p₁ p₂ b₁ b₂, data.edgeCoeff p₁ p₂ b₁ b₂ ∈ A)
    (hleg : ∀ c p a, data.legCoeff c p a ∈ A)
    (G : TauCeti.DualGraph ι) (p : G.Vertex → B) (c : ι → B) (deg : GiventalFlag G → ℕ) :
    giventalGraphFlagCont data G p c deg ∈ A := by
  rw [giventalGraphFlagCont_def]
  exact A.mul_mem (A.mul_mem
    (A.prod_mem fun v _ ↦ giventalVertexCont_mem_subalgebra data A hnorm htrans G v (p v) deg)
    (A.prod_mem fun _ _ ↦ hedge _ _ _ _)) (A.prod_mem fun _ _ ↦ hleg _ _ _)

/-- **Subalgebra closure** for `giventalGraphCont` when all action coefficients belong to `A`. -/
theorem giventalGraphCont_mem_subalgebra [DecidableEq ι]
    (hnorm : ∀ b, data.normFactor b ∈ A) (htrans : ∀ b i, 2 ≤ i → data.transCoeff b i ∈ A)
    (hedge : ∀ p₁ p₂ b₁ b₂, data.edgeCoeff p₁ p₂ b₁ b₂ ∈ A)
    (hleg : ∀ c p a, data.legCoeff c p a ∈ A)
    (G : TauCeti.DualGraph ι) (p : G.Vertex → B) (c : ι → B) :
    giventalGraphCont data G p c ∈ A := by
  rw [giventalGraphCont_def]
  exact A.mul_mem (A.algebraMap_mem _) (A.sum_mem fun deg _ ↦
    giventalGraphFlagCont_mem_subalgebra data A hnorm htrans hedge hleg G p c deg)

/-- **Subalgebra closure** for `giventalSumGraphCont` when all action coefficients belong to `A`. -/
theorem giventalSumGraphCont_mem_subalgebra [DecidableEq ι] [Fintype B]
    (hnorm : ∀ b, data.normFactor b ∈ A) (htrans : ∀ b i, 2 ≤ i → data.transCoeff b i ∈ A)
    (hedge : ∀ p₁ p₂ b₁ b₂, data.edgeCoeff p₁ p₂ b₁ b₂ ∈ A)
    (hleg : ∀ c p a, data.legCoeff c p a ∈ A)
    (G : TauCeti.DualGraph ι) (c : ι → B) : giventalSumGraphCont data G c ∈ A := by
  rw [giventalSumGraphCont_def]
  exact A.sum_mem fun p _ ↦ giventalGraphCont_mem_subalgebra data A hnorm htrans hedge hleg G p c

end SubalgebraClosure

/-! ### 5. Explicit smooth-graph evaluations and `[Nontrivial]` witnesses -/

section Witnesses

variable {R : Type*} [CommRing R] [Algebra ℚ R] {B : Type*}

private lemma card_edge_singleVertex {ι : Type*} (g : ℕ) :
    Fintype.card (PaperLib.DualGraph.singleVertex (ι := ι) g).Edge = 0 := by
  have h := (PaperLib.DualGraph.singleVertex (ι := ι) g).sum_valence
  simp only [PaperLib.DualGraph.valence_singleVertex, Finset.sum_const_zero] at h; omega

private lemma genus_singleVertex {ι : Type*} (g : ℕ)
    (v : (PaperLib.DualGraph.singleVertex (ι := ι) g).Vertex) :
    (PaperLib.DualGraph.singleVertex (ι := ι) g).genus v = g := by
  have h := PaperLib.DualGraph.arithmeticGenus_singleVertex (ι := ι) g
  rw [TauCeti.DualGraph.arithmeticGenus_def, PaperLib.DualGraph.firstBetti_singleVertex,
    add_zero] at h
  have : Subsingleton (PaperLib.DualGraph.singleVertex (ι := ι) g).Vertex :=
    Fintype.card_le_one_iff_subsingleton.mp (PaperLib.DualGraph.card_vertex_singleVertex g).le
  rwa [Finset.sum_eq_single v (fun w _ hw ↦ absurd (Subsingleton.elim w v) hw)
    (fun hv ↦ absurd (Finset.mem_univ v) hv)] at h

private lemma card_vertexFlags_singleVertex {ι : Type*} [Fintype ι] (g : ℕ)
    (v : (PaperLib.DualGraph.singleVertex (ι := ι) g).Vertex) :
    (vertexFlags (PaperLib.DualGraph.singleVertex (ι := ι) g) v).card = Fintype.card ι := by
  rw [card_vertexFlags, PaperLib.DualGraph.valence_singleVertex,
    PaperLib.DualGraph.numMarkings_singleVertex, zero_add]

private lemma vertexModuliDim_singleVertex {ι : Type*} [Fintype ι] (g : ℕ)
    (v : (PaperLib.DualGraph.singleVertex (ι := ι) g).Vertex) :
    vertexModuliDim (PaperLib.DualGraph.singleVertex (ι := ι) g) v =
      3 * g + Fintype.card ι - 3 := by
  rw [vertexModuliDim_def, card_vertexFlags_singleVertex, genus_singleVertex]

private lemma piFinset_fin_zero (s : Fin 0 → Finset ℕ) : Fintype.piFinset s = {Fin.elim0} := by
  ext f; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
  exact ⟨fun _ ↦ funext fun x ↦ x.elim0, fun _ x ↦ x.elim0⟩

private lemma giventalGraphCont_singleVertex_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ℕ)
    (data : GiventalAction R B)
    (p : (PaperLib.DualGraph.singleVertex (ι := ι) g).Vertex → B) (c : ι → B)
    (v₀ : (PaperLib.DualGraph.singleVertex (ι := ι) g).Vertex) :
    giventalGraphCont data (PaperLib.DualGraph.singleVertex (ι := ι) g) p c =
      ∑ A ∈ giventalFlagBox (PaperLib.DualGraph.singleVertex (ι := ι) g)
          (fun _ ↦ 3 * g + Fintype.card ι - 3),
        giventalVertexCont data (PaperLib.DualGraph.singleVertex (ι := ι) g) v₀ (p v₀) A *
          ∏ i : ι, data.legCoeff (c i) (p v₀) (A (.inl i)) := by
  have hsubV : Subsingleton (PaperLib.DualGraph.singleVertex (ι := ι) g).Vertex :=
    Fintype.card_le_one_iff_subsingleton.mp (PaperLib.DualGraph.card_vertex_singleVertex g).le
  have hempE : IsEmpty (PaperLib.DualGraph.singleVertex (ι := ι) g).Edge :=
    Fintype.card_eq_zero_iff.mp (card_edge_singleVertex g)
  have hAut := card_halfEdgeAut_eq_one_of_card_vertex_eq_one_of_card_edge_eq_zero
    (PaperLib.DualGraph.card_vertex_singleVertex (ι := ι) g) (card_edge_singleVertex g)
  have hv_eq :
      (Finset.univ : Finset (PaperLib.DualGraph.singleVertex (ι := ι) g).Vertex) = {v₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ v₀, fun w _ ↦ Subsingleton.elim w v₀⟩
  rw [giventalGraphCont_def, hAut]
  simp only [Nat.cast_one, inv_one, map_one, one_mul, vertexModuliDim_singleVertex]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [giventalGraphFlagCont_def, hv_eq, Finset.prod_singleton, Fintype.prod_empty, mul_one]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Subsingleton.elim ((PaperLib.DualGraph.singleVertex g).marking i) v₀]

private noncomputable def singleVertexFlagsEquiv {ι : Type*} [Fintype ι] (g : ℕ)
    (v₀ : (PaperLib.DualGraph.singleVertex (ι := ι) g).Vertex) :
    {f // f ∈ vertexFlags (PaperLib.DualGraph.singleVertex (ι := ι) g) v₀} ≃ ι := by
  have hsubV : Subsingleton (PaperLib.DualGraph.singleVertex (ι := ι) g).Vertex :=
    Fintype.card_le_one_iff_subsingleton.mp (PaperLib.DualGraph.card_vertex_singleVertex g).le
  have hempE : IsEmpty (PaperLib.DualGraph.singleVertex (ι := ι) g).Edge :=
    Fintype.card_eq_zero_iff.mp (card_edge_singleVertex g)
  exact (Equiv.subtypeUnivEquiv fun f ↦ mem_vertexFlags.mpr (Subsingleton.elim _ v₀)).trans
    ⟨fun f ↦ f.elim id fun x ↦ hempE.elim x.1, Sum.inl,
      fun f ↦ by cases f with | inl _ => rfl | inr x => exact hempE.elim x.1, fun _ ↦ rfl⟩

/-- Closed-form evaluation on the smooth genus-0 3-marked graph `singleVertex (ι := Fin 3) 0`. -/
theorem giventalGraphCont_singleVertex_zero_three (data : GiventalAction R B)
    (p : (PaperLib.DualGraph.singleVertex (ι := Fin 3) 0).Vertex → B) (c : Fin 3 → B)
    (v₀ : (PaperLib.DualGraph.singleVertex (ι := Fin 3) 0).Vertex) :
    giventalGraphCont data (PaperLib.DualGraph.singleVertex (ι := Fin 3) 0) p c =
      data.normFactor (p v₀) * ∏ i : Fin 3, data.legCoeff (c i) (p v₀) 0 := by
  rw [giventalGraphCont_singleVertex_eq 0 data p c v₀]
  have hbox : giventalFlagBox (PaperLib.DualGraph.singleVertex (ι := Fin 3) 0)
      (fun _ ↦ 3 * 0 + Fintype.card (Fin 3) - 3) = {0} := by
    ext A; simp only [mem_giventalFlagBox, Fintype.card_fin, Nat.mul_zero, zero_add, Nat.sub_self,
      Nat.le_zero, Finset.mem_singleton, funext_iff, Pi.zero_apply]
  rw [hbox, Finset.sum_singleton]; congr 1
  rw [giventalVertexCont_def, giventalVertexContTrunc_def, vertexModuliDim_singleVertex,
    card_vertexFlags_singleVertex, genus_singleVertex]
  simp only [Fintype.card_fin, Nat.mul_zero, zero_add, Nat.sub_self, Finset.range_one,
    Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_mul,
    piFinset_fin_zero, Fintype.prod_empty, Pi.zero_apply]
  let e0 : Fin 3 ≃
      {f // f ∈ vertexFlags (PaperLib.DualGraph.singleVertex (ι := Fin 3) 0) v₀} ⊕ Fin 0 :=
    (singleVertexFlagsEquiv 0 v₀).symm.trans (Equiv.sumEmpty _ (Fin 0)).symm
  have hpsi : wittenKontsevichPsiFun 0
      (Sum.elim (fun _ :
          {f // f ∈ vertexFlags (PaperLib.DualGraph.singleVertex (ι := Fin 3) 0) v₀} ↦
        (0 : ℕ)) Fin.elim0) = 1 := by
    rw [← wittenKontsevichPsiFun_comp_equiv 0 e0,
      show (Sum.elim (fun _ ↦ (0 : ℕ)) Fin.elim0) ∘ e0 = fun _ : Fin 3 ↦ 0 from rfl,
      wittenKontsevichPsiFun_def,
      show (Finset.univ : Finset (Fin 3)).val.map (fun _ : Fin 3 ↦ (0 : ℕ)) = 0 ::ₘ 0 ::ₘ {0} by
        decide]
    exact wittenKontsevichPsi_zero_three
  rw [hpsi, map_one, mul_one, show 3 + 0 - 2 = 1 by decide, pow_one]

/-- Closed-form evaluation on the smooth genus-1 1-marked graph `singleVertex (ι := Fin 1) 1`. -/
theorem giventalGraphCont_singleVertex_one_one (data : GiventalAction R B)
    (p : (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1).Vertex → B) (c : Fin 1 → B)
    (v₀ : (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1).Vertex) :
    giventalGraphCont data (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1) p c =
      algebraMap ℚ R (1 / 24 : ℚ) *
        (data.normFactor (p v₀) ^ 2 * data.transCoeff (p v₀) 2 * data.legCoeff (c 0) (p v₀) 0 +
          data.normFactor (p v₀) * data.legCoeff (c 0) (p v₀) 1) := by
  have hE : IsEmpty (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1).Edge :=
    Fintype.card_eq_zero_iff.mp (card_edge_singleVertex 1)
  rw [giventalGraphCont_singleVertex_eq 1 data p c v₀]
  let A₀ : GiventalFlag (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1) → ℕ := fun _ ↦ 0
  let A₁ : GiventalFlag (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1) → ℕ := fun _ ↦ 1
  have hbox : giventalFlagBox (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1)
      (fun _ ↦ 3 * 1 + Fintype.card (Fin 1) - 3) = {A₀, A₁} := by
    ext A
    simp only [mem_giventalFlagBox, Fintype.card_fin, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hA ↦ ?_, fun h f ↦ by rcases h with rfl | rfl <;> simp [A₀, A₁]⟩
    have heq : ∀ (b : ℕ), A (.inl 0) = b → A = fun _ ↦ b := fun b hb ↦ funext fun f ↦ by
      cases f with | inl i => rwa [Fin.eq_zero i] | inr x => exact hE.elim x.1
    exact (Nat.le_one_iff_eq_zero_or_eq_one.mp (hA (.inl 0))).imp (heq 0) (heq 1)
  have hA01 : A₀ ≠ A₁ := fun h ↦ by have := congrFun h (.inl 0); simp [A₀, A₁] at this
  have hpsi1 : ∀ a : ℕ, wittenKontsevichPsiFun 1
      (Sum.elim (fun _ :
          {f // f ∈ vertexFlags (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1) v₀} ↦
        a) Fin.elim0) = if a = 1 then 1 / 24 else 0 := fun a ↦ by
    let e1 := (singleVertexFlagsEquiv 1 v₀).symm.trans (Equiv.sumEmpty _ (Fin 0)).symm
    rw [← wittenKontsevichPsiFun_comp_equiv 1 e1,
      show (Sum.elim (fun _ ↦ a) Fin.elim0) ∘ e1 = fun _ : Fin 1 ↦ a from rfl,
      wittenKontsevichPsiFun_def,
      show (Finset.univ : Finset (Fin 1)).val.map (fun _ : Fin 1 ↦ a) = {a} by simp]
    split_ifs with ha
    · subst ha; exact wittenKontsevichPsi_one_one
    · exact wittenKontsevichPsi_of_sum_ne (by simp; omega)
  have hpsi2 : ∀ a : ℕ, wittenKontsevichPsiFun 1
      (Sum.elim (fun _ :
          {f // f ∈ vertexFlags (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1) v₀} ↦
        a) (fun _ : Fin 1 ↦ 2)) = if a = 0 then 1 / 24 else 0 := fun a ↦ by
    let e2 := (finSumFinEquiv (m := 1) (n := 1)).symm.trans
      (Equiv.sumCongr (singleVertexFlagsEquiv 1 v₀).symm (Equiv.refl _))
    rw [← wittenKontsevichPsiFun_comp_equiv 1 e2,
      show (Sum.elim (fun _ ↦ a) (fun _ : Fin 1 ↦ 2)) ∘ e2 = ![a, 2] by ext x; fin_cases x <;> rfl,
      wittenKontsevichPsiFun_def,
      show (Finset.univ : Finset (Fin 2)).val.map (![a, 2] : Fin 2 → ℕ) = a ::ₘ {2} by
        simp [Fin.univ_succ]]
    split_ifs with ha
    · subst ha; exact wittenKontsevichPsi_one_zero_two
    · exact wittenKontsevichPsi_of_sum_ne (by simp; omega)
  have hver_eval : ∀ a : ℕ,
      giventalVertexCont data (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1) v₀ (p v₀)
          (fun _ ↦ a) =
        data.normFactor (p v₀) * algebraMap ℚ R (if a = 1 then 1 / 24 else 0) +
        data.normFactor (p v₀) ^ 2 * data.transCoeff (p v₀) 2 *
          algebraMap ℚ R (if a = 0 then 1 / 24 else 0) := fun a ↦ by
    rw [giventalVertexCont_def, giventalVertexContTrunc_def, vertexModuliDim_singleVertex,
      card_vertexFlags_singleVertex, genus_singleVertex]
    simp only [Fintype.card_fin, show 3 * 1 + 1 - 3 = 1 by decide,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul, piFinset_fin_zero]
    have hpi1 : Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Ico 2 3) = {fun _ ↦ 2} := by
      ext f; simp only [Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_singleton, funext_iff]
      exact ⟨fun hf x ↦ by have := hf x; omega, fun hf x ↦ by rw [hf x]; omega⟩
    rw [hpi1, Finset.sum_singleton, Finset.sum_singleton, Fintype.prod_empty, one_mul,
      Fin.prod_univ_one, hpsi1 a, hpsi2 a]; norm_num; ring
  rw [hbox, Finset.sum_pair hA01]; simp_rw [Fin.prod_univ_one]
  dsimp only [A₀, A₁]; rw [hver_eval 0, hver_eval 1]; norm_num; ring

/-- **`[Nontrivial]` non-vacuity and rescaling witness**: over `ℚ` with `[Nontrivial]` basis
`Fin 2`, explicit Givental actions witness nonzero genus-0 3-point and genus-1 1-point evaluations,
unstable vanishing, and nontrivial `(α, β) = (2, 3)` gauge rescaling. -/
private theorem exists_giventalGraphCont_witness :
    ∃ data₁ data₂ : GiventalAction ℚ (Fin 2),
      giventalGraphCont data₂ (PaperLib.DualGraph.singleVertex (ι := Fin 3) 0)
        (fun _ ↦ 0) (fun _ ↦ 1) = 4 ∧
      giventalGraphCont data₂ (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1)
        (fun _ ↦ 1) (fun _ ↦ 0) = 2 ∧
      giventalGraphCont data₂ (PaperLib.DualGraph.singleVertex (ι := Fin 2) 0)
        (fun _ ↦ 0) (fun _ ↦ 0) = 0 ∧
      giventalGraphCont data₁ (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1)
        (fun _ ↦ 1) (fun _ ↦ 0) = 6 := by
  let data₂ : GiventalAction ℚ (Fin 2) :=
    ⟨fun _ ↦ 4, fun _ _ ↦ 1, fun _ _ _ _ ↦ 1, fun _ _ a ↦ if a = 0 then 1 else 8⟩
  let α : ℚˣ := Units.mk0 2 (by norm_num); let β : ℚ := 3
  let data₁ : GiventalAction ℚ (Fin 2) :=
    ⟨fun b ↦ (↑α⁻¹ : ℚ) * data₂.normFactor b,
      fun b i ↦ (α : ℚ) * β ^ (i - 1) * data₂.transCoeff b i,
      fun p₁ p₂ b₁ b₂ ↦ β ^ (b₁ + b₂ + 1) * data₂.edgeCoeff p₁ p₂ b₁ b₂,
      fun c p a ↦ (α : ℚ) * β ^ a * data₂.legCoeff c p a⟩
  refine ⟨data₁, data₂, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v₀⟩ : Nonempty (PaperLib.DualGraph.singleVertex (ι := Fin 3) 0).Vertex := inferInstance
    rw [giventalGraphCont_singleVertex_zero_three data₂ _ _ v₀]; norm_num [data₂]
  · obtain ⟨v₀⟩ : Nonempty (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1).Vertex := inferInstance
    rw [giventalGraphCont_singleVertex_one_one data₂ _ _ v₀]; norm_num [data₂]
  · refine giventalGraphCont_of_not_isStable data₂ (fun hstab ↦ ?_) _ _
    obtain ⟨v₀⟩ : Nonempty (PaperLib.DualGraph.singleVertex (ι := Fin 2) 0).Vertex := inferInstance
    have hdeg := (PaperLib.DualGraph.singleVertex (ι := Fin 2) 0).isStable_iff.mp hstab v₀
    rw [PaperLib.DualGraph.logCanonicalDegree_singleVertex] at hdeg; norm_num at hdeg
  · rw [giventalGraphCont_rescale data₁ data₂ α β (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    obtain ⟨v₀⟩ : Nonempty (PaperLib.DualGraph.singleVertex (ι := Fin 1) 1).Vertex := inferInstance
    rw [giventalGraphCont_singleVertex_one_one data₂ _ _ v₀,
      PaperLib.DualGraph.arithmeticGenus_singleVertex]; norm_num [data₂, α, β]

end Witnesses

end PaperLib.AlgebraicGeometry
