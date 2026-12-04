module

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Cycle

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chip-Firing, Baker–Norine Rank, and Reduced Divisors on Dual Graphs

This module develops combinatorial divisor theory, discrete Laplacian chip-firing, the
Baker–Norine divisor rank, $v_0$-reduced divisors, and acyclic orientation divisors directly on
`TauCeti.DualGraph`.

For `G : TauCeti.DualGraph ι`, vertices `u, v` have link multiplicity `G.halfEdgeLink u v`, vertex
subsets `Z` have cut valence `G.cutValence Z`, and divisors `D : G.Vertex → ℤ` carry degree
`divDeg D`, subcurve degree `subcurveDeg D Z`, canonical divisor `G.canonicalDivisor`, principal
divisors `G.prinDiv f`, linear equivalence `G.LinearlyEquiv`, and Baker–Norine rank
`G.bakerNorineRank`. We prove Laplacian conservation, uniqueness of $v_0$-reduced divisors
(`G.IsReducedDiv`), canonical duality and unwinnability of acyclic orientation divisors
`G.orientationDiv`, and explicit witnesses on `TauCeti.DualGraph.cycle 3`.

## Main declarations

* `TauCeti.DualGraph.halfEdgeLink`, `TauCeti.DualGraph.cutValence`: half-edge link multiplicity and
  cut valence, with symmetry and complementation identities.
* `TauCeti.DualGraph.divDeg`, `TauCeti.DualGraph.subcurveDeg`,
  `TauCeti.DualGraph.canonicalDivisor`: total degree, subcurve degree, and unmarked canonical
  divisor $K_G(v) = 2 g(v) - 2 + \mathrm{val}_G(v)$ of degree $2 p_a(G) - 2$.
* `TauCeti.DualGraph.prinDiv`, `TauCeti.DualGraph.LinearlyEquiv`,
  `TauCeti.DualGraph.HasEffectiveLinearlyEquiv`: chip-firing homomorphism, linear equivalence, and
  effective linear-system nonemptiness.
* `TauCeti.DualGraph.bakerNorineRankSet`, `TauCeti.DualGraph.bakerNorineRank`: admissible rank set
  and Baker–Norine rank $r_G(D) \in \mathbb{Z}$, with bounds and linear-equivalence invariance.
* `TauCeti.DualGraph.fireSubset`, `TauCeti.DualGraph.IsReducedDiv`,
  `TauCeti.DualGraph.eq_of_isReducedDiv_of_linearlyEquiv`,
  `TauCeti.DualGraph.IsReducedDiv.bakerNorineRank_nonneg_iff`: subset firing, $v_0$-reduced
  divisors, uniqueness per linear equivalence class, and effective-rank test at `v₀`.
* `TauCeti.DualGraph.orientationDiv`, `TauCeti.DualGraph.divDeg_orientationDiv`,
  `TauCeti.DualGraph.canonicalDivisor_sub_orientationDiv`,
  `TauCeti.DualGraph.bakerNorineRank_orientationDiv`: acyclic orientation divisors, degree
  $p_a(G) - 1$, canonical reversal duality, and unwinnability ($r_G(\nu_\sigma) = -1$).
* `TauCeti.DualGraph.canonicalDivisor_cycle_three`,
  `TauCeti.DualGraph.bakerNorineRank_orientationDiv_cycle_three`,
  `TauCeti.DualGraph.isReducedDiv_zero_cycle_three`,
  `TauCeti.DualGraph.bakerNorineRank_single_zero_cycle_three`: chip-firing witnesses on `cycle 3`.
-/

@[expose] public section

namespace TauCeti

namespace DualGraph

open Finset

universe u v

/-! ### Half-edge link multiplicities and cut valence -/

section HalfEdgeLinkAndCutValence

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Half-edge link multiplicity $\ell_G(u, v)$: directed half-edges `(e, i) : G.Edge × Fin 2` with
initial branch on `u` and opposite branch `i.rev` on `v` (a loop at `u` contributes `2`). -/
def halfEdgeLink (u v : G.Vertex) : ℕ :=
  #{h : G.Edge × Fin 2 | G.endpoint h.1 h.2 = u ∧ G.endpoint h.1 h.2.rev = v}

/-- Definitional equation for `DualGraph.halfEdgeLink`. -/
lemma halfEdgeLink_def (u v : G.Vertex) : G.halfEdgeLink u v =
    #{h : G.Edge × Fin 2 | G.endpoint h.1 h.2 = u ∧ G.endpoint h.1 h.2.rev = v} := rfl

/-- Branch reversal on `Fin 2` makes half-edge link multiplicity symmetric. -/
theorem halfEdgeLink_comm (u v : G.Vertex) : G.halfEdgeLink u v = G.halfEdgeLink v u := by
  simp only [halfEdgeLink_def, card_filter]
  rw [← (Equiv.prodCongr (.refl G.Edge) Fin.revPerm).sum_comp]
  simp [and_comm]

/-- Summing half-edge link multiplicities out of `v` recovers the valence of `v`. -/
@[simp, grind =]
theorem sum_halfEdgeLink_eq_valence (v : G.Vertex) : ∑ w, G.halfEdgeLink v w = G.valence v := by
  have hpart := card_eq_sum_card_fiberwise
    (s := ({h : G.Edge × Fin 2 | G.endpoint h.1 h.2 = v} : Finset (G.Edge × Fin 2)))
    (t := (univ : Finset G.Vertex)) (f := fun h ↦ G.endpoint h.1 h.2.rev) fun _ _ ↦ mem_univ _
  rw [valence_def, hpart]
  exact sum_congr rfl fun w _ ↦ by rw [halfEdgeLink_def, filter_filter]

/-- Summing half-edge link multiplicities into `v` recovers the valence of `v`. -/
theorem sum_halfEdgeLink_left_eq_valence (v : G.Vertex) :
    ∑ u, G.halfEdgeLink u v = G.valence v := by
  simp_rw [G.halfEdgeLink_comm _ v, G.sum_halfEdgeLink_eq_valence]

/-- Positive half-edge link multiplicity is equivalent to adjacency in `G`. -/
theorem halfEdgeLink_pos_iff_adj {u v : G.Vertex} : 0 < G.halfEdgeLink u v ↔ G.Adj u v := by
  rw [halfEdgeLink_def, card_pos, adj_iff]
  refine ⟨fun ⟨⟨e, i⟩, hh⟩ ↦ ?_, fun ⟨e, h⟩ ↦ ?_⟩
  · rcases (mem_filter.mp hh).2 with ⟨h1, h2⟩
    fin_cases i <;> [exact ⟨e, .inl ⟨h1, h2⟩⟩; exact ⟨e, .inr ⟨h2, h1⟩⟩]
  · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    exacts [⟨(e, 0), mem_filter.mpr ⟨mem_univ _, h0, h1⟩⟩,
      ⟨(e, 1), mem_filter.mpr ⟨mem_univ _, h1, h0⟩⟩]

/-- A vertex `v` carries no self-loop half-edges iff no edge has both branches at `v`. -/
theorem halfEdgeLink_self_eq_zero_iff {v : G.Vertex} :
    G.halfEdgeLink v v = 0 ↔ ∀ e, G.endpoint e 0 = v → G.endpoint e 1 ≠ v := by
  rw [halfEdgeLink_def, card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h e he0 he1 ↦ h (mem_univ (e, 0)) ⟨he0, he1⟩, fun h ⟨e, i⟩ _ ⟨hi1, hi2⟩ ↦ ?_⟩
  fin_cases i <;> [exact h e hi1 hi2; exact h e hi2 hi1]

variable {G} in
/-- A rational bridge carries no self-loop half-edges. -/
theorem IsRationalBridge.halfEdgeLink_self {v : G.Vertex} (hv : G.IsRationalBridge v) :
    G.halfEdgeLink v v = 0 :=
  G.halfEdgeLink_self_eq_zero_iff.mpr (G.isRationalBridge_iff.mp hv).2.2

/-- Cut valence $\partial_G(Z)$ of `Z : Finset G.Vertex`: directed half-edges from `Z` to `Zᶜ`. -/
def cutValence (Z : Finset G.Vertex) : ℕ := ∑ v ∈ Z, ∑ w ∈ Zᶜ, G.halfEdgeLink v w

/-- Definitional equation for `DualGraph.cutValence`. -/
lemma cutValence_def (Z : Finset G.Vertex) :
    G.cutValence Z = ∑ v ∈ Z, ∑ w ∈ Zᶜ, G.halfEdgeLink v w := rfl

/-- The empty vertex subset has cut valence `0`. -/
@[simp, grind =]
lemma cutValence_empty : G.cutValence ∅ = 0 := by simp [cutValence]

/-- The full vertex set has cut valence `0`. -/
@[simp, grind =]
lemma cutValence_univ : G.cutValence univ = 0 := by simp [cutValence]

/-- Cut valence is invariant under complementation: $\partial_G(V \setminus Z) = \partial_G(Z)$. -/
@[simp, grind =]
theorem cutValence_compl (Z : Finset G.Vertex) : G.cutValence Zᶜ = G.cutValence Z := by
  rw [cutValence_def, compl_compl, sum_comm]
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ G.halfEdgeLink_comm w v

/-- The cut valence of a singleton `{v}` is its valence minus its self-loop multiplicity. -/
@[simp, grind =]
theorem cutValence_singleton (v : G.Vertex) :
    G.cutValence {v} = G.valence v - G.halfEdgeLink v v := by
  have hsum := sum_add_sum_compl ({v} : Finset G.Vertex) (fun w ↦ G.halfEdgeLink v w)
  rw [sum_singleton, G.sum_halfEdgeLink_eq_valence v] at hsum
  rw [cutValence_def, sum_singleton]
  omega

variable {G} in
/-- A rational bridge `v` has singleton cut valence `2`. -/
theorem IsRationalBridge.cutValence_singleton {v : G.Vertex} (hv : G.IsRationalBridge v) :
    G.cutValence {v} = 2 := by
  rw [G.cutValence_singleton v, (G.isRationalBridge_iff.mp hv).2.1, hv.halfEdgeLink_self]

/-- On a connected dual graph, every proper nonempty subset of vertices has positive cut valence. -/
theorem cutValence_pos_of_nonempty_of_compl_nonempty {Z : Finset G.Vertex}
    (hZ : Z.Nonempty) (hZc : Zᶜ.Nonempty) : 0 < G.cutValence Z := by
  obtain ⟨v, hv⟩ := hZ
  obtain ⟨w, hw⟩ := hZc
  have hex : ∃ a ∈ Z, ∃ b ∈ Zᶜ, G.Adj a b := by
    induction G.reflTransGen_adj v w with
    | refl => exact False.elim ((mem_compl.mp hw) hv)
    | @tail x y _ hxy ih =>
      exact if hx : x ∈ Z then ⟨x, hx, y, hw, hxy⟩ else ih (mem_compl.mpr hx)
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  have ha_le : ∑ w ∈ Zᶜ, G.halfEdgeLink a w ≤ G.cutValence Z :=
    single_le_sum (f := fun v ↦ ∑ w ∈ Zᶜ, G.halfEdgeLink v w) (fun _ _ ↦ Nat.zero_le _) ha
  exact lt_of_lt_of_le (G.halfEdgeLink_pos_iff_adj.mpr hab)
    ((single_le_sum (fun _ _ ↦ Nat.zero_le _) hb).trans ha_le)

end HalfEdgeLinkAndCutValence

/-! ### Divisor degrees and the unmarked canonical divisor -/

section DivisorDegrees

variable {V : Type*} [Fintype V]

/-- Total degree $\deg(D) = \sum_{v} D(v)$ of a divisor `D` on a finite vertex type `V`. -/
def divDeg (D : V → ℤ) : ℤ := ∑ v, D v

/-- Definitional equation for `DualGraph.divDeg`. -/
lemma divDeg_def (D : V → ℤ) : divDeg D = ∑ v, D v := rfl

/-- The zero divisor has total degree `0`. -/
@[simp, grind =]
lemma divDeg_zero : divDeg (0 : V → ℤ) = 0 := by simp [divDeg]

/-- Total divisor degree is additive: `divDeg (D₁ + D₂) = divDeg D₁ + divDeg D₂`. -/
@[simp, grind =]
lemma divDeg_add (D₁ D₂ : V → ℤ) : divDeg (D₁ + D₂) = divDeg D₁ + divDeg D₂ := by
  simp [divDeg, sum_add_distrib]

/-- Negating a divisor negates its total degree. -/
@[simp, grind =]
lemma divDeg_neg (D : V → ℤ) : divDeg (-D) = -divDeg D := by simp [divDeg, sum_neg_distrib]

/-- Total divisor degree respects subtraction: `divDeg (D₁ - D₂) = divDeg D₁ - divDeg D₂`. -/
@[simp, grind =]
lemma divDeg_sub (D₁ D₂ : V → ℤ) : divDeg (D₁ - D₂) = divDeg D₁ - divDeg D₂ := by
  simp [divDeg, sum_sub_distrib]

/-- Total divisor degree scales linearly under integer scalar multiplication. -/
lemma divDeg_zsmul (n : ℤ) (D : V → ℤ) : divDeg (n • D) = n * divDeg D := by simp [divDeg, mul_sum]

/-- A single-vertex divisor `Pi.single v n` has total degree `n`. -/
@[simp, grind =]
lemma divDeg_single [DecidableEq V] (v : V) (n : ℤ) : divDeg (Pi.single v n) = n := by simp [divDeg]

/-- An effective divisor (`0 ≤ D`) has non-negative total degree. -/
lemma divDeg_nonneg_of_nonneg {D : V → ℤ} (hD : 0 ≤ D) : 0 ≤ divDeg D :=
  sum_nonneg fun v _ ↦ hD v

/-- An effective divisor of total degree `0` is identically zero. -/
lemma eq_zero_of_nonneg_of_divDeg_eq_zero {D : V → ℤ} (hD : 0 ≤ D) (hdeg : divDeg D = 0) :
    D = 0 :=
  funext fun v ↦ (sum_eq_zero_iff_of_nonneg fun w _ ↦ hD w).mp hdeg v (mem_univ v)

end DivisorDegrees

private lemma single_nonneg {V : Type*} [DecidableEq V] (v₀ : V) {n : ℤ} (hn : 0 ≤ n) :
    (0 : V → ℤ) ≤ Pi.single v₀ n :=
  fun v ↦ if hv : v = v₀ then hv ▸ by simpa using hn else by simp [hv]

section SubcurveDeg

variable {V : Type*}

/-- Subcurve degree $\deg_Z(D) = \sum_{v \in Z} D(v)$ of `D : V → ℤ` on `Z : Finset V`. -/
def subcurveDeg (D : V → ℤ) (Z : Finset V) : ℤ := ∑ v ∈ Z, D v

/-- Definitional equation for `DualGraph.subcurveDeg`. -/
lemma subcurveDeg_def (D : V → ℤ) (Z : Finset V) : subcurveDeg D Z = ∑ v ∈ Z, D v := rfl

/-- The subcurve degree on the empty vertex set is `0`. -/
@[simp, grind =]
lemma subcurveDeg_empty (D : V → ℤ) : subcurveDeg D ∅ = 0 := by simp [subcurveDeg]

/-- The subcurve degree on a singleton `{v}` is `D v`. -/
@[simp, grind =]
lemma subcurveDeg_singleton (D : V → ℤ) (v : V) : subcurveDeg D {v} = D v := by simp [subcurveDeg]

/-- The subcurve degree on `univ` equals the total degree `divDeg D`. -/
@[simp, grind =]
lemma subcurveDeg_univ [Fintype V] (D : V → ℤ) : subcurveDeg D univ = divDeg D := rfl

/-- The zero divisor has subcurve degree `0` on every vertex subset `Z`. -/
@[simp, grind =]
lemma subcurveDeg_zero (Z : Finset V) : subcurveDeg (0 : V → ℤ) Z = 0 := by simp [subcurveDeg]

/-- Subcurve degree is additive in the divisor. -/
@[simp, grind =]
lemma subcurveDeg_add (D₁ D₂ : V → ℤ) (Z : Finset V) :
    subcurveDeg (D₁ + D₂) Z = subcurveDeg D₁ Z + subcurveDeg D₂ Z := by
  simp [subcurveDeg, sum_add_distrib]

/-- Negating a divisor negates its subcurve degree on `Z`. -/
@[simp, grind =]
lemma subcurveDeg_neg (D : V → ℤ) (Z : Finset V) :
    subcurveDeg (-D) Z = -subcurveDeg D Z := by simp [subcurveDeg, sum_neg_distrib]

/-- Subcurve degree respects subtraction of divisors. -/
@[simp, grind =]
lemma subcurveDeg_sub (D₁ D₂ : V → ℤ) (Z : Finset V) :
    subcurveDeg (D₁ - D₂) Z = subcurveDeg D₁ Z - subcurveDeg D₂ Z := by
  simp [subcurveDeg, sum_sub_distrib]

/-- Subcurve degree scales linearly under integer scalar multiplication. -/
lemma subcurveDeg_zsmul (n : ℤ) (D : V → ℤ) (Z : Finset V) :
    subcurveDeg (n • D) Z = n * subcurveDeg D Z := by simp [subcurveDeg, mul_sum]

/-- Subcurve degrees on `Z` and `Zᶜ` sum to the total degree `divDeg D`. -/
theorem subcurveDeg_add_compl [Fintype V] [DecidableEq V] (D : V → ℤ) (Z : Finset V) :
    subcurveDeg D Z + subcurveDeg D Zᶜ = divDeg D := by
  rw [subcurveDeg_def, subcurveDeg_def, divDeg_def, sum_add_sum_compl]

end SubcurveDeg

section CanonicalDivisor

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- The unmarked canonical divisor $K_G(v) = 2 g(v) - 2 + \mathrm{val}_G(v)$ on `G`. -/
def canonicalDivisor (v : G.Vertex) : ℤ := 2 * (G.genus v : ℤ) - 2 + (G.valence v : ℤ)

/-- Definitional equation for `DualGraph.canonicalDivisor`. -/
lemma canonicalDivisor_def :
    G.canonicalDivisor = fun v ↦ 2 * (G.genus v : ℤ) - 2 + (G.valence v : ℤ) := rfl

/-- Pointwise evaluation of the unmarked canonical divisor at a vertex `v`. -/
@[simp, grind =]
lemma canonicalDivisor_apply (v : G.Vertex) :
    G.canonicalDivisor v = 2 * (G.genus v : ℤ) - 2 + (G.valence v : ℤ) := rfl

/-- The unmarked canonical divisor agrees with `logCanonicalDegree` on `G.reindex Empty.elim`. -/
theorem canonicalDivisor_eq_logCanonicalDegree_reindex (v : G.Vertex) :
    G.canonicalDivisor v = (G.reindex Empty.elim).logCanonicalDegree v := by
  simp [canonicalDivisor_apply, logCanonicalDegree_def]

/-- Total degree of the unmarked canonical divisor: $\deg(K_G) = 2 p_a(G) - 2$. -/
@[simp, grind =]
theorem divDeg_canonicalDivisor : divDeg G.canonicalDivisor = 2 * (G.arithmeticGenus : ℤ) - 2 := by
  have h := (G.reindex (Empty.elim : Empty → ι)).sum_logCanonicalDegree
  rw [Fintype.card_eq_zero, Nat.cast_zero, add_zero, arithmeticGenus_reindex] at h
  rw [divDeg_def, ← h]
  exact sum_congr rfl fun v _ ↦ G.canonicalDivisor_eq_logCanonicalDegree_reindex v

variable {G} in
/-- A rational bridge has unmarked canonical divisor multiplicity `0`. -/
theorem IsRationalBridge.canonicalDivisor_eq {v : G.Vertex} (hv : G.IsRationalBridge v) :
    G.canonicalDivisor v = 0 := by
  rcases G.isRationalBridge_iff.mp hv with ⟨hg, hval, -⟩
  simp [canonicalDivisor_apply, hg, hval]

end CanonicalDivisor

/-! ### Principal chip-firing divisors and linear equivalence -/

section ChipFiring

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Principal chip-firing divisor homomorphism $\mathrm{div}_G : (V \to \mathbb{Z}) \to_+
(V \to \mathbb{Z})$ sending `f` to `v ↦ ∑ w, (G.halfEdgeLink v w : ℤ) * (f v - f w)`. -/
def prinDiv : (G.Vertex → ℤ) →+ (G.Vertex → ℤ) where
  toFun f v := ∑ w, (G.halfEdgeLink v w : ℤ) * (f v - f w)
  map_zero' := by ext v; simp
  map_add' f g := by
    ext v
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun w _ ↦ by ring

/-- Definitional equation for `DualGraph.prinDiv`. -/
lemma prinDiv_def (f : G.Vertex → ℤ) :
    G.prinDiv f = fun v ↦ ∑ w, (G.halfEdgeLink v w : ℤ) * (f v - f w) := rfl

/-- Pointwise evaluation of the principal chip-firing divisor `G.prinDiv f` at `v`. -/
@[simp, grind =]
lemma prinDiv_apply (f : G.Vertex → ℤ) (v : G.Vertex) :
    G.prinDiv f v = ∑ w, (G.halfEdgeLink v w : ℤ) * (f v - f w) := rfl

/-- Constant integer potentials produce the zero principal chip-firing divisor. -/
@[simp, grind =]
lemma prinDiv_const (c : ℤ) : G.prinDiv (Function.const G.Vertex c) = 0 := by ext v; simp

/-- Laplacian conservation: every principal chip-firing divisor has total degree `0`. -/
@[simp, grind =]
theorem divDeg_prinDiv (f : G.Vertex → ℤ) : divDeg (G.prinDiv f) = 0 := by
  have hswap : (∑ v, ∑ w, (G.halfEdgeLink v w : ℤ) * (f v - f w)) =
      -(∑ v, ∑ w, (G.halfEdgeLink v w : ℤ) * (f v - f w)) := by
    rw [← sum_neg_distrib]
    nth_rw 1 [sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun w _ ↦ by rw [G.halfEdgeLink_comm w v]; ring
  rw [divDeg_def]
  simp only [prinDiv_apply]
  omega

/-- Linear equivalence $D_1 \sim_G D_2$ of divisors on `G`: `D₂ - D₁ = G.prinDiv f`. -/
def LinearlyEquiv (D₁ D₂ : G.Vertex → ℤ) : Prop := ∃ f : G.Vertex → ℤ, D₂ - D₁ = G.prinDiv f

/-- Characterization of linear equivalence `G.LinearlyEquiv D₁ D₂` via a chip-firing potential. -/
@[grind =]
lemma linearlyEquiv_iff (D₁ D₂ : G.Vertex → ℤ) :
    G.LinearlyEquiv D₁ D₂ ↔ ∃ f : G.Vertex → ℤ, D₂ - D₁ = G.prinDiv f := Iff.rfl

/-- Every divisor is linearly equivalent to itself. -/
@[refl]
lemma LinearlyEquiv.refl (D : G.Vertex → ℤ) : G.LinearlyEquiv D D := ⟨0, by simp⟩

variable {G} in
/-- Linear equivalence of divisors is symmetric. -/
@[symm]
lemma LinearlyEquiv.symm {D₁ D₂ : G.Vertex → ℤ} (h : G.LinearlyEquiv D₁ D₂) :
    G.LinearlyEquiv D₂ D₁ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨-f, by rw [map_neg, ← hf, neg_sub]⟩

variable {G} in
/-- Linear equivalence of divisors is transitive. -/
@[trans]
lemma LinearlyEquiv.trans {D₁ D₂ D₃ : G.Vertex → ℤ} (h₁₂ : G.LinearlyEquiv D₁ D₂)
    (h₂₃ : G.LinearlyEquiv D₂ D₃) : G.LinearlyEquiv D₁ D₃ := by
  obtain ⟨f₁, hf₁⟩ := h₁₂
  obtain ⟨f₂, hf₂⟩ := h₂₃
  exact ⟨f₁ + f₂, by rw [map_add, ← hf₁, ← hf₂]; abel⟩

/-- Linear equivalence of divisors on `G` is an equivalence relation. -/
theorem equivalence_linearlyEquiv : Equivalence G.LinearlyEquiv :=
  ⟨LinearlyEquiv.refl G, LinearlyEquiv.symm, LinearlyEquiv.trans⟩

variable {G} in
/-- Linear equivalence of divisors is compatible with addition. -/
lemma LinearlyEquiv.add {D₁ D₂ E₁ E₂ : G.Vertex → ℤ} (hD : G.LinearlyEquiv D₁ D₂)
    (hE : G.LinearlyEquiv E₁ E₂) : G.LinearlyEquiv (D₁ + E₁) (D₂ + E₂) := by
  obtain ⟨f, hf⟩ := hD
  obtain ⟨g, hg⟩ := hE
  exact ⟨f + g, by rw [map_add, ← hf, ← hg]; abel⟩

variable {G} in
/-- Linear equivalence of divisors is compatible with negation. -/
lemma LinearlyEquiv.neg {D₁ D₂ : G.Vertex → ℤ} (hD : G.LinearlyEquiv D₁ D₂) :
    G.LinearlyEquiv (-D₁) (-D₂) := by
  obtain ⟨f, hf⟩ := hD
  exact ⟨-f, by rw [map_neg, ← hf]; abel⟩

variable {G} in
/-- Linear equivalence of divisors is compatible with subtraction. -/
lemma LinearlyEquiv.sub {D₁ D₂ E₁ E₂ : G.Vertex → ℤ} (hD : G.LinearlyEquiv D₁ D₂)
    (hE : G.LinearlyEquiv E₁ E₂) : G.LinearlyEquiv (D₁ - E₁) (D₂ - E₂) := by
  simpa only [sub_eq_add_neg] using hD.add hE.neg

variable {G} in
/-- Linearly equivalent divisors have equal total degree. -/
theorem LinearlyEquiv.divDeg_eq {D₁ D₂ : G.Vertex → ℤ} (h : G.LinearlyEquiv D₁ D₂) :
    divDeg D₁ = divDeg D₂ := by
  obtain ⟨f, hf⟩ := h
  have hdeg := congrArg divDeg hf
  rw [divDeg_sub, G.divDeg_prinDiv] at hdeg
  omega

end ChipFiring

/-! ### Effective linear systems and the Baker–Norine rank -/

section BakerNorineRank

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Nonemptiness $|D|_G \ne \emptyset$: `D` is linearly equivalent to an effective `E ≥ 0`. -/
def HasEffectiveLinearlyEquiv (D : G.Vertex → ℤ) : Prop :=
  ∃ E : G.Vertex → ℤ, 0 ≤ E ∧ G.LinearlyEquiv D E

/-- Characterization of `G.HasEffectiveLinearlyEquiv D` as linear equivalence to some `E ≥ 0`. -/
@[grind =]
lemma hasEffectiveLinearlyEquiv_iff (D : G.Vertex → ℤ) :
    G.HasEffectiveLinearlyEquiv D ↔ ∃ E : G.Vertex → ℤ, 0 ≤ E ∧ G.LinearlyEquiv D E := Iff.rfl

/-- Every effective divisor (`0 ≤ D`) has an effective linear equivalent. -/
lemma HasEffectiveLinearlyEquiv.of_nonneg {D : G.Vertex → ℤ} (hD : 0 ≤ D) :
    G.HasEffectiveLinearlyEquiv D := ⟨D, hD, LinearlyEquiv.refl G D⟩

variable {G} in
/-- Having an effective linear equivalent is invariant under linear equivalence. -/
lemma LinearlyEquiv.hasEffectiveLinearlyEquiv_iff {D₁ D₂ : G.Vertex → ℤ}
    (h : G.LinearlyEquiv D₁ D₂) :
    G.HasEffectiveLinearlyEquiv D₁ ↔ G.HasEffectiveLinearlyEquiv D₂ :=
  ⟨fun ⟨E, hE, hlin⟩ ↦ ⟨E, hE, h.symm.trans hlin⟩, fun ⟨E, hE, hlin⟩ ↦ ⟨E, hE, h.trans hlin⟩⟩

variable {G} in
/-- A divisor with an effective linear equivalent has non-negative total degree. -/
lemma HasEffectiveLinearlyEquiv.divDeg_nonneg {D : G.Vertex → ℤ}
    (h : G.HasEffectiveLinearlyEquiv D) : 0 ≤ divDeg D := by
  obtain ⟨E, hE, hlin⟩ := h
  exact hlin.divDeg_eq ▸ divDeg_nonneg_of_nonneg hE

/-- Admissible rank set of `D`: integers `r ≥ -1` such that `D - E` has an effective linear
equivalent for every `E ≥ 0` with `divDeg E = r.toNat`. -/
def bakerNorineRankSet (D : G.Vertex → ℤ) : Set ℤ :=
  {r : ℤ | -1 ≤ r ∧ ∀ E : G.Vertex → ℤ, 0 ≤ E → divDeg E = r.toNat →
    G.HasEffectiveLinearlyEquiv (D - E)}

/-- Definitional equation for `DualGraph.bakerNorineRankSet`. -/
lemma bakerNorineRankSet_def (D : G.Vertex → ℤ) : G.bakerNorineRankSet D =
    {r : ℤ | -1 ≤ r ∧ ∀ E : G.Vertex → ℤ, 0 ≤ E → divDeg E = r.toNat →
      G.HasEffectiveLinearlyEquiv (D - E)} := rfl

/-- Membership characterization for the admissible Baker–Norine rank set. -/
@[grind =]
lemma mem_bakerNorineRankSet_iff (D : G.Vertex → ℤ) (r : ℤ) :
    r ∈ G.bakerNorineRankSet D ↔
      -1 ≤ r ∧ ∀ E : G.Vertex → ℤ, 0 ≤ E → divDeg E = r.toNat →
        G.HasEffectiveLinearlyEquiv (D - E) := Iff.rfl

private lemma neg_one_mem_bakerNorineRankSet_iff (D : G.Vertex → ℤ) :
    (-1 : ℤ) ∈ G.bakerNorineRankSet D ↔ G.HasEffectiveLinearlyEquiv D := by
  rw [mem_bakerNorineRankSet_iff]
  refine ⟨fun h ↦ by simpa using h.2 0 le_rfl divDeg_zero, fun h ↦ ⟨le_rfl, fun E hE hdeg ↦ ?_⟩⟩
  rwa [eq_zero_of_nonneg_of_divDeg_eq_zero hE (by simpa using hdeg), sub_zero]

/-- Every element of the admissible Baker–Norine rank set of `D` is bounded above by `divDeg D`. -/
lemma le_divDeg_of_mem_bakerNorineRankSet {D : G.Vertex → ℤ} {r : ℤ}
    (hr : r ∈ G.bakerNorineRankSet D) : r ≤ divDeg D := by
  obtain ⟨v₀⟩ := G.vertexNonempty
  have hnn := (hr.2 (Pi.single v₀ (r.toNat : ℤ))
    (single_nonneg v₀ (Nat.cast_nonneg _)) (divDeg_single v₀ _)).divDeg_nonneg
  rw [divDeg_sub, divDeg_single] at hnn
  omega

/-- The admissible Baker–Norine rank set of any divisor `D` is bounded above. -/
lemma bddAbove_bakerNorineRankSet (D : G.Vertex → ℤ) : BddAbove (G.bakerNorineRankSet D) :=
  ⟨divDeg D, fun _ hr ↦ G.le_divDeg_of_mem_bakerNorineRankSet hr⟩

/-- The admissible Baker–Norine rank set is downward-closed above `-1`. -/
lemma mem_bakerNorineRankSet_of_le {D : G.Vertex → ℤ} {r r' : ℤ} (hr_ge : -1 ≤ r)
    (hle : r ≤ r') (hr' : r' ∈ G.bakerNorineRankSet D) : r ∈ G.bakerNorineRankSet D := by
  obtain ⟨v₀⟩ := G.vertexNonempty
  by_cases hr0 : 0 ≤ r
  · refine ⟨hr_ge, fun E hE hdegE ↦ ?_⟩
    let P : G.Vertex → ℤ := Pi.single v₀ (r' - r)
    have hP : 0 ≤ P := single_nonneg v₀ (by omega)
    have hdegEP : divDeg (E + P) = (r'.toNat : ℤ) := by
      rw [divDeg_add, hdegE, Int.toNat_of_nonneg hr0, divDeg_single,
        Int.toNat_of_nonneg (hr0.trans hle)]
      omega
    obtain ⟨F, hF, f, hf⟩ := hr'.2 (E + P) (fun v ↦ add_nonneg (hE v) (hP v)) hdegEP
    exact ⟨F + P, fun v ↦ add_nonneg (hF v) (hP v), f, by rw [← hf]; abel⟩
  · obtain rfl : r = -1 := by omega
    let P : G.Vertex → ℤ := Pi.single v₀ (r'.toNat : ℤ)
    have hP : 0 ≤ P := single_nonneg v₀ (Nat.cast_nonneg _)
    obtain ⟨E', hE', f, hf⟩ := hr'.2 P hP (divDeg_single v₀ _)
    exact (G.neg_one_mem_bakerNorineRankSet_iff D).mpr
      ⟨E' + P, fun v ↦ add_nonneg (hE' v) (hP v), f, by rw [← hf]; abel⟩

/-- Baker–Norine rank $r_G(D) \in \mathbb{Z}$, equal to `sSup (G.bakerNorineRankSet D)` when
nonempty and `-1` otherwise (guarding `sSup ∅ = 0` on `ℤ`). -/
noncomputable def bakerNorineRank (D : G.Vertex → ℤ) : ℤ :=
  sSup (insert (-1) (G.bakerNorineRankSet D))

/-- Definitional equation for `DualGraph.bakerNorineRank`. -/
lemma bakerNorineRank_def (D : G.Vertex → ℤ) :
    G.bakerNorineRank D = sSup (insert (-1) (G.bakerNorineRankSet D)) := rfl

private lemma bakerNorineRank_mem_insert (D : G.Vertex → ℤ) :
    G.bakerNorineRank D ∈ insert (-1) (G.bakerNorineRankSet D) :=
  Int.csSup_mem (Set.insert_nonempty (-1) _) ((G.bddAbove_bakerNorineRankSet D).insert (-1))

/-- When `G.HasEffectiveLinearlyEquiv D`, `G.bakerNorineRank D = sSup (G.bakerNorineRankSet D)`. -/
theorem bakerNorineRank_eq_sSup_of_hasEffectiveLinearlyEquiv {D : G.Vertex → ℤ}
    (h : G.HasEffectiveLinearlyEquiv D) :
    G.bakerNorineRank D = sSup (G.bakerNorineRankSet D) := by
  rw [bakerNorineRank_def, Set.insert_eq_of_mem ((G.neg_one_mem_bakerNorineRankSet_iff D).mpr h)]

/-- Every divisor satisfies $-1 \le r_G(D)$. -/
theorem neg_one_le_bakerNorineRank (D : G.Vertex → ℤ) : -1 ≤ G.bakerNorineRank D :=
  le_csSup ((G.bddAbove_bakerNorineRankSet D).insert (-1)) (Set.mem_insert (-1) _)

/-- Every divisor satisfies $r_G(D) \le \max(\deg(D), -1)$. -/
theorem bakerNorineRank_le_max_divDeg (D : G.Vertex → ℤ) :
    G.bakerNorineRank D ≤ max (divDeg D) (-1) := by
  rcases Set.mem_insert_iff.mp (G.bakerNorineRank_mem_insert D) with heq | hmem
  · exact heq ▸ le_max_right _ _
  · exact (G.le_divDeg_of_mem_bakerNorineRankSet hmem).trans (le_max_left _ _)

/-- For `0 ≤ s`, `s ≤ r_G(D)` iff `D - E` has an effective linear equivalent for all `E ≥ 0` of
degree `s`. -/
theorem le_bakerNorineRank_iff (D : G.Vertex → ℤ) {s : ℤ} (hs : 0 ≤ s) :
    s ≤ G.bakerNorineRank D ↔
      ∀ E : G.Vertex → ℤ, 0 ≤ E → divDeg E = s → G.HasEffectiveLinearlyEquiv (D - E) := by
  refine ⟨fun hle E hE hdeg ↦ ?_, fun hall ↦
    le_csSup ((G.bddAbove_bakerNorineRankSet D).insert (-1)) (Set.mem_insert_of_mem (-1) ?_)⟩
  · rcases Set.mem_insert_iff.mp (G.bakerNorineRank_mem_insert D) with heq | hmem
    · omega
    · exact (G.mem_bakerNorineRankSet_of_le (by omega) hle hmem).2 E hE
        (by rw [hdeg, Int.toNat_of_nonneg hs])
  · exact ⟨by omega, fun E hE hdeg ↦ hall E hE (by rwa [Int.toNat_of_nonneg hs] at hdeg)⟩

/-- Non-negative Baker–Norine rank is equivalent to `G.HasEffectiveLinearlyEquiv D`. -/
@[simp, grind =]
theorem bakerNorineRank_nonneg_iff (D : G.Vertex → ℤ) :
    0 ≤ G.bakerNorineRank D ↔ G.HasEffectiveLinearlyEquiv D := by
  rw [G.le_bakerNorineRank_iff D le_rfl]
  refine ⟨fun h ↦ by simpa using h 0 le_rfl divDeg_zero, fun h E hE hdeg ↦ ?_⟩
  rwa [eq_zero_of_nonneg_of_divDeg_eq_zero hE hdeg, sub_zero]

/-- A divisor has Baker–Norine rank `-1` if and only if it has no effective linear equivalent. -/
@[simp, grind =]
theorem bakerNorineRank_eq_neg_one_iff (D : G.Vertex → ℤ) :
    G.bakerNorineRank D = -1 ↔ ¬ G.HasEffectiveLinearlyEquiv D := by
  rw [← G.bakerNorineRank_nonneg_iff]
  have hge := G.neg_one_le_bakerNorineRank D
  omega

variable {G} in
/-- Linearly equivalent divisors have equal admissible rank sets. -/
theorem LinearlyEquiv.bakerNorineRankSet_eq {D₁ D₂ : G.Vertex → ℤ} (h : G.LinearlyEquiv D₁ D₂) :
    G.bakerNorineRankSet D₁ = G.bakerNorineRankSet D₂ := by
  ext r
  simp only [mem_bakerNorineRankSet_iff]
  refine and_congr_right' (forall_congr' fun E ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_)
  exact (h.sub (LinearlyEquiv.refl G E)).hasEffectiveLinearlyEquiv_iff

variable {G} in
/-- Baker–Norine rank is invariant under linear equivalence. -/
theorem LinearlyEquiv.bakerNorineRank_eq {D₁ D₂ : G.Vertex → ℤ} (h : G.LinearlyEquiv D₁ D₂) :
    G.bakerNorineRank D₁ = G.bakerNorineRank D₂ := by
  rw [bakerNorineRank_def, bakerNorineRank_def, h.bakerNorineRankSet_eq]

/-- Subtracting an effective divisor does not increase the Baker–Norine rank. -/
theorem bakerNorineRank_sub_le_of_nonneg (D : G.Vertex → ℤ) {E : G.Vertex → ℤ} (hE : 0 ≤ E) :
    G.bakerNorineRank (D - E) ≤ G.bakerNorineRank D := by
  by_cases hnn : 0 ≤ G.bakerNorineRank (D - E)
  · rw [G.le_bakerNorineRank_iff D hnn]
    intro F hF hdegF
    obtain ⟨H, hH, f, hf⟩ := (G.le_bakerNorineRank_iff (D - E) hnn).mp le_rfl F hF hdegF
    exact ⟨H + E, fun v ↦ add_nonneg (hH v) (hE v), f, by rw [← hf]; abel⟩
  · have hge := G.neg_one_le_bakerNorineRank D
    omega

/-- The zero divisor on `G` has Baker–Norine rank `0`. -/
@[simp, grind =]
theorem bakerNorineRank_zero : G.bakerNorineRank 0 = 0 := by
  have hnn : 0 ≤ G.bakerNorineRank 0 := (G.bakerNorineRank_nonneg_iff 0).mpr (.of_nonneg G le_rfl)
  have hle := G.bakerNorineRank_le_max_divDeg 0
  rw [divDeg_zero] at hle
  omega

end BakerNorineRank

/-! ### Subset firing and uniqueness of $v_0$-reduced divisors -/

section ReducedDivisors

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Subset chip-firing divisor $\mathrm{div}_G(\mathbf{1}_S)$ firing every vertex in `S` once. -/
def fireSubset (S : Finset G.Vertex) : G.Vertex → ℤ := G.prinDiv (fun v ↦ if v ∈ S then 1 else 0)

/-- Definitional equation for `DualGraph.fireSubset`. -/
lemma fireSubset_def (S : Finset G.Vertex) :
    G.fireSubset S = G.prinDiv (fun v ↦ if v ∈ S then 1 else 0) := rfl

/-- Firing the empty vertex subset yields the zero divisor. -/
@[simp, grind =]
lemma fireSubset_empty : G.fireSubset ∅ = 0 := by ext v; simp [fireSubset]

/-- Firing the full vertex set yields the zero divisor. -/
@[simp, grind =]
lemma fireSubset_univ : G.fireSubset univ = 0 := by ext v; simp [fireSubset]

/-- At a vertex `v ∈ S`, firing `S` adds the net outdegree `∑ w ∈ Sᶜ, (G.halfEdgeLink v w : ℤ)`. -/
theorem fireSubset_apply_of_mem {S : Finset G.Vertex} {v : G.Vertex} (hv : v ∈ S) :
    G.fireSubset S v = ∑ w ∈ Sᶜ, (G.halfEdgeLink v w : ℤ) := by
  rw [fireSubset_def, prinDiv_apply, ← sum_add_sum_compl S,
    sum_eq_zero (s := S) fun w hw ↦ by simp [hv, hw], zero_add]
  exact sum_congr rfl fun w hw ↦ by simp [hv, mem_compl.mp hw]

/-- At `v ∉ S`, firing `S` subtracts the incoming links `∑ w ∈ S, (G.halfEdgeLink v w : ℤ)`. -/
theorem fireSubset_apply_of_notMem {S : Finset G.Vertex} {v : G.Vertex} (hv : v ∉ S) :
    G.fireSubset S v = -∑ w ∈ S, (G.halfEdgeLink v w : ℤ) := by
  rw [fireSubset_def, prinDiv_apply, ← sum_add_sum_compl S,
    sum_eq_zero (s := Sᶜ) fun w hw ↦ by simp [hv, mem_compl.mp hw], add_zero, ← sum_neg_distrib]
  exact sum_congr rfl fun w hw ↦ by simp [hv, hw]

/-- Every subset chip-firing divisor has total degree `0`. -/
@[simp, grind =]
theorem divDeg_fireSubset (S : Finset G.Vertex) : divDeg (G.fireSubset S) = 0 := G.divDeg_prinDiv _

/-- A divisor `D` is $v_0$-reduced if `0 ≤ D v` for `v ≠ v₀` and every nonempty `A ⊆ V \ {v₀}` has
some `v ∈ A` with `D v < ∑ w ∈ Aᶜ, (G.halfEdgeLink v w : ℤ)`. -/
def IsReducedDiv (v₀ : G.Vertex) (D : G.Vertex → ℤ) : Prop :=
  (∀ v, v ≠ v₀ → 0 ≤ D v) ∧
    ∀ A : Finset G.Vertex, A.Nonempty → v₀ ∉ A →
      ∃ v ∈ A, D v < ∑ w ∈ Aᶜ, (G.halfEdgeLink v w : ℤ)

/-- Characterization of `v₀`-reducedness via non-negativity off `v₀` and subset outdegree. -/
@[grind =]
lemma isReducedDiv_iff (v₀ : G.Vertex) (D : G.Vertex → ℤ) :
    G.IsReducedDiv v₀ D ↔
      (∀ v, v ≠ v₀ → 0 ≤ D v) ∧
        ∀ A : Finset G.Vertex, A.Nonempty → v₀ ∉ A →
          ∃ v ∈ A, D v < ∑ w ∈ Aᶜ, (G.halfEdgeLink v w : ℤ) := Iff.rfl

/-- The zero divisor on any connected dual graph `G` is `v₀`-reduced at every vertex `v₀`. -/
theorem isReducedDiv_zero (v₀ : G.Vertex) : G.IsReducedDiv v₀ 0 := by
  refine ⟨fun _ _ ↦ le_rfl, fun A hA hv₀A ↦ ?_⟩
  have hcut := G.cutValence_pos_of_nonempty_of_compl_nonempty hA ⟨v₀, mem_compl.mpr hv₀A⟩
  by_contra! hall
  simp only [Pi.zero_apply, ← Nat.cast_sum, Nat.cast_nonpos] at hall
  exact hcut.ne' (sum_eq_zero hall)

variable {G} in
private lemma max_attained_at_base_of_nonneg_of_isReducedDiv {v₀ : G.Vertex}
    {D₁ D₂ f : G.Vertex → ℤ} (hD₁ : ∀ v, v ≠ v₀ → 0 ≤ D₁ v) (hD₂ : G.IsReducedDiv v₀ D₂)
    (hf : D₂ - D₁ = G.prinDiv f) (w : G.Vertex) : f w ≤ f v₀ := by
  let S : Finset ℤ := univ.image f
  have hS : S.Nonempty := ⟨f v₀, mem_image_of_mem f (mem_univ v₀)⟩
  let M : ℤ := S.max' hS
  have hM_le : ∀ u, f u ≤ M := fun u ↦ S.le_max' (f u) (mem_image_of_mem f (mem_univ u))
  let A : Finset G.Vertex := {u : G.Vertex | f u = M}
  have hA_ne : A.Nonempty := by
    obtain ⟨u, _, hu⟩ := mem_image.mp (S.max'_mem hS)
    exact ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩
  have hv₀A : v₀ ∈ A := by
    by_contra hv₀_not
    obtain ⟨v, hvA, hlt⟩ := hD₂.2 A hA_ne hv₀_not
    have hvM : f v = M := (mem_filter.mp hvA).2
    have hprin : (∑ u ∈ Aᶜ, (G.halfEdgeLink v u : ℤ)) ≤ G.prinDiv f v := by
      rw [prinDiv_apply, ← sum_add_sum_compl A,
        sum_eq_zero (s := A) fun u hu ↦ by simp [hvM, (mem_filter.mp hu).2], zero_add]
      refine sum_le_sum fun u hu ↦ ?_
      have hne : f u ≠ M := by simpa [A] using hu
      have hdiff : 1 ≤ f v - f u := by have := hM_le u; omega
      nlinarith [Int.natCast_nonneg (G.halfEdgeLink v u)]
    have hD₁_nn : 0 ≤ D₁ v := hD₁ v fun heq ↦ hv₀_not (heq ▸ hvA)
    have heq_v : D₂ v - D₁ v = G.prinDiv f v := congr_fun hf v
    omega
  exact (mem_filter.mp hv₀A).2 ▸ hM_le w

variable {G} in
/-- **Uniqueness of $v_0$-reduced divisors:** linearly equivalent $v_0$-reduced divisors agree. -/
theorem eq_of_isReducedDiv_of_linearlyEquiv {v₀ : G.Vertex} {D₁ D₂ : G.Vertex → ℤ}
    (h₁ : G.IsReducedDiv v₀ D₁) (h₂ : G.IsReducedDiv v₀ D₂)
    (hlin : G.LinearlyEquiv D₁ D₂) : D₁ = D₂ := by
  obtain ⟨f, hf⟩ := hlin
  have hmax₁ := max_attained_at_base_of_nonneg_of_isReducedDiv h₁.1 h₂ hf
  have hmax₂ := max_attained_at_base_of_nonneg_of_isReducedDiv h₂.1 h₁
    (f := -f) (by rw [map_neg, ← hf, neg_sub])
  have hconst : f = Function.const G.Vertex (f v₀) :=
    funext fun w ↦ by have := hmax₁ w; have : -f w ≤ -f v₀ := hmax₂ w; simp; omega
  rw [hconst, G.prinDiv_const] at hf
  ext v
  have hv : D₂ v - D₁ v = 0 := congr_fun hf v
  omega

variable {G} in
/-- For a $v_0$-reduced divisor `D`, $0 \le r_G(D)$ holds if and only if $0 \le D(v_0)$. -/
theorem IsReducedDiv.bakerNorineRank_nonneg_iff {v₀ : G.Vertex} {D : G.Vertex → ℤ}
    (hD : G.IsReducedDiv v₀ D) : 0 ≤ G.bakerNorineRank D ↔ 0 ≤ D v₀ := by
  rw [G.bakerNorineRank_nonneg_iff]
  refine ⟨fun ⟨E, hE, hlin⟩ ↦ ?_, fun hv₀ ↦ .of_nonneg G fun v ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hlin.symm
    have hmax := max_attained_at_base_of_nonneg_of_isReducedDiv (fun v _ ↦ hE v) hD hf
    have hprin_nn : 0 ≤ G.prinDiv f v₀ :=
      sum_nonneg fun w _ ↦ mul_nonneg (Int.natCast_nonneg _) (by have := hmax w; omega)
    have heq_v₀ : D v₀ - E v₀ = G.prinDiv f v₀ := congr_fun hf v₀
    have hEv₀ : 0 ≤ E v₀ := hE v₀
    omega
  · exact if hv : v = v₀ then hv ▸ hv₀ else hD.1 v hv

end ReducedDivisors

/-! ### Acyclic orientation divisors -/

section AcyclicOrientations

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Acyclic orientation divisor $\nu_\sigma(v) = (\sum_{j < \sigma^{-1}(v)} \ell_G(v, \sigma(j))) -
1$ attached to `σ : Fin (Fintype.card G.Vertex) ≃ G.Vertex`. -/
def orientationDiv (σ : Fin (Fintype.card G.Vertex) ≃ G.Vertex) (v : G.Vertex) : ℤ :=
  (∑ j ∈ univ.filter (· < σ.symm v), (G.halfEdgeLink v (σ j) : ℤ)) - 1

/-- Definitional equation for `DualGraph.orientationDiv`. -/
lemma orientationDiv_def (σ : Fin (Fintype.card G.Vertex) ≃ G.Vertex) :
    G.orientationDiv σ =
      fun v ↦ (∑ j ∈ univ.filter (· < σ.symm v), (G.halfEdgeLink v (σ j) : ℤ)) - 1 := rfl

/-- Pointwise evaluation of the acyclic orientation divisor `G.orientationDiv σ` at `v`. -/
@[simp, grind =]
lemma orientationDiv_apply (σ : Fin (Fintype.card G.Vertex) ≃ G.Vertex) (v : G.Vertex) :
    G.orientationDiv σ v =
      (∑ j ∈ univ.filter (· < σ.symm v), (G.halfEdgeLink v (σ j) : ℤ)) - 1 := rfl

private lemma sum_lt_add_sum_gt_halfEdgeLink (hloop : ∀ v, G.halfEdgeLink v v = 0)
    (σ : Fin (Fintype.card G.Vertex) ≃ G.Vertex) (i : Fin (Fintype.card G.Vertex)) :
    (∑ j ∈ univ.filter (· < i), (G.halfEdgeLink (σ i) (σ j) : ℤ)) +
      (∑ j ∈ univ.filter (i < ·), (G.halfEdgeLink (σ i) (σ j) : ℤ)) = (G.valence (σ i) : ℤ) := by
  have hval : (G.valence (σ i) : ℤ) = ∑ w, (G.halfEdgeLink (σ i) w : ℤ) := by
    exact_mod_cast (G.sum_halfEdgeLink_eq_valence (σ i)).symm
  rw [hval, ← Equiv.sum_comp σ (fun w ↦ (G.halfEdgeLink (σ i) w : ℤ)),
    sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [hji, lt_asymm hji]
  · simp [hloop (σ j)]
  · simp [hij, lt_asymm hij]

/-- On a loop-free dual graph with `G.genus = 0`, every orientation divisor has degree `pₐ - 1`. -/
theorem divDeg_orientationDiv (hloop : ∀ v, G.halfEdgeLink v v = 0) (hgenus : G.genus = 0)
    (σ : Fin (Fintype.card G.Vertex) ≃ G.Vertex) :
    divDeg (G.orientationDiv σ) = (G.arithmeticGenus : ℤ) - 1 := by
  let Slt : ℤ := ∑ i, ∑ j ∈ univ.filter (· < i), (G.halfEdgeLink (σ i) (σ j) : ℤ)
  let Sgt : ℤ := ∑ i, ∑ j ∈ univ.filter (i < ·), (G.halfEdgeLink (σ i) (σ j) : ℤ)
  have hSgt_eq : Sgt = Slt := by
    simp only [Sgt, Slt, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by rw [G.halfEdgeLink_comm (σ i) (σ j)]
  have hsum_both : Slt + Sgt = 2 * (Fintype.card G.Edge : ℤ) := by
    simp only [Slt, Sgt, ← sum_add_distrib, G.sum_lt_add_sum_gt_halfEdgeLink hloop σ]
    rw [Equiv.sum_comp σ (fun v ↦ (G.valence v : ℤ))]
    exact_mod_cast G.sum_valence
  have hdeg : divDeg (G.orientationDiv σ) = Slt - (Fintype.card G.Vertex : ℤ) := by
    rw [divDeg_def, ← Equiv.sum_comp σ]
    simp only [orientationDiv_apply, Equiv.symm_apply_apply, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  have hgen_id : (G.arithmeticGenus : ℤ) + (Fintype.card G.Vertex : ℤ) =
      ∑ v, (G.genus v : ℤ) + (Fintype.card G.Edge : ℤ) + 1 := by
    exact_mod_cast G.arithmeticGenus_add_card_vertex
  have hgen0 : ∑ v, (G.genus v : ℤ) = 0 := by simp [hgenus]
  omega

/-- Canonical reversal duality (`G.genus = 0`, loop-free): $K_G - \nu_\sigma = \nu_{\sigma \circ
\mathrm{rev}}$. -/
theorem canonicalDivisor_sub_orientationDiv (hloop : ∀ v, G.halfEdgeLink v v = 0)
    (hgenus : G.genus = 0) (σ : Fin (Fintype.card G.Vertex) ≃ G.Vertex) :
    G.canonicalDivisor - G.orientationDiv σ = G.orientationDiv (Fin.revPerm.trans σ) := by
  ext v
  let i := σ.symm v
  have hrev_sum : (∑ j ∈ univ.filter (· < i.rev),
      (G.halfEdgeLink v ((Fin.revPerm.trans σ) j) : ℤ)) =
      ∑ k ∈ univ.filter (i < ·), (G.halfEdgeLink v (σ k) : ℤ) := by
    simp only [sum_filter, Equiv.trans_apply, Fin.revPerm_apply]
    rw [← Equiv.sum_comp Fin.revPerm]
    exact sum_congr rfl fun k _ ↦ by simp [Fin.rev_lt_rev]
  have htot := G.sum_lt_add_sum_gt_halfEdgeLink hloop σ i
  rw [show σ i = v from σ.apply_symm_apply v] at htot
  have hgv : G.genus v = 0 := congr_fun hgenus v
  simp only [Pi.sub_apply, canonicalDivisor_apply, hgv, Nat.cast_zero, mul_zero, zero_sub,
    orientationDiv_apply, show (Fin.revPerm.trans σ).symm v = i.rev from rfl,
    show σ.symm v = i from rfl, hrev_sum]
  omega

/-- Every acyclic orientation divisor $\nu_\sigma$ is unwinnable: $r_G(\nu_\sigma) = -1$. -/
@[simp, grind =]
theorem bakerNorineRank_orientationDiv (σ : Fin (Fintype.card G.Vertex) ≃ G.Vertex) :
    G.bakerNorineRank (G.orientationDiv σ) = -1 := by
  rw [bakerNorineRank_eq_neg_one_iff]
  rintro ⟨E, hE, f, hf⟩
  obtain ⟨v₀⟩ := G.vertexNonempty
  let S : Finset ℤ := univ.image f
  have hS : S.Nonempty := ⟨f v₀, mem_image_of_mem f (mem_univ v₀)⟩
  let m : ℤ := S.min' hS
  have hm_le : ∀ w, m ≤ f w := fun w ↦ S.min'_le (f w) (mem_image_of_mem f (mem_univ w))
  let A : Finset G.Vertex := {w : G.Vertex | f w = m}
  have hA : A.Nonempty := by
    obtain ⟨w, _, hw⟩ := mem_image.mp (S.min'_mem hS)
    exact ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩
  let I : Finset (Fin (Fintype.card G.Vertex)) := A.image σ.symm
  have hI : I.Nonempty := hA.image _
  obtain ⟨v, hvA, hvi₀⟩ := mem_image.mp (I.min'_mem hI)
  have hfm : f v = m := (mem_filter.mp hvA).2
  have hprin_le : G.prinDiv f v ≤ -∑ w ∈ Aᶜ, (G.halfEdgeLink v w : ℤ) := by
    rw [prinDiv_apply, ← sum_add_sum_compl A, ← sum_neg_distrib,
      sum_eq_zero (s := A) fun w hw ↦ by simp [hfm, (mem_filter.mp hw).2], zero_add]
    refine sum_le_sum fun w hw ↦ ?_
    have hne : f w ≠ m := by simpa [A] using hw
    have hdiff : f v - f w ≤ -1 := by have := hm_le w; omega
    nlinarith [Int.natCast_nonneg (G.halfEdgeLink v w)]
  have hindeg_le : (∑ j ∈ univ.filter (· < σ.symm v), (G.halfEdgeLink v (σ j) : ℤ)) ≤
      ∑ w ∈ Aᶜ, (G.halfEdgeLink v w : ℤ) := by
    rw [← sum_image (f := fun w ↦ (G.halfEdgeLink v w : ℤ)) (fun _ _ _ _ h ↦ σ.injective h)]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ Int.natCast_nonneg _
    intro w hw
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    have hj_lt : j < I.min' hI := by rw [← hvi₀]; exact (mem_filter.mp hj).2
    refine mem_compl.mpr fun hmemA ↦ not_le_of_gt hj_lt (I.min'_le j ?_)
    simpa [I] using mem_image_of_mem σ.symm hmemA
  have hEv : E v - G.orientationDiv σ v = G.prinDiv f v := congr_fun hf v
  have hEnn : 0 ≤ E v := hE v
  rw [orientationDiv_apply] at hEv
  omega

end AcyclicOrientations

/-! ### Cycle dual-graph chip-firing witnesses (`cycle 3`) -/

section CycleThreeWitnesses

private lemma halfEdgeLink_self_cycle_three (v : ZMod 3) : (cycle 3).halfEdgeLink v v = 0 := by
  rw [(cycle 3).halfEdgeLink_self_eq_zero_iff]; revert v; decide

private lemma isReducedDiv_single_sub_single_cycle_three :
    (cycle 3).IsReducedDiv 1
      (Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 0 1 - Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 1 1) := by
  refine ⟨fun v hv ↦ ?_, fun A hA h1A ↦ ?_⟩
  · fin_cases v <;> [decide; exact False.elim (hv rfl); decide]
  · by_cases h2A : (2 : ZMod 3) ∈ A
    · refine ⟨2, h2A, ?_⟩
      have hle : ((cycle 3).halfEdgeLink 2 1 : ℤ) ≤
          ∑ w ∈ Aᶜ, ((cycle 3).halfEdgeLink 2 w : ℤ) :=
        single_le_sum (fun _ _ ↦ Int.natCast_nonneg _) (mem_compl.mpr h1A)
      have h21 : ((cycle 3).halfEdgeLink 2 1 : ℤ) = 1 := by decide
      have hD2 : (Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 0 1 -
          Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 1 1) 2 = 0 := by decide
      omega
    · have h0A : (0 : ZMod 3) ∈ A := by
        obtain ⟨x : ZMod 3, hx⟩ := hA
        fin_cases x <;> [exact hx; exact (h1A hx).elim; exact (h2A hx).elim]
      refine ⟨0, h0A, ?_⟩
      have hsub : ({1, 2} : Finset (ZMod 3)) ⊆ Aᶜ := fun w hw ↦ by
        rcases (by simpa using hw : w = 1 ∨ w = 2) with rfl | rfl <;>
          [exact mem_compl.mpr h1A; exact mem_compl.mpr h2A]
      have hle : (∑ w ∈ ({1, 2} : Finset (ZMod 3)), ((cycle 3).halfEdgeLink 0 w : ℤ)) ≤
          ∑ w ∈ Aᶜ, ((cycle 3).halfEdgeLink 0 w : ℤ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Int.natCast_nonneg _
      have hsum2 : (∑ w ∈ ({1, 2} : Finset (ZMod 3)), ((cycle 3).halfEdgeLink 0 w : ℤ)) = 2 := by
        decide
      have hD0 : (Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 0 1 -
          Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 1 1) 0 = 1 := by decide
      omega

/-- Nontriviality of the vertex type `ZMod 3` of `DualGraph.cycle 3`. -/
theorem nontrivial_vertex_cycle_three : Nontrivial (cycle 3).Vertex :=
  inferInstanceAs (Nontrivial (ZMod 3))

/-- On the Kodaira $I_3$ triangle `cycle 3`, the unmarked canonical divisor is identically `0`. -/
@[simp, grind =]
theorem canonicalDivisor_cycle_three : (cycle 3).canonicalDivisor = 0 := by
  ext v; simp [canonicalDivisor_apply, valence_cycle]

/-- On `cycle 3`, every acyclic orientation divisor has total degree `0`. -/
@[simp, grind =]
theorem divDeg_orientationDiv_cycle_three
    (σ : Fin (Fintype.card (cycle 3).Vertex) ≃ (cycle 3).Vertex) :
    divDeg ((cycle 3).orientationDiv σ) = 0 := by
  rw [(cycle 3).divDeg_orientationDiv halfEdgeLink_self_cycle_three rfl σ, arithmeticGenus_cycle]
  simp

/-- On `cycle 3`, every acyclic orientation divisor has Baker–Norine rank `-1`. -/
theorem bakerNorineRank_orientationDiv_cycle_three
    (σ : Fin (Fintype.card (cycle 3).Vertex) ≃ (cycle 3).Vertex) :
    (cycle 3).bakerNorineRank ((cycle 3).orientationDiv σ) = -1 :=
  (cycle 3).bakerNorineRank_orientationDiv σ

/-- On `cycle 3`, the zero divisor is `0`-reduced. -/
theorem isReducedDiv_zero_cycle_three : (cycle 3).IsReducedDiv 0 0 :=
  (cycle 3).isReducedDiv_zero 0

/-- Negative witness for `IsReducedDiv` on `cycle 3`: constant `2` is not `0`-reduced (`1 ∈ {1, 2}`
and `2 ∈ {1, 2}` each have outdegree `1 ≤ 2` to `{0}`). -/
theorem not_isReducedDiv_const_two_cycle_three :
    ¬ (cycle 3).IsReducedDiv 0 (Function.const (ZMod 3) 2) := by
  intro h
  obtain ⟨v, hv, hlt⟩ := h.2 {1, 2} ⟨1, by simp⟩ (by decide)
  rcases (by simpa using hv : v = 1 ∨ v = 2) with rfl | rfl <;> revert hlt <;> decide

/-- On `cycle 3`, the zero divisor has Baker–Norine rank `0`. -/
theorem bakerNorineRank_zero_cycle_three : (cycle 3).bakerNorineRank 0 = 0 :=
  (cycle 3).bakerNorineRank_zero

/-- On `cycle 3`, the single-point divisor `Pi.single 0 1` has degree `1`. -/
theorem divDeg_single_zero_cycle_three : divDeg (Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 0 1) = 1 :=
  divDeg_single 0 1

/-- On `cycle 3`, `Pi.single 0 1` is `0`-reduced (on `{1, 2}`, vertex `1` has `0 < 1` outdegree). -/
theorem isReducedDiv_single_zero_cycle_three :
    (cycle 3).IsReducedDiv 0 (Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 0 1) := by
  refine ⟨fun v hv ↦ by simp [hv], fun A hA h0A ↦ ?_⟩
  obtain ⟨v, hvA, hlt⟩ := ((cycle 3).isReducedDiv_zero 0).2 A hA h0A
  have hv0 : v ≠ 0 := fun h ↦ h0A (h ▸ hvA)
  exact ⟨v, hvA, by rwa [Pi.single_eq_of_ne hv0]⟩

/-- On `cycle 3`, `Pi.single 0 1` has Baker–Norine rank `0` (effective, while subtracting
`Pi.single 1 1` leaves an unwinnable `1`-reduced divisor). -/
@[simp, grind =]
theorem bakerNorineRank_single_zero_cycle_three :
    (cycle 3).bakerNorineRank (Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 0 1) = 0 := by
  have hnn : 0 ≤ (cycle 3).bakerNorineRank (Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 0 1) :=
    ((cycle 3).bakerNorineRank_nonneg_iff _).mpr
      (.of_nonneg (cycle 3) (single_nonneg 0 zero_le_one))
  have hnot1 : ¬ 1 ≤ (cycle 3).bakerNorineRank (Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 0 1) := by
    rw [(cycle 3).le_bakerNorineRank_iff _ zero_le_one]
    intro hall
    have heff := hall (Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 1 1)
      (single_nonneg 1 zero_le_one) (divDeg_single 1 1)
    have h0 := isReducedDiv_single_sub_single_cycle_three.bakerNorineRank_nonneg_iff.mp
      (((cycle 3).bakerNorineRank_nonneg_iff _).mpr heff)
    revert h0
    decide
  omega

end CycleThreeWitnesses

end DualGraph

end TauCeti
