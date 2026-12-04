/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import PaperLib.Geometry.RealAlgebraic.Dimension
import PaperLib.Geometry.RealAlgebraic.OneDim
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Connected
import TauCeti.NumberTheory.Height.Absolute

/-!
# Algebraic Parts, Bounded-Degree Point Sets, and Pila–Wilkie Base Cases

Foundational definitions, structural finiteness theorems, Northcott finiteness, and base-case and
hypothesis-sharpness theorems (under standard Lean axioms) for the Pila–Wilkie counting theorem on
subsets $X \subseteq \mathbb{R}^n$ (`Fin n → ℝ`).

For any $X \subseteq \mathbb{R}^n$, the algebraic part `PaperLib.Real.algebraicPart X`
($X^{\mathrm{alg}}$) is the union of all connected positive-dimensional semialgebraic subsets
contained in $X$, and the transcendental part `PaperLib.Real.transcendentalPart X`
($X^{\mathrm{trans}} = X \setminus X^{\mathrm{alg}}$) is its complement in $X$. Because connected
positive-dimensional semialgebraic sets coincide with connected infinite and connected nontrivial
semialgebraic sets, $X^{\mathrm{alg}} = \emptyset$ holds if and only if $X$ contains no connected
positive-dimensional (equivalently infinite, or nontrivial) semialgebraic subset. Every
semialgebraic set $X \subseteq \mathbb{R}^n$ and every unary definable set
$X \subseteq \mathbb{R}^1$ in an o-minimal structure `Real.OMinimalStructure` has finite
transcendental part.

On the arithmetic side, `PaperLib.Real.boundedDegreePoints X k T` ($X(k, T)$) consists of points
$x \in X$ whose coordinates satisfy $[\mathbb{Q}(x_i) : \mathbb{Q}] \le k$ (expressed intrinsically
via `Module.rank ℚ ℚ⟮x i⟯ ≤ (k : Cardinal)`) and absolute multiplicative Weil height
$H(x_i) \le T$ (`NumberField.absMulHeight₁ (x i) ≤ T`), specializing at $k = 1$ to the rational
point set `PaperLib.Real.rationalPoints X T` ($X(\mathbb{Q}, T)$). Bounded-degree Northcott
finiteness for the absolute Weil height makes $X(k, T)$ finite for all $X$, $k$, and $T$, yielding
unconditional $O(T^\varepsilon)$ counting bounds on $X^{\mathrm{trans}}(k, T)$ for all
semialgebraic sets and all one-dimensional o-minimal definable sets, while the non-definable lattice
$\mathbb{N} \subseteq \mathbb{R}^1$ and the positive-dimensional interval
$[0, 1] \subseteq \mathbb{R}^1$ demonstrate the sharpness of both o-minimal definability and
removal of $X^{\mathrm{alg}}$.

## Main definitions

- `PaperLib.Real.algebraicPart`, `PaperLib.Real.transcendentalPart`: algebraic and transcendental
  parts of a subset $X \subseteq \mathbb{R}^n$.
- `PaperLib.Real.boundedDegreePoints`, `PaperLib.Real.rationalPoints`: bounded-degree and rational
  point sets of bounded absolute multiplicative Weil height.
- `PaperLib.Real.natLatticeFin1`, `PaperLib.Real.closedUnitIntervalFin1`: sharpness test sets in
  `Fin 1 → ℝ`.

## Main results

- `PaperLib.Real.algebraicPart_eq_empty_iff`,
  `PaperLib.Real.algebraicPart_eq_empty_iff_forall_infinite`,
  `PaperLib.Real.algebraicPart_eq_empty_iff_forall_nontrivial`,
  `PaperLib.Real.finite_transcendentalPart_of_isSemialgebraic`,
  `PaperLib.Real.OMinimalStructure.finite_transcendentalPart_fin_one`: characterizations of
  $X^{\mathrm{alg}} = \emptyset$ and structural finiteness.
- `PaperLib.Real.rank_adjoin_le_natCast_iff`,
  `PaperLib.Real.mem_boundedDegreePoints_iff_isAlgebraic`,
  `PaperLib.Real.boundedDegreePoints_one_eq_rationalPoints`,
  `PaperLib.Real.finite_boundedDegreePoints`, `PaperLib.Real.finite_rationalPoints`:
  minimal-polynomial degree bridges, rational specialization, and Northcott finiteness.
- `PaperLib.Real.pila_semialgebraic_baseCase`,
  `PaperLib.Real.OMinimalStructure.pila_fin_one_baseCase`,
  `PaperLib.Real.algebraicPart_natLatticeFin1`,
  `PaperLib.Real.pila_sharpness_not_definable_natLattice`,
  `PaperLib.Real.isSemialgebraic_closedUnitIntervalFin1`,
  `PaperLib.Real.isDefinable_closedUnitIntervalFin1`,
  `PaperLib.Real.pila_sharpness_algebraicPart_unitInterval`: Pila–Wilkie base cases and
  hypothesis-sharpness counterexamples under standard Lean axioms.

## References

- E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, New Math. Monogr. 4, Cambridge
  Univ. Press, 2006.
- J. Pila, *On the algebraic points of a definable set*, Selecta Math. (N.S.) 15 (2009), no. 1,
  151–170.
- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
- L. van den Dries, *Tame Topology and o-Minimal Structures*, London Math. Soc. Lecture Note Ser.
  248, Cambridge Univ. Press, 1998.
-/

public section

open IntermediateField Polynomial Real Set

namespace PaperLib.Real

/-! ### Algebraic and Transcendental Parts of Subsets of `ℝ^n` -/

section AlgebraicAndTranscendentalPart

/-- The **algebraic part** $X^{\mathrm{alg}}$ of a subset $X \subseteq \mathbb{R}^n$
(`Fin n → ℝ`), defined as the union of all connected semialgebraic subsets $S \subseteq X$ of
semialgebraic dimension at least $1$. -/
def algebraicPart {n : ℕ} (X : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋃₀ {S : Set (Fin n → ℝ) | S ⊆ X ∧ IsConnected S ∧ TauCeti.IsSemialgebraic S ∧
    (1 : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim S}

/-- Explicit set-union definition of `PaperLib.Real.algebraicPart`. -/
theorem algebraicPart_def {n : ℕ} (X : Set (Fin n → ℝ)) :
    algebraicPart X = ⋃₀ {S : Set (Fin n → ℝ) | S ⊆ X ∧ IsConnected S ∧
      TauCeti.IsSemialgebraic S ∧ (1 : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim S} := by
  rfl

/-- A point $x \in \mathbb{R}^n$ lies in `PaperLib.Real.algebraicPart X` if and only if $x$ belongs
to some connected positive-dimensional semialgebraic subset $S \subseteq X$. -/
@[grind =]
theorem mem_algebraicPart_iff {n : ℕ} {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ algebraicPart X ↔ ∃ S : Set (Fin n → ℝ),
      S ⊆ X ∧ IsConnected S ∧ TauCeti.IsSemialgebraic S ∧
        (1 : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim S ∧ x ∈ S := by
  simp only [algebraicPart, mem_sUnion, mem_ofPred_eq]
  exact ⟨fun ⟨S, ⟨hSX, hc, hs, hd⟩, hxS⟩ ↦ ⟨S, hSX, hc, hs, hd, hxS⟩,
    fun ⟨S, hSX, hc, hs, hd, hxS⟩ ↦ ⟨S, ⟨hSX, hc, hs, hd⟩, hxS⟩⟩

/-- The algebraic part of $X$ is contained in $X$. -/
theorem algebraicPart_subset {n : ℕ} (X : Set (Fin n → ℝ)) :
    algebraicPart X ⊆ X :=
  sUnion_subset fun _ hS ↦ hS.1

/-- Monotonicity of `PaperLib.Real.algebraicPart` under set inclusion. -/
theorem algebraicPart_mono {n : ℕ} {X Y : Set (Fin n → ℝ)} (hXY : X ⊆ Y) :
    algebraicPart X ⊆ algebraicPart Y :=
  sUnion_mono fun _ hS ↦ ⟨hS.1.trans hXY, hS.2⟩

/-- The algebraic part of the empty set is empty. -/
@[simp]
theorem algebraicPart_empty {n : ℕ} :
    algebraicPart (∅ : Set (Fin n → ℝ)) = ∅ :=
  subset_empty_iff.mp (algebraicPart_subset ∅)

/-- Every subset of zero-dimensional Euclidean space `Fin 0 → ℝ` has empty algebraic part. -/
@[simp]
theorem algebraicPart_fin_zero (X : Set (Fin 0 → ℝ)) :
    algebraicPart X = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hx ↦ by
    obtain ⟨S, _, _, _, hdim, _⟩ := mem_algebraicPart_iff.mp hx
    have hle : (1 : WithBot ℕ∞) ≤ (0 : ℕ) := hdim.trans (TauCeti.semialgebraicDim_le S)
    have : 1 ≤ 0 := by exact_mod_cast hle
    omega

/-- Every connected positive-dimensional semialgebraic subset $S \subseteq X$ is contained in
`PaperLib.Real.algebraicPart X`. -/
theorem subset_algebraicPart_of_isConnected_isSemialgebraic {n : ℕ} {X S : Set (Fin n → ℝ)}
    (hSX : S ⊆ X) (hconn : IsConnected S) (hsemi : TauCeti.IsSemialgebraic S)
    (hdim : (1 : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim S) :
    S ⊆ algebraicPart X :=
  subset_sUnion_of_mem ⟨hSX, hconn, hsemi, hdim⟩

/-- For $n \ge 1$, the algebraic part of the full ambient space `Fin n → ℝ` is `Set.univ`. -/
theorem algebraicPart_univ_of_pos {n : ℕ} (hn : 1 ≤ n) :
    algebraicPart (univ : Set (Fin n → ℝ)) = univ :=
  Subset.antisymm (algebraicPart_subset _) <|
    subset_algebraicPart_of_isConnected_isSemialgebraic Subset.rfl isConnected_univ
      TauCeti.isSemialgebraic_univ (by rw [TauCeti.semialgebraicDim_univ]; exact_mod_cast hn)

private lemma infinite_iff_nontrivial_of_isConnected {n : ℕ} {S : Set (Fin n → ℝ)}
    (hconn : IsConnected S) : S.Infinite ↔ S.Nontrivial := by
  refine ⟨Set.Infinite.nontrivial, fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  let f : (Fin n → ℝ) → ℝ := fun z ↦ z i
  have hconn_img : IsConnected (f '' S) := hconn.image f (continuous_apply i).continuousOn
  have hmin : min (x i) (y i) ∈ f '' S := by
    rcases min_choice (x i) (y i) with h | h <;> rw [h]
    · exact mem_image_of_mem f hx
    · exact mem_image_of_mem f hy
  have hmax : max (x i) (y i) ∈ f '' S := by
    rcases max_choice (x i) (y i) with h | h <;> rw [h]
    · exact mem_image_of_mem f hx
    · exact mem_image_of_mem f hy
  have hsub : Ioo (min (x i) (y i)) (max (x i) (y i)) ⊆ f '' S :=
    Ioo_subset_Icc_self.trans (hconn_img.isPreconnected.Icc_subset hmin hmax)
  exact ((Ioo_infinite (min_lt_max.mpr hi)).mono hsub).of_image f

/-- A subset $X \subseteq \mathbb{R}^n$ has empty algebraic part if and only if $X$ contains no
connected positive-dimensional semialgebraic subset. -/
theorem algebraicPart_eq_empty_iff {n : ℕ} {X : Set (Fin n → ℝ)} :
    algebraicPart X = ∅ ↔
      ∀ S ⊆ X, IsConnected S → TauCeti.IsSemialgebraic S →
        ¬ (1 : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim S := by
  rw [eq_empty_iff_forall_notMem]
  refine ⟨fun h S hSX hconn hsemi hdim ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, hxS⟩ := hconn.nonempty
    exact h x (subset_algebraicPart_of_isConnected_isSemialgebraic hSX hconn hsemi hdim hxS)
  · obtain ⟨S, hSX, hconn, hsemi, hdim, _⟩ := mem_algebraicPart_iff.mp hx
    exact h S hSX hconn hsemi hdim

/-- A subset $X \subseteq \mathbb{R}^n$ has empty algebraic part if and only if $X$ contains no
connected infinite semialgebraic subset. -/
theorem algebraicPart_eq_empty_iff_forall_infinite {n : ℕ} {X : Set (Fin n → ℝ)} :
    algebraicPart X = ∅ ↔
      ∀ S ⊆ X, IsConnected S → TauCeti.IsSemialgebraic S → ¬ S.Infinite := by
  rw [algebraicPart_eq_empty_iff]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ hsemi ↦
    not_congr hsemi.infinite_iff_one_le_semialgebraicDim.symm

/-- A subset $X \subseteq \mathbb{R}^n$ has empty algebraic part if and only if $X$ contains no
connected nontrivial semialgebraic subset. -/
theorem algebraicPart_eq_empty_iff_forall_nontrivial {n : ℕ} {X : Set (Fin n → ℝ)} :
    algebraicPart X = ∅ ↔
      ∀ S ⊆ X, IsConnected S → TauCeti.IsSemialgebraic S → ¬ S.Nontrivial := by
  rw [algebraicPart_eq_empty_iff_forall_infinite]
  exact forall₂_congr fun _ _ ↦ forall_congr' fun hconn ↦ forall_congr' fun _ ↦
    not_congr (infinite_iff_nontrivial_of_isConnected hconn)

/-- The **transcendental part** $X^{\mathrm{trans}} = X \setminus X^{\mathrm{alg}}$ of a subset
$X \subseteq \mathbb{R}^n$ (`Fin n → ℝ`). -/
def transcendentalPart {n : ℕ} (X : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  X \ algebraicPart X

/-- Explicit set-difference definition of `PaperLib.Real.transcendentalPart`. -/
theorem transcendentalPart_def {n : ℕ} (X : Set (Fin n → ℝ)) :
    transcendentalPart X = X \ algebraicPart X := by
  rfl

/-- Membership characterization for `PaperLib.Real.transcendentalPart`. -/
@[simp, grind =]
theorem mem_transcendentalPart_iff {n : ℕ} {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ transcendentalPart X ↔ x ∈ X ∧ x ∉ algebraicPart X := by
  rfl

/-- The transcendental part of $X$ is contained in $X$. -/
theorem transcendentalPart_subset {n : ℕ} (X : Set (Fin n → ℝ)) :
    transcendentalPart X ⊆ X :=
  sdiff_subset

/-- The transcendental part of the empty set is empty. -/
@[simp]
theorem transcendentalPart_empty {n : ℕ} :
    transcendentalPart (∅ : Set (Fin n → ℝ)) = ∅ :=
  empty_sdiff _

/-- The transcendental part of $X$ equals $X$ if and only if the algebraic part of $X$ is empty. -/
theorem transcendentalPart_eq_self_iff {n : ℕ} {X : Set (Fin n → ℝ)} :
    transcendentalPart X = X ↔ algebraicPart X = ∅ := by
  refine ⟨fun h ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_,
    fun h ↦ by rw [transcendentalPart_def, h, sdiff_empty]⟩
  have hx' : x ∈ transcendentalPart X := h.symm ▸ algebraicPart_subset X hx
  exact hx'.2 hx

/-- Every semialgebraic subset $X \subseteq \mathbb{R}^n$ has finite transcendental part, since $X$
decomposes into finitely many connected semialgebraic pieces whose positive-dimensional members lie
in $X^{\mathrm{alg}}$ and whose remaining zero-dimensional members are finite. -/
theorem finite_transcendentalPart_of_isSemialgebraic {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : TauCeti.IsSemialgebraic X) : (transcendentalPart X).Finite := by
  obtain ⟨𝒞, h𝒞_fin, _, h𝒞_cells, h𝒞_union⟩ := hX.exists_finite_isConnected_partition
  refine ((h𝒞_fin.subset (sep_subset _ _)).sUnion fun C hC ↦
    (h𝒞_cells C hC.1).2.finite_iff_semialgebraicDim_le_zero.mpr hC.2).subset ?_
  rintro x ⟨hxX, hx_not_alg⟩
  obtain ⟨C, hC𝒞, hxC⟩ := mem_sUnion.mp (h𝒞_union ▸ hxX)
  refine mem_sUnion.mpr ⟨C, ⟨hC𝒞, ?_⟩, hxC⟩
  by_contra hnot_le
  have hinf : C.Infinite :=
    fun hfin ↦ hnot_le ((h𝒞_cells C hC𝒞).2.finite_iff_semialgebraicDim_le_zero.mp hfin)
  exact hx_not_alg (subset_algebraicPart_of_isConnected_isSemialgebraic
    (h𝒞_union ▸ subset_sUnion_of_mem hC𝒞) (h𝒞_cells C hC𝒞).1 (h𝒞_cells C hC𝒞).2
    ((h𝒞_cells C hC𝒞).2.infinite_iff_one_le_semialgebraicDim.mp hinf) hxC)

private lemma isSemialgebraic_of_isDefinable_fin_one (D : OMinimalStructure)
    {X : Set (Fin 1 → ℝ)} (hX : D.IsDefinable X) : TauCeti.IsSemialgebraic X := by
  convert TauCeti.isSemialgebraic_setOf_apply_zero_mem_iff.mpr
    hX.isFiniteUnionOfPointsAndIntervals_fin_one using 1
  ext x
  simp [show ![x 0] = x from funext fun i ↦ by fin_cases i; rfl]

/-- Every unary subset $X \subseteq \mathbb{R}^1$ definable in an o-minimal structure `D` has finite
transcendental part, since o-minimality forces $X$ to be a finite union of points and open intervals
and hence semialgebraic. -/
theorem OMinimalStructure.finite_transcendentalPart_fin_one (D : OMinimalStructure)
    {X : Set (Fin 1 → ℝ)} (hX : D.IsDefinable X) : (transcendentalPart X).Finite :=
  finite_transcendentalPart_of_isSemialgebraic (isSemialgebraic_of_isDefinable_fin_one D hX)

end AlgebraicAndTranscendentalPart

/-! ### Bounded-Degree and Rational Point Sets `X(k, T)` and `X(ℚ, T)` -/

section BoundedDegreeAndRationalPoints

/-- The **bounded-degree point set** $X(k, T)$ of a subset $X \subseteq \mathbb{R}^n$ (`Fin n → ℝ`),
consisting of all $x \in X$ whose coordinates generate field extensions of $\mathbb{Q}$ of vector
space rank at most $k$ and have absolute multiplicative Weil height at most $T$. -/
def boundedDegreePoints {n : ℕ} (X : Set (Fin n → ℝ)) (k : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {x ∈ X | ∀ i : Fin n, Module.rank ℚ ℚ⟮x i⟯ ≤ (k : Cardinal) ∧
    NumberField.absMulHeight₁ (x i) ≤ T}

/-- Explicit set-builder definition of `PaperLib.Real.boundedDegreePoints`. -/
theorem boundedDegreePoints_def {n : ℕ} (X : Set (Fin n → ℝ)) (k : ℕ) (T : ℝ) :
    boundedDegreePoints X k T = {x ∈ X | ∀ i : Fin n,
      Module.rank ℚ ℚ⟮x i⟯ ≤ (k : Cardinal) ∧ NumberField.absMulHeight₁ (x i) ≤ T} := by
  rfl

/-- Membership characterization for `PaperLib.Real.boundedDegreePoints`. -/
@[grind =]
theorem mem_boundedDegreePoints_iff {n : ℕ} {X : Set (Fin n → ℝ)} {k : ℕ} {T : ℝ}
    {x : Fin n → ℝ} :
    x ∈ boundedDegreePoints X k T ↔
      x ∈ X ∧ ∀ i : Fin n, Module.rank ℚ ℚ⟮x i⟯ ≤ (k : Cardinal) ∧
        NumberField.absMulHeight₁ (x i) ≤ T := by
  rfl

/-- Over any characteristic-zero field $F$, the simple extension $\mathbb{Q}(z)$ has positive
$\mathbb{Q}$-rank, so `Module.rank ℚ ℚ⟮z⟯ ≤ 0` never holds. -/
theorem not_rank_adjoin_le_zero {F : Type*} [Field F] [CharZero F] (z : F) :
    ¬ Module.rank ℚ ℚ⟮z⟯ ≤ 0 :=
  not_le_of_gt rank_pos

/-- Any element $z$ of a characteristic-zero field $F$ whose simple extension $\mathbb{Q}(z)$ has
finite cardinal $\mathbb{Q}$-rank bounded by $k \in \mathbb{N}$ is algebraic over $\mathbb{Q}$. -/
theorem isAlgebraic_of_rank_adjoin_le_natCast {F : Type*} [Field F] [CharZero F] {z : F} {k : ℕ}
    (h : Module.rank ℚ ℚ⟮z⟯ ≤ (k : Cardinal)) : IsAlgebraic ℚ z := by
  have : Module.Finite ℚ ℚ⟮z⟯ :=
    Module.rank_lt_aleph0_iff.mp (h.trans_lt Cardinal.natCast_lt_aleph0)
  have hz : IsIntegral ℚ (AdjoinSimple.gen ℚ z) := Algebra.IsIntegral.isIntegral _
  exact isAlgebraic_iff_isIntegral.mpr (by simpa using hz.map ℚ⟮z⟯.val)

/-- For $k \ge 1$ and $z$ in a characteristic-zero field $F$, the extension degree bound
`Module.rank ℚ ℚ⟮z⟯ ≤ (k : Cardinal)` is equivalent to $z$ being algebraic over $\mathbb{Q}$ with
minimal polynomial of degree `(minpoly ℚ z).degree ≤ (k : WithBot ℕ)`. -/
theorem rank_adjoin_le_natCast_iff {F : Type*} [Field F] [CharZero F] {z : F} {k : ℕ}
    (hk : 1 ≤ k) :
    Module.rank ℚ ℚ⟮z⟯ ≤ (k : Cardinal) ↔
      IsAlgebraic ℚ z ∧ (minpoly ℚ z).degree ≤ (k : WithBot ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨fun h ↦ ?_, fun ⟨hz, hdeg⟩ ↦ ?_⟩
  · have hz : IsAlgebraic ℚ z := isAlgebraic_of_rank_adjoin_le_natCast h
    have hz_int : IsIntegral ℚ z := hz.isIntegral
    have : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional hz_int
    rw [← Module.finrank_eq_rank, IntermediateField.adjoin.finrank hz_int, Nat.cast_le] at h
    exact ⟨hz, Polynomial.natDegree_le_iff_degree_le.mp h⟩
  · have hz_int : IsIntegral ℚ z := hz.isIntegral
    have : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional hz_int
    rw [← Module.finrank_eq_rank, IntermediateField.adjoin.finrank hz_int, Nat.cast_le]
    exact Polynomial.natDegree_le_iff_degree_le.mpr hdeg

/-- For $k \ge 1$, a point $x \in \mathbb{R}^n$ belongs to `PaperLib.Real.boundedDegreePoints X k T`
if and only if $x \in X$ and every coordinate $x_i$ is algebraic over $\mathbb{Q}$ with
minimal-polynomial degree at most $k$ and absolute multiplicative Weil height at most $T$. -/
theorem mem_boundedDegreePoints_iff_isAlgebraic {n : ℕ} {X : Set (Fin n → ℝ)} {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} {x : Fin n → ℝ} :
    x ∈ boundedDegreePoints X k T ↔
      x ∈ X ∧ ∀ i : Fin n, IsAlgebraic ℚ (x i) ∧
        (minpoly ℚ (x i)).degree ≤ (k : WithBot ℕ) ∧ NumberField.absMulHeight₁ (x i) ≤ T := by
  rw [mem_boundedDegreePoints_iff]
  exact and_congr_right' (forall_congr' fun _ ↦
    (and_congr_left' (rank_adjoin_le_natCast_iff hk)).trans and_assoc)

/-- Every bounded-degree point of $X$ lies in $X$. -/
theorem boundedDegreePoints_subset {n : ℕ} (X : Set (Fin n → ℝ)) (k : ℕ) (T : ℝ) :
    boundedDegreePoints X k T ⊆ X :=
  sep_subset _ _

/-- Monotonicity of `PaperLib.Real.boundedDegreePoints` in the ambient subset $X$. -/
theorem boundedDegreePoints_mono_set {n : ℕ} {X Y : Set (Fin n → ℝ)} (hXY : X ⊆ Y) (k : ℕ)
    (T : ℝ) : boundedDegreePoints X k T ⊆ boundedDegreePoints Y k T :=
  fun _ hx ↦ ⟨hXY hx.1, hx.2⟩

/-- Monotonicity of `PaperLib.Real.boundedDegreePoints` in the degree bound $k$. -/
theorem boundedDegreePoints_mono_degree {n : ℕ} (X : Set (Fin n → ℝ)) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (T : ℝ) : boundedDegreePoints X k₁ T ⊆ boundedDegreePoints X k₂ T :=
  fun _ hx ↦ ⟨hx.1, fun i ↦ ⟨(hx.2 i).1.trans (Nat.cast_le.mpr hk), (hx.2 i).2⟩⟩

/-- Monotonicity of `PaperLib.Real.boundedDegreePoints` in the multiplicative height bound $T$. -/
theorem boundedDegreePoints_mono_height {n : ℕ} (X : Set (Fin n → ℝ)) (k : ℕ) {T₁ T₂ : ℝ}
    (hT : T₁ ≤ T₂) : boundedDegreePoints X k T₁ ⊆ boundedDegreePoints X k T₂ :=
  fun _ hx ↦ ⟨hx.1, fun i ↦ ⟨(hx.2 i).1, (hx.2 i).2.trans hT⟩⟩

/-- The empty set has no bounded-degree points. -/
@[simp]
theorem boundedDegreePoints_empty {n : ℕ} (k : ℕ) (T : ℝ) :
    boundedDegreePoints (∅ : Set (Fin n → ℝ)) k T = ∅ :=
  subset_empty_iff.mp (boundedDegreePoints_subset ∅ k T)

/-- **Northcott finiteness for bounded-degree point sets.** For every subset
$X \subseteq \mathbb{R}^n$, degree bound $k \in \mathbb{N}$, and height bound $T \in \mathbb{R}$,
the set $X(k, T)$ (`PaperLib.Real.boundedDegreePoints X k T`) is finite. -/
theorem finite_boundedDegreePoints {n : ℕ} (X : Set (Fin n → ℝ)) (k : ℕ) (T : ℝ) :
    (boundedDegreePoints X k T).Finite := by
  refine (Set.Finite.pi' fun _ : Fin n ↦
    TauCeti.finite_setOf_absMulHeight₁_le (F := ℝ) k T).subset fun x hx i ↦ ?_
  obtain ⟨hrank, hheight⟩ := hx.2 i
  have hz : IsAlgebraic ℚ (x i) := isAlgebraic_of_rank_adjoin_le_natCast hrank
  have hz_int : IsIntegral ℚ (x i) := hz.isIntegral
  have : FiniteDimensional ℚ ℚ⟮x i⟯ := IntermediateField.adjoin.finiteDimensional hz_int
  rw [← Module.finrank_eq_rank, IntermediateField.adjoin.finrank hz_int, Nat.cast_le] at hrank
  exact ⟨hz, hrank, hheight⟩

/-- The **rational point set** $X(\mathbb{Q}, T)$ of a subset $X \subseteq \mathbb{R}^n$
(`Fin n → ℝ`), consisting of all $x \in X$ whose coordinates belong to $\mathbb{Q} \subseteq
\mathbb{R}$ and have absolute multiplicative Weil height at most $T$. -/
def rationalPoints {n : ℕ} (X : Set (Fin n → ℝ)) (T : ℝ) : Set (Fin n → ℝ) :=
  {x ∈ X | ∀ i : Fin n, (∃ q : ℚ, x i = q) ∧ NumberField.absMulHeight₁ (x i) ≤ T}

/-- Explicit set-builder definition of `PaperLib.Real.rationalPoints`. -/
theorem rationalPoints_def {n : ℕ} (X : Set (Fin n → ℝ)) (T : ℝ) :
    rationalPoints X T = {x ∈ X | ∀ i : Fin n,
      (∃ q : ℚ, x i = q) ∧ NumberField.absMulHeight₁ (x i) ≤ T} := by
  rfl

/-- Membership characterization for `PaperLib.Real.rationalPoints`. -/
@[grind =]
theorem mem_rationalPoints_iff {n : ℕ} {X : Set (Fin n → ℝ)} {T : ℝ} {x : Fin n → ℝ} :
    x ∈ rationalPoints X T ↔
      x ∈ X ∧ ∀ i : Fin n, (∃ q : ℚ, x i = q) ∧ NumberField.absMulHeight₁ (x i) ≤ T := by
  rfl

/-- At degree $k = 1$, `PaperLib.Real.boundedDegreePoints X 1 T` coincides with
`PaperLib.Real.rationalPoints X T`. -/
@[simp]
theorem boundedDegreePoints_one_eq_rationalPoints {n : ℕ} (X : Set (Fin n → ℝ)) (T : ℝ) :
    boundedDegreePoints X 1 T = rationalPoints X T := by
  ext x
  simp only [mem_boundedDegreePoints_iff, mem_rationalPoints_iff, Nat.cast_one]
  refine and_congr_right' (forall_congr' fun i ↦ and_congr_left' ?_)
  have h1 : (1 : Cardinal) ≤ Module.rank ℚ ℚ⟮x i⟯ := Cardinal.one_le_iff_pos.mpr rank_pos
  have hle_iff : Module.rank ℚ ℚ⟮x i⟯ ≤ 1 ↔ Module.rank ℚ ℚ⟮x i⟯ = 1 :=
    ⟨fun h ↦ le_antisymm h h1, le_of_eq⟩
  rw [hle_iff, IntermediateField.rank_adjoin_simple_eq_one_iff, IntermediateField.mem_bot,
    Set.mem_range]
  exact exists_congr fun _ ↦ by simp [eq_comm]

/-- **Northcott finiteness for rational point sets.** For every $X \subseteq \mathbb{R}^n$ and
$T \in \mathbb{R}$, the rational point set $X(\mathbb{Q}, T)$ (`PaperLib.Real.rationalPoints X T`)
is finite. -/
theorem finite_rationalPoints {n : ℕ} (X : Set (Fin n → ℝ)) (T : ℝ) :
    (rationalPoints X T).Finite := by
  rw [← boundedDegreePoints_one_eq_rationalPoints]
  exact finite_boundedDegreePoints X 1 T

end BoundedDegreeAndRationalPoints

/-! ### Pila–Wilkie Base Cases and Hypothesis-Sharpness Witnesses -/

section BaseCasesAndSharpness

/-- **Semialgebraic base case of Pila–Wilkie** (under standard Lean axioms). For any semialgebraic
subset $X \subseteq \mathbb{R}^n$, degree bound $k \in \mathbb{N}$, and $\varepsilon > 0$, there
exists $C > 0$ such that $|X^{\mathrm{trans}}(k, T)| \le C T^\varepsilon$ for all $T \ge 1$. -/
theorem pila_semialgebraic_baseCase {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : TauCeti.IsSemialgebraic X) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((boundedDegreePoints (transcendentalPart X) k T).ncard : ℝ) ≤ C * T ^ ε := by
  have hfin : (transcendentalPart X).Finite := finite_transcendentalPart_of_isSemialgebraic hX
  let C : ℝ := ((transcendentalPart X).ncard : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  have hcard : (boundedDegreePoints (transcendentalPart X) k T).ncard ≤
      (transcendentalPart X).ncard :=
    Set.ncard_le_ncard (boundedDegreePoints_subset _ k T) hfin
  have hle_C : ((boundedDegreePoints (transcendentalPart X) k T).ncard : ℝ) ≤ C := by
    have hcast : ((boundedDegreePoints (transcendentalPart X) k T).ncard : ℝ) ≤
        ((transcendentalPart X).ncard : ℝ) := Nat.cast_le.mpr hcard
    linarith
  exact hle_C.trans (le_mul_of_one_le_right hC_pos.le (_root_.Real.one_le_rpow hT hε.le))

/-- **One-dimensional o-minimal base case of Pila–Wilkie** (under standard Lean axioms). For any
o-minimal structure `D` on $\mathbb{R}$, unary `D`-definable subset $X \subseteq \mathbb{R}^1$,
degree bound $k \in \mathbb{N}$, and $\varepsilon > 0$, there exists $C > 0$ such that
$|X^{\mathrm{trans}}(k, T)| \le C T^\varepsilon$ for all $T \ge 1$. -/
theorem OMinimalStructure.pila_fin_one_baseCase (D : OMinimalStructure)
    {X : Set (Fin 1 → ℝ)} (hX : D.IsDefinable X) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((boundedDegreePoints (transcendentalPart X) k T).ncard : ℝ) ≤ C * T ^ ε :=
  pila_semialgebraic_baseCase (isSemialgebraic_of_isDefinable_fin_one D hX) k hε

/-- The natural-number lattice $\mathbb{N} \subseteq \mathbb{R}^1$ embedded in `Fin 1 → ℝ`. -/
def natLatticeFin1 : Set (Fin 1 → ℝ) :=
  {x | ∃ m : ℕ, x = ![(m : ℝ)]}

/-- Explicit set-builder definition of `PaperLib.Real.natLatticeFin1`. -/
theorem natLatticeFin1_def :
    natLatticeFin1 = {x | ∃ m : ℕ, x = ![(m : ℝ)]} := by
  rfl

/-- Membership characterization for `PaperLib.Real.natLatticeFin1`. -/
@[grind =]
theorem mem_natLatticeFin1_iff {x : Fin 1 → ℝ} :
    x ∈ natLatticeFin1 ↔ ∃ m : ℕ, x = ![(m : ℝ)] := by
  rfl

/-- The discrete natural-number lattice `PaperLib.Real.natLatticeFin1` has empty algebraic part. -/
theorem algebraicPart_natLatticeFin1 : algebraicPart natLatticeFin1 = ∅ := by
  rw [algebraicPart_eq_empty_iff_forall_nontrivial]
  rintro S hS hconn - ⟨x, hxS, y, hyS, hxy⟩
  obtain ⟨m₁, rfl⟩ := hS hxS
  obtain ⟨m₂, rfl⟩ := hS hyS
  have hm_ne : m₁ ≠ m₂ := fun h ↦ hxy (h ▸ rfl)
  let a : ℕ := min m₁ m₂
  let b : ℕ := max m₁ m₂
  have hab : (a : ℝ) + 1 ≤ (b : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (min_lt_max.mpr hm_ne)
  let f : (Fin 1 → ℝ) → ℝ := fun z ↦ z 0
  have hconn_img : IsConnected (f '' S) := hconn.image f (continuous_apply 0).continuousOn
  have ha_mem : (a : ℝ) ∈ f '' S := by
    dsimp only [a]
    rcases min_choice m₁ m₂ with h | h <;> rw [h]
    · exact mem_image_of_mem f hxS
    · exact mem_image_of_mem f hyS
  have hb_mem : (b : ℝ) ∈ f '' S := by
    dsimp only [b]
    rcases max_choice m₁ m₂ with h | h <;> rw [h]
    · exact mem_image_of_mem f hxS
    · exact mem_image_of_mem f hyS
  have hmid_mem : (a : ℝ) + 1 / 2 ∈ f '' S :=
    hconn_img.isPreconnected.Icc_subset ha_mem hb_mem ⟨by linarith, by linarith⟩
  obtain ⟨z, hzS, hz0⟩ := hmid_mem
  obtain ⟨m, rfl⟩ := hS hzS
  have h2m : ((2 * m : ℕ) : ℝ) = ((2 * a + 1 : ℕ) : ℝ) := by
    push_cast
    dsimp only [f, Matrix.cons_val_zero] at hz0
    linarith
  have := Nat.cast_injective h2m
  omega

/-- **Sharpness of the o-minimal definability hypothesis in Pila–Wilkie.** Even though
`PaperLib.Real.natLatticeFin1` has empty algebraic part (`transcendentalPart natLatticeFin1 =
natLatticeFin1`), its rational points up to height $T$ grow linearly ($\ge \lfloor T \rfloor + 1$),
violating $|X^{\mathrm{trans}}(1, T)| \le C T^{1/2}$ for every constant $C > 0$. -/
theorem pila_sharpness_not_definable_natLattice :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((boundedDegreePoints (transcendentalPart natLatticeFin1) 1 T).ncard : ℝ) ≤
        C * T ^ (1 / 2 : ℝ) := by
  rintro ⟨C, _, hbound⟩
  let N : ℕ := Nat.ceil C + 1
  have hN_pos : 1 ≤ N := Nat.le_add_left 1 _
  have hCN : C < (N : ℝ) := by
    calc C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      _ < ((Nat.ceil C + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
  let M : ℕ := N ^ 2
  have hM_pos : 1 ≤ M := one_le_pow₀ hN_pos
  have hT_ge : 1 ≤ (M : ℝ) := by exact_mod_cast hM_pos
  let g : ℕ → Fin 1 → ℝ := fun m ↦ ![(m : ℝ)]
  have hg_inj : Function.Injective g := fun _ _ h ↦ by simpa [g] using congrFun h 0
  have hsub : g '' (Finset.range (M + 1) : Set ℕ) ⊆
      rationalPoints natLatticeFin1 (M : ℝ) := by
    rintro _ ⟨m, hm, rfl⟩
    have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hm))
    refine ⟨⟨m, rfl⟩, fun i ↦ ?_⟩
    fin_cases i
    refine ⟨⟨m, by simp [g]⟩, ?_⟩
    simp only [Fin.zero_eta, g, Matrix.cons_val_zero]
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · simpa [NumberField.absMulHeight₁_zero] using hT_ge
    · have : NeZero m := ⟨hm_pos.ne'⟩
      rw [NumberField.absMulHeight₁_natCast]
      exact_mod_cast hm_le
  have hcard : M + 1 ≤ (rationalPoints natLatticeFin1 (M : ℝ)).ncard := by
    calc M + 1 = (Finset.range (M + 1) : Set ℕ).ncard := by
          rw [Set.ncard_coe_finset, Finset.card_range]
      _ = (g '' (Finset.range (M + 1) : Set ℕ)).ncard :=
          (Set.ncard_image_of_injective _ hg_inj).symm
      _ ≤ (rationalPoints natLatticeFin1 (M : ℝ)).ncard :=
          Set.ncard_le_ncard hsub (finite_rationalPoints _ _)
  have hspec := hbound (M : ℝ) hT_ge
  rw [transcendentalPart_eq_self_iff.mpr algebraicPart_natLatticeFin1,
    boundedDegreePoints_one_eq_rationalPoints] at hspec
  have hrpow : ((M : ℝ) ^ (1 / 2 : ℝ)) = (N : ℝ) := by
    have hM_cast : (M : ℝ) = (N : ℝ) ^ (2 : ℝ) := by
      dsimp only [M]; push_cast; rw [← _root_.Real.rpow_natCast]; norm_num
    rw [hM_cast, ← _root_.Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have hcard_real : ((M + 1 : ℕ) : ℝ) ≤ C * (N : ℝ) :=
    (Nat.cast_le.mpr hcard).trans (hrpow ▸ hspec)
  have hM_eq : ((M + 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 + 1 := by dsimp only [M]; push_cast; ring
  have hmul : C * (N : ℝ) < (N : ℝ) ^ 2 := by nlinarith
  linarith

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}^1$ embedded in `Fin 1 → ℝ`. -/
def closedUnitIntervalFin1 : Set (Fin 1 → ℝ) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Explicit set-builder definition of `PaperLib.Real.closedUnitIntervalFin1`. -/
theorem closedUnitIntervalFin1_def :
    closedUnitIntervalFin1 = {x | x 0 ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

/-- Membership characterization for `PaperLib.Real.closedUnitIntervalFin1`. -/
@[simp, grind =]
theorem mem_closedUnitIntervalFin1_iff {x : Fin 1 → ℝ} :
    x ∈ closedUnitIntervalFin1 ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- The unit interval `PaperLib.Real.closedUnitIntervalFin1` in `Fin 1 → ℝ` is semialgebraic. -/
theorem isSemialgebraic_closedUnitIntervalFin1 :
    TauCeti.IsSemialgebraic closedUnitIntervalFin1 := by
  refine TauCeti.isSemialgebraic_setOf_apply_zero_mem_iff.mpr ?_
  refine ⟨{0, 1}, {Ioo 0 1}, by simp, finite_singleton _, ?_, ?_⟩
  · intro I hI
    rw [mem_singleton_iff.mp hI]
    exact .Ioo 0 1
  · ext t
    simp only [mem_Icc, mem_union, mem_insert_iff, mem_singleton_iff, sUnion_singleton, mem_Ioo]
    exact ⟨fun ⟨h0, h1⟩ ↦ (eq_or_lt_of_le h0).elim (fun h ↦ Or.inl (Or.inl h.symm)) fun h0' ↦
      (lt_or_eq_of_le h1).elim (fun h1' ↦ Or.inr ⟨h0', h1'⟩) (fun h ↦ Or.inl (Or.inr h)),
      fun h ↦ by rcases h with (rfl | rfl) | ⟨h0, h1⟩ <;> constructor <;> linarith⟩

/-- The unit interval `PaperLib.Real.closedUnitIntervalFin1` is definable in every o-minimal
structure `D` on $\mathbb{R}$. -/
theorem isDefinable_closedUnitIntervalFin1 (D : OMinimalStructure) :
    D.IsDefinable closedUnitIntervalFin1 :=
  ((_root_.Real.OMinimalStructure.IsDefinable.const_le_coord D 0 0).inter
    (_root_.Real.OMinimalStructure.IsDefinable.coord_le_const D 0 1)).of_eq (by ext x; rfl)

/-- **Sharpness of removing the algebraic part in Pila–Wilkie.** Although
`PaperLib.Real.closedUnitIntervalFin1` is semialgebraic and definable in every o-minimal structure
on $\mathbb{R}$, the unremoved point set `boundedDegreePoints closedUnitIntervalFin1 1 T` contains
all unit fractions $1 / (m + 1)$ for $0 \le m < \lfloor T \rfloor$ and therefore violates
$|X(1, T)| \le C T^{1/2}$ for every constant $C > 0$. -/
theorem pila_sharpness_algebraicPart_unitInterval :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((boundedDegreePoints closedUnitIntervalFin1 1 T).ncard : ℝ) ≤ C * T ^ (1 / 2 : ℝ) := by
  rintro ⟨C, _, hbound⟩
  let N : ℕ := Nat.ceil C + 1
  have hN_pos : 1 ≤ N := Nat.le_add_left 1 _
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hCN : C < (N : ℝ) := by
    calc C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      _ < ((Nat.ceil C + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
  let M : ℕ := N ^ 2
  have hM_pos : 1 ≤ M := one_le_pow₀ hN_pos
  have hT_ge : 1 ≤ (M : ℝ) := by exact_mod_cast hM_pos
  let f : ℕ → Fin 1 → ℝ := fun m ↦ ![((m + 1 : ℕ) : ℝ)⁻¹]
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ by
    have h0 : ((m₁ + 1 : ℕ) : ℝ)⁻¹ = ((m₂ + 1 : ℕ) : ℝ)⁻¹ := congrFun h 0
    exact Nat.succ.inj (Nat.cast_injective (inv_inj.mp h0))
  have hsub : f '' (Finset.range M : Set ℕ) ⊆ rationalPoints closedUnitIntervalFin1 (M : ℝ) := by
    rintro _ ⟨m, hm, rfl⟩
    have hm_le : m + 1 ≤ M := Finset.mem_range.mp (Finset.mem_coe.mp hm)
    have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hmem_Icc : f m ∈ closedUnitIntervalFin1 :=
      ⟨show 0 ≤ ((m + 1 : ℕ) : ℝ)⁻¹ by positivity, inv_le_one_of_one_le₀ hm1_ge⟩
    refine ⟨hmem_Icc, fun i ↦ ?_⟩
    fin_cases i
    refine ⟨⟨((m + 1 : ℕ) : ℚ)⁻¹, by simp [f]⟩, ?_⟩
    simp only [Fin.zero_eta, f, Matrix.cons_val_zero]
    rw [NumberField.absMulHeight₁_inv, NumberField.absMulHeight₁_natCast]
    exact_mod_cast hm_le
  have hcard : M ≤ (rationalPoints closedUnitIntervalFin1 (M : ℝ)).ncard := by
    calc M = (Finset.range M : Set ℕ).ncard := by rw [Set.ncard_coe_finset, Finset.card_range]
      _ = (f '' (Finset.range M : Set ℕ)).ncard := (Set.ncard_image_of_injective _ hf_inj).symm
      _ ≤ (rationalPoints closedUnitIntervalFin1 (M : ℝ)).ncard :=
          Set.ncard_le_ncard hsub (finite_rationalPoints _ _)
  have hspec := hbound (M : ℝ) hT_ge
  rw [boundedDegreePoints_one_eq_rationalPoints] at hspec
  have hrpow : ((M : ℝ) ^ (1 / 2 : ℝ)) = (N : ℝ) := by
    have hM_cast : (M : ℝ) = (N : ℝ) ^ (2 : ℝ) := by
      dsimp only [M]; push_cast; rw [← _root_.Real.rpow_natCast]; norm_num
    rw [hM_cast, ← _root_.Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have hcard_real : (M : ℝ) ≤ C * (N : ℝ) :=
    (Nat.cast_le.mpr hcard).trans (hrpow ▸ hspec)
  have hM_eq : (M : ℝ) = (N : ℝ) ^ 2 := by dsimp only [M]; push_cast; ring
  have hmul : C * (N : ℝ) < (N : ℝ) ^ 2 := by nlinarith
  linarith

end BaseCasesAndSharpness

end PaperLib.Real
