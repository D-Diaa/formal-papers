module

public import PaperLib.AlgebraicGeometry.Enumerative.OliveiraCatalan

import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Plücker Degrees of Schubert Cycles and Line Grassmannian Binomial Formulas

Characteristic-free enumerative Plücker degree theory for arbitrary Schubert cycles in Grassmannians
`Gr(k, k + m)` and closed-form hook-length and binomial Plücker degrees for two-row Schubert cycles
`Σ_{a, b}` in Grassmannians of lines `𝔾(1, N) ≅ Gr(2, N + 1)` (`m = N - 1`).

Over any commutative ring `R`, we define the Plücker degree `schubertCyclePluckerDegree R k m μ` of
a Schubert cycle `σ_μ` in `SchubertRing R k m` by intersecting `σ_μ` with the complementary
hyperplane power `σ_1^{k * m - |μ|}`, together with the `R`-linear homogeneous Chow Plücker degree
functional `chowPluckerDegree R k m codim : SchubertRing R k m →ₗ[R] R`. Using the iterated Pieri
expansion of `σ_1^n` and unimodular Poincaré duality, we prove that for every box diagram
`μ ∈ ℬ(k, m)`, `schubertCyclePluckerDegree R k m μ.1` equals the standard Young tableau count
`f^{μ^∨}` of its complementary dual diagram `μ^∨`.

For two-row Young diagrams `twoRowDiagram p q` (`q ≤ p`), we compute both the three-factor
hook-length product and the exact standard tableau count
`f^{λ(p, q)} = (p + q).choose q * (p + 1 - q) / (p + 1)` via the Frobenius determinant formula.
Specializing to `μ = twoRowDiagram a b` inside `BoxDiagram 2 (N - 1)` (`1 ≤ N`, `b ≤ a ≤ N - 1`),
whose dual is `twoRowDiagram (N - 1 - b) (N - 1 - a)`, we establish the natural-number divisibility,
three-product hook-length factorial identity, characteristic-free ring identity, and
characteristic-zero quotient formula for the Plücker degree `lineSchubertPluckerDegreeNat N a b` of
`Σ_{a, b} ⊂ 𝔾(1, N)`, and evaluate all `15` Schubert cycle Plücker degrees on `𝔾(1, 5)`.

## Main declarations

- `MvPolynomial.schubertCyclePluckerDegree`, `MvPolynomial.chowPluckerDegree`,
  `MvPolynomial.lineSchubertPluckerDegreeNat`.
- `MvPolynomial.schubertCyclePluckerDegree_bot`,
  `MvPolynomial.schubertCyclePluckerDegree_boxTop`,
  `MvPolynomial.schubertCyclePluckerDegree_eq_zero_of_not_fitsInBox`,
  `MvPolynomial.schubertCyclePluckerDegree_eq_standardCount_dual`,
  `MvPolynomial.map_schubertCyclePluckerDegree`,
  `MvPolynomial.chowPluckerDegree_schubertClass`,
  `MvPolynomial.chowPluckerDegree_twoRowClass`.
- `YoungDiagram.prod_hookLength_twoRowDiagram`,
  `TauCeti.standardCount_twoRowDiagram_mul_factorial`,
  `TauCeti.standardCount_twoRowDiagram_mul_succ`,
  `TauCeti.standardCount_twoRowDiagram_mul_succ_eq_choose_left`,
  `TauCeti.succ_dvd_choose_mul_sub_twoRow`,
  `TauCeti.standardCount_twoRowDiagram`,
  `TauCeti.cast_standardCount_twoRowDiagram`.
- `YoungDiagram.prod_hookLength_twoRowDiagram_dual_line`,
  `MvPolynomial.standardCount_twoRowDiagram_dual_eq_lineSchubertPluckerDegreeNat`,
  `MvPolynomial.lineSchubertPluckerDegreeNat_mul_hookLength_prod`,
  `MvPolynomial.lineSchubertPluckerDegreeNat_mul_sub`,
  `MvPolynomial.sub_dvd_choose_mul_lineSchubertPluckerDegree`,
  `MvPolynomial.schubertCyclePluckerDegree_twoRowDiagram`,
  `MvPolynomial.schubertCyclePluckerDegree_twoRowDiagram_eq_div`,
  `MvPolynomial.schubertCyclePluckerDegree_twoRowDiagram_rat`,
  `MvPolynomial.schubertCyclePluckerDegree_twoRowDiagram_eq_factorial_div_hookProd`.
- Closed-form `@[simp]` Plücker degree evaluations on `𝔾(1, 5)` (`N = 5`, `m = 4`) for all `15`
  pairs `0 ≤ b ≤ a ≤ 4`: `lineSchubertPluckerDegreeNat_five_*` and
  `schubertCyclePluckerDegree_four_twoRow_*`.
-/

public section

/-! ### General Schubert cycle Plücker degree and homogeneous Chow degree functional -/

namespace MvPolynomial

/-- The **Plücker degree** `deg_{Pl}(k, m, μ; R) = deg_{k, m}(σ_μ * σ_1^{k m - |μ|}) ∈ R` of the
Schubert cycle `σ_μ` in `SchubertRing R k m`. -/
noncomputable def schubertCyclePluckerDegree (R : Type*) [CommRing R] (k m : ℕ)
    (μ : YoungDiagram) : R :=
  schubertDegree R k m
    (schubertClass R k m μ * specialSchubertClass R k m 1 ^ (k * m - μ.card))

/-- Unfolds `MvPolynomial.schubertCyclePluckerDegree`. -/
theorem schubertCyclePluckerDegree_def (R : Type*) [CommRing R] (k m : ℕ) (μ : YoungDiagram) :
    schubertCyclePluckerDegree R k m μ =
      schubertDegree R k m
        (schubertClass R k m μ * specialSchubertClass R k m 1 ^ (k * m - μ.card)) := (rfl)

/-- For the empty Young diagram `⊥`, `schubertCyclePluckerDegree` recovers the ambient Grassmannian
Plücker degree `schubertPluckerDegree R k m`. -/
@[simp]
theorem schubertCyclePluckerDegree_bot (R : Type*) [CommRing R] (k m : ℕ) :
    schubertCyclePluckerDegree R k m ⊥ = schubertPluckerDegree R k m := by
  rw [schubertCyclePluckerDegree_def, schubertClass_bot,
    show (⊥ : YoungDiagram).card = 0 from Finset.card_empty, Nat.sub_zero, one_mul,
    schubertPluckerDegree_def]

/-- The point Schubert cycle `σ_{□_{k, m}}` of the full `k × m` rectangle has Plücker degree `1`. -/
@[simp]
theorem schubertCyclePluckerDegree_boxTop (R : Type*) [CommRing R] (k m : ℕ) :
    schubertCyclePluckerDegree R k m (YoungDiagram.BoxDiagram.boxTop k m).1 = 1 := by
  rw [schubertCyclePluckerDegree_def, YoungDiagram.BoxDiagram.card_boxTop, Nat.sub_self, pow_zero,
    mul_one, schubertDegree_schubertClass_boxDiagram, ite_eq_left rfl]

/-- Whenever `μ` does not fit inside the `k × m` rectangle, `schubertCyclePluckerDegree R k m μ`
vanishes. -/
theorem schubertCyclePluckerDegree_eq_zero_of_not_fitsInBox {R : Type*} [CommRing R] {k m : ℕ}
    {μ : YoungDiagram} (hμ : ¬ μ.FitsInBox k m) :
    schubertCyclePluckerDegree R k m μ = 0 := by
  rw [schubertCyclePluckerDegree_def, schubertClass_eq_zero_of_not_fitsInBox hμ, zero_mul, map_zero]

/-- **Complementary standard-tableau Plücker degree formula**: for every `μ ∈ ℬ(k, m)`, the Plücker
degree of `σ_μ` in `SchubertRing R k m` equals the standard Young tableau count `f^{μ^∨}` of its
complementary dual diagram `μ^∨ ∈ ℬ(k, m)`. -/
theorem schubertCyclePluckerDegree_eq_standardCount_dual (R : Type*) [CommRing R] {k m : ℕ}
    (μ : YoungDiagram.BoxDiagram k m) :
    schubertCyclePluckerDegree R k m μ.1 = (TauCeti.standardCount μ.dual.1 : R) := by
  classical
  rw [schubertCyclePluckerDegree_def, specialSchubertClass_one_pow, Finset.mul_sum, map_sum]
  have hmem : μ.dual ∈ Finset.univ.filter
      (fun ν : YoungDiagram.BoxDiagram k m ↦ ν.1.card = k * m - μ.1.card) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsum := μ.card_add_card_dual
    omega
  rw [Finset.sum_eq_single μ.dual]
  · rw [mul_smul_comm, map_smul, schubertDegree_mul_dual, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro ν _ hne
    rw [mul_smul_comm, map_smul]
    conv_lhs => arg 2; arg 2; arg 2; rw [← ν.dual_dual]
    rw [schubertDegree_mul_dual, ite_eq_right, smul_zero]
    intro heq
    exact hne (by rw [heq, ν.dual_dual])
  · intro hnot; exact False.elim (hnot hmem)

/-- Ring homomorphisms preserve `MvPolynomial.schubertCyclePluckerDegree` for every Young diagram
`μ`. -/
theorem map_schubertCyclePluckerDegree {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k m : ℕ) (μ : YoungDiagram) :
    f (schubertCyclePluckerDegree R k m μ) = schubertCyclePluckerDegree S k m μ := by
  by_cases hμ : μ.FitsInBox k m
  · let lam : YoungDiagram.BoxDiagram k m := ⟨μ, hμ⟩
    change f (schubertCyclePluckerDegree R k m lam.1) = schubertCyclePluckerDegree S k m lam.1
    rw [schubertCyclePluckerDegree_eq_standardCount_dual R lam,
      schubertCyclePluckerDegree_eq_standardCount_dual S lam, map_natCast]
  · rw [schubertCyclePluckerDegree_eq_zero_of_not_fitsInBox hμ,
      schubertCyclePluckerDegree_eq_zero_of_not_fitsInBox hμ, map_zero]

/-- The **homogeneous Chow Plücker degree functional** in codimension `codim` on
`SchubertRing R k m`, sending a class `α` to `deg_{k, m}(α * σ_1^{k * m - codim})`. -/
noncomputable def chowPluckerDegree (R : Type*) [CommRing R] (k m codim : ℕ) :
    SchubertRing R k m →ₗ[R] R :=
  (schubertDegree R k m).comp
    (LinearMap.mulRight R (specialSchubertClass R k m 1 ^ (k * m - codim)))

/-- Unfolds `MvPolynomial.chowPluckerDegree`. -/
theorem chowPluckerDegree_def (R : Type*) [CommRing R] (k m codim : ℕ) :
    chowPluckerDegree R k m codim =
      (schubertDegree R k m).comp
        (LinearMap.mulRight R (specialSchubertClass R k m 1 ^ (k * m - codim))) := (rfl)

/-- Evaluates `MvPolynomial.chowPluckerDegree` on a class `α ∈ SchubertRing R k m`. -/
@[grind =]
theorem chowPluckerDegree_apply (R : Type*) [CommRing R] (k m codim : ℕ)
    (α : SchubertRing R k m) :
    chowPluckerDegree R k m codim α =
      schubertDegree R k m (α * specialSchubertClass R k m 1 ^ (k * m - codim)) := (rfl)

/-- At codimension `0`, evaluating `chowPluckerDegree` on `1` recovers `schubertPluckerDegree`. -/
@[simp]
theorem chowPluckerDegree_one_zero (R : Type*) [CommRing R] (k m : ℕ) :
    chowPluckerDegree R k m 0 1 = schubertPluckerDegree R k m := by
  rw [chowPluckerDegree_apply, Nat.sub_zero, one_mul, schubertPluckerDegree_def]

/-- Evaluating `chowPluckerDegree R k m codim` on a Schubert class `σ_μ` of size `|μ| = codim`
recovers `schubertCyclePluckerDegree R k m μ`. -/
@[simp]
theorem chowPluckerDegree_schubertClass (R : Type*) [CommRing R] (k m : ℕ) {codim : ℕ}
    {μ : YoungDiagram} (hcard : μ.card = codim) :
    chowPluckerDegree R k m codim (schubertClass R k m μ) =
      schubertCyclePluckerDegree R k m μ := by
  rw [chowPluckerDegree_apply, ← hcard, schubertCyclePluckerDegree_def]

/-- Evaluating `chowPluckerDegree R 2 m codim` on a two-row Schubert class `twoRowClass R m a b`
with `b ≤ a` and `a + b = codim` recovers `schubertCyclePluckerDegree R 2 m (twoRowDiagram a b)`. -/
@[simp]
theorem chowPluckerDegree_twoRowClass (R : Type*) [CommRing R] (m : ℕ) {codim a b : ℕ}
    (hab : b ≤ a) (hcodim : a + b = codim) :
    chowPluckerDegree R 2 m codim (twoRowClass R m a b) =
      schubertCyclePluckerDegree R 2 m (YoungDiagram.twoRowDiagram a b) := by
  rw [twoRowClass_def, chowPluckerDegree_schubertClass R 2 m
    ((YoungDiagram.card_twoRowDiagram_of_le hab).trans hcodim)]

end MvPolynomial

/-! ### Hook-length product and standard tableau count of two-row Young diagrams -/

namespace YoungDiagram

/-- Hook lengths of the cells of `twoRowDiagram p q` (`q ≤ p`): in row `0`, `p + 1 - j` for `j < q`
and `p - j` for `q ≤ j < p`; in row `1`, `q - j` for `j < q`. -/
theorem hookLength_twoRowDiagram {p q : ℕ} (hpq : q ≤ p) {i j : ℕ}
    (hmem : (i, j) ∈ twoRowDiagram p q) :
    (twoRowDiagram p q).hookLength (i, j) =
      if i = 0 then (if j < q then p + 1 - j else p - j) else q - j := by
  rw [mem_twoRowDiagram_iff, min_eq_right hpq] at hmem
  rw [hookLength_def, armLength_def, legLength_def, rowLen_twoRowDiagram, colLen_twoRowDiagram]
  simp only [min_eq_right hpq]
  rcases hmem with ⟨rfl, hjp⟩ | ⟨rfl, hjq⟩
  · split_ifs with hjq <;> omega
  · have hjp : j < p := lt_of_lt_of_le hjq hpq
    simp only [one_ne_zero, ite_false]
    split_ifs <;> omega

/-- **Three-factor hook-length product** for `twoRowDiagram p q` (`q ≤ p`):
`∏_{c ∈ λ(p, q)} h(c) = (∏_{j < q} (p + 1 - j)) * (∏_{q ≤ j < p} (p - j)) * (∏_{j < q} (q - j))`. -/
theorem prod_hookLength_twoRowDiagram {p q : ℕ} (hpq : q ≤ p) :
    ∏ c ∈ (twoRowDiagram p q).cells, (twoRowDiagram p q).hookLength c =
      (∏ j ∈ Finset.range q, (p + 1 - j)) *
        (∏ j ∈ Finset.Ico q p, (p - j)) *
        (∏ j ∈ Finset.range q, (q - j)) := by
  rw [prod_cells_eq_prod_range (twoRowDiagram p q) (colLen_zero_twoRowDiagram_le p q),
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    rowLen_twoRowDiagram, rowLen_twoRowDiagram]
  simp only [ite_true, one_ne_zero, ite_false, min_eq_right hpq]
  have hrow0 : ∏ j ∈ Finset.range p, (twoRowDiagram p q).hookLength (0, j) =
      (∏ j ∈ Finset.range q, (p + 1 - j)) * ∏ j ∈ Finset.Ico q p, (p - j) := by
    rw [← Finset.prod_range_mul_prod_Ico _ hpq]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj ↦ ?_)
      (Finset.prod_congr rfl fun j hj ↦ ?_)
    · have hjq : j < q := Finset.mem_range.mp hj
      rw [hookLength_twoRowDiagram hpq
        (mem_twoRowDiagram_iff.mpr (Or.inl ⟨rfl, lt_of_lt_of_le hjq hpq⟩)),
        ite_eq_left rfl, ite_eq_left hjq]
    · obtain ⟨hjq, hjp⟩ := Finset.mem_Ico.mp hj
      rw [hookLength_twoRowDiagram hpq (mem_twoRowDiagram_iff.mpr (Or.inl ⟨rfl, hjp⟩)),
        ite_eq_left rfl, ite_eq_right (not_lt.mpr hjq)]
  have hrow1 : ∏ j ∈ Finset.range q, (twoRowDiagram p q).hookLength (1, j) =
      ∏ j ∈ Finset.range q, (q - j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hjq : j < q := Finset.mem_range.mp hj
      rw [hookLength_twoRowDiagram hpq
        (mem_twoRowDiagram_iff.mpr (Or.inr ⟨rfl, by rwa [min_eq_right hpq]⟩)),
        ite_eq_right one_ne_zero]
  rw [hrow0, hrow1]

/-- **Three-product hook-length identity** for the dual diagram
`twoRowDiagram (N - 1 - b) (N - 1 - a)` of a line Schubert cycle `Σ_{a, b} ⊂ 𝔾(1, N)`
(`1 ≤ N`, `b ≤ a ≤ N - 1`), indexed over `1 ≤ k ≤ N - 1 - a` and `N - a ≤ k ≤ N - 1 - b`. -/
theorem prod_hookLength_twoRowDiagram_dual_line {N a b : ℕ} (hN : 1 ≤ N) (hab : b ≤ a)
    (ha : a ≤ N - 1) :
    ∏ c ∈ (twoRowDiagram (N - 1 - b) (N - 1 - a)).cells,
        (twoRowDiagram (N - 1 - b) (N - 1 - a)).hookLength c =
      (∏ k ∈ Finset.Icc 1 (N - 1 - a), (N + 1 - b - k)) *
        (∏ k ∈ Finset.Icc (N - a) (N - 1 - b), (N - b - k)) *
        (∏ k ∈ Finset.Icc 1 (N - 1 - a), (N - a - k)) := by
  have hpq : N - 1 - a ≤ N - 1 - b := Nat.sub_le_sub_left hab (N - 1)
  rw [prod_hookLength_twoRowDiagram hpq]
  have hf1 : ∏ j ∈ Finset.range (N - 1 - a), (N - 1 - b + 1 - j) =
      ∏ k ∈ Finset.Icc 1 (N - 1 - a), (N + 1 - b - k) :=
    Finset.prod_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr
        (by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; omega),
        by have := (Finset.mem_Icc.mp hk).1; omega⟩)
      (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)
  have hf2 : ∏ j ∈ Finset.Ico (N - 1 - a) (N - 1 - b), (N - 1 - b - j) =
      ∏ k ∈ Finset.Icc (N - a) (N - 1 - b), (N - b - k) :=
    Finset.prod_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by have := (Finset.mem_Ico.mp hj).2; omega)
  have hf3 : ∏ j ∈ Finset.range (N - 1 - a), (N - 1 - a - j) =
      ∏ k ∈ Finset.Icc 1 (N - 1 - a), (N - a - k) :=
    Finset.prod_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr
        (by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; omega),
        by have := (Finset.mem_Icc.mp hk).1; omega⟩)
      (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)
  rw [hf1, hf2, hf3]

/-- **Frobenius determinant identity for two-row Young diagrams**: for `q ≤ p`,
`f^{λ(p, q)} * ((p + 1)! * q!) = (p + q)! * (p + 1 - q)`. -/
theorem standardCount_twoRowDiagram_mul_factorial {p q : ℕ} (hpq : q ≤ p) :
    TauCeti.standardCount (twoRowDiagram p q) * ((p + 1).factorial * q.factorial) =
      (p + q).factorial * (p + 1 - q) := by
  have hfrob := TauCeti.standardCount_mul_prod_factorial_betaNumber
    (twoRowDiagram p q) (colLen_zero_twoRowDiagram_le p q)
  rw [card_twoRowDiagram_of_le hpq] at hfrob
  have hb0 : (twoRowDiagram p q).betaNumber 2 0 = p + 1 := by
    rw [betaNumber_def, rowLen_twoRowDiagram]; simp
  have hb1 : (twoRowDiagram p q).betaNumber 2 1 = q := by
    rw [betaNumber_def, rowLen_twoRowDiagram]
    simp [min_eq_right hpq]
  have hprod_lhs : ∏ i ∈ Finset.range 2,
      ((twoRowDiagram p q).betaNumber 2 i).factorial =
      (p + 1).factorial * q.factorial := by
    rw [Finset.prod_range_succ, Finset.prod_range_one, hb0, hb1]
  have hprod_rhs : ∏ k ∈ Finset.range 2, ∏ l ∈ Finset.Ico (k + 1) 2,
      ((twoRowDiagram p q).betaNumber 2 k -
        (twoRowDiagram p q).betaNumber 2 l) = p + 1 - q := by
    rw [Finset.prod_range_succ, Finset.prod_range_one,
      show Finset.Ico (0 + 1) 2 = {1} by decide, show Finset.Ico (1 + 1) 2 = ∅ by decide,
      Finset.prod_singleton, Finset.prod_empty, mul_one, hb0, hb1]
  rwa [hprod_lhs, hprod_rhs] at hfrob

/-- **Exact binomial multiplicative identity** for two-row standard Young tableaux (`q ≤ p`):
`f^{λ(p, q)} * (p + 1) = (p + q).choose q * (p + 1 - q)`. -/
theorem standardCount_twoRowDiagram_mul_succ {p q : ℕ} (hpq : q ≤ p) :
    TauCeti.standardCount (twoRowDiagram p q) * (p + 1) =
      (p + q).choose q * (p + 1 - q) := by
  have hfrob := standardCount_twoRowDiagram_mul_factorial hpq
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left q p)
  rw [Nat.add_sub_cancel] at hchoose
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p.factorial_pos q.factorial_pos) ?_
  calc
    TauCeti.standardCount (twoRowDiagram p q) * (p + 1) * (p.factorial * q.factorial)
      = TauCeti.standardCount (twoRowDiagram p q) * ((p + 1).factorial * q.factorial) := by
          rw [Nat.factorial_succ]; ring
    _ = (p + q).factorial * (p + 1 - q) := hfrob
    _ = ((p + q).choose q * q.factorial * p.factorial) * (p + 1 - q) := by rw [← hchoose]
    _ = (p + q).choose q * (p + 1 - q) * (p.factorial * q.factorial) := by ring

/-- Symmetric binomial form of `standardCount_twoRowDiagram_mul_succ` (`q ≤ p`):
`f^{λ(p, q)} * (p + 1) = (p + q).choose p * (p + 1 - q)`. -/
theorem standardCount_twoRowDiagram_mul_succ_eq_choose_left {p q : ℕ} (hpq : q ≤ p) :
    TauCeti.standardCount (twoRowDiagram p q) * (p + 1) =
      (p + q).choose p * (p + 1 - q) := by
  rw [standardCount_twoRowDiagram_mul_succ hpq, ← Nat.choose_symm (Nat.le_add_right p q),
    Nat.add_sub_cancel_left]

/-- Exact divisibility `(p + 1) ∣ (p + q).choose q * (p + 1 - q)` for `q ≤ p`. -/
theorem succ_dvd_choose_mul_sub_twoRow {p q : ℕ} (hpq : q ≤ p) :
    (p + 1) ∣ (p + q).choose q * (p + 1 - q) :=
  ⟨TauCeti.standardCount (twoRowDiagram p q), by
    rw [← standardCount_twoRowDiagram_mul_succ hpq, mul_comm]⟩

/-- **Closed-form two-row standard Young tableau count**: for `q ≤ p`,
`f^{λ(p, q)} = (p + q).choose q * (p + 1 - q) / (p + 1)`. -/
theorem standardCount_twoRowDiagram {p q : ℕ} (hpq : q ≤ p) :
    TauCeti.standardCount (twoRowDiagram p q) =
      (p + q).choose q * (p + 1 - q) / (p + 1) :=
  (Nat.div_eq_of_eq_mul_left (Nat.succ_pos p)
    (standardCount_twoRowDiagram_mul_succ hpq).symm).symm

/-- Over any characteristic-zero field `K`, the standard Young tableau count of `twoRowDiagram p q`
(`q ≤ p`) equals `((p + q).choose q : K) * (p + 1 - q) / (p + 1)`. -/
theorem cast_standardCount_twoRowDiagram (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    (hpq : q ≤ p) :
    (TauCeti.standardCount (twoRowDiagram p q) : K) =
      ((p + q).choose q : K) * ((p + 1 - q : ℕ) : K) / ((p + 1 : ℕ) : K) := by
  have hp1 : ((p + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  rw [eq_div_iff hp1, ← Nat.cast_mul, ← Nat.cast_mul,
    standardCount_twoRowDiagram_mul_succ hpq]

end YoungDiagram

/-! ### Closed-form Plücker degrees of Schubert cycles in Grassmannians of lines `𝔾(1, N)` -/

namespace MvPolynomial

/-- Natural-number closed form `binom(2N - 2 - a - b, N - 1 - b) * (a - b + 1) / (N - b)` for the
Plücker degree of the Schubert cycle `Σ_{a, b}` in the Grassmannian of lines `𝔾(1, N)`. -/
def lineSchubertPluckerDegreeNat (N a b : ℕ) : ℕ :=
  (2 * N - 2 - a - b).choose (N - 1 - b) * (a - b + 1) / (N - b)

/-- Unfolds `MvPolynomial.lineSchubertPluckerDegreeNat`. -/
theorem lineSchubertPluckerDegreeNat_def (N a b : ℕ) :
    lineSchubertPluckerDegreeNat N a b =
      (2 * N - 2 - a - b).choose (N - 1 - b) * (a - b + 1) / (N - b) := (rfl)

/-- For `1 ≤ N`, `b ≤ a`, and `a ≤ N - 1`, the standard Young tableau count of the complementary
dual two-row diagram `twoRowDiagram (N - 1 - b) (N - 1 - a)` equals
`lineSchubertPluckerDegreeNat N a b`. -/
theorem standardCount_twoRowDiagram_dual_eq_lineSchubertPluckerDegreeNat {N a b : ℕ}
    (hN : 1 ≤ N) (hab : b ≤ a) (ha : a ≤ N - 1) :
    TauCeti.standardCount (YoungDiagram.twoRowDiagram (N - 1 - b) (N - 1 - a)) =
      lineSchubertPluckerDegreeNat N a b := by
  have hpq : N - 1 - a ≤ N - 1 - b := Nat.sub_le_sub_left hab (N - 1)
  have hmul := YoungDiagram.standardCount_twoRowDiagram_mul_succ_eq_choose_left hpq
  rw [show N - 1 - b + (N - 1 - a) = 2 * N - 2 - a - b by omega,
    show N - 1 - b + 1 - (N - 1 - a) = a - b + 1 by omega,
    show N - 1 - b + 1 = N - b by omega] at hmul
  rw [lineSchubertPluckerDegreeNat_def]
  exact (Nat.div_eq_of_eq_mul_left (by omega : 0 < N - b) hmul.symm).symm

/-- Exact multiplicative form of the Plücker degree of `Σ_{a, b} ⊂ 𝔾(1, N)` (`1 ≤ N`, `b ≤ a`,
`a ≤ N - 1`): `lineSchubertPluckerDegreeNat N a b * (N - b)` equals
`(2 * N - 2 - a - b).choose (N - 1 - b) * (a - b + 1)`. -/
theorem lineSchubertPluckerDegreeNat_mul_sub {N a b : ℕ} (hN : 1 ≤ N) (hab : b ≤ a)
    (ha : a ≤ N - 1) :
    lineSchubertPluckerDegreeNat N a b * (N - b) =
      (2 * N - 2 - a - b).choose (N - 1 - b) * (a - b + 1) := by
  rw [← standardCount_twoRowDiagram_dual_eq_lineSchubertPluckerDegreeNat hN hab ha]
  have hpq : N - 1 - a ≤ N - 1 - b := Nat.sub_le_sub_left hab (N - 1)
  have hmul := YoungDiagram.standardCount_twoRowDiagram_mul_succ_eq_choose_left hpq
  rwa [show N - 1 - b + (N - 1 - a) = 2 * N - 2 - a - b by omega,
    show N - 1 - b + 1 - (N - 1 - a) = a - b + 1 by omega,
    show N - 1 - b + 1 = N - b by omega] at hmul

/-- Exact divisibility `(N - b) ∣ (2 * N - 2 - a - b).choose (N - 1 - b) * (a - b + 1)` for
`1 ≤ N`, `b ≤ a`, and `a ≤ N - 1`. -/
theorem sub_dvd_choose_mul_lineSchubertPluckerDegree {N a b : ℕ} (hN : 1 ≤ N) (hab : b ≤ a)
    (ha : a ≤ N - 1) :
    (N - b) ∣ (2 * N - 2 - a - b).choose (N - 1 - b) * (a - b + 1) :=
  ⟨lineSchubertPluckerDegreeNat N a b, by
    rw [← lineSchubertPluckerDegreeNat_mul_sub hN hab ha, mul_comm]⟩

/-- **Three-product multiplicative hook-length factorial identity** for the Plücker degree of
`Σ_{a, b} ⊂ 𝔾(1, N)` (`1 ≤ N`, `b ≤ a`, `a ≤ N - 1`). -/
theorem lineSchubertPluckerDegreeNat_mul_hookLength_prod {N a b : ℕ} (hN : 1 ≤ N) (hab : b ≤ a)
    (ha : a ≤ N - 1) :
    lineSchubertPluckerDegreeNat N a b *
        ((∏ k ∈ Finset.Icc 1 (N - 1 - a), (N + 1 - b - k)) *
          (∏ k ∈ Finset.Icc (N - a) (N - 1 - b), (N - b - k)) *
          (∏ k ∈ Finset.Icc 1 (N - 1 - a), (N - a - k))) =
      (2 * N - 2 - a - b).factorial := by
  rw [← standardCount_twoRowDiagram_dual_eq_lineSchubertPluckerDegreeNat hN hab ha,
    ← YoungDiagram.prod_hookLength_twoRowDiagram_dual_line hN hab ha,
    TauCeti.standardCount_mul_prod_hookLength,
    YoungDiagram.card_twoRowDiagram_of_le (Nat.sub_le_sub_left hab (N - 1)),
    show N - 1 - b + (N - 1 - a) = 2 * N - 2 - a - b by omega]

/-- **Characteristic-free Plücker degree of a line Schubert cycle**: over any commutative ring `R`,
for `1 ≤ N`, `b ≤ a`, and `a ≤ N - 1`, the Plücker degree of `σ_{a, b}` in
`SchubertRing R 2 (N - 1)` equals `(lineSchubertPluckerDegreeNat N a b : R)`. -/
theorem schubertCyclePluckerDegree_twoRowDiagram (R : Type*) [CommRing R] {N a b : ℕ}
    (hN : 1 ≤ N) (hab : b ≤ a) (ha : a ≤ N - 1) :
    schubertCyclePluckerDegree R 2 (N - 1) (YoungDiagram.twoRowDiagram a b) =
      (lineSchubertPluckerDegreeNat N a b : R) := by
  let μ : YoungDiagram.BoxDiagram 2 (N - 1) :=
    ⟨YoungDiagram.twoRowDiagram a b,
      (YoungDiagram.fitsInBox_twoRowDiagram_iff (N - 1) a b).mpr ha⟩
  change schubertCyclePluckerDegree R 2 (N - 1) μ.1 = _
  rw [schubertCyclePluckerDegree_eq_standardCount_dual R μ,
    YoungDiagram.twoRowDiagram_dual (N - 1) hab ha,
    standardCount_twoRowDiagram_dual_eq_lineSchubertPluckerDegreeNat hN hab ha]

/-- **Characteristic-zero quotient Plücker degree formula for line Schubert cycles**: over any
characteristic-zero field `K`, for `1 ≤ N`, `b ≤ a`, and `a ≤ N - 1`, the Plücker degree of
`Σ_{a, b} ⊂ 𝔾(1, N)` equals `binom(2N - 2 - a - b, N - 1 - b) * (a - b + 1) / (N - b)`. -/
theorem schubertCyclePluckerDegree_twoRowDiagram_eq_div (K : Type*) [Field K] [CharZero K]
    {N a b : ℕ} (hN : 1 ≤ N) (hab : b ≤ a) (ha : a ≤ N - 1) :
    schubertCyclePluckerDegree K 2 (N - 1) (YoungDiagram.twoRowDiagram a b) =
      ((2 * N - 2 - a - b).choose (N - 1 - b) : K) *
        ((a - b + 1 : ℕ) : K) / ((N - b : ℕ) : K) := by
  have hNb : ((N - b : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [schubertCyclePluckerDegree_twoRowDiagram K hN hab ha, eq_div_iff hNb, ← Nat.cast_mul,
    ← Nat.cast_mul, lineSchubertPluckerDegreeNat_mul_sub hN hab ha]

/-- Rational specialization (`K = ℚ`) of the binomial Plücker degree formula for
`Σ_{a, b} ⊂ 𝔾(1, N)`. -/
theorem schubertCyclePluckerDegree_twoRowDiagram_rat {N a b : ℕ} (hN : 1 ≤ N) (hab : b ≤ a)
    (ha : a ≤ N - 1) :
    schubertCyclePluckerDegree ℚ 2 (N - 1) (YoungDiagram.twoRowDiagram a b) =
      ((2 * N - 2 - a - b).choose (N - 1 - b) : ℚ) *
        ((a - b + 1 : ℕ) : ℚ) / ((N - b : ℕ) : ℚ) :=
  schubertCyclePluckerDegree_twoRowDiagram_eq_div ℚ hN hab ha

/-- **Three-product hook-length quotient identity** over a characteristic-zero field `K` for the
Plücker degree of `Σ_{a, b} ⊂ 𝔾(1, N)` (`1 ≤ N`, `b ≤ a`, `a ≤ N - 1`). -/
theorem schubertCyclePluckerDegree_twoRowDiagram_eq_factorial_div_hookProd (K : Type*) [Field K]
    [CharZero K] {N a b : ℕ} (hN : 1 ≤ N) (hab : b ≤ a) (ha : a ≤ N - 1) :
    schubertCyclePluckerDegree K 2 (N - 1) (YoungDiagram.twoRowDiagram a b) =
      ((2 * N - 2 - a - b).factorial : K) /
        (((∏ k ∈ Finset.Icc 1 (N - 1 - a), ((N + 1 - b - k : ℕ) : K)) *
          (∏ k ∈ Finset.Icc (N - a) (N - 1 - b), ((N - b - k : ℕ) : K)) *
          (∏ k ∈ Finset.Icc 1 (N - 1 - a), ((N - a - k : ℕ) : K)))) := by
  have hcast :
      ((∏ k ∈ Finset.Icc 1 (N - 1 - a), ((N + 1 - b - k : ℕ) : K)) *
        (∏ k ∈ Finset.Icc (N - a) (N - 1 - b), ((N - b - k : ℕ) : K)) *
        (∏ k ∈ Finset.Icc 1 (N - 1 - a), ((N - a - k : ℕ) : K))) =
      (((∏ k ∈ Finset.Icc 1 (N - 1 - a), (N + 1 - b - k)) *
        (∏ k ∈ Finset.Icc (N - a) (N - 1 - b), (N - b - k)) *
        (∏ k ∈ Finset.Icc 1 (N - 1 - a), (N - a - k)) : ℕ) : K) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, Nat.cast_prod]
  have hpos : 0 < (∏ k ∈ Finset.Icc 1 (N - 1 - a), (N + 1 - b - k)) *
      (∏ k ∈ Finset.Icc (N - a) (N - 1 - b), (N - b - k)) *
      (∏ k ∈ Finset.Icc 1 (N - 1 - a), (N - a - k)) := by
    rw [← YoungDiagram.prod_hookLength_twoRowDiagram_dual_line hN hab ha]
    exact YoungDiagram.prod_hookLength_pos _
  have hne : (((∏ k ∈ Finset.Icc 1 (N - 1 - a), (N + 1 - b - k)) *
      (∏ k ∈ Finset.Icc (N - a) (N - 1 - b), (N - b - k)) *
      (∏ k ∈ Finset.Icc 1 (N - 1 - a), (N - a - k)) : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  rw [hcast, schubertCyclePluckerDegree_twoRowDiagram K hN hab ha, eq_div_iff hne,
    ← Nat.cast_mul, lineSchubertPluckerDegreeNat_mul_hookLength_prod hN hab ha]

/-! ### Complete closed-form Plücker degree table for all 15 Schubert cycles on `𝔾(1, 5)` -/

@[simp] theorem lineSchubertPluckerDegreeNat_five_zero_zero :
    lineSchubertPluckerDegreeNat 5 0 0 = 14 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_one_zero :
    lineSchubertPluckerDegreeNat 5 1 0 = 14 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_two_zero :
    lineSchubertPluckerDegreeNat 5 2 0 = 9 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_one_one :
    lineSchubertPluckerDegreeNat 5 1 1 = 5 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_three_zero :
    lineSchubertPluckerDegreeNat 5 3 0 = 4 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_two_one :
    lineSchubertPluckerDegreeNat 5 2 1 = 5 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_four_zero :
    lineSchubertPluckerDegreeNat 5 4 0 = 1 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_three_one :
    lineSchubertPluckerDegreeNat 5 3 1 = 3 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_two_two :
    lineSchubertPluckerDegreeNat 5 2 2 = 2 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_four_one :
    lineSchubertPluckerDegreeNat 5 4 1 = 1 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_three_two :
    lineSchubertPluckerDegreeNat 5 3 2 = 2 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_four_two :
    lineSchubertPluckerDegreeNat 5 4 2 = 1 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_three_three :
    lineSchubertPluckerDegreeNat 5 3 3 = 1 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_four_three :
    lineSchubertPluckerDegreeNat 5 4 3 = 1 := by decide

@[simp] theorem lineSchubertPluckerDegreeNat_five_four_four :
    lineSchubertPluckerDegreeNat 5 4 4 = 1 := by decide

/-- On `𝔾(1, 5)` (`m = 4`), `deg(Σ_{0, 0}) = 14` (proved via `schubertCyclePluckerDegree_bot` to
preserve `simpNF` normal form with `twoRowDiagram_zero`). -/
theorem schubertCyclePluckerDegree_four_twoRow_zero_zero (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 0 0) = 14 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_zero_zero, Nat.cast_ofNat]

/-- On `𝔾(1, 5)` (`m = 4`), the ambient Plücker degree `schubertPluckerDegree R 2 4` equals `14`. -/
@[simp] theorem schubertPluckerDegree_two_four (R : Type*) [CommRing R] :
    schubertPluckerDegree R 2 4 = 14 := by
  simpa using schubertCyclePluckerDegree_four_twoRow_zero_zero R

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_one_zero (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 1 0) = 14 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_one_zero, Nat.cast_ofNat]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_two_zero (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 2 0) = 9 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_two_zero, Nat.cast_ofNat]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_one_one (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 1 1) = 5 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_one_one, Nat.cast_ofNat]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_three_zero (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 3 0) = 4 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_three_zero, Nat.cast_ofNat]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_two_one (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 2 1) = 5 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_two_one, Nat.cast_ofNat]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_four_zero (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 4 0) = 1 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_four_zero, Nat.cast_one]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_three_one (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 3 1) = 3 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_three_one, Nat.cast_ofNat]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_two_two (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 2 2) = 2 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_two_two, Nat.cast_ofNat]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_four_one (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 4 1) = 1 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_four_one, Nat.cast_one]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_three_two (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 3 2) = 2 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_three_two, Nat.cast_ofNat]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_four_two (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 4 2) = 1 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_four_two, Nat.cast_one]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_three_three (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 3 3) = 1 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_three_three, Nat.cast_one]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_four_three (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 4 3) = 1 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_four_three, Nat.cast_one]

@[simp] theorem schubertCyclePluckerDegree_four_twoRow_four_four (R : Type*) [CommRing R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 4 4) = 1 := by
  rw [schubertCyclePluckerDegree_twoRowDiagram R (N := 5) (by omega) (by omega) (by omega),
    lineSchubertPluckerDegreeNat_five_four_four, Nat.cast_one]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Over any characteristic-zero commutative ring `R`, the two codimension-`2` Schubert cycles
`Σ_{2, 0}` (`deg = 9`) and `Σ_{1, 1}` (`deg = 5`) on `𝔾(1, 5)` have distinct nonzero Plücker
degrees, whereas `Σ_{5, 0}` lies outside `ℬ(2, 4)` and has Plücker degree `0`. -/
theorem schubertCyclePluckerDegree_four_twoRow_two_zero_ne_one_one (R : Type*) [CommRing R]
    [CharZero R] :
    schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 2 0) ≠
        schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 1 1) ∧
      schubertCyclePluckerDegree R 2 4 (YoungDiagram.twoRowDiagram 5 0) = 0 := by
  refine ⟨?_, schubertCyclePluckerDegree_eq_zero_of_not_fitsInBox ?_⟩
  · rw [schubertCyclePluckerDegree_four_twoRow_two_zero,
      schubertCyclePluckerDegree_four_twoRow_one_one]
    norm_num
  · rw [YoungDiagram.fitsInBox_twoRowDiagram_iff]
    omega

end MvPolynomial
