module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.FrickeContinuity
import Mathlib.Analysis.Calculus.Monotone

/-!
# Multicurve Cut Specifications and Polynomial Coefficient Uniqueness

Develops the topological cut-surface specification API for ordered multicurves on closed orientable
surfaces `Σ_g` (`MulticurveCutSpec`, `IsConnectedMulticurveCutSpec`, `HasMulticurveCutSpec`,
`sepCutSpec`, `nonsepCutSpec`), the combinatorial `3g - 3` upper bound
`le_three_mul_sub_three_of_isConnectedMulticurveCutSpec`, the `r = 1` separating / non-separating
classification helpers used to deduce the Farb–Margalit 1-curve orbit theorems from the general
multicurve Change-of-Coordinates principle, and the multivariate even-polynomial uniqueness lemma
`even_poly_zero_nd` used to identify Weil–Petersson volume polynomial coefficients. All results in
this file are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.WeilPetersson.MulticurveCutSpec`: topological cut specification for an ordered
  `r`-multicurve on `Σ_g`.
* `PaperLib.WeilPetersson.IsConnectedMulticurveCutSpec`: connectedness and double-incidence
  validity predicate for `MulticurveCutSpec g r`.
* `PaperLib.WeilPetersson.HasMulticurveCutSpec`: geometric realization of a cut specification
  `S : MulticurveCutSpec g r` across `ModuliSpace g`.
* `PaperLib.WeilPetersson.sepCutSpec`, `PaperLib.WeilPetersson.nonsepCutSpec`: canonical 1-curve
  cut specifications for separating and non-separating simple closed curves.

## Main results

* `PaperLib.WeilPetersson.le_three_mul_sub_three_of_isConnectedMulticurveCutSpec`: every connected
  double-incident cut specification on `Σ_g` (`g ≥ 2`) has `r ≤ 3g - 3`.
* `PaperLib.WeilPetersson.even_poly_zero_nd`: multivariate even-polynomial coefficient uniqueness on
  the nonnegative orthant `[0, ∞)^n`.
* `PaperLib.WeilPetersson.classify_cutSpec_one`,
  `PaperLib.WeilPetersson.hasMulticurveCutSpec_one_of_equiv`,
  `PaperLib.WeilPetersson.eq_of_mem_sepCutSpec_both`: `r = 1` cut-specification classification and
  disjointness lemmas.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, PMS **49**, Princeton Univ. Press,
  2012, §1.3.1–§1.3.2 (pp. 37–39), ISBN `978-0-691-14794-9`, DOI `10.1515/9781400839049`, MR2850125.
* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progr. Math. **106**, Birkhäuser,
  1992 (2010 reprint), §4.2, DOI `10.1007/978-0-8176-4992-0`.
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace Topology WeilPetersson

namespace PaperLib.WeilPetersson

private lemma totalBoundaryLength_eq' {n : ℕ} (L : Fin n → ℝ) :
    totalBoundaryLength L = ∑ i, L i := rfl

/-! ### 1. Multivariate Even-Polynomial Uniqueness on `[0, ∞)^n` -/

/-- Univariate even-polynomial uniqueness on `[0, ∞)`: if `∑_{k ≤ D} a_k t^{2k} = 0` for all
`t ≥ 0`, then `a_k = 0` for all `k ≤ D`. -/
theorem even_poly_zero_1d :
    ∀ (D : ℕ) (a : ℕ → ℝ),
      (∀ t : ℝ, 0 ≤ t → ∑ k ∈ Finset.range (D + 1), a k * t ^ (2 * k) = 0) →
      ∀ k ≤ D, a k = 0
  | 0, a, h, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; simpa using h 0 le_rfl
  | D + 1, a, h, k, hk => by
    have ha0 : a 0 = 0 := by
      have h0 := h 0 le_rfl
      rw [Finset.sum_range_succ'] at h0
      have hz : ∑ x ∈ Finset.range (D + 1), a (x + 1) * (0 : ℝ) ^ (2 * (x + 1)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [zero_pow (by omega : 2 * (x + 1) ≠ 0)]
      simpa [hz] using h0
    have hpos : ∀ t : ℝ, 0 < t →
        ∑ x ∈ Finset.range (D + 1), a (x + 1) * t ^ (2 * x) = 0 := by
      intro t ht
      have h1 := h t ht.le
      rw [Finset.sum_range_succ', ha0, zero_mul, add_zero] at h1
      have hfac : ∑ x ∈ Finset.range (D + 1), a (x + 1) * t ^ (2 * (x + 1)) =
          t ^ 2 * ∑ x ∈ Finset.range (D + 1), a (x + 1) * t ^ (2 * x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show 2 * (x + 1) = 2 + 2 * x by omega, pow_add]; ring
      rw [hfac] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ht.ne')
    have hnonneg : ∀ t : ℝ, 0 ≤ t →
        ∑ x ∈ Finset.range (D + 1), a (x + 1) * t ^ (2 * x) = 0 := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · let f : ℝ → ℝ := fun s ↦ ∑ x ∈ Finset.range (D + 1), a (x + 1) * s ^ (2 * x)
        have hcont : Continuous f := by fun_prop
        have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos s hs).symm)
        have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        exact tendsto_nhds_unique htend hzero
      · exact hpos t hlt
    cases k with
    | zero => exact ha0
    | succ m => exact even_poly_zero_1d D (fun x ↦ a (x + 1)) hnonneg m (by omega)

/-- Multivariate even-polynomial uniqueness on `[0, ∞)^n`: if
`∑_{α ∈ [0, D]^n} c(α) ∏_i L_i^{2 α_i} = 0` for all `L ≥ 0`, then `c(α) = 0` for all
`α ∈ [0, D]^n`. -/
theorem even_poly_zero_nd :
    ∀ (n D : ℕ) (c : (Fin n → ℕ) → ℝ),
      (∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
        ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (D + 1)),
          c α * ∏ i, L i ^ (2 * α i) = 0) →
      ∀ α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (D + 1)), c α = 0
  | 0, D, c, h, α, _ => by
    have h0 := h 0 (fun i ↦ i.elim0)
    have huniq : Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range (D + 1)) = {α} := by
      ext β
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim β α),
        fun _ ↦ Fintype.mem_piFinset.mpr fun i ↦ i.elim0⟩
    rw [huniq] at h0
    simpa using h0
  | n + 1, D, c, h, α, hα => by
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun β ↦ (β 0, fun i ↦ β i.succ)
        invFun := fun p ↦ Fin.cons (α := fun _ ↦ ℕ) p.1 p.2
        left_inv := fun β ↦ by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨k, β⟩ ↦ rfl }
    have hsplit : ∀ (t : ℝ) (L' : Fin n → ℝ), 0 ≤ t → (∀ i, 0 ≤ L' i) →
        ∑ k ∈ Finset.range (D + 1),
          (∑ β ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (D + 1)),
            c (Fin.cons (α := fun _ ↦ ℕ) k β) * ∏ i, L' i ^ (2 * β i)) * t ^ (2 * k) = 0 := by
      intro t L' ht hL'
      have hL : ∀ i : Fin (n + 1), 0 ≤ Fin.cons (α := fun _ ↦ ℝ) t L' i := by
        intro i; cases i using Fin.cases with | zero => exact ht | succ j => exact hL' j
      have h0 := h (Fin.cons (α := fun _ ↦ ℝ) t L') hL
      rw [← h0]
      simp_rw [Finset.sum_mul, ← Finset.sum_product']
      refine Finset.sum_nbij' (fun p ↦ Fin.cons (α := fun _ ↦ ℕ) p.1 p.2) e
        (fun p hp ↦ by
          simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range] at hp ⊢
          intro i; cases i using Fin.cases with | zero => exact hp.1 | succ j => exact hp.2 j)
        (fun β hβ ↦ by
          simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range] at hβ ⊢
          exact ⟨hβ 0, fun j ↦ hβ j.succ⟩)
        (fun p _ ↦ rfl) (fun β _ ↦ e.left_inv β) fun p _ ↦ ?_
      rw [Fin.prod_univ_succ]; simp [mul_left_comm, mul_comm]
    have hcoeff : ∀ k ≤ D, ∀ L' : Fin n → ℝ, (∀ i, 0 ≤ L' i) →
        ∑ β ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (D + 1)),
          c (Fin.cons (α := fun _ ↦ ℕ) k β) * ∏ i, L' i ^ (2 * β i) = 0 :=
      fun k hk L' hL' ↦ even_poly_zero_1d D _ (fun t ht ↦ hsplit t L' ht hL') k hk
    have hmem0 : α 0 < D + 1 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hα) 0)
    have hmem' : (fun i : Fin n ↦ α i.succ) ∈
        Fintype.piFinset (fun _ : Fin n ↦ Finset.range (D + 1)) :=
      Fintype.mem_piFinset.mpr fun j ↦ (Fintype.mem_piFinset.mp hα) j.succ
    have hres := even_poly_zero_nd n D (fun β ↦ c (Fin.cons (α := fun _ ↦ ℕ) (α 0) β))
      (hcoeff (α 0) (by omega)) (fun i ↦ α i.succ) hmem'
    simpa [show Fin.cons (α := fun _ ↦ ℕ) (α 0) (fun i : Fin n ↦ α i.succ) = α from e.left_inv α]
      using hres

/-! ### 2. Topological Multicurve Cut Specifications -/

/-- Topological cut specification for an ordered `r`-multicurve on `Σ_g`: `numPieces` connected
complementary pieces of signatures `(pieceGenus a, pieceBoundary a)` together with the map
`curveIndex` assigning each boundary component to one of the `r` cut curves. -/
structure MulticurveCutSpec (g r : ℕ) : Type where
  /-- Number of connected components after cutting along the `r` curves. -/
  numPieces : ℕ
  /-- Topological genus of the `a`-th cut piece. -/
  pieceGenus : Fin numPieces → ℕ
  /-- Number of boundary components of the `a`-th cut piece. -/
  pieceBoundary : Fin numPieces → ℕ
  /-- Index in `Fin r` of the cut curve bounding the `j`-th boundary of piece `a`. -/
  curveIndex : ∀ a : Fin numPieces, Fin (pieceBoundary a) → Fin r
  one_le_numPieces : 1 ≤ numPieces
  one_le_pieceBoundary : ∀ a : Fin numPieces, 1 ≤ pieceBoundary a
  piece_euler_pos : ∀ a : Fin numPieces,
    1 ≤ 2 * (pieceGenus a : ℤ) - 2 + (pieceBoundary a : ℤ)
  euler_sum_eq : ∑ a : Fin numPieces, (2 * pieceGenus a + pieceBoundary a - 2) = 2 * g - 2

/-- Boundary-length assignment on piece `a` induced by a length vector `v : Fin r → ℝ`. -/
@[expose] def MulticurveCutSpec.pieceLengths {g r : ℕ} (S : MulticurveCutSpec g r)
    (v : Fin r → ℝ) (a : Fin S.numPieces) : Fin (S.pieceBoundary a) → ℝ :=
  fun j ↦ v (S.curveIndex a j)

/-- Geometric realization of `S : MulticurveCutSpec g r` by `γ₀` across `ModuliSpace g`. -/
@[expose] def HasMulticurveCutSpec {g r : ℕ} (γ₀ : Fin r → PrimitiveEssentialCurve g)
    (S : MulticurveCutSpec g r) : Prop :=
  2 ≤ g ∧ 1 ≤ r ∧ Injective γ₀ ∧
    ∀ (X : ModuliSpace g) (c : Fin r → UnorientedPrimitiveGeodesic X),
      c ∈ orderedGeodesicOrbit γ₀ X →
      (∀ i, IsSimpleUnoriented (c i)) ∧
      (∀ i j, i ≠ j → Disjoint (unorientedGeodesicImage (c i)) (unorientedGeodesicImage (c j))) ∧
      ∃ U : Fin S.numPieces → GeodesicSubsurface X,
        ((∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (U a₁).carrier (U a₂).carrier) ∧
         (∀ a i, Disjoint (U a).carrier (unorientedGeodesicImage (c i))) ∧
         ((⋃ a, (U a).carrier) ∪ (⋃ i, unorientedGeodesicImage (c i)) = Set.univ) ∧
         (∀ i : Fin r, ∑ a : Fin S.numPieces,
           Nat.card {j : Fin (S.pieceBoundary a) // S.curveIndex a j = i} = 2) ∧
         (∀ a (i : Fin r), let _ := (moduliIsClosed X).discrete
           ∀ᶠ ε in 𝓝[>] (0 : ℝ), Set.ncard (Set.univ : Set (ConnectedComponents
             {x : QuotientSurface (moduliGroup X) //
               x ∈ (U a).carrier ∧ ∃ y ∈ unorientedGeodesicImage (c i), dist x y < ε})) =
             Nat.card {j : Fin (S.pieceBoundary a) // S.curveIndex a j = i})) ∧
        (∀ a, (U a).subGenus = S.pieceGenus a ∧ (U a).numBoundary = S.pieceBoundary a ∧
          ((U a).boundaryMulticurve : Set (UnorientedPrimitiveGeodesic X)) =
            Set.range (fun j ↦ c (S.curveIndex a j)) ∧
          subsurfaceBoundaryLength (U a) =
            totalBoundaryLength (S.pieceLengths (fun i ↦ unorientedPrimitiveLength (c i)) a))

/-- Cut specification for a separating simple closed curve splitting `Σ_g` into `Σ_{k, 1}` and
`Σ_{g - k, 1}` (`1 ≤ k ≤ g / 2`, `2 ≤ g`). -/
@[expose] def sepCutSpec (g k : ℕ) (hg : 2 ≤ g) (hk1 : 1 ≤ k) (hkg : k ≤ g / 2) :
    MulticurveCutSpec g 1 where
  numPieces := 2
  pieceGenus := ![k, g - k]
  pieceBoundary := ![1, 1]
  curveIndex := fun _ _ ↦ 0
  one_le_numPieces := by decide
  one_le_pieceBoundary := fun a ↦ by fin_cases a <;> decide
  piece_euler_pos := fun a ↦ by fin_cases a <;> simp <;> omega
  euler_sum_eq := by simp [Fin.sum_univ_two]; omega

/-- Cut specification for a non-separating simple closed curve cutting `Σ_g` into `Σ_{g - 1, 2}`. -/
@[expose] def nonsepCutSpec (g : ℕ) (hg : 2 ≤ g) : MulticurveCutSpec g 1 where
  numPieces := 1
  pieceGenus := ![g - 1]
  pieceBoundary := ![2]
  curveIndex := fun _ _ ↦ 0
  one_le_numPieces := le_rfl
  one_le_pieceBoundary := fun a ↦ by fin_cases a; decide
  piece_euler_pos := fun a ↦ by fin_cases a; simp; omega
  euler_sum_eq := by simp; omega

/-- Connectedness and double-incidence validity predicate for `S : MulticurveCutSpec g r`:
each of the `r` cut curves bounds exactly two piece boundaries (across one or two pieces),
and the dual gluing graph on `Fin S.numPieces` is connected. -/
@[expose] def IsConnectedMulticurveCutSpec {g r : ℕ} (S : MulticurveCutSpec g r) : Prop :=
  2 ≤ g ∧ 1 ≤ r ∧
    (∀ i : Fin r,
      ∑ a : Fin S.numPieces,
        Nat.card {j : Fin (S.pieceBoundary a) // S.curveIndex a j = i} = 2) ∧
    ∀ a b : Fin S.numPieces,
      Relation.ReflTransGen
        (fun u v : Fin S.numPieces ↦
          ∃ (i : Fin r) (j₁ : Fin (S.pieceBoundary u)) (j₂ : Fin (S.pieceBoundary v)),
            S.curveIndex u j₁ = i ∧ S.curveIndex v j₂ = i) a b

/-- Base case: `sepCutSpec g k` satisfies `IsConnectedMulticurveCutSpec`. -/
@[simp] theorem isConnectedMulticurveCutSpec_sepCutSpec (g k : ℕ) (hg : 2 ≤ g) (hk1 : 1 ≤ k)
    (hkg : k ≤ g / 2) : IsConnectedMulticurveCutSpec (sepCutSpec g k hg hk1 hkg) := by
  refine ⟨hg, le_rfl, fun i ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases i
    change ∑ a : Fin 2, Nat.card {j : Fin ((![1, 1] : Fin 2 → ℕ) a) // (0 : Fin 1) = 0} = 2
    rw [Fin.sum_univ_two]; simp
  · refine Relation.ReflTransGen.single ⟨0,
      ⟨0, (sepCutSpec g k hg hk1 hkg).one_le_pieceBoundary a⟩,
      ⟨0, (sepCutSpec g k hg hk1 hkg).one_le_pieceBoundary b⟩, rfl, rfl⟩

/-- Base case: `nonsepCutSpec g` satisfies `IsConnectedMulticurveCutSpec`. -/
@[simp] theorem isConnectedMulticurveCutSpec_nonsepCutSpec (g : ℕ) (hg : 2 ≤ g) :
    IsConnectedMulticurveCutSpec (nonsepCutSpec g hg) := by
  refine ⟨hg, le_rfl, fun i ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases i
    change ∑ a : Fin 1, Nat.card {j : Fin ((![2] : Fin 1 → ℕ) a) // (0 : Fin 1) = 0} = 2
    rw [Fin.sum_univ_one]; simp
  · fin_cases a; fin_cases b; exact Relation.ReflTransGen.refl

/-- Every valid multicurve cut specification on `Σ_g` (`g ≥ 2`) has at most `3g - 3` curves
(combinatorial Euler-characteristic bound under standard Lean axioms). -/
theorem le_three_mul_sub_three_of_isConnectedMulticurveCutSpec {g r : ℕ}
    {S : MulticurveCutSpec g r} (hS : IsConnectedMulticurveCutSpec S) :
    r ≤ 3 * g - 3 := by
  have h2r : 2 * r = ∑ a : Fin S.numPieces, S.pieceBoundary a := by
    have hsum : ∑ i : Fin r, ∑ a : Fin S.numPieces,
        Nat.card {j : Fin (S.pieceBoundary a) // S.curveIndex a j = i} = 2 * r := by
      simp_rw [hS.2.2.1]; simp [mul_comm]
    rw [← hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hpart : ∑ i : Fin r,
        (Finset.univ.filter fun j : Fin (S.pieceBoundary a) ↦ S.curveIndex a j = i).card =
        (Finset.univ : Finset (Fin (S.pieceBoundary a))).card := by
      rw [← Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun j h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext j; simp
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hpart
  have hle : ∑ a : Fin S.numPieces, S.pieceBoundary a ≤
      3 * ∑ a : Fin S.numPieces, (2 * S.pieceGenus a + S.pieceBoundary a - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hb := S.one_le_pieceBoundary a
    have he := S.piece_euler_pos a
    omega
  rw [S.euler_sum_eq] at hle
  have hg := hS.1
  omega

-- Hypothesis-sharpness example under standard Lean axioms: a disconnected `MulticurveCutSpec 3 2`
-- satisfies double-incidence yet fails `IsConnectedMulticurveCutSpec`.
example : ∃ S : MulticurveCutSpec 3 2,
    (∀ i : Fin 2, ∑ a : Fin S.numPieces,
      Nat.card {j : Fin (S.pieceBoundary a) // S.curveIndex a j = i} = 2) ∧
    ¬ IsConnectedMulticurveCutSpec S := by
  let S : MulticurveCutSpec 3 2 :=
    { numPieces := 2, pieceGenus := ![1, 1], pieceBoundary := ![2, 2],
      curveIndex := fun a _ ↦ a, one_le_numPieces := by decide,
      one_le_pieceBoundary := fun a ↦ by fin_cases a <;> decide,
      piece_euler_pos := fun a ↦ by fin_cases a <;> decide,
      euler_sum_eq := by decide }
  refine ⟨S, fun i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · change Nat.card {j : Fin 2 // (0 : Fin 2) = 0} + Nat.card {j : Fin 2 // (1 : Fin 2) = 0} = 2
      simp only [Nat.card_eq_fintype_card]; decide
    · change Nat.card {j : Fin 2 // (0 : Fin 2) = 1} + Nat.card {j : Fin 2 // (1 : Fin 2) = 1} = 2
      simp only [Nat.card_eq_fintype_card]; decide
  have h01 : Relation.ReflTransGen (fun u v : Fin 2 ↦
      ∃ (i : Fin 2) (j₁ : Fin (S.pieceBoundary u)) (j₂ : Fin (S.pieceBoundary v)),
        S.curveIndex u j₁ = i ∧ S.curveIndex v j₂ = i) 0 1 := h.2.2.2 0 1
  have hfixed : ∀ v : Fin 2, Relation.ReflTransGen (fun u v : Fin 2 ↦
      ∃ (i : Fin 2) (j₁ : Fin (S.pieceBoundary u)) (j₂ : Fin (S.pieceBoundary v)),
        S.curveIndex u j₁ = i ∧ S.curveIndex v j₂ = i) 0 v → v = 0 := by
    intro v hv
    induction hv with
    | refl => rfl
    | @tail b c _ hbc hb =>
      subst hb; rcases hbc with ⟨i, j₁, j₂, h1, h2⟩; exact h2.trans h1.symm
  exact absurd (hfixed 1 h01) (by decide)

/-! ### 3. `r = 1` Cut-Specification Classification and Separating/Non-Separating Helpers -/

/-- Characterization of `IsSeparatingSimpleUnoriented` via complement disconnectedness. -/
theorem isSeparatingSimpleUnoriented_iff {g : ℕ} {X : ModuliSpace g}
    (δ : UnorientedPrimitiveGeodesic X) :
    IsSeparatingSimpleUnoriented δ ↔
      IsSimpleUnoriented δ ∧ ¬ IsPreconnected (Set.univ \ unorientedGeodesicImage δ) := by
  induction δ using Quotient.inductionOn with | h p => rfl

/-- Characterization of `IsNonseparatingSimpleUnoriented` via complement connectedness. -/
theorem isNonseparatingSimpleUnoriented_iff {g : ℕ} {X : ModuliSpace g}
    (δ : UnorientedPrimitiveGeodesic X) :
    IsNonseparatingSimpleUnoriented δ ↔
      IsSimpleUnoriented δ ∧ IsPreconnected (Set.univ \ unorientedGeodesicImage δ) := by
  induction δ using Quotient.inductionOn with | h p => rfl

/-- Transport of `HasMulticurveCutSpec` across piece-reindexing equivalences for `r = 1`. -/
theorem hasMulticurveCutSpec_one_of_equiv {g : ℕ} {γ₀ : Fin 1 → PrimitiveEssentialCurve g}
    {S₁ S₂ : MulticurveCutSpec g 1} (h₁ : HasMulticurveCutSpec γ₀ S₁)
    (e : Fin S₁.numPieces ≃ Fin S₂.numPieces)
    (hG : ∀ a, S₂.pieceGenus (e a) = S₁.pieceGenus a)
    (hB : ∀ a, S₂.pieceBoundary (e a) = S₁.pieceBoundary a) :
    HasMulticurveCutSpec γ₀ S₂ := by
  refine ⟨h₁.1, h₁.2.1, h₁.2.2.1, fun X c hc ↦ ?_⟩
  obtain ⟨hsimp, hdisj, U, ⟨hUdisj, hUc, hcov, hcnt, hcol⟩, hinv⟩ := h₁.2.2.2 X c hc
  have hB' : ∀ a, S₂.pieceBoundary a = S₁.pieceBoundary (e.symm a) := fun a ↦ by
    simpa using hB (e.symm a)
  have hG' : ∀ a, S₂.pieceGenus a = S₁.pieceGenus (e.symm a) := fun a ↦ by
    simpa using hG (e.symm a)
  have hcard1 : ∀ (S : MulticurveCutSpec g 1) a (i : Fin 1),
      Nat.card {j : Fin (S.pieceBoundary a) // S.curveIndex a j = i} = S.pieceBoundary a := by
    intro S a i
    have hall : ∀ j : Fin (S.pieceBoundary a), S.curveIndex a j = i := fun j ↦ Subsingleton.elim _ _
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype, hall]
  refine ⟨hsimp, hdisj, fun a ↦ U (e.symm a), ⟨?_, fun a i ↦ hUc (e.symm a) i, ?_, ?_, ?_⟩, ?_⟩
  · intro a₁ a₂ hne; exact hUdisj _ _ (fun h ↦ hne (e.symm.injective h))
  · rw [e.symm.surjective.iUnion_comp fun a ↦ (U a).carrier]; exact hcov
  · intro i
    simp_rw [hcard1 S₂ _ i, hB']
    have hsum : ∑ a : Fin S₂.numPieces, S₁.pieceBoundary (e.symm a) =
        ∑ a : Fin S₁.numPieces, S₁.pieceBoundary a := Equiv.sum_comp e.symm S₁.pieceBoundary
    rw [hsum]; simpa only [hcard1 S₁ _ i] using hcnt i
  · intro a i
    rw [hcard1 S₂ a i, hB' a, ← hcard1 S₁ (e.symm a) i]
    exact hcol (e.symm a) i
  · intro a
    obtain ⟨hgU, hbU, hbmU, hblU⟩ := hinv (e.symm a)
    refine ⟨hgU.trans (hG' a).symm, hbU.trans (hB' a).symm, ?_, ?_⟩
    · rw [hbmU]; ext δ; simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨⟨0, S₂.one_le_pieceBoundary a⟩, by simp [Subsingleton.elim (S₂.curveIndex a _) 0,
          Subsingleton.elim (S₁.curveIndex (e.symm a) j) 0]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨⟨0, S₁.one_le_pieceBoundary (e.symm a)⟩, by
          simp [Subsingleton.elim (S₂.curveIndex a j) 0,
            Subsingleton.elim (S₁.curveIndex (e.symm a) _) 0]⟩
    · rw [hblU, totalBoundaryLength_eq', totalBoundaryLength_eq']
      simp only [MulticurveCutSpec.pieceLengths, Subsingleton.elim (S₁.curveIndex _ _) 0,
        Subsingleton.elim (S₂.curveIndex _ _) 0, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hB' a]

/-- Every geodesic in the orbit of a `sepCutSpec g k` curve is separating. -/
theorem isSeparating_of_sepCutSpec {g k : ℕ} {hg : 2 ≤ g} {hk1 : 1 ≤ k} {hkg : k ≤ g / 2}
    {γ : Fin 1 → PrimitiveEssentialCurve g}
    (hγ : HasMulticurveCutSpec γ (sepCutSpec g k hg hk1 hkg))
    {X : ModuliSpace g} {c : Fin 1 → UnorientedPrimitiveGeodesic X}
    (hc : c ∈ orderedGeodesicOrbit γ X) : IsSeparatingSimpleUnoriented (c 0) := by
  obtain ⟨hsimp, -, U, ⟨hUdisj, hUc, hcov, -, -⟩, -⟩ := hγ.2.2.2 X c hc
  dsimp only [sepCutSpec] at U hUdisj hUc hcov
  rw [isSeparatingSimpleUnoriented_iff]
  refine ⟨hsimp 0, fun hpre ↦ ?_⟩
  have hsub : Set.univ \ unorientedGeodesicImage (c 0) ⊆ (U 0).carrier ∪ (U 1).carrier := by
    intro x hx
    have hxU : x ∈ (⋃ a : Fin 2, (U a).carrier) ∪ (⋃ i : Fin 1, unorientedGeodesicImage (c i)) :=
      hcov ▸ Set.mem_univ x
    rcases hxU with ⟨_, ⟨a, rfl⟩, hxa⟩ | ⟨_, ⟨i, rfl⟩, hxi⟩
    · fin_cases a
      · exact Or.inl hxa
      · exact Or.inr hxa
    · exact (hx.2 (by simpa [Subsingleton.elim i 0] using hxi)).elim
  have h0ne : ((Set.univ \ unorientedGeodesicImage (c 0)) ∩ (U 0).carrier).Nonempty := by
    obtain ⟨x, hx⟩ := (U 0).isSubsurface.2.1
    exact ⟨x, ⟨⟨trivial, Set.disjoint_left.mp (hUc 0 0) hx⟩, hx⟩⟩
  have h1ne : ((Set.univ \ unorientedGeodesicImage (c 0)) ∩ (U 1).carrier).Nonempty := by
    obtain ⟨x, hx⟩ := (U 1).isSubsurface.2.1
    exact ⟨x, ⟨⟨trivial, Set.disjoint_left.mp (hUc 1 0) hx⟩, hx⟩⟩
  obtain ⟨x, -, hx0, hx1⟩ :=
    hpre (U 0).carrier (U 1).carrier (U 0).isSubsurface.1 (U 1).isSubsurface.1 hsub h0ne h1ne
  exact Set.disjoint_left.mp (hUdisj 0 1 (by decide)) hx0 hx1

/-- Every geodesic in the orbit of a `nonsepCutSpec g` curve is non-separating. -/
theorem isNonseparating_of_nonsepCutSpec {g : ℕ} {hg : 2 ≤ g}
    {γ : Fin 1 → PrimitiveEssentialCurve g} (hγ : HasMulticurveCutSpec γ (nonsepCutSpec g hg))
    {X : ModuliSpace g} {c : Fin 1 → UnorientedPrimitiveGeodesic X}
    (hc : c ∈ orderedGeodesicOrbit γ X) : IsNonseparatingSimpleUnoriented (c 0) := by
  obtain ⟨hsimp, -, U, ⟨-, hUc, hcov, -, -⟩, -⟩ := hγ.2.2.2 X c hc
  dsimp only [nonsepCutSpec] at U hUc hcov
  rw [isNonseparatingSimpleUnoriented_iff]
  refine ⟨hsimp 0, ?_⟩
  have heq : Set.univ \ unorientedGeodesicImage (c 0) = (U 0).carrier := by
    ext x; constructor
    · intro hx
      have hxU : x ∈ (⋃ a : Fin 1, (U a).carrier) ∪ (⋃ i : Fin 1, unorientedGeodesicImage (c i)) :=
        hcov ▸ Set.mem_univ x
      rcases hxU with ⟨_, ⟨a, rfl⟩, hxa⟩ | ⟨_, ⟨i, rfl⟩, hxi⟩
      · simpa [Subsingleton.elim a 0] using hxa
      · exact (hx.2 (by simpa [Subsingleton.elim i 0] using hxi)).elim
    · intro hx; exact ⟨trivial, Set.disjoint_left.mp (hUc 0 0) hx⟩
  rw [heq]; exact (U 0).isSubsurface.2.2.1

/-- Separating orbits indexed by distinct `k₁, k₂ ∈ [1, g / 2]` are disjoint. -/
theorem eq_of_mem_sepCutSpec_both {g k₁ k₂ : ℕ} {hg : 2 ≤ g}
    {hk1 : 1 ≤ k₁} {hkg1 : k₁ ≤ g / 2} {hk2 : 1 ≤ k₂} {hkg2 : k₂ ≤ g / 2}
    {γ₁ γ₂ : Fin 1 → PrimitiveEssentialCurve g}
    (hγ₁ : HasMulticurveCutSpec γ₁ (sepCutSpec g k₁ hg hk1 hkg1))
    (hγ₂ : HasMulticurveCutSpec γ₂ (sepCutSpec g k₂ hg hk2 hkg2))
    {X : ModuliSpace g} {c₁ c₂ : Fin 1 → UnorientedPrimitiveGeodesic X}
    (hc₁ : c₁ ∈ orderedGeodesicOrbit γ₁ X) (hc₂ : c₂ ∈ orderedGeodesicOrbit γ₂ X)
    (heq : c₁ 0 = c₂ 0) : k₁ = k₂ := by
  obtain ⟨-, -, U, ⟨hUdisj, hUc, hUcov, -, -⟩, hUinv⟩ := hγ₁.2.2.2 X c₁ hc₁
  obtain ⟨-, -, V, ⟨hVdisj, hVc, hVcov, -, -⟩, hVinv⟩ := hγ₂.2.2.2 X c₂ hc₂
  dsimp only [sepCutSpec] at U hUdisj hUc hUcov hUinv V hVdisj hVc hVcov hVinv
  have hcompl_eq : (U 0).carrier ∪ (U 1).carrier = (V 0).carrier ∪ (V 1).carrier := by
    have hUV : ∀ (W : Fin 2 → GeodesicSubsurface X) (c : Fin 1 → UnorientedPrimitiveGeodesic X),
        (∀ a i, Disjoint (W a).carrier (unorientedGeodesicImage (c i))) →
        ((⋃ a, (W a).carrier) ∪ (⋃ i, unorientedGeodesicImage (c i)) = Set.univ) →
        (W 0).carrier ∪ (W 1).carrier = Set.univ \ unorientedGeodesicImage (c 0) := by
      intro W c hWc hWcov; ext x; constructor
      · rintro (h0 | h1)
        · exact ⟨trivial, Set.disjoint_left.mp (hWc 0 0) h0⟩
        · exact ⟨trivial, Set.disjoint_left.mp (hWc 1 0) h1⟩
      · intro hx
        have hmem : x ∈ (⋃ a, (W a).carrier) ∪ (⋃ i, unorientedGeodesicImage (c i)) :=
          hWcov ▸ Set.mem_univ x
        rcases hmem with ⟨_, ⟨a, rfl⟩, hxa⟩ | ⟨_, ⟨i, rfl⟩, hxi⟩
        · fin_cases a
          · exact Or.inl hxa
          · exact Or.inr hxa
        · exact (hx.2 (by simpa [Subsingleton.elim i 0] using hxi)).elim
    rw [hUV U c₁ hUc hUcov, hUV V c₂ hVc hVcov, heq]
  have hsub_or : ∀ (A B₀ B₁ : Set (QuotientSurface (moduliGroup X))),
      IsPreconnected A → A.Nonempty → IsOpen B₀ → IsOpen B₁ → Disjoint B₀ B₁ → A ⊆ B₀ ∪ B₁ →
      A ⊆ B₀ ∨ A ⊆ B₁ := by
    intro A B₀ B₁ hA hAne hB₀ hB₁ hdisj hsub
    by_contra hnot; push Not at hnot
    obtain ⟨x, hxA, hx0⟩ := Set.not_subset.mp hnot.1
    obtain ⟨y, hyA, hy1⟩ := Set.not_subset.mp hnot.2
    have hx1 : x ∈ B₁ := (hsub hxA).resolve_left hx0
    have hy0 : y ∈ B₀ := (hsub hyA).resolve_right hy1
    obtain ⟨z, -, hz0, hz1⟩ := hA B₀ B₁ hB₀ hB₁ hsub ⟨y, hyA, hy0⟩ ⟨x, hxA, hx1⟩
    exact Set.disjoint_left.mp hdisj hz0 hz1
  have hU0_sub : (U 0).carrier ⊆ (V 0).carrier ∨ (U 0).carrier ⊆ (V 1).carrier :=
    hsub_or _ _ _ (U 0).isSubsurface.2.2.1 (U 0).isSubsurface.2.1 (V 0).isSubsurface.1
      (V 1).isSubsurface.1 (hVdisj 0 1 (by decide)) (hcompl_eq ▸ Set.subset_union_left)
  rcases hU0_sub with h0 | h1
  · have hV0_sub : (V 0).carrier ⊆ (U 0).carrier := by
      rcases hsub_or _ _ _ (V 0).isSubsurface.2.2.1 (V 0).isSubsurface.2.1 (U 0).isSubsurface.1
          (U 1).isSubsurface.1 (hUdisj 0 1 (by decide)) (hcompl_eq.symm ▸ Set.subset_union_left)
        with h | h
      · exact h
      · obtain ⟨x, hx⟩ := (U 0).isSubsurface.2.1
        exact (Set.disjoint_left.mp (hUdisj 0 1 (by decide)) hx (h (h0 hx))).elim
    have hUV : U 0 = V 0 := GeodesicSubsurface.ext (Set.Subset.antisymm h0 hV0_sub)
    have hgk : (U 0).subGenus = (V 0).subGenus := congrArg GeodesicSubsurface.subGenus hUV
    rw [(hUinv 0).1, (hVinv 0).1] at hgk; simpa using hgk
  · have hV1_sub : (V 1).carrier ⊆ (U 0).carrier := by
      rcases hsub_or _ _ _ (V 1).isSubsurface.2.2.1 (V 1).isSubsurface.2.1 (U 0).isSubsurface.1
          (U 1).isSubsurface.1 (hUdisj 0 1 (by decide)) (hcompl_eq.symm ▸ Set.subset_union_right)
        with h | h
      · exact h
      · obtain ⟨x, hx⟩ := (U 0).isSubsurface.2.1
        exact (Set.disjoint_left.mp (hUdisj 0 1 (by decide)) hx (h (h1 hx))).elim
    have hUV : U 0 = V 1 := GeodesicSubsurface.ext (Set.Subset.antisymm h1 hV1_sub)
    have hgk : (U 0).subGenus = (V 1).subGenus := congrArg GeodesicSubsurface.subGenus hUV
    rw [(hUinv 0).1, (hVinv 1).1] at hgk
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hgk; omega

/-- Every valid 1-curve cut specification on `Σ_g` (`g ≥ 2`) is piece-equivalent to either
`nonsepCutSpec g` or `sepCutSpec g k` for some `1 ≤ k ≤ g / 2`. -/
theorem classify_cutSpec_one {g : ℕ} (hg : 2 ≤ g) (S : MulticurveCutSpec g 1)
    (hS : IsConnectedMulticurveCutSpec S) :
    (∃ e : Fin 1 ≃ Fin S.numPieces,
      (∀ a, S.pieceGenus (e a) = (nonsepCutSpec g hg).pieceGenus a) ∧
      (∀ a, S.pieceBoundary (e a) = (nonsepCutSpec g hg).pieceBoundary a)) ∨
    (∃ (k : ℕ) (hk1 : 1 ≤ k) (hkg : k ≤ g / 2) (e : Fin 2 ≃ Fin S.numPieces),
      (∀ a, S.pieceGenus (e a) = (sepCutSpec g k hg hk1 hkg).pieceGenus a) ∧
      (∀ a, S.pieceBoundary (e a) = (sepCutSpec g k hg hk1 hkg).pieceBoundary a)) := by
  have hsum : ∑ a : Fin S.numPieces, S.pieceBoundary a = 2 := by
    have h0 := hS.2.2.1 0
    have hcard : ∀ a, Nat.card {j : Fin (S.pieceBoundary a) // S.curveIndex a j = 0} =
        S.pieceBoundary a := fun a ↦ by
      have hall : ∀ j : Fin (S.pieceBoundary a), S.curveIndex a j = 0 :=
        fun j ↦ Subsingleton.elim _ _
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype, hall]
    simpa only [hcard] using h0
  have hle : S.numPieces ≤ 2 := by
    have h1 : S.numPieces ≤ ∑ a : Fin S.numPieces, S.pieceBoundary a := by
      simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ S.one_le_pieceBoundary a
    omega
  have hge := S.one_le_numPieces
  have h12 : S.numPieces = 1 ∨ S.numPieces = 2 := by omega
  rcases h12 with h1 | h2
  · left
    let e : Fin 1 ≃ Fin S.numPieces := finCongr h1.symm
    have hb0 : S.pieceBoundary (e 0) = 2 := by
      have hs := (Equiv.sum_comp e S.pieceBoundary).trans hsum
      simpa using hs
    have hg0 : S.pieceGenus (e 0) = g - 1 := by
      have he := (Equiv.sum_comp e fun a ↦ 2 * S.pieceGenus a + S.pieceBoundary a - 2).trans
        S.euler_sum_eq
      simp only [Fin.sum_univ_one, hb0] at he; omega
    exact ⟨e, fun a ↦ by fin_cases a; simpa [nonsepCutSpec] using hg0,
      fun a ↦ by fin_cases a; simpa [nonsepCutSpec] using hb0⟩
  · right
    let e0 : Fin 2 ≃ Fin S.numPieces := finCongr h2.symm
    have hbs : S.pieceBoundary (e0 0) + S.pieceBoundary (e0 1) = 2 := by
      have hs := (Equiv.sum_comp e0 S.pieceBoundary).trans hsum
      simpa [Fin.sum_univ_two] using hs
    have hb0 : S.pieceBoundary (e0 0) = 1 := by
      have := S.one_le_pieceBoundary (e0 0); have := S.one_le_pieceBoundary (e0 1); omega
    have hb1 : S.pieceBoundary (e0 1) = 1 := by omega
    have hes : (2 * S.pieceGenus (e0 0) + 1 - 2) + (2 * S.pieceGenus (e0 1) + 1 - 2) =
        2 * g - 2 := by
      have he := (Equiv.sum_comp e0 fun a ↦ 2 * S.pieceGenus a + S.pieceBoundary a - 2).trans
        S.euler_sum_eq
      simpa [Fin.sum_univ_two, hb0, hb1] using he
    have hg0_pos : 1 ≤ S.pieceGenus (e0 0) := by
      have := S.piece_euler_pos (e0 0); rw [hb0] at this; omega
    have hg1_pos : 1 ≤ S.pieceGenus (e0 1) := by
      have := S.piece_euler_pos (e0 1); rw [hb1] at this; omega
    by_cases hcmp : S.pieceGenus (e0 0) ≤ S.pieceGenus (e0 1)
    · refine ⟨S.pieceGenus (e0 0), hg0_pos, by omega, e0, fun a ↦ ?_, fun a ↦ ?_⟩
      · fin_cases a
        · simp [sepCutSpec]
        · simp [sepCutSpec]; omega
      · fin_cases a <;> simp [sepCutSpec, hb0, hb1]
    · let e1 : Fin 2 ≃ Fin S.numPieces := (Equiv.swap (0 : Fin 2) 1).trans e0
      refine ⟨S.pieceGenus (e0 1), hg1_pos, by omega, e1, fun a ↦ ?_, fun a ↦ ?_⟩
      · fin_cases a
        · simp [e1, sepCutSpec]
        · simp [e1, sepCutSpec]; omega
      · fin_cases a <;> simp [e1, sepCutSpec, hb0, hb1]

end PaperLib.WeilPetersson

end
