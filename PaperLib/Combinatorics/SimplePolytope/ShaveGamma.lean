module

public import PaperLib.Combinatorics.SimplePolytope.GammaPoly
public import PaperLib.Combinatorics.SimplePolytope.ShavingSequence

/-!
# Face-Shaving `f`-, `h`-, `H`-, and `γ`-Polynomials and Cube-Shaving Nonnegativity

Exact enumerative polynomial transformation formulas under combinatorial face shaving
(`CombPolytope.shaveFace`) for `f`-vectors, `f`-polynomials, `h`-polynomials, homogeneous
bivariate `H`-polynomials (and their ring evaluations), and `γ`-polynomials of simple
combinatorial polytopes; the codimension-`2` shaving increment
`γ(Shave(P, σ))(τ) = γ(P)(τ) + τ · γ(P.face σ)(τ)` and coefficientwise monotonicity;
nonnegativity of `γ`-vectors (`GalConjectureFor`) and monotonicity under codimension-`2` shavings
on the cube-shaving class `InCubeShavingClass` (`𝒫^cube`); and concrete positive and sharp
higher-codimension counterexample witnesses on `I³` and `I⁴`.

## Main declarations

- `CombPolytope.biHPoly_simplexCombPolytope`, `CombPolytope.evalBiHPoly_simplexCombPolytope`,
  `CombPolytope.fPoly_face_eq_sum_superset`, `CombPolytope.fPoly_face_empty`,
  `CombPolytope.fPoly_face_map_some_shaveFace`: simplex bivariate `H`-polynomials and face-link
  `f`-polynomial decomposition under shaving.
- `CombPolytope.fPoly_shaveFace`, `CombPolytope.IsSimpleCombPolytope.fPoly_shaveFace`,
  `CombPolytope.fPoly_shaveFace_eq_add_mul_sub_one`, `CombPolytope.fVector_shaveFace`,
  `CombPolytope.IsSimpleCombPolytope.fVector_shaveFace`, `CombPolytope.hPoly_shaveFace`,
  `CombPolytope.IsSimpleCombPolytope.hPoly_shaveFace`, `CombPolytope.biHPoly_shaveFace`,
  `CombPolytope.IsSimpleCombPolytope.biHPoly_shaveFace`, `CombPolytope.evalBiHPoly_shaveFace`,
  `CombPolytope.IsSimpleCombPolytope.evalBiHPoly_shaveFace`,
  `CombPolytope.IsSimpleCombPolytope.gammaPoly_shaveFace`: general codimension `≥ 2` shaving
  transformation formulas for `f`-, `h`-, `H`-, and `γ`-polynomials.
- `CombPolytope.hPoly_shaveFace_of_card_eq_two`,
  `CombPolytope.IsSimpleCombPolytope.hPoly_shaveFace_of_card_eq_two`,
  `CombPolytope.biHPoly_shaveFace_of_card_eq_two`,
  `CombPolytope.IsSimpleCombPolytope.biHPoly_shaveFace_of_card_eq_two`,
  `CombPolytope.evalBiHPoly_shaveFace_of_card_eq_two`,
  `CombPolytope.IsSimpleCombPolytope.evalBiHPoly_shaveFace_of_card_eq_two`,
  `CombPolytope.IsSimpleCombPolytope.gammaPoly_shaveFace_of_card_eq_two`,
  `CombPolytope.IsSimpleCombPolytope.gammaVector_shaveFace_zero_of_card_eq_two`,
  `CombPolytope.IsSimpleCombPolytope.gammaVector_shaveFace_succ_of_card_eq_two`,
  `CombPolytope.IsSimpleCombPolytope.gammaVector_shaveFace_of_card_eq_two`,
  `CombPolytope.IsSimpleCombPolytope.gammaVector_le_shaveFace_of_card_eq_two`,
  `CombPolytope.IsSimpleCombPolytope.galConjectureFor_shaveFace_of_card_eq_two`:
  codimension-`2` shaving increment formulas and coefficientwise monotonicity.
- `CombPolytope.InCubeShavingClass.gammaVector_nonneg`,
  `CombPolytope.InCubeShavingClass.coeff_gammaPoly_nonneg`,
  `CombPolytope.InCubeShavingClass.galConjectureFor`,
  `CombPolytope.InCubeShavingClass.hVector_nonneg`,
  `CombPolytope.InCubeShavingClass.charneyDavis_nonneg`,
  `CombPolytope.IsObtainedByCodimTwoShavings.inCubeShavingClass`,
  `CombPolytope.IsObtainedByCodimTwoShavings.gammaVector_le`,
  `CombPolytope.IsRawCodimTwoShaving.inCubeShavingClass`,
  `CombPolytope.IsRawCodimTwoShaving.gammaVector_le`,
  `CombPolytope.IsCodimTwoShaveList.gammaVector_le`,
  `CombPolytope.GalConjecture.gammaVector_le_of_isObtainedByCodimTwoShavings`:
  `γ`-nonnegativity and codimension-`2` shaving monotonicity on `\mathcal{P}^{cube}`.
- `CombPolytope.IsSimpleCombPolytope.gammaPoly_eq_one_of_dim_le_one`,
  `CombPolytope.gammaPoly_shaveFace_cubeCombPolytope_three_edge`,
  `CombPolytope.gammaVector_shaveFace_cubeCombPolytope_three_edge_pos`,
  `CombPolytope.gammaVector_cubeCombPolytope_three_lt_shaveFace_edge`,
  `CombPolytope.gammaPoly_shaveFace_cubeCombPolytope_four_vertex`,
  `CombPolytope.not_galConjectureFor_shaveFace_cubeCombPolytope_four_vertex`:
  positive edge-shaved `3`-cube witness (`γ = 1 + τ`) and sharp vertex-shaved `4`-cube
  counterexample (`γ = 1 + τ - τ²`).
-/

public section

namespace CombPolytope

/-! ### 1. Simplex bivariate `H`-polynomials and face-link `f`-polynomial decomposition -/

section FaceLinkAndSimplex

open Polynomial

/-- The `h`-polynomial of the `0`-simplex `Δ⁰` is `1`. -/
@[simp, grind =]
theorem hPoly_simplexCombPolytope_zero : (simplexCombPolytope 0).hPoly = 1 := by
  rw [hPoly_simplexCombPolytope, Finset.sum_range_one, pow_zero]

/-- The homogeneous bivariate `H`-polynomial of the standard `n`-simplex `Δⁿ` is
`∑_{i = 0}^n α^{n - i} t^i`. -/
theorem biHPoly_simplexCombPolytope (n : ℕ) :
    (simplexCombPolytope n).biHPoly =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.X 0 ^ (n - i) * MvPolynomial.X 1 ^ i := by
  rw [biHPoly_eq_sum_hVector, dim_simplexCombPolytope]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hVector_simplexCombPolytope, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
    map_one, one_mul]

/-- The homogeneous bivariate `H`-polynomial of the `0`-simplex `Δ⁰` is `1`. -/
@[simp, grind =]
theorem biHPoly_simplexCombPolytope_zero : (simplexCombPolytope 0).biHPoly = 1 := by
  rw [biHPoly_simplexCombPolytope, Finset.sum_range_one]; simp

/-- Ring evaluation of the bivariate `H`-polynomial of the standard `n`-simplex `Δⁿ`:
`H(Δⁿ)(a, t) = ∑_{i = 0}^n a^{n - i} t^i`. -/
theorem evalBiHPoly_simplexCombPolytope {R : Type*} [CommRing R] (n : ℕ) (a t : R) :
    (simplexCombPolytope n).evalBiHPoly a t =
      ∑ i ∈ Finset.range (n + 1), a ^ (n - i) * t ^ i := by
  rw [evalBiHPoly_eq_sum_hVector, dim_simplexCombPolytope]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hVector_simplexCombPolytope, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
    Int.cast_one, one_mul]

/-- Ring evaluation of the bivariate `H`-polynomial of the `0`-simplex `Δ⁰` is `1`. -/
@[simp, grind =]
theorem evalBiHPoly_simplexCombPolytope_zero {R : Type*} [CommRing R] (a t : R) :
    (simplexCombPolytope 0).evalBiHPoly a t = 1 := by
  rw [evalBiHPoly_simplexCombPolytope, Finset.sum_range_one]; simp

variable {F : Type*} [DecidableEq F]

private theorem card_le_dim_face_of_forall {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) (σ : Finset F) :
    ∀ α ∈ (P.face σ).nerve, α.card ≤ (P.face σ).dim := fun α hα ↦ by
  have hmem := (mem_nerve_face_iff hP).mp hα
  have hdis : Disjoint (α.map (Function.Embedding.subtype _)) σ :=
    Finset.disjoint_left.mpr fun _ hx hxσ ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
      exact u.2.1 hxσ
  have hle := hcard _ hmem
  rw [Finset.card_union_of_disjoint hdis, Finset.card_map] at hle
  rw [dim_face]; omega

private theorem card_le_dim_shaveFace_of_forall {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) (σ : Finset F) :
    ∀ K ∈ (P.shaveFace σ).nerve, K.card ≤ (P.shaveFace σ).dim := fun K hK ↦ by
  rw [dim_shaveFace]
  by_cases hnone : none ∈ K
  · have hKeq : K = Finset.insertNone K.eraseNone := by
      rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem hnone]
    rw [hKeq] at hK ⊢
    obtain ⟨hnot, hunion⟩ := mem_nerve_shaveFace_insertNone_iff.mp hK
    have hle := hcard _ hunion
    have hpos : 1 ≤ (σ \ K.eraseNone).card := (Finset.sdiff_nonempty.mpr hnot).card_pos
    have hcu : (K.eraseNone ∪ σ).card = K.eraseNone.card + (σ \ K.eraseNone).card := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    rw [Finset.card_insertNone]; omega
  · have hKeq : K = K.eraseNone.map Function.Embedding.some := by
      rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hnone]
    rw [hKeq, Finset.card_map]
    exact hcard _ (eraseNone_mem_nerve_of_mem_nerve_shaveFace hP hK)

/-- Superset-sum formula for the `f`-polynomial of any face link `P.face σ`:
`f(P.face σ)(t) = ∑_{τ ∈ P.nerve, σ ⊆ τ} t^{P.dim - |τ|}`. -/
theorem fPoly_face_eq_sum_superset {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) (σ : Finset F) :
    (P.face σ).fPoly =
      ∑ τ ∈ P.nerve.filter (σ ⊆ ·), (Polynomial.X : Polynomial ℤ) ^ (P.dim - τ.card) := by
  rw [fPoly_eq_sum_nerve (card_le_dim_face_of_forall hP hcard σ)]
  have hdis : ∀ α : Finset (FaceFacet P σ), Disjoint (α.map (Function.Embedding.subtype _)) σ :=
    fun α ↦ Finset.disjoint_left.mpr fun _ hx hxσ ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
      exact u.2.1 hxσ
  refine Finset.sum_bij (fun α _ ↦ α.map (Function.Embedding.subtype _) ∪ σ)
    (fun α hα ↦ Finset.mem_filter.mpr
      ⟨(mem_nerve_face_iff hP).mp hα, Finset.subset_union_right⟩)
    (fun α₁ _ α₂ _ heq ↦ Finset.map_injective (Function.Embedding.subtype _) <| by
      simpa [Finset.union_sdiff_cancel_right (hdis α₁),
        Finset.union_sdiff_cancel_right (hdis α₂)] using congrArg (· \ σ) heq)
    (fun τ hτ ↦ ?_)
    (fun α _ ↦ by
      rw [dim_face, Finset.card_union_of_disjoint (hdis α), Finset.card_map, Nat.sub_sub,
        add_comm])
  obtain ⟨hτP, hστ⟩ := Finset.mem_filter.mp hτ
  have hστ_eq : σ ∪ τ = τ := Finset.union_eq_right.mpr hστ
  refine ⟨liftToFaceFacet hP (hστ_eq.symm ▸ hτP),
    liftToFaceFacet_mem_nerve_face hP (hστ_eq.symm ▸ hτP), ?_⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
    mem_liftToFaceFacet_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨_, hxτ, hEq⟩ ↦ hEq ▸ hxτ) (fun hxσ ↦ hστ hxσ),
    fun hxτ ↦ (em (x ∈ σ)).elim Or.inr fun hxσ ↦ Or.inl ⟨⟨x, hxσ,
      isDownwardClosed_iff.mp hP hτP (Finset.insert_subset hxτ hστ)⟩, hxτ, rfl⟩⟩

/-- Taking the empty-set face link preserves the `f`-polynomial on any downward-closed
combinatorial polytope with face cardinalities at most `P.dim`. -/
theorem fPoly_face_empty {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) :
    (P.face ∅).fPoly = P.fPoly := by
  rw [fPoly_face_eq_sum_superset hP hcard ∅, fPoly_eq_sum_nerve hcard]
  simp

/-- General inclusion-exclusion decomposition of the `f`-polynomial of any face link
`I.map some` in `P.shaveFace σ`:
`f((P.shaveFace σ).face (some '' I)) =
  f(P.face I) + f((P.shaveFace σ).face (insertNone I)) - f(P.face (I ∪ σ))`. -/
theorem fPoly_face_map_some_shaveFace {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) (I σ : Finset F) :
    ((P.shaveFace σ).face (I.map Function.Embedding.some)).fPoly =
      (P.face I).fPoly +
        ((P.shaveFace σ).face (Finset.insertNone I)).fPoly -
        (P.face (I ∪ σ)).fPoly := by
  have hP' := hP.shaveFace σ
  have hcard' := card_le_dim_shaveFace_of_forall hP hcard σ
  rw [fPoly_face_eq_sum_superset hP' hcard' (I.map Function.Embedding.some),
    fPoly_face_eq_sum_superset hP' hcard' (Finset.insertNone I),
    fPoly_face_eq_sum_superset hP hcard I,
    fPoly_face_eq_sum_superset hP hcard (I ∪ σ), dim_shaveFace]
  rw [← Finset.sum_filter_add_sum_filter_not _ (none ∈ ·), Finset.filter_filter,
    Finset.filter_filter]
  have hwith_none :
      (P.shaveFace σ).nerve.filter (fun K ↦ I.map Function.Embedding.some ⊆ K ∧ none ∈ K) =
        (P.shaveFace σ).nerve.filter (Finset.insertNone I ⊆ ·) := by
    ext K; simp only [Finset.mem_filter, and_congr_right_iff]
    refine fun _ ↦ ⟨fun ⟨hsub, hnone⟩ x hx ↦ match x with
        | none => hnone
        | some a => hsub (Finset.mem_map_of_mem _ (Finset.some_mem_insertNone.mp hx)),
      fun hsub ↦ ⟨fun x hx ↦ let ⟨a, ha, h⟩ := Finset.mem_map.mp hx
        h ▸ hsub (Finset.some_mem_insertNone.mpr ha), hsub Finset.none_mem_insertNone⟩⟩
  have hwithout_none :
      (P.shaveFace σ).nerve.filter (fun K ↦ I.map Function.Embedding.some ⊆ K ∧ none ∉ K) =
        (P.nerve.filter fun τ ↦ I ⊆ τ ∧ ¬ σ ⊆ τ).map
          (Finset.mapEmbedding Function.Embedding.some).toEmbedding := by
    ext K; simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    refine ⟨fun ⟨hK, hsub, hnone⟩ ↦ ?_,
      fun ⟨τ, ⟨hτ, hIτ, hστ⟩, hEq⟩ ↦ hEq ▸
        ⟨mem_nerve_shaveFace_map_some_iff.mpr ⟨hτ, hστ⟩, Finset.map_subset_map.mpr hIτ, by simp⟩⟩
    have hKeq : K = K.eraseNone.map Function.Embedding.some := by
      rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hnone]
    rw [hKeq] at hK hsub
    exact ⟨K.eraseNone, ⟨(mem_nerve_shaveFace_map_some_iff.mp hK).1,
      Finset.map_subset_map.mp hsub, (mem_nerve_shaveFace_map_some_iff.mp hK).2⟩, hKeq.symm⟩
  rw [hwith_none, hwithout_none, Finset.sum_map]
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map]
  have hsplit := Finset.sum_filter_add_sum_filter_not (P.nerve.filter (I ⊆ ·)) (σ ⊆ ·)
    (fun τ ↦ (Polynomial.X : Polynomial ℤ) ^ (P.dim - τ.card))
  rw [Finset.filter_filter, Finset.filter_filter,
    show P.nerve.filter (fun τ ↦ I ⊆ τ ∧ σ ⊆ τ) = P.nerve.filter (I ∪ σ ⊆ ·) by
      ext τ; simp [Finset.union_subset_iff]] at hsplit
  rw [← hsplit]; ring

end FaceLinkAndSimplex

/-! ### 2. Face-shaving transformation formulas for `f`-, `h`-, `H`-, and `γ`-polynomials -/

section ShaveFacePolynomials

open Polynomial

variable {F : Type*} [DecidableEq F]

/-- Face-shaving `f`-polynomial formula on downward-closed polytopes: for `σ ∈ P.nerve` with
`2 ≤ σ.card`, `f(Shave(P, σ)) = f(P) + f(P.face σ) * f(Δ^{|σ| - 1}) - f(P.face σ)`. -/
theorem fPoly_shaveFace {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) {σ : Finset F} (hσ : σ ∈ P.nerve)
    (hcardσ : 2 ≤ σ.card) :
    (P.shaveFace σ).fPoly =
      P.fPoly + (P.face σ).fPoly * (simplexCombPolytope (σ.card - 1)).fPoly - (P.face σ).fPoly := by
  have hstep := fPoly_face_map_some_shaveFace hP hcard ∅ σ
  rw [Finset.map_empty, Finset.empty_union] at hstep
  have heq := isCombEquiv_face_singleton_none_shaveFace hP hσ hcardσ (hcard σ hσ)
  have hprod : ((P.face σ).prod (simplexCombPolytope (σ.card - 1))).fPoly =
      (P.face σ).fPoly * (simplexCombPolytope (σ.card - 1)).fPoly :=
    fPoly_prod (card_le_dim_face_of_forall hP hcard σ)
      (fun _ hτ ↦ (dim_simplexCombPolytope _).symm ▸ mem_nerve_simplexCombPolytope_iff.mp hτ)
  rw [fPoly_face_empty (hP.shaveFace σ) (card_le_dim_shaveFace_of_forall hP hcard σ),
    fPoly_face_empty hP hcard, show Finset.insertNone (∅ : Finset F) = {none} from rfl,
    heq.fPoly_eq, hprod] at hstep
  exact hstep

/-- Face-shaving `f`-polynomial formula for simple combinatorial polytopes:
`f(Shave(P, σ)) = f(P) + f(P.face σ) * f(Δ^{|σ| - 1}) - f(P.face σ)`. -/
theorem IsSimpleCombPolytope.fPoly_shaveFace {P : CombPolytope F} (hP : P.IsSimpleCombPolytope)
    {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : 2 ≤ σ.card) :
    (P.shaveFace σ).fPoly =
      P.fPoly + (P.face σ).fPoly * (simplexCombPolytope (σ.card - 1)).fPoly - (P.face σ).fPoly :=
  CombPolytope.fPoly_shaveFace hP.isDownwardClosed (fun _ h ↦ hP.card_le_dim h) hσ hcardσ

/-- Factored `f`-polynomial shaving increment:
`f(Shave(P, σ)) = f(P) + f(P.face σ) * (f(Δ^{|σ| - 1}) - 1)`. -/
theorem fPoly_shaveFace_eq_add_mul_sub_one {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) {σ : Finset F} (hσ : σ ∈ P.nerve)
    (hcardσ : 2 ≤ σ.card) :
    (P.shaveFace σ).fPoly =
      P.fPoly + (P.face σ).fPoly * ((simplexCombPolytope (σ.card - 1)).fPoly - 1) := by
  rw [fPoly_shaveFace hP hcard hσ hcardσ]; ring

/-- Face-vector shaving identity in `ℕ` (free of truncating subtraction): for every `k : ℕ`,
`f_k(Shave(P, σ)) + f_k(P.face σ) = f_k(P) + f_k(P.face σ × Δ^{|σ| - 1})`. -/
theorem fVector_shaveFace {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) {σ : Finset F} (hσ : σ ∈ P.nerve)
    (hcardσ : 2 ≤ σ.card) (k : ℕ) :
    (P.shaveFace σ).fVector k + (P.face σ).fVector k =
      P.fVector k + ((P.face σ).prod (simplexCombPolytope (σ.card - 1))).fVector k := by
  have hprod : ((P.face σ).prod (simplexCombPolytope (σ.card - 1))).fPoly =
      (P.face σ).fPoly * (simplexCombPolytope (σ.card - 1)).fPoly :=
    fPoly_prod (card_le_dim_face_of_forall hP hcard σ)
      (fun _ hτ ↦ (dim_simplexCombPolytope _).symm ▸ mem_nerve_simplexCombPolytope_iff.mp hτ)
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) (fPoly_shaveFace hP hcard hσ hcardσ)
  rw [← hprod, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_fPoly, coeff_fPoly, coeff_fPoly,
    coeff_fPoly] at hc
  omega

/-- Face-vector shaving identity in `ℕ` for a simple combinatorial polytope:
`f_k(Shave(P, σ)) + f_k(P.face σ) = f_k(P) + f_k(P.face σ × Δ^{|σ| - 1})`. -/
theorem IsSimpleCombPolytope.fVector_shaveFace {P : CombPolytope F} (hP : P.IsSimpleCombPolytope)
    {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : 2 ≤ σ.card) (k : ℕ) :
    (P.shaveFace σ).fVector k + (P.face σ).fVector k =
      P.fVector k + ((P.face σ).prod (simplexCombPolytope (σ.card - 1))).fVector k :=
  CombPolytope.fVector_shaveFace hP.isDownwardClosed (fun _ h ↦ hP.card_le_dim h) hσ hcardσ k

/-- Intermediate `h`-polynomial shaving identity:
`h(Shave(P, σ)) = h(P) + h(P.face σ) * h(Δ^{|σ| - 1}) - h(P.face σ)`. -/
theorem hPoly_shaveFace_eq_add_mul_sub {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) {σ : Finset F} (hσ : σ ∈ P.nerve)
    (hcardσ : 2 ≤ σ.card) :
    (P.shaveFace σ).hPoly =
      P.hPoly + (P.face σ).hPoly * (simplexCombPolytope (σ.card - 1)).hPoly - (P.face σ).hPoly := by
  simp only [hPoly_def, fPoly_shaveFace hP hcard hσ hcardσ, Polynomial.sub_comp,
    Polynomial.add_comp, Polynomial.mul_comp]

/-- Intermediate `h`-polynomial shaving identity for simple combinatorial polytopes:
`h(Shave(P, σ)) = h(P) + h(P.face σ) * h(Δ^{|σ| - 1}) - h(P.face σ)`. -/
theorem IsSimpleCombPolytope.hPoly_shaveFace_eq_add_mul_sub {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : 2 ≤ σ.card) :
    (P.shaveFace σ).hPoly =
      P.hPoly + (P.face σ).hPoly * (simplexCombPolytope (σ.card - 1)).hPoly - (P.face σ).hPoly :=
  CombPolytope.hPoly_shaveFace_eq_add_mul_sub hP.isDownwardClosed
    (fun _ h ↦ hP.card_le_dim h) hσ hcardσ

/-- Exact `h`-polynomial shaving formula: for a downward-closed polytope `P` with face
cardinalities at most `P.dim` and `σ ∈ P.nerve` with `2 ≤ σ.card`,
`h(Shave(P, σ))(t) = h(P)(t) + t · h(P.face σ)(t) · h(Δ^{|σ| - 2})(t)`. -/
theorem hPoly_shaveFace {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) {σ : Finset F} (hσ : σ ∈ P.nerve)
    (hcardσ : 2 ≤ σ.card) :
    (P.shaveFace σ).hPoly =
      P.hPoly + Polynomial.X * (P.face σ).hPoly * (simplexCombPolytope (σ.card - 2)).hPoly := by
  have h1 : (P.shaveFace σ).hPoly =
      P.hPoly + (P.face σ).hPoly * ((simplexCombPolytope (σ.card - 1)).hPoly - 1) := by
    rw [hPoly_shaveFace_eq_add_mul_sub hP hcard hσ hcardσ]; ring
  rw [h1, hPoly_simplexCombPolytope_sub_one (by omega : 1 ≤ σ.card - 1),
    show σ.card - 1 - 1 = σ.card - 2 by omega]
  ring

/-- Exact `h`-polynomial shaving formula for simple combinatorial polytopes:
`h(Shave(P, σ))(t) = h(P)(t) + t · h(P.face σ)(t) · h(Δ^{|σ| - 2})(t)`. -/
theorem IsSimpleCombPolytope.hPoly_shaveFace {P : CombPolytope F} (hP : P.IsSimpleCombPolytope)
    {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : 2 ≤ σ.card) :
    (P.shaveFace σ).hPoly =
      P.hPoly + Polynomial.X * (P.face σ).hPoly * (simplexCombPolytope (σ.card - 2)).hPoly :=
  CombPolytope.hPoly_shaveFace hP.isDownwardClosed (fun _ h ↦ hP.card_le_dim h) hσ hcardσ

/-- Exact homogeneous bivariate `H`-polynomial shaving formula:
`H(Shave(P, σ))(α, t) = H(P)(α, t) + α t · H(P.face σ)(α, t) · H(Δ^{|σ| - 2})(α, t)`. -/
theorem biHPoly_shaveFace {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) {σ : Finset F} (hσ : σ ∈ P.nerve)
    (hcardσ : 2 ≤ σ.card) :
    (P.shaveFace σ).biHPoly =
      P.biHPoly +
        MvPolynomial.X 0 * MvPolynomial.X 1 * (P.face σ).biHPoly *
          (simplexCombPolytope (σ.card - 2)).biHPoly := by
  have hσle : σ.card ≤ P.dim := hcard σ hσ
  rw [biHPoly_def, dim_shaveFace, hPoly_shaveFace hP hcard hσ hcardσ, homogenizePoly_add,
    ← biHPoly_def]
  congr 1
  have hdegX : (Polynomial.X : Polynomial ℤ).natDegree ≤ 2 :=
    Polynomial.natDegree_X_le.trans (by decide)
  have hdegG : (P.face σ).hPoly.natDegree ≤ P.dim - σ.card := by
    simpa [dim_face] using natDegree_hPoly_le (P.face σ)
  have hdegΔ : (simplexCombPolytope (σ.card - 2)).hPoly.natDegree ≤ σ.card - 2 := by
    simpa [dim_simplexCombPolytope] using natDegree_hPoly_le (simplexCombPolytope (σ.card - 2))
  have hdegXG : (Polynomial.X * (P.face σ).hPoly).natDegree ≤ 2 + (P.dim - σ.card) :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdegX hdegG)
  rw [show P.dim = 2 + (P.dim - σ.card) + (σ.card - 2) by omega,
    homogenizePoly_mul hdegXG hdegΔ, homogenizePoly_mul hdegX hdegG, homogenizePoly_two_X,
    biHPoly_def, dim_face, biHPoly_def, dim_simplexCombPolytope]

/-- Exact homogeneous bivariate `H`-polynomial shaving formula for simple combinatorial polytopes:
`H(Shave(P, σ))(α, t) = H(P)(α, t) + α t · H(P.face σ)(α, t) · H(Δ^{|σ| - 2})(α, t)`. -/
theorem IsSimpleCombPolytope.biHPoly_shaveFace {P : CombPolytope F} (hP : P.IsSimpleCombPolytope)
    {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : 2 ≤ σ.card) :
    (P.shaveFace σ).biHPoly =
      P.biHPoly +
        MvPolynomial.X 0 * MvPolynomial.X 1 * (P.face σ).biHPoly *
          (simplexCombPolytope (σ.card - 2)).biHPoly :=
  CombPolytope.biHPoly_shaveFace hP.isDownwardClosed (fun _ h ↦ hP.card_le_dim h) hσ hcardσ

/-- Ring evaluation form of the bivariate `H`-polynomial shaving formula over any commutative ring:
`H(Shave(P, σ))(a, t) = H(P)(a, t) + a t · H(P.face σ)(a, t) · H(Δ^{|σ| - 2})(a, t)`. -/
theorem evalBiHPoly_shaveFace {R : Type*} [CommRing R] {P : CombPolytope F}
    (hP : P.IsDownwardClosed) (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) {σ : Finset F}
    (hσ : σ ∈ P.nerve) (hcardσ : 2 ≤ σ.card) (a t : R) :
    (P.shaveFace σ).evalBiHPoly a t =
      P.evalBiHPoly a t +
        a * t * (P.face σ).evalBiHPoly a t *
          (simplexCombPolytope (σ.card - 2)).evalBiHPoly a t := by
  rw [evalBiHPoly_def, biHPoly_shaveFace hP hcard hσ hcardσ, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_X, ← evalBiHPoly_def, ← evalBiHPoly_def, ← evalBiHPoly_def]
  simp

/-- Ring evaluation form of the bivariate `H`-polynomial shaving formula for simple combinatorial
polytopes over any commutative ring. -/
theorem IsSimpleCombPolytope.evalBiHPoly_shaveFace {R : Type*} [CommRing R] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : 2 ≤ σ.card)
    (a t : R) :
    (P.shaveFace σ).evalBiHPoly a t =
      P.evalBiHPoly a t +
        a * t * (P.face σ).evalBiHPoly a t *
          (simplexCombPolytope (σ.card - 2)).evalBiHPoly a t :=
  CombPolytope.evalBiHPoly_shaveFace hP.isDownwardClosed (fun _ h ↦ hP.card_le_dim h) hσ hcardσ a t

/-- Exact `γ`-polynomial shaving formula for simple combinatorial polytopes: for `σ ∈ P.nerve`
with `2 ≤ σ.card`,
`γ(Shave(P, σ))(τ) = γ(P)(τ) + τ · γ(P.face σ)(τ) · γ(Δ^{|σ| - 2})(τ)`. -/
theorem IsSimpleCombPolytope.gammaPoly_shaveFace {P : CombPolytope F} (hP : P.IsSimpleCombPolytope)
    {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : 2 ≤ σ.card) :
    (P.shaveFace σ).gammaPoly =
      P.gammaPoly +
        Polynomial.X * (P.face σ).gammaPoly * (simplexCombPolytope (σ.card - 2)).gammaPoly := by
  have hσdim : σ.card ≤ P.dim := hP.card_le_dim hσ
  have hn : 2 ≤ P.dim := hcardσ.trans hσdim
  have hG : (P.face σ).IsSimpleCombPolytope := hP.face hσ
  have hΔ : (simplexCombPolytope (σ.card - 2)).IsSimpleCombPolytope :=
    isSimpleCombPolytope_simplexCombPolytope (σ.card - 2)
  have hdegG : (P.face σ).gammaPoly.natDegree ≤ (P.dim - σ.card) / 2 := by
    simpa [dim_face] using natDegree_gammaPoly_le (P.face σ)
  have hdegΔ : (simplexCombPolytope (σ.card - 2)).gammaPoly.natDegree ≤ (σ.card - 2) / 2 := by
    simpa [dim_simplexCombPolytope] using natDegree_gammaPoly_le (simplexCombPolytope (σ.card - 2))
  symm
  refine eq_gammaPoly_of_gammaExpand_eq ?_ ?_
  · rw [dim_shaveFace]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (natDegree_gammaPoly_le P) ?_)
    have hmul1 :
        (Polynomial.X * (P.face σ).gammaPoly *
            (simplexCombPolytope (σ.card - 2)).gammaPoly).natDegree ≤
          (Polynomial.X * (P.face σ).gammaPoly).natDegree +
            (simplexCombPolytope (σ.card - 2)).gammaPoly.natDegree :=
      Polynomial.natDegree_mul_le
    have hmul2 :
        (Polynomial.X * (P.face σ).gammaPoly).natDegree ≤ 1 + (P.face σ).gammaPoly.natDegree :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_X_le _)
    omega
  · rw [dim_shaveFace, gammaExpand_add, hP.gammaExpand_gammaPoly, hP.hPoly_shaveFace hσ hcardσ]
    congr 1
    rw [mul_assoc, gammaExpand_X_mul hn,
      show P.dim - 2 = (P.dim - σ.card) + (σ.card - 2) by omega,
      gammaExpand_mul hdegG hdegΔ]
    have hG_exp : gammaExpand (P.dim - σ.card) (P.face σ).gammaPoly = (P.face σ).hPoly := by
      simpa [dim_face] using hG.gammaExpand_gammaPoly
    have hΔ_exp :
        gammaExpand (σ.card - 2) (simplexCombPolytope (σ.card - 2)).gammaPoly =
          (simplexCombPolytope (σ.card - 2)).hPoly := by
      simpa [dim_simplexCombPolytope] using hΔ.gammaExpand_gammaPoly
    rw [hG_exp, hΔ_exp, mul_assoc]

end ShaveFacePolynomials

/-! ### 3. Codimension-`2` shaving formulas and coefficientwise monotonicity -/

section CodimTwoShaveGamma

open Polynomial

variable {F : Type*} [DecidableEq F]

/-- Codimension-`2` `h`-polynomial shaving formula: when `σ ∈ P.nerve` has `σ.card = 2`,
`h(Shave(P, σ))(t) = h(P)(t) + t · h(P.face σ)(t)`. -/
theorem hPoly_shaveFace_of_card_eq_two {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) {σ : Finset F} (hσ : σ ∈ P.nerve)
    (hcardσ : σ.card = 2) :
    (P.shaveFace σ).hPoly = P.hPoly + Polynomial.X * (P.face σ).hPoly := by
  rw [hPoly_shaveFace hP hcard hσ hcardσ.ge, hcardσ, Nat.sub_self, hPoly_simplexCombPolytope_zero,
    mul_one]

/-- Codimension-`2` `h`-polynomial shaving formula for simple combinatorial polytopes:
`h(Shave(P, σ))(t) = h(P)(t) + t · h(P.face σ)(t)`. -/
theorem IsSimpleCombPolytope.hPoly_shaveFace_of_card_eq_two {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : σ.card = 2) :
    (P.shaveFace σ).hPoly = P.hPoly + Polynomial.X * (P.face σ).hPoly :=
  CombPolytope.hPoly_shaveFace_of_card_eq_two hP.isDownwardClosed
    (fun _ h ↦ hP.card_le_dim h) hσ hcardσ

/-- Codimension-`2` bivariate `H`-polynomial shaving formula:
`H(Shave(P, σ))(α, t) = H(P)(α, t) + α t · H(P.face σ)(α, t)`. -/
theorem biHPoly_shaveFace_of_card_eq_two {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) {σ : Finset F} (hσ : σ ∈ P.nerve)
    (hcardσ : σ.card = 2) :
    (P.shaveFace σ).biHPoly =
      P.biHPoly + MvPolynomial.X 0 * MvPolynomial.X 1 * (P.face σ).biHPoly := by
  rw [biHPoly_shaveFace hP hcard hσ hcardσ.ge, hcardσ, Nat.sub_self,
    biHPoly_simplexCombPolytope_zero, mul_one]

/-- Codimension-`2` bivariate `H`-polynomial shaving formula for simple combinatorial polytopes:
`H(Shave(P, σ))(α, t) = H(P)(α, t) + α t · H(P.face σ)(α, t)`. -/
theorem IsSimpleCombPolytope.biHPoly_shaveFace_of_card_eq_two {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : σ.card = 2) :
    (P.shaveFace σ).biHPoly =
      P.biHPoly + MvPolynomial.X 0 * MvPolynomial.X 1 * (P.face σ).biHPoly :=
  CombPolytope.biHPoly_shaveFace_of_card_eq_two hP.isDownwardClosed
    (fun _ h ↦ hP.card_le_dim h) hσ hcardσ

/-- Ring evaluation of the codimension-`2` bivariate `H`-polynomial shaving formula over any
commutative ring: `H(Shave(P, σ))(a, t) = H(P)(a, t) + a t · H(P.face σ)(a, t)`. -/
theorem evalBiHPoly_shaveFace_of_card_eq_two {R : Type*} [CommRing R] {P : CombPolytope F}
    (hP : P.IsDownwardClosed) (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) {σ : Finset F}
    (hσ : σ ∈ P.nerve) (hcardσ : σ.card = 2) (a t : R) :
    (P.shaveFace σ).evalBiHPoly a t = P.evalBiHPoly a t + a * t * (P.face σ).evalBiHPoly a t := by
  rw [evalBiHPoly_shaveFace hP hcard hσ hcardσ.ge, hcardσ, Nat.sub_self,
    evalBiHPoly_simplexCombPolytope_zero, mul_one]

/-- Ring evaluation of the codimension-`2` bivariate `H`-polynomial shaving formula for simple
combinatorial polytopes over any commutative ring. -/
theorem IsSimpleCombPolytope.evalBiHPoly_shaveFace_of_card_eq_two {R : Type*} [CommRing R]
    {P : CombPolytope F} (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve)
    (hcardσ : σ.card = 2) (a t : R) :
    (P.shaveFace σ).evalBiHPoly a t = P.evalBiHPoly a t + a * t * (P.face σ).evalBiHPoly a t :=
  CombPolytope.evalBiHPoly_shaveFace_of_card_eq_two hP.isDownwardClosed
    (fun _ h ↦ hP.card_le_dim h) hσ hcardσ a t

/-- Codimension-`2` `γ`-polynomial shaving formula: when `σ ∈ P.nerve` has `σ.card = 2`,
`γ(Shave(P, σ))(τ) = γ(P)(τ) + τ · γ(P.face σ)(τ)`. -/
theorem IsSimpleCombPolytope.gammaPoly_shaveFace_of_card_eq_two {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : σ.card = 2) :
    (P.shaveFace σ).gammaPoly = P.gammaPoly + Polynomial.X * (P.face σ).gammaPoly := by
  rw [hP.gammaPoly_shaveFace hσ hcardσ.ge, hcardσ, Nat.sub_self,
    gammaPoly_simplexCombPolytope_zero, mul_one]

/-- Under codimension-`2` shaving of a simple combinatorial polytope, the zeroth `γ`-number is
unchanged: `γ_0(Shave(P, σ)) = γ_0(P)`. -/
theorem IsSimpleCombPolytope.gammaVector_shaveFace_zero_of_card_eq_two {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : σ.card = 2) :
    (P.shaveFace σ).gammaVector 0 = P.gammaVector 0 := by
  rw [← coeff_gammaPoly, ← coeff_gammaPoly, hP.gammaPoly_shaveFace_of_card_eq_two hσ hcardσ,
    Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero]

/-- Under codimension-`2` shaving of a simple combinatorial polytope, the `(i + 1)`-st `γ`-number
shifts by `γ_i(P.face σ)`: `γ_{i + 1}(Shave(P, σ)) = γ_{i + 1}(P) + γ_i(P.face σ)`. -/
theorem IsSimpleCombPolytope.gammaVector_shaveFace_succ_of_card_eq_two {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : σ.card = 2)
    (i : ℕ) :
    (P.shaveFace σ).gammaVector (i + 1) = P.gammaVector (i + 1) + (P.face σ).gammaVector i := by
  rw [← coeff_gammaPoly, ← coeff_gammaPoly, ← coeff_gammaPoly,
    hP.gammaPoly_shaveFace_of_card_eq_two hσ hcardσ, Polynomial.coeff_add, Polynomial.coeff_X_mul]

/-- Unified entrywise `γ`-vector formula under codimension-`2` shaving of a simple combinatorial
polytope. -/
theorem IsSimpleCombPolytope.gammaVector_shaveFace_of_card_eq_two {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : σ.card = 2)
    (i : ℕ) :
    (P.shaveFace σ).gammaVector i =
      match i with
      | 0 => P.gammaVector 0
      | k + 1 => P.gammaVector (k + 1) + (P.face σ).gammaVector k := by
  cases i with
  | zero => exact hP.gammaVector_shaveFace_zero_of_card_eq_two hσ hcardσ
  | succ k => exact hP.gammaVector_shaveFace_succ_of_card_eq_two hσ hcardσ k

/-- Monotonicity under a single codimension-`2` shaving: if every `γ`-number of the shaved face
`P.face σ` is nonnegative, then `γ_i(P) ≤ γ_i(Shave(P, σ))` for all `i : ℕ`. -/
theorem IsSimpleCombPolytope.gammaVector_le_shaveFace_of_card_eq_two {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : σ.card = 2)
    (hG : ∀ j, 0 ≤ (P.face σ).gammaVector j) (i : ℕ) :
    P.gammaVector i ≤ (P.shaveFace σ).gammaVector i := by
  cases i with
  | zero => rw [hP.gammaVector_shaveFace_zero_of_card_eq_two hσ hcardσ]
  | succ k =>
    rw [hP.gammaVector_shaveFace_succ_of_card_eq_two hσ hcardσ k]
    linarith [hG k]

/-- Closure of `GalConjectureFor` under a single codimension-`2` shaving whenever both `P` and
the shaved face `P.face σ` satisfy `GalConjectureFor`. -/
theorem IsSimpleCombPolytope.galConjectureFor_shaveFace_of_card_eq_two {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcardσ : σ.card = 2)
    (hPgal : P.GalConjectureFor) (hGgal : (P.face σ).GalConjectureFor) :
    (P.shaveFace σ).GalConjectureFor :=
  galConjectureFor_iff.mpr fun i ↦
    (galConjectureFor_iff.mp hPgal i).trans
      (hP.gammaVector_le_shaveFace_of_card_eq_two hσ hcardσ (galConjectureFor_iff.mp hGgal) i)

end CodimTwoShaveGamma

/-! ### 4. `γ`-nonnegativity and monotonicity on the cube-shaving class `𝒫^cube` -/

section CubeShavingClassGamma

universe u

private theorem isRawCubeShaving_gammaVector_nonneg {F : Type} [DecidableEq F] {P : CombPolytope F}
    (hraw : IsRawCubeShaving P)
    (hlow : ∀ {F' : Type} [DecidableEq F'] {G : CombPolytope F'},
      G.InCubeShavingClass → G.dim < P.dim → ∀ i : ℕ, 0 ≤ G.gammaVector i)
    (i : ℕ) :
    0 ≤ P.gammaVector i := by
  induction hraw generalizing i with
  | cube n =>
    rw [gammaVector_cubeCombPolytope]; split_ifs <;> decide
  | @shaveFace F _ P₀ σ hP₀ hσ hcardσ ih =>
    have hsimple₀ := hP₀.isSimpleCombPolytope
    have hσdim : σ.card ≤ P₀.dim := hsimple₀.card_le_dim hσ
    have hlow₀ : ∀ {F' : Type} [DecidableEq F'] {G : CombPolytope F'},
        G.InCubeShavingClass → G.dim < P₀.dim → ∀ j : ℕ, 0 ≤ G.gammaVector j :=
      fun hG hlt ↦ hlow hG (by rw [dim_shaveFace]; exact hlt)
    cases i with
    | zero =>
      rw [hsimple₀.gammaVector_shaveFace_zero_of_card_eq_two hσ hcardσ]
      exact ih hlow₀ 0
    | succ k =>
      rw [hsimple₀.gammaVector_shaveFace_succ_of_card_eq_two hσ hcardσ k]
      have h1 : 0 ≤ P₀.gammaVector (k + 1) := ih hlow₀ (k + 1)
      have hG_lt : (P₀.face σ).dim < (P₀.shaveFace σ).dim := by
        rw [dim_face, dim_shaveFace]; omega
      have h2 : 0 ≤ (P₀.face σ).gammaVector k := hlow (hP₀.inCubeShavingClass.face hσ) hG_lt k
      omega

private theorem inCubeShavingClass_gammaVector_nonneg_of_dim_eq (n : ℕ) :
    ∀ {F : Type} {P : CombPolytope F},
      P.InCubeShavingClass → P.dim = n → ∀ i : ℕ, 0 ≤ P.gammaVector i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F P hP hdim i
    obtain ⟨_, _, P₀, hraw, he⟩ := inCubeShavingClass_iff.mp hP
    rw [← he.gammaVector_eq i]
    have hdim₀ : P₀.dim = n := he.dim_eq.trans hdim
    refine isRawCubeShaving_gammaVector_nonneg hraw (fun {F'} _ {G} hG hlt k ↦ ?_) i
    rw [hdim₀] at hlt
    exact ih G.dim hlt hG rfl k

/-- Every polytope in the cube-shaving class `\mathcal{P}^{cube}` has a nonnegative `γ`-vector:
`0 ≤ γ_i(P)` for all `i : ℕ`. -/
theorem InCubeShavingClass.gammaVector_nonneg {F : Type*} {P : CombPolytope F}
    (hP : P.InCubeShavingClass) (i : ℕ) :
    0 ≤ P.gammaVector i := by
  obtain ⟨_, _, P₀, hraw, he⟩ := inCubeShavingClass_iff.mp hP
  rw [← he.gammaVector_eq i]
  exact inCubeShavingClass_gammaVector_nonneg_of_dim_eq P₀.dim hraw.inCubeShavingClass rfl i

/-- Every coefficient of the `γ`-polynomial of a polytope in `\mathcal{P}^{cube}` is nonnegative. -/
theorem InCubeShavingClass.coeff_gammaPoly_nonneg {F : Type*} {P : CombPolytope F}
    (hP : P.InCubeShavingClass) (i : ℕ) :
    0 ≤ P.gammaPoly.coeff i := by
  rw [coeff_gammaPoly]
  exact hP.gammaVector_nonneg i

/-- Every polytope in `\mathcal{P}^{cube}` satisfies Gal's nonnegativity property
`GalConjectureFor`. -/
theorem InCubeShavingClass.galConjectureFor {F : Type*} {P : CombPolytope F}
    (hP : P.InCubeShavingClass) :
    P.GalConjectureFor :=
  galConjectureFor_iff.mpr hP.gammaVector_nonneg

/-- Every polytope in `\mathcal{P}^{cube}` has a nonnegative `h`-vector. -/
theorem InCubeShavingClass.hVector_nonneg {F : Type*} {P : CombPolytope F}
    (hP : P.InCubeShavingClass) (k : ℕ) :
    0 ≤ P.hVector k := by
  classical
  exact hP.galConjectureFor.hVector_nonneg hP.isSimpleCombPolytope k

/-- Every even-dimensional polytope in `\mathcal{P}^{cube}` satisfies the Charney–Davis
inequality `0 ≤ (-1)^m h(P)(-1)`. -/
theorem InCubeShavingClass.charneyDavis_nonneg {F : Type*} {P : CombPolytope F}
    (hP : P.InCubeShavingClass) {m : ℕ} (hm : P.dim = 2 * m) :
    0 ≤ (-1 : ℤ) ^ m * P.hPoly.eval (-1) := by
  classical
  exact hP.galConjectureFor.charneyDavis_nonneg hP.isSimpleCombPolytope hm

/-- Iterated codimension-`2` shavings preserve membership in `\mathcal{P}^{cube}`. -/
theorem IsObtainedByCodimTwoShavings.inCubeShavingClass {F₁ F₂ : Type}
    {P : CombPolytope F₁} {Q : CombPolytope F₂}
    (h : IsObtainedByCodimTwoShavings P Q) (hP : P.InCubeShavingClass) :
    Q.InCubeShavingClass := by
  induction h with
  | of_equiv he => exact he.inCubeShavingClass hP
  | shaveFace _ hσ hcardσ ih => exact (ih hP).shaveFace hσ hcardσ
  | trans_equiv _ he ih => exact he.inCubeShavingClass (ih hP)

/-- Coefficientwise `γ`-vector monotonicity along any codimension-`2` shaving chain starting in
`\mathcal{P}^{cube}`: if `P ∈ \mathcal{P}^{cube}` and `Q` is obtained from `P` by codimension-`2`
shavings, then `γ_i(P) ≤ γ_i(Q)` for every `i : ℕ`. -/
theorem IsObtainedByCodimTwoShavings.gammaVector_le {F₁ F₂ : Type}
    {P : CombPolytope F₁} {Q : CombPolytope F₂}
    (h : IsObtainedByCodimTwoShavings P Q) (hP : P.InCubeShavingClass) (i : ℕ) :
    P.gammaVector i ≤ Q.gammaVector i := by
  induction h with
  | of_equiv he => rw [he.gammaVector_eq]
  | shaveFace hprev hσ hcardσ ih =>
    have hmid := hprev.inCubeShavingClass hP
    exact (ih hP).trans
      (hmid.isSimpleCombPolytope.gammaVector_le_shaveFace_of_card_eq_two hσ hcardσ
        (hmid.face hσ).gammaVector_nonneg i)
  | trans_equiv _ he ih => rw [← he.gammaVector_eq]; exact ih hP

/-- Raw codimension-`2` shavings preserve membership in `\mathcal{P}^{cube}` across arbitrary
universes. -/
theorem IsRawCodimTwoShaving.inCubeShavingClass {F₀ F : Type u} [DecidableEq F₀] [DecidableEq F]
    {P₀ : CombPolytope F₀} {P : CombPolytope F}
    (h : IsRawCodimTwoShaving P₀ P) (hP₀ : P₀.InCubeShavingClass) :
    P.InCubeShavingClass := by
  induction h with
  | base => exact hP₀
  | shaveFace _ hσ hcardσ ih => exact ih.shaveFace hσ hcardσ

/-- Coefficientwise `γ`-vector monotonicity along any raw codimension-`2` shaving chain starting in
`\mathcal{P}^{cube}` (universe-polymorphic). -/
theorem IsRawCodimTwoShaving.gammaVector_le {F₀ F : Type u} [DecidableEq F₀] [DecidableEq F]
    {P₀ : CombPolytope F₀} {P : CombPolytope F}
    (h : IsRawCodimTwoShaving P₀ P) (hP₀ : P₀.InCubeShavingClass) (i : ℕ) :
    P₀.gammaVector i ≤ P.gammaVector i := by
  induction h with
  | base => exact le_rfl
  | shaveFace hprev hσ hcardσ ih =>
    have hmid := hprev.inCubeShavingClass hP₀
    exact ih.trans
      (hmid.isSimpleCombPolytope.gammaVector_le_shaveFace_of_card_eq_two hσ hcardσ
        (hmid.face hσ).gammaVector_nonneg i)

/-- Coefficientwise `γ`-vector monotonicity for explicit list-driven codimension-`2` shavings
starting in `\mathcal{P}^{cube}`. -/
theorem IsCodimTwoShaveList.gammaVector_le {F : Type u} [DecidableEq F] {P : CombPolytope F}
    {L : List (Finset F)} (h : IsCodimTwoShaveList P L) (hP : P.InCubeShavingClass) (i : ℕ) :
    P.gammaVector i ≤ (shaveFaceList P L).gammaVector i :=
  h.isRawCodimTwoShaving.gammaVector_le hP i

/-- Conditional monotonicity under Gal's conjecture: assuming `GalConjecture`, if `P` is a flag
simple combinatorial polytope and `Q` is obtained from `P` by codimension-`2` shavings, then
`γ_i(P) ≤ γ_i(Q)` for every `i : ℕ`. -/
theorem GalConjecture.gammaVector_le_of_isObtainedByCodimTwoShavings {F₁ F₂ : Type}
    [DecidableEq F₁] {P : CombPolytope F₁} {Q : CombPolytope F₂}
    (hGal : GalConjecture) (hPs : P.IsSimpleCombPolytope) (hPf : P.IsFlagPolytope)
    (h : IsObtainedByCodimTwoShavings P Q) (i : ℕ) :
    P.gammaVector i ≤ Q.gammaVector i := by
  induction h with
  | of_equiv he => rw [he.gammaVector_eq]
  | shaveFace hprev hσ hcardσ ih =>
    have hQs := hprev.isSimpleCombPolytope hPs
    have hQf := hprev.isFlagPolytope hPs hPf
    have hGnn : ∀ j, 0 ≤ (_ : CombPolytope _).gammaVector j :=
      hGal.gammaVector_nonneg (hQs.face hσ) (hQf.face hQs.isDownwardClosed hσ)
    exact (ih hPs hPf).trans (hQs.gammaVector_le_shaveFace_of_card_eq_two hσ hcardσ hGnn i)
  | trans_equiv _ he ih => rw [← he.gammaVector_eq]; exact ih hPs hPf

end CubeShavingClassGamma

/-! ### 5. Concrete positive and sharp counterexample witnesses -/

section Witnesses

open Polynomial

/-- Every simple combinatorial polytope of dimension at most `1` has `γ`-polynomial equal to `1`. -/
theorem IsSimpleCombPolytope.gammaPoly_eq_one_of_dim_le_one {F : Type*} [DecidableEq F]
    {P : CombPolytope F} (hP : P.IsSimpleCombPolytope) (hd : P.dim ≤ 1) :
    P.gammaPoly = 1 := by
  ext i
  cases i with
  | zero => rw [coeff_gammaPoly, (AddMonoidAlgebra.coeff_one_zero (M := ℕ)), hP.gammaVector_zero]
  | succ k =>
    rw [coeff_gammaPoly, Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero k),
      gammaVector_eq_zero_of_gt P (by omega)]

/-- Concrete witness: shaving an edge of the standard `3`-cube `I³` yields `γ(Q)(τ) = 1 + τ`. -/
theorem gammaPoly_shaveFace_cubeCombPolytope_three_edge :
    ((cubeCombPolytope 3).shaveFace ({(0, 0), (1, 0)} : Finset (Fin 3 × Fin 2))).gammaPoly =
      1 + Polynomial.X := by
  let σ : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 0)}
  have hσ : σ ∈ (cubeCombPolytope 3).nerve := mem_nerve_cubeCombPolytope_iff.mpr (by decide)
  have hcard : σ.card = 2 := by decide
  have hP := isSimpleCombPolytope_cubeCombPolytope 3
  have hG1 : ((cubeCombPolytope 3).face σ).gammaPoly = 1 :=
    (hP.face hσ).gammaPoly_eq_one_of_dim_le_one (by rw [dim_face, dim_cubeCombPolytope, hcard])
  rw [hP.gammaPoly_shaveFace_of_card_eq_two hσ hcard, gammaPoly_cubeCombPolytope, hG1, mul_one]

/-- Positive witness: shaving an edge of `I³` yields a polytope whose in-range `γ`-vector entries
are strictly positive (`γ_0 = 1 > 0`, `γ_1 = 1 > 0`). -/
theorem gammaVector_shaveFace_cubeCombPolytope_three_edge_pos (i : ℕ)
    (hi : i ≤ ((cubeCombPolytope 3).shaveFace
      ({(0, 0), (1, 0)} : Finset (Fin 3 × Fin 2))).dim / 2) :
    0 < ((cubeCombPolytope 3).shaveFace
      ({(0, 0), (1, 0)} : Finset (Fin 3 × Fin 2))).gammaVector i := by
  rw [dim_shaveFace, dim_cubeCombPolytope] at hi
  rw [← coeff_gammaPoly, gammaPoly_shaveFace_cubeCombPolytope_three_edge]
  match i with
  | 0 => simp
  | 1 => simp [Polynomial.coeff_one]
  | k + 2 => omega

/-- Strict monotonicity witness: shaving an edge of `I³` strictly increases `γ_1` from `0` to `1`.
-/
theorem gammaVector_cubeCombPolytope_three_lt_shaveFace_edge :
    (cubeCombPolytope 3).gammaVector 1 <
      ((cubeCombPolytope 3).shaveFace
        ({(0, 0), (1, 0)} : Finset (Fin 3 × Fin 2))).gammaVector 1 := by
  rw [gammaVector_cubeCombPolytope, ← coeff_gammaPoly,
    gammaPoly_shaveFace_cubeCombPolytope_three_edge]
  simp [Polynomial.coeff_one]

/-- Sharp higher-codimension witness: shaving a vertex (codimension `4`) of the standard `4`-cube
`I⁴` yields `γ(Q)(τ) = 1 + τ - τ²`. -/
theorem gammaPoly_shaveFace_cubeCombPolytope_four_vertex :
    ((cubeCombPolytope 4).shaveFace
      ({(0, 0), (1, 0), (2, 0), (3, 0)} : Finset (Fin 4 × Fin 2))).gammaPoly =
      1 + Polynomial.X - Polynomial.X ^ 2 := by
  let σ : Finset (Fin 4 × Fin 2) := {(0, 0), (1, 0), (2, 0), (3, 0)}
  have hσ : σ ∈ (cubeCombPolytope 4).nerve := mem_nerve_cubeCombPolytope_iff.mpr (by decide)
  have hcard : σ.card = 4 := by decide
  have hP := isSimpleCombPolytope_cubeCombPolytope 4
  have hG1 : ((cubeCombPolytope 4).face σ).gammaPoly = 1 :=
    (hP.face hσ).gammaPoly_eq_one_of_dim_le_one
      (by rw [dim_face, dim_cubeCombPolytope, hcard]; decide)
  rw [hP.gammaPoly_shaveFace hσ (by omega), gammaPoly_cubeCombPolytope, hG1, hcard, mul_one,
    show 4 - 2 = 2 by rfl, gammaPoly_simplexCombPolytope_two]
  ring

/-- Sharpness of the codimension-`2` hypothesis: shaving a vertex of the flag `4`-cube `I⁴`
produces a simple `4`-polytope violating `GalConjectureFor` (`γ_2 = -1 < 0`). -/
theorem not_galConjectureFor_shaveFace_cubeCombPolytope_four_vertex :
    ¬ ((cubeCombPolytope 4).shaveFace
      ({(0, 0), (1, 0), (2, 0), (3, 0)} : Finset (Fin 4 × Fin 2))).GalConjectureFor := by
  intro hgal
  have h2 := galConjectureFor_iff.mp hgal 2
  rw [← coeff_gammaPoly, gammaPoly_shaveFace_cubeCombPolytope_four_vertex] at h2
  simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h2

end Witnesses

end CombPolytope
