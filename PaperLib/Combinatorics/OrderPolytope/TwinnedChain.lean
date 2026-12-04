module

public import PaperLib.Combinatorics.ExtremalGraphTheory.MoonMoser
public import PaperLib.Combinatorics.OrderPolytope.ChainPolytope
public import PaperLib.Geometry.Convex.Polytope.DirectSum
public import PaperLib.Order.Extension.LinearExtensionShuffle
public import TauCeti.Analysis.Convex.L1Ball

/-!
# Twinned Chain Polytopes, Direct Sums, and Twinned Maximal Chains

This module develops Tsuchiya's **twinned chain polytope**
$\Gamma(P, Q) = \mathrm{conv}(\mathcal{C}(P) \cup (-\mathcal{C}(Q)))$ for finite posets $P$ and $Q$
paired by a bijection $e : P \simeq Q$, together with direct-sum commutation, origin-interiority,
and the combinatorics of twinned ordinal sums $\Delta_W(P, Q) = P_W \oplus Q_{\overline{W}}$:

1. **Twinned polytopes and direct-sum commutation** (`Convex.twinnedPolytope`,
   `Convex.twinnedPolytope_directSum`, `Convex.piDirectSum_twinnedPolytope`,
   `AlgebraicGeometry.euclideanDirectSum_twinnedPolytope`,
   `AlgebraicGeometry.batyrevPolar_twinnedPolytope`): abstract, coordinate, and Euclidean
   commutation of $\Gamma(A, B)$ with orthogonal direct sums.
2. **Ordinal-sum chain polytopes and twinned chain polytopes** (`Order.sumLexSplitEquiv`,
   `Order.image_sumLexSplitEquiv_chainPolytope`, `Order.twinnedChainPolytope`,
   `Order.euclideanTwinnedChainPolytope`, `Order.l1Ball_subset_twinnedChainPolytope`):
   identification of $\mathcal{C}(P_1 \oplus P_2)$ with $\mathcal{C}(P_1) \oplus \mathcal{C}(P_2)$,
   $\ell^1$-ball containment, and origin-interiority.
3. **Twinned ordinal sums and partition-free maximality** (`Order.twinnedDelta`,
   `Order.twinnedMaxChains`, `Order.mem_twinnedMaxChains_iff`,
   `Order.card_twinnedMaxChains_congr_comparabilityGraph`, `Order.card_twinnedMaxChains_sumLex`):
   the finset $\bigcup_{W \subseteq P} \mathcal{M}(\Delta_W(P, Q))$, its partition-free
   characterization, comparability-graph invariance, and ordinal-sum multiplicativity.

## Main declarations

- `Convex.twinnedPolytope`, `Convex.twinnedPolytope_def`, `Convex.convex_twinnedPolytope`,
  `Convex.isPolytope_twinnedPolytope`, `Convex.twinnedPolytope_directSum`,
  `Convex.piDirectSum_twinnedPolytope`, `AlgebraicGeometry.euclideanDirectSum_twinnedPolytope`,
  `AlgebraicGeometry.batyrevPolar_twinnedPolytope`,
  `AlgebraicGeometry.isLatticePolytope_twinnedPolytope`.
- `Order.sumLexSplitEquiv`, `Order.image_sumLexSplitEquiv_chainPolytope`,
  `Order.twinnedChainPolytope`, `Order.twinnedChainPolytope_def`,
  `Order.euclideanTwinnedChainPolytope`, `Order.euclideanTwinnedChainPolytope_def`,
  `Order.piToEuclideanEquiv`, `Order.sumLexPairingEquiv`,
  `Order.image_sumLexSplitEquiv_twinnedChainPolytope`,
  `Order.euclideanTwinnedChainPolytope_sumLex`, `Order.l1Ball_subset_twinnedChainPolytope`,
  `Order.zero_mem_interior_twinnedChainPolytope`,
  `Order.zero_mem_interior_euclideanTwinnedChainPolytope`.
- `Order.twinnedDelta`, `Order.twinnedDeltaEmb`, `Order.twinnedLeft`, `Order.twinnedRight`,
  `Order.twinnedMaxChains`, `Order.mem_twinnedMaxChains_iff`,
  `Order.card_twinnedMaxChains_congr_comparabilityGraph`,
  `Order.card_twinnedMaxChains_sumLex`.
-/

@[expose] public section

open Set Finset Filter Topology
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Twinned polytopes, direct-sum commutation, and polarity -/

namespace Convex

section TwinnedBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **twinned polytope** `Γ(A, B) := convexHull ℝ (A ∪ -B)` of two subsets `A, B ⊆ E`. -/
noncomputable def twinnedPolytope (A B : Set E) : Set E := convexHull ℝ (A ∪ -B)

/-- Definitional unfolding of `Convex.twinnedPolytope`. -/
theorem twinnedPolytope_def (A B : Set E) : twinnedPolytope A B = convexHull ℝ (A ∪ -B) := rfl

/-- `Convex.twinnedPolytope A B` is convex over `ℝ`. -/
theorem convex_twinnedPolytope (A B : Set E) : Convex ℝ (twinnedPolytope A B) :=
  convex_convexHull ℝ _

/-- The left summand `A` is contained in `Convex.twinnedPolytope A B`. -/
theorem subset_twinnedPolytope_left (A B : Set E) : A ⊆ twinnedPolytope A B :=
  Set.Subset.trans Set.subset_union_left (subset_convexHull ℝ _)

/-- The negation `-B` of the right summand is contained in `Convex.twinnedPolytope A B`. -/
theorem neg_subset_twinnedPolytope_right (A B : Set E) : -B ⊆ twinnedPolytope A B :=
  Set.Subset.trans Set.subset_union_right (subset_convexHull ℝ _)

/-- Linear maps commute with `Convex.twinnedPolytope`. -/
theorem image_linearMap_twinnedPolytope {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (A B : Set E) :
    L '' twinnedPolytope A B = twinnedPolytope (L '' A) (L '' B) := by
  have hneg : L '' (-B) = -(L '' B) := by
    ext y; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨-x, hx, by simp [hxy]⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨-x, by simpa using hx, by simp [hxy]⟩⟩
  rw [twinnedPolytope_def, twinnedPolytope_def, L.image_convexHull, Set.image_union, hneg]

/-- Linear equivalences commute with `Convex.twinnedPolytope`. -/
theorem image_linearEquiv_twinnedPolytope {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : E ≃ₗ[ℝ] F) (A B : Set E) :
    L '' twinnedPolytope A B = twinnedPolytope (L '' A) (L '' B) :=
  image_linearMap_twinnedPolytope L.toLinearMap A B

/-- The twinned polytope of two convex polytopes is a convex polytope. -/
theorem isPolytope_twinnedPolytope {A B : Set E} (hA : IsPolytope A) (hB : IsPolytope B) :
    IsPolytope (twinnedPolytope A B) := by
  classical
  obtain ⟨S, rfl⟩ := hA; obtain ⟨T, rfl⟩ := hB
  refine ⟨S ∪ T.image (-·), ?_⟩
  rw [twinnedPolytope_def, Finset.coe_union, Finset.coe_image]
  let negL : E →ₗ[ℝ] E := -LinearMap.id
  have himg : ∀ U : Set E, negL '' U = -U := fun U ↦ by
    ext x
    simp only [negL, Set.mem_image, LinearMap.neg_apply, LinearMap.id_apply, Set.mem_neg]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
  have hneg : -(convexHull ℝ (T : Set E)) = convexHull ℝ (-(T : Set E)) := by
    rw [← himg, negL.image_convexHull, himg]
  refine Set.Subset.antisymm
    (convexHull_min (Set.union_subset
      (fun x hx ↦ subset_convexHull ℝ _ (Or.inl (subset_convexHull ℝ _ hx)))
      (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ subset_convexHull ℝ _ (Or.inr
        (Set.mem_neg.mpr (subset_convexHull ℝ _ (by simpa using hx))))))
      (convex_convexHull ℝ _))
    (convexHull_min (Set.union_subset (convexHull_mono Set.subset_union_left) ?_)
      (convex_convexHull ℝ _))
  rw [hneg]
  exact convexHull_mono fun x hx ↦ Or.inr ⟨-x, Set.mem_neg.mp hx, neg_neg x⟩

end TwinnedBasic

section TwinnedDirectSum

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- **Direct-sum commutation for `Convex.twinnedPolytope`**:
`twinnedPolytope (directSum A₁ A₂) (directSum B₁ B₂) =
directSum (twinnedPolytope A₁ B₁) (twinnedPolytope A₂ B₂)`. -/
theorem twinnedPolytope_directSum (A₁ B₁ : Set E₁) (A₂ B₂ : Set E₂) :
    twinnedPolytope (directSum A₁ A₂) (directSum B₁ B₂) =
      directSum (twinnedPolytope A₁ B₁) (twinnedPolytope A₂ B₂) := by
  let negL := (-LinearMap.id : WithLp 2 (E₁ × E₂) →ₗ[ℝ] WithLp 2 (E₁ × E₂))
  have himg : ∀ S : Set (WithLp 2 (E₁ × E₂)), negL '' S = -S := fun S ↦ by
    ext x
    simp only [negL, Set.mem_image, LinearMap.neg_apply, LinearMap.id_apply, Set.mem_neg]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
  have h1 : -((inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)) '' B₁) = inlL2 '' (-B₁) := by
    ext z; simp only [Set.mem_neg, Set.mem_image]
    constructor
    · rintro ⟨x, hx, h⟩; refine ⟨-x, by simpa using hx, ?_⟩
      apply WithLp.ofLp_injective 2
      have h' := congrArg (fun w : WithLp 2 (E₁ × E₂) ↦ (-w).ofLp) h
      simpa [WithLp.ofLp_neg] using h'
    · rintro ⟨x, hx, h⟩; refine ⟨-x, hx, ?_⟩
      apply WithLp.ofLp_injective 2
      have h' := congrArg (fun w : WithLp 2 (E₁ × E₂) ↦ (-w).ofLp) h
      simpa [WithLp.ofLp_neg] using h'
  have h2 : -((inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)) '' B₂) = inrL2 '' (-B₂) := by
    ext z; simp only [Set.mem_neg, Set.mem_image]
    constructor
    · rintro ⟨x, hx, h⟩; refine ⟨-x, by simpa using hx, ?_⟩
      apply WithLp.ofLp_injective 2
      have h' := congrArg (fun w : WithLp 2 (E₁ × E₂) ↦ (-w).ofLp) h
      simpa [WithLp.ofLp_neg] using h'
    · rintro ⟨x, hx, h⟩; refine ⟨-x, hx, ?_⟩
      apply WithLp.ofLp_injective 2
      have h' := congrArg (fun w : WithLp 2 (E₁ × E₂) ↦ (-w).ofLp) h
      simpa [WithLp.ofLp_neg] using h'
  have hneg : -(directSum B₁ B₂) =
      convexHull ℝ ((inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)) '' (-B₁) ∪
        (inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)) '' (-B₂)) := by
    rw [← himg, directSum_def, negL.image_convexHull, Set.image_union, himg, himg, h1, h2]
  refine Set.Subset.antisymm (convexHull_min (Set.union_subset ?_ ?_) (convex_directSum _ _))
    (convexHull_min (Set.union_subset ?_ ?_) (convex_twinnedPolytope _ _))
  · exact convexHull_mono (Set.union_subset
      (Set.Subset.trans (Set.image_mono (f := (inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)))
        (subset_twinnedPolytope_left A₁ B₁)) Set.subset_union_left)
      (Set.Subset.trans (Set.image_mono (f := (inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)))
        (subset_twinnedPolytope_left A₂ B₂)) Set.subset_union_right))
  · rw [hneg]
    exact convexHull_mono (Set.union_subset
      (Set.Subset.trans (Set.image_mono (f := (inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)))
        (neg_subset_twinnedPolytope_right A₁ B₁)) Set.subset_union_left)
      (Set.Subset.trans (Set.image_mono (f := (inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)))
        (neg_subset_twinnedPolytope_right A₂ B₂)) Set.subset_union_right))
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : (inlL2 x : WithLp 2 (E₁ × E₂)) ∈
        (inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap '' convexHull ℝ (A₁ ∪ -B₁) :=
      ⟨x, hx, rfl⟩
    rw [(inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap.image_convexHull, Set.image_union]
      at hx'
    refine convexHull_min (Set.union_subset ?_ ?_) (convex_twinnedPolytope _ _) hx'
    · exact fun z hz ↦ subset_twinnedPolytope_left _ _ (subset_convexHull ℝ _ (Or.inl hz))
    · rintro z ⟨y, hy, rfl⟩
      refine neg_subset_twinnedPolytope_right _ _ ?_
      rw [Set.mem_neg]
      refine subset_convexHull ℝ _ (Or.inl ⟨-y, Set.mem_neg.mp hy, ?_⟩)
      apply WithLp.ofLp_injective 2; simp
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : (inrL2 y : WithLp 2 (E₁ × E₂)) ∈
        (inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap '' convexHull ℝ (A₂ ∪ -B₂) :=
      ⟨y, hy, rfl⟩
    rw [(inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap.image_convexHull, Set.image_union]
      at hy'
    refine convexHull_min (Set.union_subset ?_ ?_) (convex_twinnedPolytope _ _) hy'
    · exact fun z hz ↦ subset_twinnedPolytope_left _ _ (subset_convexHull ℝ _ (Or.inr hz))
    · rintro z ⟨x, hx, rfl⟩
      refine neg_subset_twinnedPolytope_right _ _ ?_
      rw [Set.mem_neg]
      refine subset_convexHull ℝ _ (Or.inr ⟨-x, Set.mem_neg.mp hx, ?_⟩)
      apply WithLp.ofLp_injective 2; simp

/-- Direct-sum commutation in `Fin (m + n) → ℝ` via `Convex.piDirectSum`. -/
theorem piDirectSum_twinnedPolytope {m n : ℕ} (A₁ B₁ : Set (Fin m → ℝ)) (A₂ B₂ : Set (Fin n → ℝ)) :
    twinnedPolytope (piDirectSum A₁ A₂) (piDirectSum B₁ B₂) =
      piDirectSum (twinnedPolytope A₁ B₁) (twinnedPolytope A₂ B₂) := by
  rw [piDirectSum_def, piDirectSum_def, piDirectSum_def,
    ← image_linearEquiv_twinnedPolytope (withLpPiAppendLinearEquiv m n),
    twinnedPolytope_directSum]

end TwinnedDirectSum

end Convex

namespace AlgebraicGeometry

open Convex

/-- Euclidean direct-sum commutation for `Convex.twinnedPolytope`. -/
theorem euclideanDirectSum_twinnedPolytope {m n : ℕ}
    (A₁ B₁ : Set (EuclideanSpace ℝ (Fin m))) (A₂ B₂ : Set (EuclideanSpace ℝ (Fin n))) :
    twinnedPolytope (euclideanDirectSum A₁ A₂) (euclideanDirectSum B₁ B₂) =
      euclideanDirectSum (twinnedPolytope A₁ B₁) (twinnedPolytope A₂ B₂) := by
  rw [euclideanDirectSum_def, euclideanDirectSum_def, euclideanDirectSum_def]
  change twinnedPolytope ((euclideanAppendEquiv m n).toLinearEquiv '' directSum A₁ A₂)
      ((euclideanAppendEquiv m n).toLinearEquiv '' directSum B₁ B₂) =
    (euclideanAppendEquiv m n).toLinearEquiv ''
      directSum (twinnedPolytope A₁ B₁) (twinnedPolytope A₂ B₂)
  rw [← image_linearEquiv_twinnedPolytope (euclideanAppendEquiv m n).toLinearEquiv,
    twinnedPolytope_directSum]

/-- The Batyrev polar of `twinnedPolytope A B` equals
`batyrevPolar A ∩ InnerProductSpace.oneSidedPolar B`. -/
theorem batyrevPolar_twinnedPolytope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : Set E) :
    batyrevPolar (twinnedPolytope A B) = batyrevPolar A ∩ InnerProductSpace.oneSidedPolar B := by
  rw [twinnedPolytope_def, batyrevPolar_convexHull, batyrevPolar_union]
  congr 1
  ext y; simp only [mem_batyrevPolar_iff, Set.mem_neg, InnerProductSpace.mem_oneSidedPolar]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have h1 := h (-x) (by simpa using hx)
    rw [inner_neg_left] at h1; linarith
  · have h1 := h (-x) hx
    rw [inner_neg_left] at h1; linarith

/-- The twinned polytope of two integral lattice polytopes in `EuclideanSpace ℝ (Fin n)` is an
integral lattice polytope. -/
theorem isLatticePolytope_twinnedPolytope {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsLatticePolytope A) (hB : IsLatticePolytope B) :
    IsLatticePolytope (twinnedPolytope A B) := by
  classical
  obtain ⟨S, rfl⟩ := hA; obtain ⟨T, rfl⟩ := hB
  refine ⟨S ∪ T.image (-·), ?_⟩
  rw [twinnedPolytope_def, latticePolytope_def, latticePolytope_def, latticePolytope_def,
    Finset.coe_union, Finset.coe_image]
  let negL := (-LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have himg : ∀ U : Set (EuclideanSpace ℝ (Fin n)), negL '' U = -U := fun U ↦ by
    ext x
    simp only [negL, Set.mem_image, LinearMap.neg_apply, LinearMap.id_apply, Set.mem_neg]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
  have hneg : -(convexHull ℝ (intToEuclidean n '' (T : Set (Fin n → ℤ)))) =
      convexHull ℝ (intToEuclidean n '' ((-·) '' (T : Set (Fin n → ℤ)))) := by
    rw [← himg, negL.image_convexHull, himg]
    congr 1; ext y; simp only [Set.mem_neg, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, hzy⟩
      refine ⟨-z, ⟨z, hz, rfl⟩, ?_⟩
      rw [map_neg, hzy, neg_neg]
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzy⟩
      refine ⟨z, hz, ?_⟩
      rw [← hzy, map_neg, neg_neg]
  refine Set.Subset.antisymm
    (convexHull_min (Set.union_subset ?_ ?_) (convex_convexHull ℝ _))
    (convexHull_min ?_ (convex_convexHull ℝ _))
  · exact convexHull_mono (Set.image_mono (f := intToEuclidean n) Set.subset_union_left)
  · rw [hneg]
    exact convexHull_mono (Set.image_mono (f := intToEuclidean n) Set.subset_union_right)
  · rintro _ ⟨z, hz | ⟨w, hw, rfl⟩, rfl⟩
    · exact subset_convexHull ℝ _ (Or.inl (subset_convexHull ℝ _ ⟨z, hz, rfl⟩))
    · refine subset_convexHull ℝ _ (Or.inr (Set.mem_neg.mpr ?_))
      rw [map_neg, neg_neg]
      exact subset_convexHull ℝ _ ⟨w, hw, rfl⟩

end AlgebraicGeometry

/-! ### 2. Ordinal-sum chain polytopes and twinned chain polytopes -/

namespace Order

section SumLexChainPolytope

/-- Linear equivalence splitting `(P ⊕ₗ Q) → ℝ` into `WithLp 2 ((P → ℝ) × (Q → ℝ))`. -/
noncomputable def sumLexSplitEquiv (P Q : Type*) :
    ((P ⊕ₗ Q) → ℝ) ≃ₗ[ℝ] WithLp 2 ((P → ℝ) × (Q → ℝ)) where
  toFun x := WithLp.toLp 2 (fun p ↦ x (toLex (Sum.inl p)), fun q ↦ x (toLex (Sum.inr q)))
  invFun z u := match ofLex u with | Sum.inl p => z.fst p | Sum.inr q => z.snd q
  left_inv x := by funext u; induction u using Lex.rec with | h u => rcases u with p | q <;> rfl
  right_inv z := by apply WithLp.ofLp_injective 2; rfl
  map_add' _ _ := by apply WithLp.ofLp_injective 2; rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; rfl

@[simp, grind =]
theorem sumLexSplitEquiv_apply {P Q : Type*} (x : (P ⊕ₗ Q) → ℝ) :
    sumLexSplitEquiv P Q x =
      WithLp.toLp 2 (fun p ↦ x (toLex (Sum.inl p)), fun q ↦ x (toLex (Sum.inr q))) := rfl

@[simp, grind =]
theorem sumLexSplitEquiv_symm_inl {P Q : Type*} (z : WithLp 2 ((P → ℝ) × (Q → ℝ))) (p : P) :
    (sumLexSplitEquiv P Q).symm z (toLex (Sum.inl p)) = z.fst p := rfl

@[simp, grind =]
theorem sumLexSplitEquiv_symm_inr {P Q : Type*} (z : WithLp 2 ((P → ℝ) × (Q → ℝ))) (q : Q) :
    (sumLexSplitEquiv P Q).symm z (toLex (Sum.inr q)) = z.snd q := rfl

private lemma antichain_sumLex_subset_inl_or_inr {P Q : Type*} [LE P] [LE Q]
    (A : Antichain (P ⊕ₗ Q)) :
    (∀ u ∈ A, ∃ p : P, u = toLex (Sum.inl p)) ∨
      (∀ u ∈ A, ∃ q : Q, u = toLex (Sum.inr q)) := by
  by_contra h
  push Not at h
  obtain ⟨⟨u₁, hu₁, hnu₁⟩, ⟨u₂, hu₂, hnu₂⟩⟩ := h
  induction u₁ using Lex.rec with | h u₁ =>
  rcases u₁ with p | q
  · exact (hnu₁ p rfl).elim
  · induction u₂ using Lex.rec with | h u₂ =>
    rcases u₂ with p | q'
    · have hne : (toLex (Sum.inl p) : P ⊕ₗ Q) ≠ toLex (Sum.inr q) := fun e ↦ by
        nomatch toLex.injective e
      exact A.isAntichain hu₂ hu₁ hne (Sum.Lex.inl_le_inr p q)
    · exact (hnu₂ q' rfl).elim

/-- **Ordinal-sum chain polytope direct-sum theorem**: for finite partial orders `P` and `Q`,
`sumLexSplitEquiv P Q '' chainPolytope (P ⊕ₗ Q) = directSum (chainPolytope P) (chainPolytope Q)`. -/
theorem image_sumLexSplitEquiv_chainPolytope (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] :
    sumLexSplitEquiv P Q '' chainPolytope (P ⊕ₗ Q) =
      Convex.directSum (chainPolytope P) (chainPolytope Q) := by
  rw [chainPolytope_eq_convexHull]
  change (sumLexSplitEquiv P Q).toLinearMap '' convexHull ℝ (Set.range (Antichain.charVec)) = _
  rw [(sumLexSplitEquiv P Q).toLinearMap.image_convexHull,
    Convex.directSum_def, chainPolytope_eq_convexHull, chainPolytope_eq_convexHull]
  have himg_inl : (Convex.inlL2 : (P → ℝ) →ₗᵢ[ℝ] WithLp 2 ((P → ℝ) × (Q → ℝ))) ''
      convexHull ℝ (Set.range (Antichain.charVec (P := P))) =
      convexHull ℝ (Convex.inlL2 '' Set.range (Antichain.charVec (P := P))) :=
    (Convex.inlL2 : (P → ℝ) →ₗᵢ[ℝ] _).toLinearMap.image_convexHull _
  have himg_inr : (Convex.inrL2 : (Q → ℝ) →ₗᵢ[ℝ] WithLp 2 ((P → ℝ) × (Q → ℝ))) ''
      convexHull ℝ (Set.range (Antichain.charVec (P := Q))) =
      convexHull ℝ (Convex.inrL2 '' Set.range (Antichain.charVec (P := Q))) :=
    (Convex.inrL2 : (Q → ℝ) →ₗᵢ[ℝ] _).toLinearMap.image_convexHull _
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min (Set.union_subset ?_ ?_) (convex_convexHull ℝ _))
  · rintro _ ⟨_, ⟨A, rfl⟩, rfl⟩
    rcases antichain_sumLex_subset_inl_or_inr A with hL | hR
    · let AP : Antichain P := ⟨{p : P | toLex (Sum.inl p) ∈ A}, fun _ h₁ _ h₂ hne hle ↦
        A.isAntichain h₁ h₂ (fun e ↦ hne (Sum.inl.inj (toLex.injective e)))
          (Sum.Lex.inl_le_inl_iff.mpr hle)⟩
      have heq : (sumLexSplitEquiv P Q).toLinearMap A.charVec = Convex.inlL2 AP.charVec := by
        apply WithLp.ofLp_injective 2; apply Prod.ext
        · funext p; by_cases hp : (toLex (Sum.inl p) : P ⊕ₗ Q) ∈ A
          · simp [A.charVec_apply_of_mem hp, AP.charVec_apply_of_mem hp]
          · simp [A.charVec_apply_of_notMem hp, AP.charVec_apply_of_notMem hp]
        · funext q; simp only [LinearEquiv.coe_coe, sumLexSplitEquiv_apply, Convex.inlL2_apply,
            Pi.zero_apply]
          by_cases hq : (toLex (Sum.inr q) : P ⊕ₗ Q) ∈ A
          · obtain ⟨p, hp⟩ := hL _ hq; nomatch toLex.injective hp
          · simp [hq]
      rw [heq]
      exact subset_convexHull ℝ _ (Or.inl ⟨AP.charVec, subset_convexHull ℝ _ ⟨AP, rfl⟩, rfl⟩)
    · let AQ : Antichain Q := ⟨{q : Q | toLex (Sum.inr q) ∈ A}, fun _ h₁ _ h₂ hne hle ↦
        A.isAntichain h₁ h₂ (fun e ↦ hne (Sum.inr.inj (toLex.injective e)))
          (Sum.Lex.inr_le_inr_iff.mpr hle)⟩
      have heq : (sumLexSplitEquiv P Q).toLinearMap A.charVec = Convex.inrL2 AQ.charVec := by
        apply WithLp.ofLp_injective 2; apply Prod.ext
        · funext p; simp only [LinearEquiv.coe_coe, sumLexSplitEquiv_apply, Convex.inrL2_apply,
            Pi.zero_apply]
          by_cases hp : (toLex (Sum.inl p) : P ⊕ₗ Q) ∈ A
          · obtain ⟨q, hq⟩ := hR _ hp; nomatch toLex.injective hq
          · simp [hp]
        · funext q; by_cases hq : (toLex (Sum.inr q) : P ⊕ₗ Q) ∈ A
          · simp [A.charVec_apply_of_mem hq, AQ.charVec_apply_of_mem hq]
          · simp [A.charVec_apply_of_notMem hq, AQ.charVec_apply_of_notMem hq]
      rw [heq]
      exact subset_convexHull ℝ _ (Or.inr ⟨AQ.charVec, subset_convexHull ℝ _ ⟨AQ, rfl⟩, rfl⟩)
  · rw [himg_inl]; refine convexHull_mono ?_
    rintro _ ⟨_, ⟨AP, rfl⟩, rfl⟩
    let A : Antichain (P ⊕ₗ Q) :=
      ⟨(toLex ∘ Sum.inl) '' (AP : Set P), fun _ ⟨p₁, hp₁, h₁⟩ _ ⟨p₂, hp₂, h₂⟩ hne hle ↦ by
        subst h₁ h₂
        exact AP.isAntichain hp₁ hp₂ (fun e ↦ hne (congrArg (toLex ∘ Sum.inl) e))
          (Sum.Lex.inl_le_inl_iff.mp hle)⟩
    refine ⟨A.charVec, ⟨A, rfl⟩, ?_⟩
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · funext p
      by_cases hp : p ∈ AP <;> simp [A, hp, Set.mem_image]
    · funext q; simp [A, Antichain.charVec_def, Set.mem_image]
  · rw [himg_inr]; refine convexHull_mono ?_
    rintro _ ⟨_, ⟨AQ, rfl⟩, rfl⟩
    let A : Antichain (P ⊕ₗ Q) :=
      ⟨(toLex ∘ Sum.inr) '' (AQ : Set Q), fun _ ⟨q₁, hq₁, h₁⟩ _ ⟨q₂, hq₂, h₂⟩ hne hle ↦ by
        subst h₁ h₂
        exact AQ.isAntichain hq₁ hq₂ (fun e ↦ hne (congrArg (toLex ∘ Sum.inr) e))
          (Sum.Lex.inr_le_inr_iff.mp hle)⟩
    refine ⟨A.charVec, ⟨A, rfl⟩, ?_⟩
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · funext p; simp [A, Antichain.charVec_def, Set.mem_image]
    · funext q
      by_cases hq : q ∈ AQ <;> simp [A, hq, Set.mem_image]

end SumLexChainPolytope

section TwinnedChainDef

/-- The **twinned chain polytope** `Γ(P, Q)` in `P → ℝ` associated with posets `P, Q` paired by a
bijection `e : P ≃ Q`. -/
noncomputable def twinnedChainPolytope {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃ Q) : Set (P → ℝ) :=
  Convex.twinnedPolytope (chainPolytope P) ((fun y p ↦ y (e p)) '' chainPolytope Q)

/-- Definitional unfolding of `Order.twinnedChainPolytope`. -/
theorem twinnedChainPolytope_def {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃ Q) :
    twinnedChainPolytope e =
      Convex.twinnedPolytope (chainPolytope P) ((fun y p ↦ y (e p)) '' chainPolytope Q) := rfl

/-- The Euclidean realization `Γ_{p, q}(P, Q) ⊆ EuclideanSpace ℝ (Fin d)` of the twinned chain
polytope of posets `P` and `Q` indexed by `p : Fin d ≃ P` and `q : Fin d ≃ Q`. -/
noncomputable def euclideanTwinnedChainPolytope {d : ℕ} {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] (p : Fin d ≃ P) (q : Fin d ≃ Q) : Set (EuclideanSpace ℝ (Fin d)) :=
  Convex.twinnedPolytope
    ((fun x : P → ℝ ↦ WithLp.toLp 2 fun i ↦ x (p i)) '' chainPolytope P)
    ((fun y : Q → ℝ ↦ WithLp.toLp 2 fun i ↦ y (q i)) '' chainPolytope Q)

/-- Definitional unfolding of `Order.euclideanTwinnedChainPolytope`. -/
theorem euclideanTwinnedChainPolytope_def {d : ℕ} {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] (p : Fin d ≃ P) (q : Fin d ≃ Q) :
    euclideanTwinnedChainPolytope p q = Convex.twinnedPolytope
      ((fun x : P → ℝ ↦ WithLp.toLp 2 fun i ↦ x (p i)) '' chainPolytope P)
      ((fun y : Q → ℝ ↦ WithLp.toLp 2 fun i ↦ y (q i)) '' chainPolytope Q) := rfl

/-- Linear equivalence transporting `P → ℝ` to `EuclideanSpace ℝ (Fin d)` along `p : Fin d ≃ P`. -/
noncomputable def piToEuclideanEquiv {d : ℕ} {P : Type*} (p : Fin d ≃ P) :
    (P → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun i ↦ x (p i)
  invFun z r := z (p.symm r)
  left_inv x := by funext r; simp
  right_inv z := by apply WithLp.ofLp_injective 2; funext i; simp
  map_add' _ _ := by apply WithLp.ofLp_injective 2; rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; rfl

@[simp, grind =]
theorem piToEuclideanEquiv_apply {d : ℕ} {P : Type*} (p : Fin d ≃ P) (x : P → ℝ) :
    piToEuclideanEquiv p x = WithLp.toLp 2 fun i ↦ x (p i) := rfl

@[simp, grind =]
theorem piToEuclideanEquiv_symm_apply {d : ℕ} {P : Type*} (p : Fin d ≃ P)
    (z : EuclideanSpace ℝ (Fin d)) (r : P) :
    (piToEuclideanEquiv p).symm z r = z (p.symm r) := rfl

/-- Transport between `Order.twinnedChainPolytope (p.symm.trans q)` and
`Order.euclideanTwinnedChainPolytope p q`. -/
theorem image_piToEuclideanEquiv_twinnedChainPolytope {d : ℕ} {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] (p : Fin d ≃ P) (q : Fin d ≃ Q) :
    piToEuclideanEquiv p '' twinnedChainPolytope (p.symm.trans q) =
      euclideanTwinnedChainPolytope p q := by
  rw [twinnedChainPolytope_def,
    Convex.image_linearEquiv_twinnedPolytope (piToEuclideanEquiv p),
    euclideanTwinnedChainPolytope_def]
  congr 1
  rw [Set.image_image]; congr 1; funext y; apply WithLp.ofLp_injective 2; funext i; simp

/-- `Order.twinnedChainPolytope e` is a convex polytope for finite `P` and `Q`. -/
theorem isPolytope_twinnedChainPolytope {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (e : P ≃ Q) : Convex.IsPolytope (twinnedChainPolytope e) := by
  let L : (Q → ℝ) →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun y p ↦ y (e p), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Convex.isPolytope_twinnedPolytope (isPolytope_chainPolytope P)
    ((isPolytope_chainPolytope Q).image_linearMap L)

/-- `Order.euclideanTwinnedChainPolytope p q` is a convex polytope. -/
theorem isPolytope_euclideanTwinnedChainPolytope {d : ℕ} {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] (p : Fin d ≃ P) (q : Fin d ≃ Q) :
    Convex.IsPolytope (euclideanTwinnedChainPolytope p q) := by
  have : Finite P := Finite.of_equiv (Fin d) p
  have : Finite Q := Finite.of_equiv (Fin d) q
  rw [← image_piToEuclideanEquiv_twinnedChainPolytope p q]
  exact (isPolytope_twinnedChainPolytope _).image_linearMap (piToEuclideanEquiv p).toLinearMap

/-- Canonical pairing equivalence `(P₁ ⊕ₗ P₂) ≃ (Q₁ ⊕ₗ Q₂)` induced by `e₁` and `e₂`. -/
def sumLexPairingEquiv {P₁ Q₁ P₂ Q₂ : Type*} (e₁ : P₁ ≃ Q₁) (e₂ : P₂ ≃ Q₂) :
    (P₁ ⊕ₗ P₂) ≃ (Q₁ ⊕ₗ Q₂) :=
  ofLex.trans ((Equiv.sumCongr e₁ e₂).trans toLex)

/-- Definitional unfolding of `Order.sumLexPairingEquiv`. -/
theorem sumLexPairingEquiv_def {P₁ Q₁ P₂ Q₂ : Type*} (e₁ : P₁ ≃ Q₁) (e₂ : P₂ ≃ Q₂) :
    sumLexPairingEquiv e₁ e₂ = ofLex.trans ((Equiv.sumCongr e₁ e₂).trans toLex) := rfl

@[simp, grind =]
theorem sumLexPairingEquiv_apply_inl {P₁ Q₁ P₂ Q₂ : Type*} (e₁ : P₁ ≃ Q₁) (e₂ : P₂ ≃ Q₂)
    (p₁ : P₁) :
    sumLexPairingEquiv e₁ e₂ (toLex (Sum.inl p₁)) = toLex (Sum.inl (e₁ p₁)) := rfl

@[simp, grind =]
theorem sumLexPairingEquiv_apply_inr {P₁ Q₁ P₂ Q₂ : Type*} (e₁ : P₁ ≃ Q₁) (e₂ : P₂ ≃ Q₂)
    (p₂ : P₂) :
    sumLexPairingEquiv e₁ e₂ (toLex (Sum.inr p₂)) = toLex (Sum.inr (e₂ p₂)) := rfl

/-- Twinned chain polytope of ordinal sums splits via `Convex.directSum`. -/
theorem image_sumLexSplitEquiv_twinnedChainPolytope {P₁ Q₁ P₂ Q₂ : Type*}
    [PartialOrder P₁] [PartialOrder Q₁] [PartialOrder P₂] [PartialOrder Q₂]
    [Fintype P₁] [Finite Q₁] [Fintype P₂] [Finite Q₂] (e₁ : P₁ ≃ Q₁) (e₂ : P₂ ≃ Q₂) :
    sumLexSplitEquiv P₁ P₂ '' twinnedChainPolytope (sumLexPairingEquiv e₁ e₂) =
      Convex.directSum (twinnedChainPolytope e₁) (twinnedChainPolytope e₂) := by
  have : Fintype Q₁ := Fintype.ofFinite Q₁
  have : Fintype Q₂ := Fintype.ofFinite Q₂
  rw [twinnedChainPolytope_def,
    Convex.image_linearEquiv_twinnedPolytope (sumLexSplitEquiv P₁ P₂),
    image_sumLexSplitEquiv_chainPolytope, twinnedChainPolytope_def, twinnedChainPolytope_def,
    ← Convex.twinnedPolytope_directSum]
  congr 1
  have hQ : (sumLexSplitEquiv P₁ P₂ : ((P₁ ⊕ₗ P₂) → ℝ) → _) ''
      ((fun y (u : P₁ ⊕ₗ P₂) ↦ y (sumLexPairingEquiv e₁ e₂ u)) '' chainPolytope (Q₁ ⊕ₗ Q₂)) =
      Convex.directSum ((fun y p₁ ↦ y (e₁ p₁)) '' chainPolytope Q₁)
        ((fun y p₂ ↦ y (e₂ p₂)) '' chainPolytope Q₂) := by
    let g₁ : (Q₁ → ℝ) →ₗ[ℝ] (P₁ → ℝ) :=
      { toFun := fun y p ↦ y (e₁ p), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let g₂ : (Q₂ → ℝ) →ₗ[ℝ] (P₂ → ℝ) :=
      { toFun := fun y p ↦ y (e₂ p), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let g : WithLp 2 ((Q₁ → ℝ) × (Q₂ → ℝ)) →ₗ[ℝ] WithLp 2 ((P₁ → ℝ) × (P₂ → ℝ)) :=
      { toFun := fun z ↦ WithLp.toLp 2 (g₁ z.fst, g₂ z.snd)
        map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; rfl
        map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; rfl }
    have hlhs : (sumLexSplitEquiv P₁ P₂ : ((P₁ ⊕ₗ P₂) → ℝ) → _) ''
        ((fun y (u : P₁ ⊕ₗ P₂) ↦ y (sumLexPairingEquiv e₁ e₂ u)) '' chainPolytope (Q₁ ⊕ₗ Q₂)) =
        g '' (sumLexSplitEquiv Q₁ Q₂ '' chainPolytope (Q₁ ⊕ₗ Q₂)) := by
      rw [Set.image_image, Set.image_image]; congr 1
    rw [hlhs, image_sumLexSplitEquiv_chainPolytope, Convex.directSum_def, g.image_convexHull,
      Set.image_union, Set.image_image, Set.image_image, Convex.directSum_def]
    congr 2 <;> [change (fun x ↦ Convex.inlL2 (g₁ x)) '' _ = _;
      change (fun x ↦ Convex.inrL2 (g₂ x)) '' _ = _] <;>
      · rw [Set.image_image]; rfl
  exact hQ

/-- Coordinate-sum equivalence `(Fin (m + n)) ≃ (P₁ ⊕ₗ P₂)` from `p₁ : Fin m ≃ P₁` and
`p₂ : Fin n ≃ P₂`. -/
def appendSumLexEquiv {m n : ℕ} {P₁ P₂ : Type*} (p₁ : Fin m ≃ P₁) (p₂ : Fin n ≃ P₂) :
    Fin (m + n) ≃ (P₁ ⊕ₗ P₂) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr p₁ p₂)).trans toLex

/-- Definitional unfolding of `Order.appendSumLexEquiv`. -/
theorem appendSumLexEquiv_def {m n : ℕ} {P₁ P₂ : Type*} (p₁ : Fin m ≃ P₁) (p₂ : Fin n ≃ P₂) :
    appendSumLexEquiv p₁ p₂ = (finSumFinEquiv.symm.trans (Equiv.sumCongr p₁ p₂)).trans toLex :=
  rfl

@[simp, grind =]
theorem appendSumLexEquiv_castAdd {m n : ℕ} {P₁ P₂ : Type*} (p₁ : Fin m ≃ P₁) (p₂ : Fin n ≃ P₂)
    (i : Fin m) :
    appendSumLexEquiv p₁ p₂ (Fin.castAdd n i) = toLex (Sum.inl (p₁ i)) := by
  simp [appendSumLexEquiv]

@[simp, grind =]
theorem appendSumLexEquiv_natAdd {m n : ℕ} {P₁ P₂ : Type*} (p₁ : Fin m ≃ P₁) (p₂ : Fin n ≃ P₂)
    (j : Fin n) :
    appendSumLexEquiv p₁ p₂ (Fin.natAdd m j) = toLex (Sum.inr (p₂ j)) := by
  simp [appendSumLexEquiv]

/-- Euclidean twinned chain polytope of ordinal sums equals
`AlgebraicGeometry.euclideanDirectSum`. -/
theorem euclideanTwinnedChainPolytope_sumLex {m n : ℕ} {P₁ Q₁ P₂ Q₂ : Type*}
    [PartialOrder P₁] [PartialOrder Q₁] [PartialOrder P₂] [PartialOrder Q₂]
    (p₁ : Fin m ≃ P₁) (q₁ : Fin m ≃ Q₁) (p₂ : Fin n ≃ P₂) (q₂ : Fin n ≃ Q₂) :
    euclideanTwinnedChainPolytope (appendSumLexEquiv p₁ p₂) (appendSumLexEquiv q₁ q₂) =
      AlgebraicGeometry.euclideanDirectSum (euclideanTwinnedChainPolytope p₁ q₁)
        (euclideanTwinnedChainPolytope p₂ q₂) := by
  have : Fintype P₁ := Fintype.ofEquiv (Fin m) p₁
  have : Fintype Q₁ := Fintype.ofEquiv (Fin m) q₁
  have : Fintype P₂ := Fintype.ofEquiv (Fin n) p₂
  have : Fintype Q₂ := Fintype.ofEquiv (Fin n) q₂
  have hpair : (appendSumLexEquiv p₁ p₂).symm.trans (appendSumLexEquiv q₁ q₂) =
      sumLexPairingEquiv (p₁.symm.trans q₁) (p₂.symm.trans q₂) := by
    ext u; induction u using Lex.rec with | h u =>
    rcases u with a | b <;> simp [appendSumLexEquiv]
  rw [← image_piToEuclideanEquiv_twinnedChainPolytope, hpair,
    AlgebraicGeometry.euclideanDirectSum_def, ← image_piToEuclideanEquiv_twinnedChainPolytope p₁ q₁,
    ← image_piToEuclideanEquiv_twinnedChainPolytope p₂ q₂]
  let φ₁ := (piToEuclideanEquiv p₁).toLinearMap
  let φ₂ := (piToEuclideanEquiv p₂).toLinearMap
  let Φ : WithLp 2 ((P₁ → ℝ) × (P₂ → ℝ)) →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun z ↦ WithLp.toLp 2 (φ₁ z.fst, φ₂ z.snd)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; rfl
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; rfl }
  have hdir : Φ '' Convex.directSum (twinnedChainPolytope (p₁.symm.trans q₁))
      (twinnedChainPolytope (p₂.symm.trans q₂)) =
      Convex.directSum (piToEuclideanEquiv p₁ '' twinnedChainPolytope (p₁.symm.trans q₁))
        (piToEuclideanEquiv p₂ '' twinnedChainPolytope (p₂.symm.trans q₂)) := by
    rw [Convex.directSum_def, Φ.image_convexHull, Set.image_union, Set.image_image,
      Set.image_image, Convex.directSum_def]
    congr 2 <;> [change (fun x ↦ Convex.inlL2 (φ₁ x)) '' _ = _;
      change (fun x ↦ Convex.inrL2 (φ₂ x)) '' _ = _] <;>
      · rw [Set.image_image]; rfl
  rw [← hdir, ← image_sumLexSplitEquiv_twinnedChainPolytope, Set.image_image, Set.image_image]
  congr 1; funext x; apply WithLp.ofLp_injective 2; ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [Φ, φ₁, AlgebraicGeometry.euclideanAppendEquiv_apply, Fin.append_left]
  · simp [Φ, φ₂, AlgebraicGeometry.euclideanAppendEquiv_apply, Fin.append_right]

private lemma single_mem_chainPolytope {P : Type*} [PartialOrder P] [DecidableEq P] (p : P) :
    (Pi.single p (1 : ℝ) : P → ℝ) ∈ chainPolytope P := by
  refine ⟨fun q ↦ by by_cases h : q = p <;> simp [h], fun K _ ↦ ?_⟩
  rw [Finset.sum_pi_single']; split_ifs <;> norm_num

/-- The `ℓ¹` unit ball `TauCeti.l1Ball P` is contained in `Order.twinnedChainPolytope e`. -/
theorem l1Ball_subset_twinnedChainPolytope {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] (e : P ≃ Q) : TauCeti.l1Ball P ⊆ twinnedChainPolytope e := by
  classical
  intro x hx
  rw [TauCeti.mem_l1Ball] at hx
  let s : ℝ := ∑ p : P, |x p|
  let r : P → (P → ℝ) := fun p ↦ if 0 ≤ x p then (Pi.single p (1 : ℝ) : P → ℝ) else
    -(Pi.single p (1 : ℝ) : P → ℝ)
  have hr_mem : ∀ p : P, r p ∈ twinnedChainPolytope e := fun p ↦ by
    dsimp [r]; split_ifs
    · exact Convex.subset_twinnedPolytope_left _ _ (single_mem_chainPolytope p)
    · refine Convex.neg_subset_twinnedPolytope_right _ _ ?_
      rw [Set.mem_neg]
      refine ⟨(Pi.single (e p) (1 : ℝ) : Q → ℝ), single_mem_chainPolytope (e p), ?_⟩
      ext q; by_cases hqp : q = p
      · subst hqp; simp
      · simp [Pi.single_eq_of_ne hqp, Pi.single_eq_of_ne (e.injective.ne hqp)]
  have h0_mem : (0 : P → ℝ) ∈ twinnedChainPolytope e :=
    Convex.subset_twinnedPolytope_left _ _ (zero_mem_chainPolytope P)
  have hcomb : (1 - s) • (0 : P → ℝ) + ∑ p : P, |x p| • r p ∈ twinnedChainPolytope e := by
    let α : Option P → ℝ := Option.elim' (1 - s) (fun p ↦ |x p|)
    let v : Option P → (P → ℝ) := Option.elim' 0 r
    have hα_nn : ∀ u ∈ (Finset.univ : Finset (Option P)), 0 ≤ α u := by
      rintro (_ | p) _ <;> simp [α, s, sub_nonneg.mpr hx]
    have hα_sum : ∑ u : Option P, α u = 1 := by
      rw [Fintype.sum_option]; simp [α, s]
    have hv_mem : ∀ u ∈ (Finset.univ : Finset (Option P)), v u ∈ twinnedChainPolytope e := by
      rintro (_ | p) _ <;> simp [v, h0_mem, hr_mem]
    rw [twinnedChainPolytope_def]
    simpa [v, α, Fintype.sum_option] using
      (Convex.convex_twinnedPolytope (chainPolytope P)
        ((fun y p ↦ y (e p)) '' chainPolytope Q)).sum_mem hα_nn hα_sum hv_mem
  have heq : (1 - s) • (0 : P → ℝ) + ∑ p : P, |x p| • r p = x := by
    funext q; rw [smul_zero, zero_add, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, r]
    rw [Finset.sum_eq_single q]
    · split_ifs with hq
      · simp [abs_of_nonneg hq]
      · simp [abs_of_neg (not_le.mp hq)]
    · intro p _ hpq; split_ifs <;> simp [Pi.single_eq_of_ne hpq.symm]
    · simp
  rwa [heq] at hcomb

/-- The origin `0` lies in the interior of `Order.twinnedChainPolytope e`. -/
theorem zero_mem_interior_twinnedChainPolytope {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] (e : P ≃ Q) : (0 : P → ℝ) ∈ interior (twinnedChainPolytope e) := by
  have : Fintype P := Fintype.ofFinite P
  exact interior_mono (l1Ball_subset_twinnedChainPolytope e) (TauCeti.zero_mem_interior_l1Ball P)

/-- The origin `0` lies in the interior of `Order.euclideanTwinnedChainPolytope p q`. -/
theorem zero_mem_interior_euclideanTwinnedChainPolytope {d : ℕ} {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] (p : Fin d ≃ P) (q : Fin d ≃ Q) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (euclideanTwinnedChainPolytope p q) := by
  have : Finite P := Finite.of_equiv (Fin d) p
  let H := (piToEuclideanEquiv p).toContinuousLinearEquiv.toHomeomorph
  rw [← image_piToEuclideanEquiv_twinnedChainPolytope p q,
    show (piToEuclideanEquiv p '' twinnedChainPolytope (p.symm.trans q)) =
      H '' twinnedChainPolytope (p.symm.trans q) from rfl, ← H.image_interior]
  exact ⟨0, zero_mem_interior_twinnedChainPolytope _, map_zero (piToEuclideanEquiv p)⟩

end TwinnedChainDef

/-! ### 3. Twinned ordinal sums and partition-free maximality -/

section TwinnedMaxChains

/-- The twinned ordinal sum poset `Δ_W(P, Q) := P_W ⊕ₗ Q_{Wᶜ}` for `W : Finset P`. -/
def twinnedDelta {P Q : Type*} (e : P ≃ Q) (W : Finset P) : Type _ :=
  {p : P // p ∈ W} ⊕ₗ {q : Q // e.symm q ∉ W}

/-- Partial order instance on the twinned ordinal sum `Order.twinnedDelta e W`. -/
instance instPartialOrderTwinnedDelta {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃ Q) (W : Finset P) : PartialOrder (twinnedDelta e W) :=
  Sum.Lex.partialOrder

/-- Finiteness instance on `Order.twinnedDelta e W` when `P` and `Q` are finite. -/
instance instFiniteTwinnedDelta {P Q : Type*} [Finite P] [Finite Q] (e : P ≃ Q) (W : Finset P) :
    Finite (twinnedDelta e W) :=
  inferInstanceAs (Finite ({p : P // p ∈ W} ⊕ₗ {q : Q // e.symm q ∉ W}))

/-- Canonical embedding `twinnedDelta e W ↪ P ⊕ Q`. -/
def twinnedDeltaEmb {P Q : Type*} (e : P ≃ Q) (W : Finset P) :
    twinnedDelta e W ↪ P ⊕ Q where
  toFun u := match ofLex u with | Sum.inl p => Sum.inl p.1 | Sum.inr q => Sum.inr q.1
  inj' u₁ u₂ h := by
    induction u₁ using Lex.rec with | h u₁ =>
    induction u₂ using Lex.rec with | h u₂ =>
    rcases u₁ with ⟨p₁, hp₁⟩ | ⟨q₁, hq₁⟩ <;> rcases u₂ with ⟨p₂, hp₂⟩ | ⟨q₂, hq₂⟩ <;>
      simp only [ofLex_toLex, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · subst h; rfl
    · subst h; rfl

@[simp, grind =]
theorem twinnedDeltaEmb_apply_inl {P Q : Type*} (e : P ≃ Q)
    (W : Finset P) (p : {p : P // p ∈ W}) :
    twinnedDeltaEmb e W (toLex (Sum.inl p)) = Sum.inl p.1 := rfl

@[simp, grind =]
theorem twinnedDeltaEmb_apply_inr {P Q : Type*} (e : P ≃ Q)
    (W : Finset P) (q : {q : Q // e.symm q ∉ W}) :
    twinnedDeltaEmb e W (toLex (Sum.inr q)) = Sum.inr q.1 := rfl

/-- Left `P`-projection of a subset `M : Finset (P ⊕ Q)`. -/
noncomputable def twinnedLeft {P Q : Type*} (M : Finset (P ⊕ Q)) : Finset P :=
  M.preimage Sum.inl Sum.inl_injective.injOn

/-- Definitional unfolding of `Order.twinnedLeft`. -/
theorem twinnedLeft_def {P Q : Type*} (M : Finset (P ⊕ Q)) :
    twinnedLeft M = M.preimage Sum.inl Sum.inl_injective.injOn := rfl

/-- Right `Q`-projection of a subset `M : Finset (P ⊕ Q)`. -/
noncomputable def twinnedRight {P Q : Type*} (M : Finset (P ⊕ Q)) : Finset Q :=
  M.preimage Sum.inr Sum.inr_injective.injOn

/-- Definitional unfolding of `Order.twinnedRight`. -/
theorem twinnedRight_def {P Q : Type*} (M : Finset (P ⊕ Q)) :
    twinnedRight M = M.preimage Sum.inr Sum.inr_injective.injOn := rfl

@[simp, grind =]
theorem mem_twinnedLeft {P Q : Type*} {M : Finset (P ⊕ Q)} {p : P} :
    p ∈ twinnedLeft M ↔ Sum.inl p ∈ M := Finset.mem_preimage

@[simp, grind =]
theorem mem_twinnedRight {P Q : Type*} {M : Finset (P ⊕ Q)} {q : Q} :
    q ∈ twinnedRight M ↔ Sum.inr q ∈ M := Finset.mem_preimage

theorem twinnedLeft_twinnedRight_ext {P Q : Type*} {M₁ M₂ : Finset (P ⊕ Q)}
    (hL : twinnedLeft M₁ = twinnedLeft M₂) (hR : twinnedRight M₁ = twinnedRight M₂) :
    M₁ = M₂ := by
  ext (p | q)
  · rw [← mem_twinnedLeft, ← mem_twinnedLeft, hL]
  · rw [← mem_twinnedRight, ← mem_twinnedRight, hR]

/-- The finset `⋃_{W ⊆ P} ℳ(Δ_W(P, Q))` of twinned maximal chains in `P ⊕ Q`. -/
noncomputable def twinnedMaxChains {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (e : P ≃ Q) : Finset (Finset (P ⊕ Q)) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  exact Finset.univ.biUnion fun W : Finset P ↦
    (maximalChainFinsets (twinnedDelta e W)).image (Finset.map (twinnedDeltaEmb e W))

/-- Definitional unfolding of `Order.twinnedMaxChains`. -/
theorem twinnedMaxChains_def {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Finite Q] [DecidableEq P] [DecidableEq Q] (e : P ≃ Q) :
    twinnedMaxChains e = Finset.univ.biUnion fun W : Finset P ↦
      (maximalChainFinsets (twinnedDelta e W)).image (Finset.map (twinnedDeltaEmb e W)) := by
  classical
  ext M; simp [twinnedMaxChains]

/-- Partition-free characterization of `M ∈ twinnedMaxChains e`. -/
theorem mem_twinnedMaxChains_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (e : P ≃ Q) {M : Finset (P ⊕ Q)} :
    M ∈ twinnedMaxChains e ↔
      IsChain (· ≤ ·) (twinnedLeft M : Set P) ∧
      IsChain (· ≤ ·) (twinnedRight M : Set Q) ∧
      (∀ p : P, ¬ (p ∈ twinnedLeft M ∧ e p ∈ twinnedRight M)) ∧
      ∀ p : P, p ∉ twinnedLeft M → e p ∉ twinnedRight M →
        ¬ (IsChain (· ≤ ·) (insert p (twinnedLeft M : Set P)) ∧
           IsChain (· ≤ ·) (insert (e p) (twinnedRight M : Set Q))) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  simp only [twinnedMaxChains, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    mem_maximalChainFinsets_iff]
  constructor
  · rintro ⟨W, C, hCmax, rfl⟩
    have hL_eq : ∀ p : P, p ∈ twinnedLeft (C.map (twinnedDeltaEmb e W)) ↔
        ∃ hp : p ∈ W, (toLex (Sum.inl ⟨p, hp⟩) : twinnedDelta e W) ∈ C := fun p ↦ by
      simp only [mem_twinnedLeft, Finset.mem_map]
      refine ⟨?_, fun ⟨hp, hmem⟩ ↦ ⟨toLex (Sum.inl ⟨p, hp⟩), hmem, rfl⟩⟩
      rintro ⟨u, hu, heq⟩; induction u using Lex.rec with | h u =>
      rcases u with ⟨p', hp'⟩ | ⟨q', hq'⟩
      · simp only [twinnedDeltaEmb_apply_inl, Sum.inl.injEq] at heq; subst heq; exact ⟨hp', hu⟩
      · simp only [twinnedDeltaEmb_apply_inr, reduceCtorEq] at heq
    have hR_eq : ∀ q : Q, q ∈ twinnedRight (C.map (twinnedDeltaEmb e W)) ↔
        ∃ hq : e.symm q ∉ W, (toLex (Sum.inr ⟨q, hq⟩) : twinnedDelta e W) ∈ C := fun q ↦ by
      simp only [mem_twinnedRight, Finset.mem_map]
      refine ⟨?_, fun ⟨hq, hmem⟩ ↦ ⟨toLex (Sum.inr ⟨q, hq⟩), hmem, rfl⟩⟩
      rintro ⟨u, hu, heq⟩; induction u using Lex.rec with | h u =>
      rcases u with ⟨p', hp'⟩ | ⟨q', hq'⟩
      · simp only [twinnedDeltaEmb_apply_inl, reduceCtorEq] at heq
      · simp only [twinnedDeltaEmb_apply_inr, Sum.inr.injEq] at heq; subst heq; exact ⟨hq', hu⟩
    refine ⟨fun p₁ hp₁ p₂ hp₂ hne ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne ↦ ?_, fun p ⟨hpL, hpR⟩ ↦ ?_,
      fun p hpL hpR ⟨hchP, hchQ⟩ ↦ ?_⟩
    · obtain ⟨hp₁W, h₁⟩ := (hL_eq p₁).mp hp₁; obtain ⟨hp₂W, h₂⟩ := (hL_eq p₂).mp hp₂
      have hne' : (toLex (Sum.inl ⟨p₁, hp₁W⟩) : twinnedDelta e W) ≠
          toLex (Sum.inl ⟨p₂, hp₂W⟩) := fun h ↦
        hne (congrArg (fun u ↦ match ofLex u with | Sum.inl p => p.1 | Sum.inr _ => p₁) h)
      exact (hCmax.isChain h₁ h₂ hne').imp
        (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inl_le_inl_iff.mp h))
        (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inl_le_inl_iff.mp h))
    · obtain ⟨hq₁W, h₁⟩ := (hR_eq q₁).mp hq₁; obtain ⟨hq₂W, h₂⟩ := (hR_eq q₂).mp hq₂
      have hne' : (toLex (Sum.inr ⟨q₁, hq₁W⟩) : twinnedDelta e W) ≠
          toLex (Sum.inr ⟨q₂, hq₂W⟩) := fun h ↦
        hne (congrArg (fun u ↦ match ofLex u with | Sum.inr q => q.1 | Sum.inl _ => q₁) h)
      exact (hCmax.isChain h₁ h₂ hne').imp
        (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inr_le_inr_iff.mp h))
        (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inr_le_inr_iff.mp h))
    · obtain ⟨hpW, _⟩ := (hL_eq p).mp hpL; obtain ⟨hqW, _⟩ := (hR_eq (e p)).mp hpR
      rw [e.symm_apply_apply] at hqW; exact hqW hpW
    · by_cases hpW : p ∈ W
      · let u : twinnedDelta e W := toLex (Sum.inl ⟨p, hpW⟩)
        have huC : u ∉ C := fun hu ↦ hpL ((hL_eq p).mpr ⟨hpW, hu⟩)
        have hins : IsChain (· ≤ ·) (insert u (C : Set (twinnedDelta e W))) := by
          refine hCmax.isChain.insert fun v hv hvu ↦ ?_
          induction v using Lex.rec with | h v =>
          rcases v with ⟨p', hp'⟩ | ⟨q', hq'⟩
          · have hvL : p' ∈ twinnedLeft (C.map (twinnedDeltaEmb e W)) :=
              (hL_eq p').mpr ⟨hp', hv⟩
            have hne' : p ≠ p' := fun heq ↦ by subst heq; exact hvu rfl
            have hcmp := hchP (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hvL) hne'
            exact hcmp.imp (fun h ↦ Sum.Lex.inl_le_inl_iff.mpr h)
              (fun h ↦ Sum.Lex.inl_le_inl_iff.mpr h)
          · exact Or.inl (Sum.Lex.inl_le_inr _ _)
        have hEq := hCmax.2 hins (Set.subset_insert _ _)
        exact huC (Finset.mem_coe.mp (hEq ▸ Set.mem_insert u (C : Set (twinnedDelta e W))))
      · have hqW : e.symm (e p) ∉ W := by rwa [e.symm_apply_apply]
        let u : twinnedDelta e W := toLex (Sum.inr ⟨e p, hqW⟩)
        have huC : u ∉ C := fun hu ↦ hpR ((hR_eq (e p)).mpr ⟨hqW, hu⟩)
        have hins : IsChain (· ≤ ·) (insert u (C : Set (twinnedDelta e W))) := by
          refine hCmax.isChain.insert fun v hv hvu ↦ ?_
          induction v using Lex.rec with | h v =>
          rcases v with ⟨p', hp'⟩ | ⟨q', hq'⟩
          · exact Or.inr (Sum.Lex.inl_le_inr _ _)
          · have hvR : q' ∈ twinnedRight (C.map (twinnedDeltaEmb e W)) :=
              (hR_eq q').mpr ⟨hq', hv⟩
            have hne' : e p ≠ q' := fun heq ↦ by subst heq; exact hvu rfl
            have hcmp := hchQ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hvR) hne'
            exact hcmp.imp (fun h ↦ Sum.Lex.inr_le_inr_iff.mpr h)
              (fun h ↦ Sum.Lex.inr_le_inr_iff.mpr h)
        have hEq := hCmax.2 hins (Set.subset_insert _ _)
        exact huC (Finset.mem_coe.mp (hEq ▸ Set.mem_insert u (C : Set (twinnedDelta e W))))
  · rintro ⟨hchP, hchQ, hdisj, hmax⟩
    let W : Finset P := twinnedLeft M ∪ Finset.univ.filter fun p : P ↦ p ∉ twinnedLeft M ∧
      e p ∉ twinnedRight M ∧ ¬ IsChain (· ≤ ·) (insert p (twinnedLeft M : Set P))
    have hL_W : ∀ p ∈ twinnedLeft M, p ∈ W := fun p hp ↦ Finset.mem_union_left _ hp
    have hR_W : ∀ q ∈ twinnedRight M, e.symm q ∉ W := fun q hq hm ↦ by
      rcases Finset.mem_union.mp hm with hm | hm
      · exact hdisj (e.symm q) ⟨hm, by simpa using hq⟩
      · exact (Finset.mem_filter.mp hm).2.2.1 (by simpa using hq)
    let mkL : {p : P // p ∈ W} → twinnedDelta e W := fun p ↦ toLex (Sum.inl p)
    let mkR : {q : Q // e.symm q ∉ W} → twinnedDelta e W := fun q ↦ toLex (Sum.inr q)
    let Lset : Finset (twinnedDelta e W) :=
      (twinnedLeft M).attach.image fun p ↦ mkL ⟨p.1, hL_W p.1 p.2⟩
    let Rset : Finset (twinnedDelta e W) :=
      (twinnedRight M).attach.image fun q ↦ mkR ⟨q.1, hR_W q.1 q.2⟩
    let C : Finset (twinnedDelta e W) := Lset ∪ Rset
    have hmemC_L : ∀ {p : P} (hp : p ∈ W),
        (toLex (Sum.inl ⟨p, hp⟩) : twinnedDelta e W) ∈ C ↔ p ∈ twinnedLeft M := fun {p} hp ↦ by
      change mkL ⟨p, hp⟩ ∈ Lset ∪ Rset ↔ p ∈ twinnedLeft M
      rw [Finset.mem_union]
      constructor
      · rintro (hL | hR)
        · obtain ⟨⟨p', hp'⟩, _, heq⟩ := Finset.mem_image.mp hL
          have hp_eq : p' = p := congrArg (fun u ↦ match ofLex u with | Sum.inl x => x.1 | _ => p)
            heq
          rwa [← hp_eq]
        · obtain ⟨⟨q', _⟩, _, heq⟩ := Finset.mem_image.mp hR
          nomatch toLex.injective heq
      · intro hpL
        exact Or.inl (Finset.mem_image.mpr ⟨⟨p, hpL⟩, Finset.mem_attach _ _, rfl⟩)
    have hmemC_R : ∀ {q : Q} (hq : e.symm q ∉ W),
        (toLex (Sum.inr ⟨q, hq⟩) : twinnedDelta e W) ∈ C ↔ q ∈ twinnedRight M := fun {q} hq ↦ by
      change mkR ⟨q, hq⟩ ∈ Lset ∪ Rset ↔ q ∈ twinnedRight M
      rw [Finset.mem_union]
      constructor
      · rintro (hL | hR)
        · obtain ⟨⟨p', _⟩, _, heq⟩ := Finset.mem_image.mp hL
          nomatch toLex.injective heq
        · obtain ⟨⟨q', hq'⟩, _, heq⟩ := Finset.mem_image.mp hR
          have hq_eq : q' = q := congrArg (fun u ↦ match ofLex u with | Sum.inr y => y.1 | _ => q)
            heq
          rwa [← hq_eq]
      · intro hqR
        exact Or.inr (Finset.mem_image.mpr ⟨⟨q, hqR⟩, Finset.mem_attach _ _, rfl⟩)
    have hC_ch : IsChain (· ≤ ·) (C : Set (twinnedDelta e W)) := by
      rintro u₁ hu₁ u₂ hu₂ hne
      change u₁ ∈ Lset ∪ Rset at hu₁
      change u₂ ∈ Lset ∪ Rset at hu₂
      rw [Finset.mem_union] at hu₁ hu₂
      rcases hu₁ with h₁ | h₁ <;> rcases hu₂ with h₂ | h₂
      · obtain ⟨⟨p₁, hp₁⟩, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨⟨p₂, hp₂⟩, _, rfl⟩ := Finset.mem_image.mp h₂
        have hne' : p₁ ≠ p₂ := fun h ↦ hne (by subst h; rfl)
        exact (hchP hp₁ hp₂ hne').imp (fun h ↦ Sum.Lex.inl_le_inl_iff.mpr h)
          (fun h ↦ Sum.Lex.inl_le_inl_iff.mpr h)
      · obtain ⟨⟨p₁, _⟩, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨⟨q₂, _⟩, _, rfl⟩ := Finset.mem_image.mp h₂
        exact Or.inl (Sum.Lex.inl_le_inr _ _)
      · obtain ⟨⟨q₁, _⟩, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨⟨p₂, _⟩, _, rfl⟩ := Finset.mem_image.mp h₂
        exact Or.inr (Sum.Lex.inl_le_inr _ _)
      · obtain ⟨⟨q₁, hq₁⟩, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨⟨q₂, hq₂⟩, _, rfl⟩ := Finset.mem_image.mp h₂
        have hne' : q₁ ≠ q₂ := fun h ↦ hne (by subst h; rfl)
        exact (hchQ hq₁ hq₂ hne').imp (fun h ↦ Sum.Lex.inr_le_inr_iff.mpr h)
          (fun h ↦ Sum.Lex.inr_le_inr_iff.mpr h)
    have hC_max : IsMaxChain (· ≤ ·) (C : Set (twinnedDelta e W)) := by
      refine ⟨hC_ch, fun T hT hCT ↦ Set.Subset.antisymm hCT fun u huT ↦ ?_⟩
      by_contra huC
      induction u using Lex.rec with | h u =>
      rcases u with ⟨p, hpW⟩ | ⟨q, hqW⟩
      · have hpL : p ∉ twinnedLeft M := fun hp ↦ huC ((hmemC_L hpW).mpr hp)
        have hnotP : ¬ IsChain (· ≤ ·) (insert p (twinnedLeft M : Set P)) := by
          rcases Finset.mem_union.mp hpW with hm | hm
          · exact absurd hm hpL
          · exact (Finset.mem_filter.mp hm).2.2.2
        apply hnotP; rintro a ha b hb hab
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · have hbT : (toLex (Sum.inl ⟨b, hL_W b hb⟩) : twinnedDelta e W) ∈ T :=
            hCT (Finset.mem_coe.mpr ((hmemC_L _).mpr hb))
          have hne_lex : (toLex (Sum.inl ⟨a, hpW⟩) : twinnedDelta e W) ≠
              toLex (Sum.inl ⟨b, hL_W b hb⟩) := fun e' ↦
            hab (congrArg (fun w ↦ match ofLex w with | Sum.inl x => x.1 | _ => a) e')
          exact (hT huT hbT hne_lex).imp (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inl_le_inl_iff.mp h))
            (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inl_le_inl_iff.mp h))
        · have haT : (toLex (Sum.inl ⟨a, hL_W a ha⟩) : twinnedDelta e W) ∈ T :=
            hCT (Finset.mem_coe.mpr ((hmemC_L _).mpr ha))
          have hne_lex : (toLex (Sum.inl ⟨a, hL_W a ha⟩) : twinnedDelta e W) ≠
              toLex (Sum.inl ⟨b, hpW⟩) := fun e' ↦
            hab (congrArg (fun w ↦ match ofLex w with | Sum.inl x => x.1 | _ => a) e')
          exact (hT haT huT hne_lex).imp (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inl_le_inl_iff.mp h))
            (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inl_le_inl_iff.mp h))
        · exact hchP ha hb hab
      · let p := e.symm q
        have hqR : e p ∉ twinnedRight M := fun hq ↦ by
          simp only [p, e.apply_symm_apply] at hq
          exact huC ((hmemC_R hqW).mpr hq)
        have hpL : p ∉ twinnedLeft M := fun hp ↦ hqW (hL_W p hp)
        have hP' : IsChain (· ≤ ·) (insert p (twinnedLeft M : Set P)) := by
          by_contra hnot
          exact hqW (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ p, hpL, hqR, hnot⟩))
        have hQ' : IsChain (· ≤ ·) (insert (e p) (twinnedRight M : Set Q)) := by
          rw [show e p = q by simp [p]]
          rintro a ha b hb hab
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hab rfl).elim
          · have hbT : (toLex (Sum.inr ⟨b, hR_W b hb⟩) : twinnedDelta e W) ∈ T :=
              hCT (Finset.mem_coe.mpr ((hmemC_R _).mpr hb))
            have hne_lex : (toLex (Sum.inr ⟨a, hqW⟩) : twinnedDelta e W) ≠
                toLex (Sum.inr ⟨b, hR_W b hb⟩) := fun e' ↦
              hab (congrArg (fun w ↦ match ofLex w with | Sum.inr y => y.1 | _ => a) e')
            exact (hT huT hbT hne_lex).imp
              (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inr_le_inr_iff.mp h))
              (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inr_le_inr_iff.mp h))
          · have haT : (toLex (Sum.inr ⟨a, hR_W a ha⟩) : twinnedDelta e W) ∈ T :=
              hCT (Finset.mem_coe.mpr ((hmemC_R _).mpr ha))
            have hne_lex : (toLex (Sum.inr ⟨a, hR_W a ha⟩) : twinnedDelta e W) ≠
                toLex (Sum.inr ⟨b, hqW⟩) := fun e' ↦
              hab (congrArg (fun w ↦ match ofLex w with | Sum.inr y => y.1 | _ => a) e')
            exact (hT haT huT hne_lex).imp
              (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inr_le_inr_iff.mp h))
              (fun h ↦ Subtype.mk_le_mk.mp (Sum.Lex.inr_le_inr_iff.mp h))
          · exact hchQ ha hb hab
        exact hmax p hpL hqR ⟨hP', hQ'⟩
    refine ⟨W, C, hC_max, ?_⟩
    ext (p | q)
    · rw [Finset.mem_map, ← mem_twinnedLeft]
      refine ⟨?_, fun hpM ↦ ⟨toLex (Sum.inl ⟨p, hL_W p hpM⟩), (hmemC_L _).mpr hpM, rfl⟩⟩
      rintro ⟨u, huC, hu_eq⟩; induction u using Lex.rec with | h u =>
      rcases u with ⟨p', hp'⟩ | ⟨q', hq'⟩
      · simp only [twinnedDeltaEmb_apply_inl, Sum.inl.injEq] at hu_eq; subst hu_eq
        exact (hmemC_L hp').mp huC
      · simp only [twinnedDeltaEmb_apply_inr, reduceCtorEq] at hu_eq
    · rw [Finset.mem_map, ← mem_twinnedRight]
      refine ⟨?_, fun hqM ↦ ⟨toLex (Sum.inr ⟨q, hR_W q hqM⟩), (hmemC_R _).mpr hqM, rfl⟩⟩
      rintro ⟨u, huC, hu_eq⟩; induction u using Lex.rec with | h u =>
      rcases u with ⟨p', hp'⟩ | ⟨q', hq'⟩
      · simp only [twinnedDeltaEmb_apply_inl, reduceCtorEq] at hu_eq
      · simp only [twinnedDeltaEmb_apply_inr, Sum.inr.injEq] at hu_eq; subst hu_eq
        exact (hmemC_R hq').mp huC

/-- **Comparability-graph invariance (Remark 2.2)**: if `φ : P ≃ P'` is an isomorphism between
comparability graphs `comparabilityGraph P ≃g comparabilityGraph P'`, then
`twinnedMaxChains (φ.symm.trans e)` has the same cardinality as `twinnedMaxChains e`. -/
theorem card_twinnedMaxChains_congr_comparabilityGraph {P P' Q : Type*}
    [PartialOrder P] [PartialOrder P'] [PartialOrder Q] [Finite P] [Finite P'] [Finite Q]
    (e : P ≃ Q) (φ : comparabilityGraph P ≃g comparabilityGraph P') :
    (twinnedMaxChains (φ.symm.toEquiv.trans e)).card = (twinnedMaxChains e).card := by
  classical
  have hchain : ∀ A : Finset P, IsChain (· ≤ ·) (A.image φ.toEquiv : Set P') ↔
      IsChain (· ≤ ·) (A : Set P) := fun A ↦ by
    rw [← isClique_comparabilityGraph_iff, ← isClique_comparabilityGraph_iff]
    simp only [Finset.coe_image]
    constructor
    · intro h x hx y hy hne
      exact φ.map_rel_iff.mp (h (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
        (φ.injective.ne hne))
    · intro h x' hx' y' hy' hne
      obtain ⟨x, hx, rfl⟩ := hx'
      obtain ⟨y, hy, rfl⟩ := hy'
      exact φ.map_rel_iff.mpr (h hx hy fun e' ↦ hne (congrArg φ.toEquiv e'))
  let mapF : Finset (P ⊕ Q) → Finset (P' ⊕ Q) := fun M ↦ M.image (Sum.map φ.toEquiv id)
  refine (Finset.card_bij (fun M _ ↦ mapF M) (fun M hM ↦ ?_) (fun M₁ _ M₂ _ h ↦ ?_)
    (fun M' hM' ↦ ?_)).symm
  · have hL : twinnedLeft (mapF M) = (twinnedLeft M).image φ.toEquiv := by
      ext p'; simp only [mem_twinnedLeft, mapF, Finset.mem_image, Sum.exists, Sum.map_inl,
        Sum.inl.injEq, Sum.map_inr, reduceCtorEq, and_false, exists_false, or_false]
    have hR : twinnedRight (mapF M) = twinnedRight M := by
      ext q; simp only [mem_twinnedRight, mapF, Finset.mem_image, Sum.exists, Sum.map_inl,
        reduceCtorEq, and_false, exists_false, Sum.map_inr, Sum.inr.injEq, id_eq, exists_eq_right,
        false_or]
    obtain ⟨hcP, hcQ, hdisj, hmax⟩ := (mem_twinnedMaxChains_iff e).mp hM
    refine (mem_twinnedMaxChains_iff (φ.symm.toEquiv.trans e)).mpr
      ⟨?_, hR ▸ hcQ, fun p' ⟨hpL, hpR⟩ ↦ ?_, fun p' hpL hpR ⟨hc1, hc2⟩ ↦ ?_⟩
    · rw [hL]; exact (hchain _).mpr hcP
    · rw [hL, Finset.mem_image] at hpL
      obtain ⟨p, hp, rfl⟩ := hpL
      rw [hR] at hpR
      exact hdisj p ⟨hp, by simpa using hpR⟩
    · let p := φ.symm p'
      have hpL' : p ∉ twinnedLeft M := fun hp ↦ hpL <| by
        rw [hL, Finset.mem_image]; exact ⟨p, hp, by simp [p]⟩
      have hpR' : e p ∉ twinnedRight M := fun hp ↦ hpR <| by
        simpa [hR, p] using hp
      have hc1' : IsChain (· ≤ ·) (insert p (twinnedLeft M : Set P)) := by
        rw [← Finset.coe_insert, ← hchain (insert p (twinnedLeft M)), Finset.image_insert,
          Finset.coe_insert, ← hL]
        simpa [p] using hc1
      exact hmax p hpL' hpR' ⟨hc1', by simpa [p, hR] using hc2⟩
  · exact Finset.image_injective (Sum.map_injective.mpr ⟨φ.injective, Function.injective_id⟩) h
  · refine ⟨M'.image (Sum.map φ.symm.toEquiv id), ?_, ?_⟩
    · obtain ⟨hcP, hcQ, hdisj, hmax⟩ := (mem_twinnedMaxChains_iff (φ.symm.toEquiv.trans e)).mp hM'
      have hL : twinnedLeft (M'.image (Sum.map φ.symm.toEquiv id)) =
          (twinnedLeft M').image φ.symm.toEquiv := by
        ext p; simp [mem_twinnedLeft, Sum.exists]
      have hR : twinnedRight (M'.image (Sum.map φ.symm.toEquiv id)) = twinnedRight M' := by
        ext q; simp [mem_twinnedRight, Sum.exists]
      refine (mem_twinnedMaxChains_iff e).mpr ⟨?_, hR ▸ hcQ, fun p ⟨hpL, hpR⟩ ↦ ?_,
        fun p hpL hpR ⟨hc1, hc2⟩ ↦ ?_⟩
      · rw [hL, ← hchain]; simpa [Finset.image_image] using hcP
      · rw [hL, Finset.mem_image] at hpL
        obtain ⟨p', hp', rfl⟩ := hpL
        exact hdisj p' ⟨hp', by simpa [hR] using hpR⟩
      · have hpL' : φ p ∉ twinnedLeft M' := fun hp ↦ hpL <| by
          rw [hL, Finset.mem_image]; exact ⟨φ p, hp, by simp⟩
        have hpR' : (φ.symm.toEquiv.trans e) (φ p) ∉ twinnedRight M' := by
          simpa [hR] using hpR
        have hc1' : IsChain (· ≤ ·) (insert (φ p) (twinnedLeft M' : Set P')) := by
          have himg : (insert p (twinnedLeft (M'.image (Sum.map φ.symm.toEquiv id)))).image
              φ.toEquiv = insert (φ p) (twinnedLeft M') := by
            rw [Finset.image_insert, hL, Finset.image_image]
            simp
          rw [← Finset.coe_insert, ← himg]
          refine (hchain _).mpr ?_
          rw [Finset.coe_insert]; exact hc1
        rw [hR] at hc2
        exact hmax (φ p) hpL' hpR'
          ⟨hc1', by simpa only [Equiv.trans_apply, RelIso.coe_fn_toEquiv,
            φ.symm_apply_apply] using hc2⟩
    · simp [mapF, Finset.image_image, Sum.map_comp_map]

private lemma isChain_sumLex_iff {A B : Type*} [PartialOrder A] [PartialOrder B]
    (S : Set (A ⊕ₗ B)) :
    IsChain (· ≤ ·) S ↔
      IsChain (· ≤ ·) {a : A | toLex (Sum.inl a) ∈ S} ∧
        IsChain (· ≤ ·) {b : B | toLex (Sum.inr b) ∈ S} := by
  refine ⟨fun h ↦ ⟨fun a₁ ha₁ a₂ ha₂ hne ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_⟩,
    fun ⟨hA, hB⟩ u₁ hu₁ u₂ hu₂ hne ↦ ?_⟩
  · exact (h ha₁ ha₂ fun e' ↦ hne (Sum.inl.inj (toLex.injective e'))).imp
      Sum.Lex.inl_le_inl_iff.mp Sum.Lex.inl_le_inl_iff.mp
  · exact (h hb₁ hb₂ fun e' ↦ hne (Sum.inr.inj (toLex.injective e'))).imp
      Sum.Lex.inr_le_inr_iff.mp Sum.Lex.inr_le_inr_iff.mp
  · induction u₁ using Lex.rec with | h u₁ =>
    induction u₂ using Lex.rec with | h u₂ =>
    rcases u₁ with a₁ | b₁ <;> rcases u₂ with a₂ | b₂
    · exact (hA hu₁ hu₂ fun e' ↦ hne (by subst e'; rfl)).imp
        Sum.Lex.inl_le_inl_iff.mpr Sum.Lex.inl_le_inl_iff.mpr
    · exact Or.inl (Sum.Lex.inl_le_inr _ _)
    · exact Or.inr (Sum.Lex.inl_le_inr _ _)
    · exact (hB hu₁ hu₂ fun e' ↦ hne (by subst e'; rfl)).imp
        Sum.Lex.inr_le_inr_iff.mpr Sum.Lex.inr_le_inr_iff.mpr

/-- Ordinal-sum multiplicativity of `twinnedMaxChains` count. -/
theorem card_twinnedMaxChains_sumLex {P₁ Q₁ P₂ Q₂ : Type*}
    [PartialOrder P₁] [PartialOrder Q₁] [PartialOrder P₂] [PartialOrder Q₂]
    [Finite P₁] [Finite Q₁] [Finite P₂] [Finite Q₂] (e₁ : P₁ ≃ Q₁) (e₂ : P₂ ≃ Q₂) :
    (twinnedMaxChains (sumLexPairingEquiv e₁ e₂)).card =
      (twinnedMaxChains e₁).card * (twinnedMaxChains e₂).card := by
  classical
  let injL : P₁ ⊕ Q₁ → (P₁ ⊕ₗ P₂) ⊕ (Q₁ ⊕ₗ Q₂) :=
    Sum.map (fun p ↦ toLex (Sum.inl p)) (fun q ↦ toLex (Sum.inl q))
  let injR : P₂ ⊕ Q₂ → (P₁ ⊕ₗ P₂) ⊕ (Q₁ ⊕ₗ Q₂) :=
    Sum.map (fun p ↦ toLex (Sum.inr p)) (fun q ↦ toLex (Sum.inr q))
  let glue : Finset (P₁ ⊕ Q₁) × Finset (P₂ ⊕ Q₂) → Finset ((P₁ ⊕ₗ P₂) ⊕ (Q₁ ⊕ₗ Q₂)) :=
    fun p ↦ p.1.image injL ∪ p.2.image injR
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun p _ ↦ glue p) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun M hM ↦ ?_)).symm
  · rcases p with ⟨M₁, M₂⟩
    obtain ⟨hM₁, hM₂⟩ := Finset.mem_product.mp hp
    have h1 := (mem_twinnedMaxChains_iff e₁).mp hM₁
    have h2 := (mem_twinnedMaxChains_iff e₂).mp hM₂
    have hL : twinnedLeft (glue (M₁, M₂)) =
        (twinnedLeft M₁).image (fun p ↦ toLex (Sum.inl p)) ∪
          (twinnedLeft M₂).image (fun p ↦ toLex (Sum.inr p)) := by
      ext u; induction u using Lex.rec with | h u =>
      rcases u with a | b <;> simp [glue, injL, injR, mem_twinnedLeft]
    have hR : twinnedRight (glue (M₁, M₂)) =
        (twinnedRight M₁).image (fun q ↦ toLex (Sum.inl q)) ∪
          (twinnedRight M₂).image (fun q ↦ toLex (Sum.inr q)) := by
      ext u; induction u using Lex.rec with | h u =>
      rcases u with a | b <;> simp [glue, injL, injR, mem_twinnedRight]
    refine (mem_twinnedMaxChains_iff _).mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hL, Finset.coe_union, Finset.coe_image, Finset.coe_image, isChain_sumLex_iff]
      refine ⟨?_, ?_⟩
      · convert h1.1 using 1; ext a; simp
      · convert h2.1 using 1; ext b; simp
    · rw [hR, Finset.coe_union, Finset.coe_image, Finset.coe_image, isChain_sumLex_iff]
      refine ⟨?_, ?_⟩
      · convert h1.2.1 using 1; ext a; simp
      · convert h2.2.1 using 1; ext b; simp
    · intro u; induction u using Lex.rec with | h u =>
      rcases u with p₁ | p₂
      · simp only [hL, hR, Finset.mem_union, Finset.mem_image, toLex_inj, Sum.inl.injEq,
          reduceCtorEq, and_false, exists_false, or_false, exists_eq_right,
          sumLexPairingEquiv_apply_inl]
        rintro ⟨hp1, hp2⟩; exact h1.2.2.1 p₁ ⟨hp1, hp2⟩
      · simp only [hL, hR, Finset.mem_union, Finset.mem_image, toLex_inj, reduceCtorEq, and_false,
          exists_false, Sum.inr.injEq, exists_eq_right, false_or, sumLexPairingEquiv_apply_inr]
        rintro ⟨hp1, hp2⟩; exact h2.2.2.1 p₂ ⟨hp1, hp2⟩
    · intro u huL huR ⟨hcP, hcQ⟩
      induction u using Lex.rec with | h u =>
      rw [hL, Finset.coe_union, Finset.coe_image, Finset.coe_image, isChain_sumLex_iff] at hcP
      rw [hR, Finset.coe_union, Finset.coe_image, Finset.coe_image, isChain_sumLex_iff] at hcQ
      rcases u with p₁ | p₂
      · exact h1.2.2.2 p₁ (by simpa [hL] using huL) (by simpa [hR] using huR)
          ⟨by convert hcP.1 using 1; ext a; simp,
           by convert hcQ.1 using 1; ext a; simp⟩
      · exact h2.2.2.2 p₂ (by simpa [hL] using huL) (by simpa [hR] using huR)
          ⟨by convert hcP.2 using 1; ext b; simp,
           by convert hcQ.2 using 1; ext b; simp⟩
  · rcases p₁ with ⟨M₁, M₂⟩; rcases p₂ with ⟨N₁, N₂⟩
    have h1 : M₁ = N₁ := by
      ext (p | q)
      · have := Finset.ext_iff.mp h (Sum.inl (toLex (Sum.inl p)))
        simpa [glue, injL, injR] using this
      · have := Finset.ext_iff.mp h (Sum.inr (toLex (Sum.inl q)))
        simpa [glue, injL, injR] using this
    have h2 : M₂ = N₂ := by
      ext (p | q)
      · have := Finset.ext_iff.mp h (Sum.inl (toLex (Sum.inr p)))
        simpa [glue, injL, injR] using this
      · have := Finset.ext_iff.mp h (Sum.inr (toLex (Sum.inr q)))
        simpa [glue, injL, injR] using this
    exact Prod.ext h1 h2
  · let M₁ : Finset (P₁ ⊕ Q₁) := M.preimage injL (fun x _ y _ h ↦ by
      rcases x with p | q <;> rcases y with p' | q' <;> simp_all [injL])
    let M₂ : Finset (P₂ ⊕ Q₂) := M.preimage injR (fun x _ y _ h ↦ by
      rcases x with p | q <;> rcases y with p' | q' <;> simp_all [injR])
    have hM₁_mem : ∀ x, x ∈ M₁ ↔ injL x ∈ M := fun _ ↦ Finset.mem_preimage
    have hM₂_mem : ∀ x, x ∈ M₂ ↔ injR x ∈ M := fun _ ↦ Finset.mem_preimage
    have hM_spec := (mem_twinnedMaxChains_iff (sumLexPairingEquiv e₁ e₂)).mp hM
    have hL₁ : ∀ p : P₁, p ∈ twinnedLeft M₁ ↔ toLex (Sum.inl p) ∈ twinnedLeft M := fun p ↦ by
      simp only [mem_twinnedLeft, hM₁_mem, injL, Sum.map_inl]
    have hR₁ : ∀ q : Q₁, q ∈ twinnedRight M₁ ↔ toLex (Sum.inl q) ∈ twinnedRight M := fun q ↦ by
      simp only [mem_twinnedRight, hM₁_mem, injL, Sum.map_inr]
    have hL₂ : ∀ p : P₂, p ∈ twinnedLeft M₂ ↔ toLex (Sum.inr p) ∈ twinnedLeft M := fun p ↦ by
      simp only [mem_twinnedLeft, hM₂_mem, injR, Sum.map_inl]
    have hR₂ : ∀ q : Q₂, q ∈ twinnedRight M₂ ↔ toLex (Sum.inr q) ∈ twinnedRight M := fun q ↦ by
      simp only [mem_twinnedRight, hM₂_mem, injR, Sum.map_inr]
    have hM_chP := (isChain_sumLex_iff (twinnedLeft M : Set (P₁ ⊕ₗ P₂))).mp hM_spec.1
    have hM_chQ := (isChain_sumLex_iff (twinnedRight M : Set (Q₁ ⊕ₗ Q₂))).mp hM_spec.2.1
    refine ⟨(M₁, M₂), Finset.mem_product.mpr ⟨(mem_twinnedMaxChains_iff e₁).mpr ?_,
        (mem_twinnedMaxChains_iff e₂).mpr ?_⟩, ?_⟩
    · refine ⟨fun a₁ ha₁ a₂ ha₂ hne ↦ hM_chP.1 ((hL₁ a₁).mp ha₁) ((hL₁ a₂).mp ha₂) hne,
        fun b₁ hb₁ b₂ hb₂ hne ↦ hM_chQ.1 ((hR₁ b₁).mp hb₁) ((hR₁ b₂).mp hb₂) hne,
        fun p ⟨hpL, hpR⟩ ↦ hM_spec.2.2.1 (toLex (Sum.inl p))
          ⟨(hL₁ p).mp hpL, (hR₁ (e₁ p)).mp hpR⟩,
        fun p hpL hpR ⟨hc1, hc2⟩ ↦ hM_spec.2.2.2 (toLex (Sum.inl p))
          ((hL₁ p).not.mp hpL) ((hR₁ (e₁ p)).not.mp hpR) ⟨?_, ?_⟩⟩
      · rw [isChain_sumLex_iff]
        refine ⟨?_, fun b₁ hb₁ b₂ hb₂ hne ↦ hM_chP.2 (by simpa using hb₁) (by simpa using hb₂) hne⟩
        intro a₁ ha₁ a₂ ha₂ hne
        exact hc1 (Set.mem_insert_iff.mpr ((Set.mem_insert_iff.mp ha₁).imp
          (fun h ↦ toLex.injective h |> Sum.inl.inj) (fun h ↦ (hL₁ a₁).mpr h)))
          (Set.mem_insert_iff.mpr ((Set.mem_insert_iff.mp ha₂).imp
          (fun h ↦ toLex.injective h |> Sum.inl.inj) (fun h ↦ (hL₁ a₂).mpr h))) hne
      · rw [isChain_sumLex_iff]
        refine ⟨?_, fun b₁ hb₁ b₂ hb₂ hne ↦ hM_chQ.2 (by simpa using hb₁) (by simpa using hb₂) hne⟩
        intro b₁ hb₁ b₂ hb₂ hne
        exact hc2 (Set.mem_insert_iff.mpr ((Set.mem_insert_iff.mp hb₁).imp
          (fun h ↦ toLex.injective h |> Sum.inl.inj) (fun h ↦ (hR₁ b₁).mpr h)))
          (Set.mem_insert_iff.mpr ((Set.mem_insert_iff.mp hb₂).imp
          (fun h ↦ toLex.injective h |> Sum.inl.inj) (fun h ↦ (hR₁ b₂).mpr h))) hne
    · refine ⟨fun a₁ ha₁ a₂ ha₂ hne ↦ hM_chP.2 ((hL₂ a₁).mp ha₁) ((hL₂ a₂).mp ha₂) hne,
        fun b₁ hb₁ b₂ hb₂ hne ↦ hM_chQ.2 ((hR₂ b₁).mp hb₁) ((hR₂ b₂).mp hb₂) hne,
        fun p ⟨hpL, hpR⟩ ↦ hM_spec.2.2.1 (toLex (Sum.inr p))
          ⟨(hL₂ p).mp hpL, (hR₂ (e₂ p)).mp hpR⟩,
        fun p hpL hpR ⟨hc1, hc2⟩ ↦ hM_spec.2.2.2 (toLex (Sum.inr p))
          ((hL₂ p).not.mp hpL) ((hR₂ (e₂ p)).not.mp hpR) ⟨?_, ?_⟩⟩
      · rw [isChain_sumLex_iff]
        refine ⟨fun a₁ ha₁ a₂ ha₂ hne ↦ hM_chP.1 (by simpa using ha₁) (by simpa using ha₂) hne, ?_⟩
        intro a₁ ha₁ a₂ ha₂ hne
        exact hc1 (Set.mem_insert_iff.mpr ((Set.mem_insert_iff.mp ha₁).imp
          (fun h ↦ toLex.injective h |> Sum.inr.inj) (fun h ↦ (hL₂ a₁).mpr h)))
          (Set.mem_insert_iff.mpr ((Set.mem_insert_iff.mp ha₂).imp
          (fun h ↦ toLex.injective h |> Sum.inr.inj) (fun h ↦ (hL₂ a₂).mpr h))) hne
      · rw [isChain_sumLex_iff]
        refine ⟨fun b₁ hb₁ b₂ hb₂ hne ↦ hM_chQ.1 (by simpa using hb₁) (by simpa using hb₂) hne, ?_⟩
        intro b₁ hb₁ b₂ hb₂ hne
        exact hc2 (Set.mem_insert_iff.mpr ((Set.mem_insert_iff.mp hb₁).imp
          (fun h ↦ toLex.injective h |> Sum.inr.inj) (fun h ↦ (hR₂ b₁).mpr h)))
          (Set.mem_insert_iff.mpr ((Set.mem_insert_iff.mp hb₂).imp
          (fun h ↦ toLex.injective h |> Sum.inr.inj) (fun h ↦ (hR₂ b₂).mpr h))) hne
    · ext (u | v)
      · induction u using Lex.rec with | h u =>
        rcases u with p₁ | p₂ <;> simp [glue, hM₁_mem, hM₂_mem, injL, injR]
      · induction v using Lex.rec with | h v =>
        rcases v with q₁ | q₂ <;> simp [glue, hM₁_mem, hM₂_mem, injL, injR]

end TwinnedMaxChains

end Order
