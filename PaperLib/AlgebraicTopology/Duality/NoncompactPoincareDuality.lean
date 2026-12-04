module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.HasGroupoid
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality

import Mathlib.Algebra.FiveLemma
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import PaperLib.AlgebraicTopology.Duality.MayerVietorisSign
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.DirectedUnion
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Euclidean.Basic
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Euclidean.Duality
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.MayerVietoris
import TauCeti.AlgebraicTopology.Singular.CompactSupport
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Subcomplex

/-!
# Poincaré Duality for Noncompact Oriented Manifolds

General Poincaré duality for arbitrary (not necessarily compact, not necessarily second-countable)
Hausdorff oriented topological $n$-manifolds without boundary (Hatcher, Theorem 3.35), together
with vanishing of compactly supported singular cohomology in degrees strictly greater than $n$ and
pullback of homological orientations along local homeomorphisms.

## Main definitions

In `PaperLib.AlgebraicTopology.Duality.NoncompactPoincareDuality`:
- `dualityIso`: canonical isomorphism $D_M \colon H^p_c(M; L) \xrightarrow{\sim} H_q(M; L)$ for
  $p + q = n$ on any Hausdorff oriented $n$-manifold $M$.
- `homologicalOrientationComapOfIsLocalHomeomorph`: pullback of a homological orientation along a
  local homeomorphism between Hausdorff manifolds modelled on the same finite-dimensional space.

## Main results

In `PaperLib.AlgebraicTopology.Duality.NoncompactPoincareDuality`:
- `isZero_compactSupportCohomology_of_gt`: $H^p_c(M; L) = 0$ for every $p > n$ on a Hausdorff
  topological $n$-manifold $M$ without boundary.
- `bijective_dualityMap`: bijectivity of the duality map
  $D_M \colon H^p_c(M; L) \xrightarrow{\sim} H_q(M; L)$ for $p + q = n$ on any Hausdorff oriented
  $n$-manifold $M$.

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, Theorem 3.35
  and Lemma 3.36, ISBN: `0-521-79540-0`.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology.Duality.NoncompactPoincareDuality

open CategoryTheory Limits MonoidalCategory Module TopologicalSpace Topology Set Opens
open TauCeti
open scoped unitInterval

/-! ### Generic Induction on Open Subsets of a Manifold -/

section OpenInduction

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E]

/-- Restricting a chart `φ` to an open subset `W ⊆ φ.source` gives an open embedding `W → E`
whose range is `φ '' W`. -/
private lemma isOpenEmbedding_chart_restrict (φ : OpenPartialHomeomorph M E) (W : Opens M)
    (hW : (W : Set M) ⊆ φ.source) :
    IsOpenEmbedding (fun w : W ↦ φ w.1) := by
  have hcont : Continuous (fun w : W ↦ φ w.1) :=
    φ.continuousOn.comp_continuous continuous_subtype_val fun w ↦ hW w.2
  have hinj : Function.Injective (fun w : W ↦ φ w.1) := fun w₁ w₂ h ↦
    Subtype.ext (φ.injOn (hW w₁.2) (hW w₂.2) h)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj fun s hs ↦ ?_
  have hs' : IsOpen ((Subtype.val : W → M) '' s) :=
    W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap s hs
  have hsub : (Subtype.val : W → M) '' s ⊆ φ.source := by
    rintro _ ⟨w, -, rfl⟩
    exact hW w.2
  have himg : (fun w : W ↦ φ w.1) '' s = φ '' ((Subtype.val : W → M) '' s) := by
    ext y
    simp
  rw [himg]
  exact φ.isOpen_image_of_subset_source hs' hsub

private lemma range_chart_restrict (φ : OpenPartialHomeomorph M E) (W : Opens M) :
    range (fun w : W ↦ φ w.1) = φ '' (W : Set M) := by
  ext y
  simp

/-- Pulling back an open subset `B ⊆ φ.target` along a chart `φ` yields an open subset of `M`
contained in `φ.source` with image `B`. -/
private def chartPreimageOpen (φ : OpenPartialHomeomorph M E) {B : Set E} (hB : IsOpen B)
    (hBφ : B ⊆ φ.target) : Opens M :=
  ⟨φ.symm '' B, φ.symm.isOpen_image_of_subset_source hB hBφ⟩

private lemma chartPreimageOpen_subset_source (φ : OpenPartialHomeomorph M E) {B : Set E}
    (hB : IsOpen B) (hBφ : B ⊆ φ.target) :
    (chartPreimageOpen φ hB hBφ : Set M) ⊆ φ.source := by
  rintro _ ⟨y, hy, rfl⟩
  exact φ.map_target (hBφ hy)

private lemma image_chartPreimageOpen (φ : OpenPartialHomeomorph M E) {B : Set E}
    (hB : IsOpen B) (hBφ : B ⊆ φ.target) :
    φ '' (chartPreimageOpen φ hB hBφ : Set M) = B := by
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rwa [φ.right_inv (hBφ hz)]
  · intro hy
    exact ⟨φ.symm y, ⟨y, hy, rfl⟩, φ.right_inv (hBφ hy)⟩

private lemma mem_finset_sup_opens {ι : Type*} (s : Finset ι) (F : ι → Opens M) (x : M) :
    x ∈ s.sup F ↔ ∃ i ∈ s, x ∈ F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simp [Finset.sup_insert, ih]

end OpenInduction

section OpenInductionMain

variable {M E : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- If a predicate `P` on open subsets of a manifold `M` (modelled on a finite-dimensional real
normed space `E`) holds on every open subset embedding openly onto a convex subset of `E`, is
closed under binary unions `U ⊔ V` whenever `U`, `V`, `U ⊓ V` satisfy `P`, and is closed under
nonempty directed unions, then `P` holds on `⊤`. -/
private theorem open_induction_on_manifold (P : Opens M → Prop)
    (h_convex : ∀ W : Opens M,
      (∃ j : W → E, IsOpenEmbedding j ∧ Convex ℝ (range j)) → P W)
    (h_union : ∀ U V : Opens M, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (h_dir : ∀ {ι : Type} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
      (U : ι → Opens M), Monotone U → (∀ i, P (U i)) → P (⨆ i, U i)) :
    P ⊤ := by
  have h_bot : P ⊥ := h_convex ⊥ ⟨fun x ↦ False.elim x.2,
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_def.2 fun _ _ ↦ by convert isOpen_empty; ext x; exact False.elim x.2)
      (fun x ↦ False.elim x.2) (fun s _ ↦ by
        convert isOpen_empty
        ext y
        simp),
    by
      convert convex_empty (𝕜 := ℝ) (E := E)
      ext y
      simp⟩
  -- Step 1: finite unions of open subsets inside a single chart with convex images in `E`.
  have h_fin_convex (φ : OpenPartialHomeomorph M E) {ι : Type} (s : Finset ι) :
      ∀ (F : ι → Opens M),
        (∀ i ∈ s, (F i : Set M) ⊆ φ.source ∧ Convex ℝ (φ '' (F i : Set M))) →
        P (s.sup F) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro F _
      simpa only [Finset.sup_empty] using h_bot
    | insert a s _ ih =>
      intro F hF
      rw [Finset.sup_insert]
      have ha := hF a (Finset.mem_insert_self a s)
      have hPa : P (F a) := h_convex (F a) ⟨fun w ↦ φ w.1,
        isOpenEmbedding_chart_restrict φ (F a) ha.1, by rw [range_chart_restrict]; exact ha.2⟩
      have hPs : P (s.sup F) := ih F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have hPinf : P (F a ⊓ s.sup F) := by
        have hdist : F a ⊓ s.sup F = s.sup (fun i ↦ F a ⊓ F i) := by
          ext x
          change x ∈ F a ∧ x ∈ s.sup F ↔ x ∈ s.sup (fun i ↦ F a ⊓ F i)
          simp only [mem_finset_sup_opens, Opens.mem_inf]
          constructor
          · rintro ⟨hxa, i, hi, hxi⟩
            exact ⟨i, hi, hxa, hxi⟩
          · rintro ⟨i, hi, hxa, hxi⟩
            exact ⟨hxa, i, hi, hxi⟩
        rw [hdist]
        refine ih (fun i ↦ F a ⊓ F i) fun i hi ↦ ?_
        have hi' := hF i (Finset.mem_insert_of_mem hi)
        refine ⟨(Set.inter_subset_left (t := (F i : Set M))).trans ha.1, ?_⟩
        have himg : φ '' ((F a ⊓ F i : Opens M) : Set M) =
            (φ '' (F a : Set M)) ∩ (φ '' (F i : Set M)) := by
          rw [Opens.coe_inf]
          exact Set.InjOn.image_inter (φ.injOn.mono (Set.union_subset ha.1 hi'.1))
            Set.subset_union_left Set.subset_union_right
        rw [himg]
        exact ha.2.inter hi'.2
      exact h_union (F a) (s.sup F) hPa hPs hPinf
  -- Step 2: any open subset contained in a single chart domain satisfies `P`.
  have h_in_chart (φ : OpenPartialHomeomorph M E) (W : Opens M)
      (hW : (W : Set M) ⊆ φ.source) : P W := by
    rcases (W : Set M).eq_empty_or_nonempty with hW₀ | ⟨x₀, hx₀⟩
    · convert h_bot
      ext x
      simp [hW₀]
    have hO : IsOpen (φ '' (W : Set M)) := φ.isOpen_image_of_subset_source W.isOpen hW
    have hOφ : φ '' (W : Set M) ⊆ φ.target := φ.mapsTo.image_subset.trans' (image_mono hW)
    -- Cover `φ '' W` by a countable family of open balls contained in `φ '' W`.
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
    let S : Set (E × ℚ) :=
      {p | p.1 ∈ D ∧ (0 : ℚ) < p.2 ∧ Metric.ball p.1 (p.2 : ℝ) ⊆ φ '' (W : Set M)}
    have hSc : S.Countable := (hDc.prod (Set.to_countable (Set.univ : Set ℚ))).mono
      fun p hp ↦ Set.mem_prod.2 ⟨hp.1, Set.mem_univ _⟩
    have hScover : ⋃ p ∈ S, Metric.ball p.1 (p.2 : ℝ) = φ '' (W : Set M) := by
      ext y
      constructor
      · rintro ⟨_, ⟨p, rfl⟩, _, ⟨hp, rfl⟩, hy⟩
        exact hp.2.2 hy
      · intro hy
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO y hy
        obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (half_pos hε)
        obtain ⟨d, hdy, hdD⟩ := Metric.dense_iff.1 hDd y (q : ℝ) hq0
        refine mem_iUnion₂.2
          ⟨(d, q), ⟨hdD, by exact_mod_cast hq0, fun z hz ↦ hball ?_⟩, ?_⟩
        · have hdy' : dist d y < (q : ℝ) := by simpa [Metric.mem_ball] using hdy
          have h1 : dist z y < (q : ℝ) + (q : ℝ) :=
            (dist_triangle z d y).trans_lt (add_lt_add hz hdy')
          have h2 : (q : ℝ) + (q : ℝ) < ε := by linarith
          exact h1.trans h2
        · simpa [Metric.mem_ball, dist_comm] using hdy
    have hSne : S.Nonempty := by
      have hy : φ x₀ ∈ ⋃ p ∈ S, Metric.ball p.1 (p.2 : ℝ) :=
        hScover.symm ▸ ⟨x₀, hx₀, rfl⟩
      obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 hy
      exact ⟨p, hp⟩
    obtain ⟨f, hf⟩ := hSc.exists_eq_range hSne
    let B : ℕ → Opens M := fun k ↦
      chartPreimageOpen φ Metric.isOpen_ball
        (((hf ▸ mem_range_self k : f k ∈ S).2.2).trans hOφ)
    have hB : ∀ k : ℕ,
        (B k : Set M) ⊆ φ.source ∧ Convex ℝ (φ '' (B k : Set M)) := fun k ↦
      ⟨chartPreimageOpen_subset_source φ _ _, by
        rw [image_chartPreimageOpen]
        exact convex_ball _ _⟩
    let U : ℕ → Opens M := fun n ↦ (Finset.range (n + 1)).sup B
    have hUmono : Monotone U := fun m n hmn ↦
      Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hmn 1))
    have hPU : ∀ n, P (U n) := fun n ↦ h_fin_convex φ (Finset.range (n + 1)) B fun k _ ↦ hB k
    have hUsup : ⨆ n, U n = W := by
      ext x
      change x ∈ ⨆ n, U n ↔ x ∈ W
      simp only [Opens.mem_iSup, U, mem_finset_sup_opens, Finset.mem_range]
      constructor
      · rintro ⟨n, k, -, hxk⟩
        have hfx : φ x ∈ Metric.ball (f k).1 ((f k).2 : ℝ) := by
          have : φ x ∈ φ '' (B k : Set M) := ⟨x, hxk, rfl⟩
          rwa [image_chartPreimageOpen] at this
        have hW' : φ x ∈ φ '' (W : Set M) := (hf ▸ mem_range_self k : f k ∈ S).2.2 hfx
        obtain ⟨w, hw, hwx⟩ := hW'
        rwa [φ.injOn (hW hw) ((hB k).1 hxk) hwx] at hw
      · intro hx
        have hfx : φ x ∈ ⋃ p ∈ S, Metric.ball p.1 (p.2 : ℝ) :=
          hScover.symm ▸ ⟨x, hx, rfl⟩
        obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.1 hfx
        rw [hf] at hp
        obtain ⟨k, rfl⟩ := hp
        refine ⟨k, k, Nat.lt_succ_self k, ?_⟩
        exact ⟨φ x, hpx, φ.left_inv (hW hx)⟩
    rw [← hUsup]
    exact h_dir U hUmono hPU
  -- Step 3: Zorn's lemma on `{W : Opens M | P W}`.
  have hchain : ∀ c ⊆ {W : Opens M | P W}, IsChain (· ≤ ·) c →
      ∃ ub ∈ {W : Opens M | P W}, ∀ W ∈ c, W ≤ ub := by
    intro c hc hch
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, h_bot, fun _ h ↦ False.elim h⟩
    have : Nonempty c := hne.to_subtype
    have : IsDirected c (· ≤ ·) := ⟨fun a b ↦ by
      rcases hch.total a.2 b.2 with h | h
      · exact ⟨b, h, le_rfl⟩
      · exact ⟨a, le_rfl, h⟩⟩
    refine ⟨⨆ W : c, W.1, h_dir (fun W : c ↦ W.1) (fun _ _ h ↦ h) (fun W ↦ hc W.2),
      fun W hW ↦ le_iSup (fun W : c ↦ W.1) ⟨W, hW⟩⟩
  obtain ⟨Wmax, hPWmax, hmax⟩ := zorn_le₀ {W : Opens M | P W} hchain
  suffices htop : Wmax = ⊤ from htop ▸ hPWmax
  by_contra hne
  have hsub : ¬ (Set.univ ⊆ (Wmax : Set M)) := fun h ↦
    hne (Opens.ext (Set.eq_univ_of_forall fun x ↦ h (mem_univ x)))
  obtain ⟨x, -, hx⟩ := Set.not_subset.1 hsub
  let φ := chartAt E x
  let U : Opens M := ⟨φ.source, φ.open_source⟩
  have hPU : P U := h_in_chart φ U subset_rfl
  have hPinf : P (Wmax ⊓ U) := h_in_chart φ (Wmax ⊓ U) Set.inter_subset_right
  have hPsup : P (Wmax ⊔ U) := h_union Wmax U hPWmax hPU hPinf
  have hle : Wmax ⊔ U ≤ Wmax := hmax hPsup le_sup_left
  exact hx (hle (Or.inr (mem_chart_source E x)))

end OpenInductionMain

/-! ### Homeomorphisms of Open Subsets Inside a Union -/

section OpenSubsets

variable {M : Type} [TopologicalSpace M]

/-- Given `W ≤ W'` in `Opens M`, the open subset of `W'` corresponding to `W`. -/
private def openIn (W W' : Opens M) : Opens ↥W' :=
  ⟨(Subtype.val : W' → M) ⁻¹' W, W.isOpen.preimage continuous_subtype_val⟩

/-- For `W ≤ W'`, the homeomorphism `openIn W W' ≃ₜ W`. -/
private def openInHomeomorph {W W' : Opens M} (h : W ≤ W') :
    ↥(openIn W W') ≃ₜ ↥W where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Homeomorphism between `openIn U (U ⊔ V) ⊓ openIn V (U ⊔ V)` and `U ⊓ V`. -/
private def openInInfHomeomorph (U V : Opens M) :
    ↥(openIn U (U ⊔ V) ⊓ openIn V (U ⊔ V)) ≃ₜ ↥(U ⊓ V) where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, Or.inl x.2.1⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma openIn_sup_eq_top (U V : Opens M) :
    openIn U (U ⊔ V) ⊔ openIn V (U ⊔ V) = ⊤ := by
  ext ⟨x, hx⟩
  exact ⟨fun _ ↦ trivial, fun _ ↦ hx⟩

private lemma openIn_inf_eq (U V : Opens M) :
    openIn U (U ⊔ V) ⊓ openIn V (U ⊔ V) = openIn (U ⊓ V) (U ⊔ V) := by
  ext ⟨x, hx⟩
  simp [openIn]

/-- A homeomorphism `e : X ≃ₜ Y` between Hausdorff spaces induces an isomorphism on compactly
supported singular cohomology. -/
private def compactSupportCohomologyIsoOfHomeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] (L : ModuleCat.{0} ℤ) (e : X ≃ₜ Y)
    (p : ℕ) :
    (TopCat.of X).compactSupportCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p ≅
      (TopCat.of Y).compactSupportCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p where
  hom := TopCat.compactSupportCohomologyExtend (f := TopCat.ofHom (e : C(X, Y)))
    e.isOpenEmbedding p
  inv := TopCat.compactSupportCohomologyExtend (f := TopCat.ofHom (e.symm : C(Y, X)))
    e.symm.isOpenEmbedding p
  hom_inv_id := by
    rw [← TopCat.compactSupportCohomologyExtend_comp e.isOpenEmbedding e.symm.isOpenEmbedding p
      (e.symm.isOpenEmbedding.comp e.isOpenEmbedding)]
    refine (TopCat.compactSupportCohomologyExtend_congr ?_ _ IsOpenEmbedding.id p).trans
      (TopCat.compactSupportCohomologyExtend_id p _)
    ext x
    exact e.symm_apply_apply x
  inv_hom_id := by
    rw [← TopCat.compactSupportCohomologyExtend_comp e.symm.isOpenEmbedding e.isOpenEmbedding p
      (e.isOpenEmbedding.comp e.symm.isOpenEmbedding)]
    refine (TopCat.compactSupportCohomologyExtend_congr ?_ _ IsOpenEmbedding.id p).trans
      (TopCat.compactSupportCohomologyExtend_id p _)
    ext y
    exact e.apply_symm_apply y

end OpenSubsets

/-! ### Vanishing of Compactly Supported Cohomology Above the Dimension -/

section Vanishing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For an open embedding `j : W → E` with convex range, `Hᵖ_c(W; L) = 0` for all `p ≠ n`. -/
private theorem isZero_compactSupportCohomology_of_convex {n : ℕ} (hn : finrank ℝ E = n)
    (L : ModuleCat.{0} ℤ) {W : Type} [TopologicalSpace W] {j : W → E}
    (hj : IsOpenEmbedding j) (hconv : Convex ℝ (range j)) {p : ℕ} (hp : p ≠ n) :
    IsZero ((TopCat.of W).compactSupportCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) := by
  rcases isEmpty_or_nonempty W with hW | ⟨⟨w₀⟩⟩
  · exact (TauCeti.isZero_singularCohomology_of_isEmpty _ ℤ L (TopCat.of W) p).of_iso
      (TopCat.compactSupportCohomologyIsoOfCompactSpace p)
  have hstar : StarConvex ℝ (j w₀) (range j) := hconv.starConvex (mem_range_self w₀)
  have hE0 : IsZero
      ((TopCat.of E).compactSupportCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) := by
    have hlin : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) =
        ModuleCat.instLinear := by
      cases (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ))
      cases (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ))
      congr
      funext X Y
      exact Subsingleton.elim _ _
    convert TopCat.isZero_compactSupportCohomology_euclidean
      (ModuleCat.of ℤ (ULift.{0} ℤ)) L (hn.symm ▸ hp)
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y ↦ ?_⟩
  suffices hzero : ∀ z : (TopCat.of W).compactSupportCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p, z = 0 by
    rw [hzero x, hzero y]
  intro z
  obtain ⟨K₀, -, a, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq z ⊥
  let j' : TopCat.of W ⟶ TopCat.of E := TopCat.ofHom ⟨j, hj.continuous⟩
  let S : Compacts (TopCat.of E) :=
    Compacts.starHull (E := E) ℝ (j w₀) (K₀.map j' j'.hom.continuous)
  have hS : (S : Set E) ⊆ range j := Compacts.starHull_subset hstar (mem_range_self w₀) (by
    rintro _ ⟨w, -, rfl⟩
    exact mem_range_self w)
  let K : Compacts (TopCat.of W) :=
    ⟨j ⁻¹' S, hj.isInducing.isCompact_preimage' S.isCompact hS⟩
  have hK₀K : K₀ ≤ K := fun w hw ↦
    Compacts.le_starHull (E := E) ℝ (j w₀) _ ⟨w, hw, rfl⟩
  have hKS : ((K.map j' j'.hom.continuous : Compacts (TopCat.of E)) : Set E) = S :=
    image_preimage_eq_of_subset hS
  have hSzero : IsZero ((TopPair.ofSubset (S : Set (TopCat.of E))ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) := by
    have := TauCeti.isIso_singularCohomologyMap_compl_of_starConvex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L
      (Compacts.starConvex_starHull (E := E) ℝ (j w₀) (K₀.map j' j'.hom.continuous))
      (Compacts.mem_starHull_self (E := E) ℝ (j w₀) (K₀.map j' j'.hom.continuous))
      S.isCompact.isBounded p
    have h2 : IsZero ((TopPair.ofSubset ({j w₀}ᶜ : Set (TopCat.of E))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :=
      hE0.of_iso (TopCat.compactSupportCohomologyEuclideanIso _ ℤ L (j w₀) p).symm
    exact h2.of_iso (asIso (TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
        (TopCat.mapsTo_id_compl_compacts
          (Compacts.singleton_le_starHull (E := E) ℝ (j w₀) _))) p)).symm
  have hKzero : IsZero ((TopPair.ofSubset (K : Set (TopCat.of W))ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) := by
    have h1 : IsZero ((TopPair.ofSubset ((K.map j' j'.hom.continuous : Compacts (TopCat.of E)) :
        Set (TopCat.of E))ᶜ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) := by
      simpa only [hKS] using hSzero
    exact h1.of_iso (TopCat.singularCohomologyComplCompactsMapIso _ ℤ L hj K p).symm
  have : Subsingleton ((TopPair.ofSubset (K : Set (TopCat.of W))ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :=
    ModuleCat.isZero_iff_subsingleton.1 hKzero
  have ha0 : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of W))
      (TopCat.mapsTo_id_compl_compacts hK₀K)) p a = 0 := Subsingleton.elim _ _
  rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p hK₀K, ha0,
    map_zero]

/-- **Vanishing of compactly supported cohomology above the manifold dimension**: for every
Hausdorff topological `n`-manifold `M` without boundary, abelian group `L`, and degree `p > n`,
`Hᵖ_c(M; L) = 0`. -/
theorem isZero_compactSupportCohomology_of_gt {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n) (L : ModuleCat.{0} ℤ) {p : ℕ}
    (hp : n < p) :
    IsZero ((TopCat.of M).compactSupportCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) := by
  have htop : ∀ q, n < q →
      IsZero (((Opens.toTopCat (TopCat.of M)).obj (⊤ : Opens M)).compactSupportCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q) := by
    refine open_induction_on_manifold (E := E)
      (fun W : Opens M ↦ ∀ q, n < q →
        IsZero (((Opens.toTopCat (TopCat.of M)).obj W).compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q)) ?_ ?_ ?_
    · rintro W ⟨j, hj, hconv⟩ q hq
      exact isZero_compactSupportCohomology_of_convex hn L hj hconv (by omega)
    · intro U V hU hV hI q hq
      let X := TopCat.of ↥(U ⊔ V)
      let U' : Opens X := openIn U (U ⊔ V)
      let V' : Opens X := openIn V (U ⊔ V)
      have hUV' : U' ⊔ V' = ⊤ := openIn_sup_eq_top U V
      have hU'0 : IsZero (((Opens.toTopCat X).obj U').compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q) :=
        (hU q hq).of_iso
          (compactSupportCohomologyIsoOfHomeomorph L (openInHomeomorph le_sup_left) q)
      have hV'0 : IsZero (((Opens.toTopCat X).obj V').compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q) :=
        (hV q hq).of_iso
          (compactSupportCohomologyIsoOfHomeomorph L (openInHomeomorph le_sup_right) q)
      have hI'0 : IsZero (((Opens.toTopCat X).obj (U' ⊓ V')).compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L (q + 1)) := by
        rw [openIn_inf_eq U V]
        exact (hI (q + 1) (by omega)).of_iso
          (compactSupportCohomologyIsoOfHomeomorph L
            (openInHomeomorph (inf_le_left.trans le_sup_left)) (q + 1))
      have hex := (ShortComplex.moduleCat_exact_iff _).1
        (TopCat.compactSupportCohomologyMayerVietoris_exact₃
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L U' V' hUV' q (q + 1) rfl)
      have : Subsingleton (((Opens.toTopCat X).obj U').compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q) := ModuleCat.isZero_iff_subsingleton.1 hU'0
      have : Subsingleton (((Opens.toTopCat X).obj V').compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q) := ModuleCat.isZero_iff_subsingleton.1 hV'0
      have : Subsingleton (((Opens.toTopCat X).obj (U' ⊓ V')).compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L (q + 1)) :=
        ModuleCat.isZero_iff_subsingleton.1 hI'0
      rw [ModuleCat.isZero_iff_subsingleton]
      refine ⟨fun x y ↦ ?_⟩
      suffices hzero : ∀ z : X.compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q, z = 0 by
        rw [hzero x, hzero y]
      intro z
      obtain ⟨w, hw⟩ := hex z (Subsingleton.elim _ _)
      have hw0 : w = 0 := by
        let A := ((Opens.toTopCat X).obj U').compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q
        let B := ((Opens.toTopCat X).obj V').compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q
        have h1 : (biprod.fst (X := A) (Y := B)) w = 0 := Subsingleton.elim _ _
        have h2 : (biprod.snd (X := A) (Y := B)) w = 0 := Subsingleton.elim _ _
        rw [← ModuleCat.biprod_inl_fst_add_inr_snd_apply (M := A) (N := B) w,
          h1, h2, map_zero, map_zero, add_zero]
      rw [← hw, hw0, map_zero]
    · intro ι _ _ _ U hUmono hU q hq
      let X := TopCat.of ↥(⨆ i, U i)
      let U' : ι → Opens X := fun i ↦ openIn (U i) (⨆ j, U j)
      have hU'mono : Monotone U' := fun i j hij x hx ↦ hUmono hij hx
      have hcover : ⨆ i, U' i = ⊤ := by
        ext ⟨x, hx⟩
        exact ⟨fun _ ↦ trivial, fun _ ↦ by simpa [U', openIn] using hx⟩
      rw [ModuleCat.isZero_iff_subsingleton]
      refine ⟨fun x y ↦ ?_⟩
      suffices hzero : ∀ z : X.compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q, z = 0 by
        rw [hzero x, hzero y]
      intro z
      obtain ⟨i, w, rfl⟩ :=
        TopCat.exists_compactSupportCohomologyExtend_eq_of_iSup_eq_top hU'mono hcover z
      have hi0 : IsZero (((Opens.toTopCat X).obj (U' i)).compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q) :=
        (hU i q hq).of_iso
          (compactSupportCohomologyIsoOfHomeomorph L (openInHomeomorph (le_iSup U i)) q)
      have : Subsingleton (((Opens.toTopCat X).obj (U' i)).compactSupportCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L q) := ModuleCat.isZero_iff_subsingleton.1 hi0
      rw [Subsingleton.elim w 0, map_zero]
  let e : ((Opens.toTopCat (TopCat.of M)).obj (⊤ : Opens M)) ≃ₜ M :=
    Homeomorph.Set.univ M
  exact (htop p hp).of_iso (compactSupportCohomologyIsoOfHomeomorph L e p).symm

end Vanishing

/-! ### Poincaré Duality for Arbitrary Oriented Manifolds -/

section PoincareDuality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Bijectivity of the Poincaré duality map is invariant under homeomorphisms. -/
private lemma bijective_dualityMap_of_homeomorph
    {U V : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace E U]
    [TopologicalSpace V] [T2Space V] [ChartedSpace E V]
    {n : ℕ} (hn : finrank ℝ E = n) (o : HomologicalOrientation V E n)
    (L : ModuleCat.{0} ℤ) (e : U ≃ₜ V) {p q : ℕ} (h : p + q = n)
    (hV : Function.Bijective (o.dualityMap hn L p q h)) :
    Function.Bijective ((o.comap e.isOpenEmbedding).dualityMap hn L p q h) := by
  have hnat := o.compactSupportCohomologyExtend_dualityMap hn L (j := (e : C(U, V)))
    e.isOpenEmbedding p q h
  have hiso₁ : IsIso (TopCat.compactSupportCohomologyExtend (f := TopCat.ofHom (e : C(U, V)))
      e.isOpenEmbedding p (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L)) :=
    (inferInstance : IsIso (compactSupportCohomologyIsoOfHomeomorph L e p).hom)
  have hiso₂ : IsIso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom (e : C(U, V)))) := by
    have hhom : TopCat.ofHom (e : C(U, V)) = (TopCat.isoOfHomeo e).hom := rfl
    rw [hhom]
    infer_instance
  have hisoV : IsIso (o.dualityMap hn L p q h) := (ConcreteCategory.isIso_iff_bijective _).2 hV
  have hiso_comp : IsIso ((o.comap e.isOpenEmbedding).dualityMap hn L p q h ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom (e : C(U, V)))) := by
    rw [← hnat]; infer_instance
  have hisoU : IsIso ((o.comap e.isOpenEmbedding).dualityMap hn L p q h) :=
    IsIso.of_isIso_comp_right _
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom (e : C(U, V))))
  exact (ConcreteCategory.isIso_iff_bijective _).1 hisoU

/-- Helper: scaling a `ℤ`-linear map by `(-1 : ℤ) ^ k` preserves bijectivity. -/
private lemma bijective_neg_one_pow_smul {A B : ModuleCat.{0} ℤ} (k : ℕ) (f : A ⟶ B)
    (hf : Function.Bijective f.hom) :
    Function.Bijective (((-1 : ℤ) ^ k • f).hom) := by
  have hsq : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hεB : ∀ y : B, ((-1 : ℤ) ^ k) • (((-1 : ℤ) ^ k) • y) = y := fun y ↦ by
    rw [← mul_smul, hsq, one_smul]
  refine ⟨fun x₁ x₂ hx ↦ hf.1 ?_, fun y ↦ ?_⟩
  · have h1 : ((-1 : ℤ) ^ k) • (f.hom x₁) = ((-1 : ℤ) ^ k) • (f.hom x₂) := hx
    have h2 := congrArg (((-1 : ℤ) ^ k) • ·) h1
    simpa only [hεB] using h2
  · obtain ⟨x, hx⟩ := hf.2 (((-1 : ℤ) ^ k) • y)
    refine ⟨x, ?_⟩
    change ((-1 : ℤ) ^ k) • (f.hom x) = y
    rw [hx, hεB]

/-- Extract `Function.Exact` from a `ShortComplex.Exact` in `ModuleCat ℤ`. -/
private lemma function_exact_of_shortComplex_exact {S : ShortComplex (ModuleCat.{0} ℤ)}
    (h : S.Exact) : Function.Exact S.f.hom S.g.hom := fun x ↦ by
  refine ⟨fun hx ↦ (ShortComplex.moduleCat_exact_iff S).1 h x hx, ?_⟩
  rintro ⟨y, rfl⟩
  have h0 := ConcreteCategory.congr_hom S.zero y
  simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h0

/-- `biprod.map` of two bijective morphisms in `ModuleCat ℤ` is bijective. -/
private lemma bijective_biprod_map {A₁ A₂ B₁ B₂ : ModuleCat.{0} ℤ}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂)
    (hf : Function.Bijective f.hom) (hg : Function.Bijective g.hom) :
    Function.Bijective (biprod.map f g).hom := by
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective _).2 hf
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective _).2 hg
  have hiso : IsIso (biprod.map f g) :=
    ⟨⟨biprod.map (inv f) (inv g),
      by apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp,
      by apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp⟩⟩
  exact (ConcreteCategory.isIso_iff_bijective _).1 hiso

/-- Binary open cover step for Poincaré duality via the five-lemma on the Mayer–Vietoris
ladder (Hatcher, Lemma 3.36). -/
private lemma bijective_dualityMap_of_sup_eq_top
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    {n : ℕ} (hn : finrank ℝ E = n) (o : HomologicalOrientation M E n)
    (L : ModuleCat.{0} ℤ) (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (hU : ∀ p q (h : p + q = n),
      Function.Bijective ((o.comap U.isOpenEmbedding').dualityMap hn L p q h))
    (hV : ∀ p q (h : p + q = n),
      Function.Bijective ((o.comap V.isOpenEmbedding').dualityMap hn L p q h))
    (hI : ∀ p q (h : p + q = n),
      Function.Bijective ((o.comap (U ⊓ V).isOpenEmbedding').dualityMap hn L p q h)) :
    ∀ p q (h : p + q = n), Function.Bijective (o.dualityMap hn L p q h) := by
  let X : TopCat.{0} := TopCat.of M
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hUVset : (U : Set M) ∪ (V : Set M) = Set.univ := by rw [← Opens.coe_sup, hUV]; rfl
  let D_UV (p q : ℕ) (h : p + q = n) :
      ((Opens.toTopCat X).obj (U ⊓ V)).compactSupportCohomology R ℤ L p ⟶
        (TopCat.toSSet.obj (TopCat.of ↥((U : Set M) ∩ (V : Set M)))).homology L q :=
    (o.comap (U ⊓ V).isOpenEmbedding').dualityMap hn L p q h
  let D_U (p q : ℕ) (h : p + q = n) :
      ((Opens.toTopCat X).obj U).compactSupportCohomology R ℤ L p ⟶
        (TopCat.toSSet.obj (TopCat.of ↥(U : Set M))).homology L q :=
    (o.comap U.isOpenEmbedding').dualityMap hn L p q h
  let D_V (p q : ℕ) (h : p + q = n) :
      ((Opens.toTopCat X).obj V).compactSupportCohomology R ℤ L p ⟶
        (TopCat.toSSet.obj (TopCat.of ↥(V : Set M))).homology L q :=
    (o.comap V.isOpenEmbedding').dualityMap hn L p q h
  let D_M (p q : ℕ) (h : p + q = n) :
      X.compactSupportCohomology R ℤ L p ⟶ (TopCat.toSSet.obj X).homology L q :=
    o.dualityMap hn L p q h
  let D_B (p q : ℕ) (h : p + q = n) := biprod.map (D_U p q h) (D_V p q h)
  have hD_B_bij : ∀ p q (h : p + q = n), Function.Bijective (D_B p q h).hom := fun p q h ↦
    bijective_biprod_map (D_U p q h) (D_V p q h) (hU p q h) (hV p q h)
  let ιU : C(↥U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιV : C(↥V, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιUV_U : C(↥(U ⊓ V), ↥U) :=
    ⟨fun x ↦ ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let ιUV_V : C(↥(U ⊓ V), ↥V) :=
    ⟨fun x ↦ ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hιUV_U : IsOpenEmbedding ιUV_U := Opens.isOpenEmbedding_of_le inf_le_left
  have hιUV_V : IsOpenEmbedding ιUV_V := Opens.isOpenEmbedding_of_le inf_le_right
  let incL := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_left (s := (U : Set M)) (t := (V : Set M)))))
  let incR := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_right (s := (U : Set M)) (t := (V : Set M)))))
  let subU := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set M)))
  let subV := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set M)))
  -- Square 1: `ToBiprod` commutes with duality on the nose.
  have hSq1 : ∀ p q (h : p + q = n),
      TopCat.compactSupportCohomologyMayerVietorisToBiprod (X := X) R ℤ L U V p ≫ D_B p q h =
        D_UV p q h ≫ SSet.mayerVietorisToBiprod L incL incR q := by
    intro p q h
    refine biprod.hom_ext _ _ ?_ ?_
    · dsimp only [D_B]
      rw [Category.assoc, biprod.map_fst,
        TopCat.compactSupportCohomologyMayerVietorisToBiprod_fst_assoc,
        Category.assoc, SSet.mayerVietorisToBiprod_fst]
      have hnat := (o.comap U.isOpenEmbedding').compactSupportCohomologyExtend_dualityMap hn L
        (j := ιUV_U) hιUV_U p q h
      have hcomap : (o.comap U.isOpenEmbedding').comap hιUV_U =
          o.comap (U ⊓ V).isOpenEmbedding' :=
        o.comap_comap_of_comp_eq U.isOpenEmbedding' hιUV_U (U ⊓ V).isOpenEmbedding' rfl
      rw [hcomap] at hnat
      exact hnat
    · dsimp only [D_B]
      rw [Category.assoc, biprod.map_snd,
        TopCat.compactSupportCohomologyMayerVietorisToBiprod_snd_assoc,
        Preadditive.neg_comp, Category.assoc, SSet.mayerVietorisToBiprod_snd, Preadditive.comp_neg]
      refine congrArg Neg.neg ?_
      have hnat := (o.comap V.isOpenEmbedding').compactSupportCohomologyExtend_dualityMap hn L
        (j := ιUV_V) hιUV_V p q h
      have hcomap : (o.comap V.isOpenEmbedding').comap hιUV_V =
          o.comap (U ⊓ V).isOpenEmbedding' :=
        o.comap_comap_of_comp_eq V.isOpenEmbedding' hιUV_V (U ⊓ V).isOpenEmbedding' rfl
      rw [hcomap] at hnat
      exact hnat
  -- Square 2: `FromBiprod` commutes with duality on the nose.
  have hSq2 : ∀ p q (h : p + q = n),
      TopCat.compactSupportCohomologyMayerVietorisFromBiprod (X := X) R ℤ L U V p ≫ D_M p q h =
        D_B p q h ≫ SSet.mayerVietorisFromBiprod L subU subV q := by
    intro p q h
    refine biprod.hom_ext' _ _ ?_ ?_
    · dsimp only [D_B]
      rw [TopCat.inl_compactSupportCohomologyMayerVietorisFromBiprod_assoc,
        biprod.inl_map_assoc, SSet.inl_mayerVietorisFromBiprod]
      exact o.compactSupportCohomologyExtend_dualityMap hn L (j := ιU) U.isOpenEmbedding' p q h
    · dsimp only [D_B]
      rw [TopCat.inr_compactSupportCohomologyMayerVietorisFromBiprod_assoc,
        biprod.inr_map_assoc, SSet.inr_mayerVietorisFromBiprod]
      exact o.compactSupportCohomologyExtend_dualityMap hn L (j := ιV) V.isOpenEmbedding' p q h
  intro p q h
  cases q with
  | zero =>
    have hf₂_surj : Function.Surjective
        (TopCat.compactSupportCohomologyMayerVietorisFromBiprod (X := X) R ℤ L U V p).hom := by
      have hex := (ShortComplex.moduleCat_exact_iff _).1
        (TopCat.compactSupportCohomologyMayerVietoris_exact₃ (X := X) R ℤ L U V hUV
          p (p + 1) rfl)
      have hzero : IsZero
          (((Opens.toTopCat X).obj (U ⊓ V)).compactSupportCohomology R ℤ L (p + 1)) :=
        isZero_compactSupportCohomology_of_gt (M := ↥(U ⊓ V)) (E := E) hn L (p := p + 1)
          (by omega)
      have : Subsingleton
          (((Opens.toTopCat X).obj (U ⊓ V)).compactSupportCohomology R ℤ L (p + 1)) :=
        ModuleCat.isZero_iff_subsingleton.1 hzero
      intro y
      exact hex y (Subsingleton.elim _ _)
    have hg₂_epi : Epi (SSet.mayerVietorisFromBiprod L subU subV 0) :=
      TopCat.epi_mayerVietorisFromBiprod_zero (X := X) (U := (U : Set M)) (V := (V : Set M))
        L hUVset
    have hg₂_surj : Function.Surjective (SSet.mayerVietorisFromBiprod L subU subV 0).hom :=
      (ModuleCat.epi_iff_surjective _).1 hg₂_epi
    have hf₁_ex : Function.Exact
        (TopCat.compactSupportCohomologyMayerVietorisToBiprod (X := X) R ℤ L U V p).hom
        (TopCat.compactSupportCohomologyMayerVietorisFromBiprod (X := X) R ℤ L U V p).hom :=
      function_exact_of_shortComplex_exact
        (TopCat.compactSupportCohomologyMayerVietoris_exact₂ (X := X) R ℤ L U V hUV p)
    have hg₁_ex : Function.Exact (SSet.mayerVietorisToBiprod L incL incR 0).hom
        (SSet.mayerVietorisFromBiprod L subU subV 0).hom :=
      function_exact_of_shortComplex_exact
        (TopCat.mayerVietoris_exact₂ (X := X) L U.isOpen V.isOpen hUVset 0)
    exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
      (f₁ := (TopCat.compactSupportCohomologyMayerVietorisToBiprod (X := X) R ℤ L U V p).hom)
      (f₂ := (TopCat.compactSupportCohomologyMayerVietorisFromBiprod (X := X) R ℤ L U V p).hom)
      (g₁ := (SSet.mayerVietorisToBiprod L incL incR 0).hom)
      (g₂ := (SSet.mayerVietorisFromBiprod L subU subV 0).hom)
      (i₁ := (D_UV p 0 h).hom)
      (i₂ := (D_B p 0 h).hom)
      (i₃ := (D_M p 0 h).hom)
      (hc₁ := by ext x; exact (ConcreteCategory.congr_hom (hSq1 p 0 h) x).symm)
      (hc₂ := by ext x; exact (ConcreteCategory.congr_hom (hSq2 p 0 h) x).symm)
      (hf₁ := hf₁_ex)
      (hg₁ := hg₁_ex)
      (hi₁ := (hI p 0 h).2)
      (hi₂ := hD_B_bij p 0 h)
      (hf₂ := hf₂_surj)
      (hg₂ := hg₂_surj)
  | succ q' =>
    have h' : (p + 1) + q' = n := by omega
    let ε : ℤ := (-1 : ℤ) ^ (p + 1)
    have hSq3 : D_M p (q' + 1) h ≫
          TopCat.mayerVietorisδ (X := X) L U.isOpen V.isOpen hUVset (q' + 1) q' rfl =
        TopCat.compactSupportCohomologyMayerVietorisδ (X := X) R ℤ L U V hUV p (p + 1) rfl ≫
          (ε • D_UV (p + 1) q' h') := by
      rw [Preadditive.comp_zsmul]
      exact MayerVietorisSign.dualityMap_comp_mayerVietorisδ hn o L U V hUV p q' h
    have hSq4 : (ε • D_UV (p + 1) q' h') ≫ SSet.mayerVietorisToBiprod L incL incR q' =
        TopCat.compactSupportCohomologyMayerVietorisToBiprod (X := X) R ℤ L U V (p + 1) ≫
          (ε • D_B (p + 1) q' h') := by
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, hSq1 (p + 1) q' h']
    have hf₁_ex : Function.Exact
        (TopCat.compactSupportCohomologyMayerVietorisToBiprod (X := X) R ℤ L U V p).hom
        (TopCat.compactSupportCohomologyMayerVietorisFromBiprod (X := X) R ℤ L U V p).hom :=
      function_exact_of_shortComplex_exact
        (TopCat.compactSupportCohomologyMayerVietoris_exact₂ (X := X) R ℤ L U V hUV p)
    have hf₂_ex : Function.Exact
        (TopCat.compactSupportCohomologyMayerVietorisFromBiprod (X := X) R ℤ L U V p).hom
        (TopCat.compactSupportCohomologyMayerVietorisδ (X := X) R ℤ L U V hUV
          p (p + 1) rfl).hom :=
      function_exact_of_shortComplex_exact
        (TopCat.compactSupportCohomologyMayerVietoris_exact₃ (X := X) R ℤ L U V hUV
          p (p + 1) rfl)
    have hf₃_ex : Function.Exact
        (TopCat.compactSupportCohomologyMayerVietorisδ (X := X) R ℤ L U V hUV
          p (p + 1) rfl).hom
        (TopCat.compactSupportCohomologyMayerVietorisToBiprod (X := X) R ℤ L U V
          (p + 1)).hom :=
      function_exact_of_shortComplex_exact
        (TopCat.compactSupportCohomologyMayerVietoris_exact₁ (X := X) R ℤ L U V hUV
          p (p + 1) rfl)
    have hg₁_ex : Function.Exact (SSet.mayerVietorisToBiprod L incL incR (q' + 1)).hom
        (SSet.mayerVietorisFromBiprod L subU subV (q' + 1)).hom :=
      function_exact_of_shortComplex_exact
        (TopCat.mayerVietoris_exact₂ (X := X) L U.isOpen V.isOpen hUVset (q' + 1))
    have hg₂_ex : Function.Exact (SSet.mayerVietorisFromBiprod L subU subV (q' + 1)).hom
        (TopCat.mayerVietorisδ (X := X) L U.isOpen V.isOpen hUVset (q' + 1) q' rfl).hom :=
      function_exact_of_shortComplex_exact
        (TopCat.mayerVietoris_exact₃ (X := X) L U.isOpen V.isOpen hUVset (q' + 1) q' rfl)
    have hg₃_ex : Function.Exact
        (TopCat.mayerVietorisδ (X := X) L U.isOpen V.isOpen hUVset (q' + 1) q' rfl).hom
        (SSet.mayerVietorisToBiprod L incL incR q').hom :=
      function_exact_of_shortComplex_exact
        (TopCat.mayerVietoris_exact₁ (X := X) L U.isOpen V.isOpen hUVset (q' + 1) q' rfl)
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (f₁ := (TopCat.compactSupportCohomologyMayerVietorisToBiprod (X := X) R ℤ L U V p).hom)
      (f₂ := (TopCat.compactSupportCohomologyMayerVietorisFromBiprod (X := X) R ℤ L U V p).hom)
      (f₃ := (TopCat.compactSupportCohomologyMayerVietorisδ (X := X) R ℤ L U V hUV
        p (p + 1) rfl).hom)
      (f₄ := (TopCat.compactSupportCohomologyMayerVietorisToBiprod (X := X) R ℤ L U V
        (p + 1)).hom)
      (g₁ := (SSet.mayerVietorisToBiprod L incL incR (q' + 1)).hom)
      (g₂ := (SSet.mayerVietorisFromBiprod L subU subV (q' + 1)).hom)
      (g₃ := (TopCat.mayerVietorisδ (X := X) L U.isOpen V.isOpen hUVset (q' + 1) q' rfl).hom)
      (g₄ := (SSet.mayerVietorisToBiprod L incL incR q').hom)
      (i₁ := (D_UV p (q' + 1) h).hom)
      (i₂ := (D_B p (q' + 1) h).hom)
      (i₃ := (D_M p (q' + 1) h).hom)
      (i₄ := (ε • D_UV (p + 1) q' h').hom)
      (i₅ := (ε • D_B (p + 1) q' h').hom)
      (hc₁ := by ext x; exact (ConcreteCategory.congr_hom (hSq1 p (q' + 1) h) x).symm)
      (hc₂ := by ext x; exact (ConcreteCategory.congr_hom (hSq2 p (q' + 1) h) x).symm)
      (hc₃ := by ext x; exact ConcreteCategory.congr_hom hSq3 x)
      (hc₄ := by ext x; exact ConcreteCategory.congr_hom hSq4 x)
      (hf₁ := hf₁_ex)
      (hf₂ := hf₂_ex)
      (hf₃ := hf₃_ex)
      (hg₁ := hg₁_ex)
      (hg₂ := hg₂_ex)
      (hg₃ := hg₃_ex)
      (hi₁ := (hI p (q' + 1) h).2)
      (hi₂ := hD_B_bij p (q' + 1) h)
      (hi₄ := bijective_neg_one_pow_smul (p + 1) (D_UV (p + 1) q' h') (hI (p + 1) q' h'))
      (hi₅ := (bijective_neg_one_pow_smul (p + 1) (D_B (p + 1) q' h') (hD_B_bij (p + 1) q' h')).1)

/-- Directed union step for Poincaré duality. -/
private lemma bijective_dualityMap_of_iSup_eq_top
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    {n : ℕ} (hn : finrank ℝ E = n) (o : HomologicalOrientation M E n)
    (L : ModuleCat.{0} ℤ) {ι : Type} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (U : ι → Opens M) (hUmono : Monotone U) (hcover : ⨆ i, U i = ⊤)
    (hU : ∀ i p q (h : p + q = n),
      Function.Bijective ((o.comap (U i).isOpenEmbedding').dualityMap hn L p q h)) :
    ∀ p q (h : p + q = n), Function.Bijective (o.dualityMap hn L p q h) := by
  let X : TopCat.{0} := TopCat.of M
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  intro p q h
  constructor
  · -- Injectivity via compact support of homology and directedness.
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨i, z, rfl⟩ :=
      TopCat.exists_compactSupportCohomologyExtend_eq_of_iSup_eq_top (X := X) hUmono hcover x
    let ιUi : C(↥(U i), M) := ⟨Subtype.val, continuous_subtype_val⟩
    have hnat_i := ConcreteCategory.congr_hom
      (o.compactSupportCohomologyExtend_dualityMap hn L (j := ιUi)
        (U i).isOpenEmbedding' p q h) z
    have hDz_zero : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom ιUi)
        ((o.comap (U i).isOpenEmbedding').dualityMap hn L p q h z) = 0 :=
      hnat_i.symm.trans hx
    obtain ⟨K, hK, y, hy⟩ := TauCeti.exists_isCompact_singularHomologyMap_subtypeVal_eq L q
      ((o.comap (U i).isOpenEmbedding').dualityMap hn L p q h z)
    let K' : Set M := (Subtype.val : ↥(U i) → M) '' K
    have hK' : IsCompact K' := hK.image continuous_subtype_val
    let fK : C(↥K, ↥K') := ⟨fun a ↦ ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    let y' := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
      (TopCat.ofHom fK) y
    have hy'_zero : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom (ContinuousMap.subtypeVal K')) y' = 0 := by
      have hcomp : TopCat.ofHom fK ≫ TopCat.ofHom (ContinuousMap.subtypeVal K') =
          TopCat.ofHom (ContinuousMap.subtypeVal K) ≫ TopCat.ofHom ιUi := rfl
      have h1 := ConcreteCategory.congr_hom
        (Functor.map_comp ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L)
          (TopCat.ofHom fK) (TopCat.ofHom (ContinuousMap.subtypeVal K'))) y
      have h2 := ConcreteCategory.congr_hom
        (Functor.map_comp ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L)
          (TopCat.ofHom (ContinuousMap.subtypeVal K)) (TopCat.ofHom ιUi)) y
      simp only [ConcreteCategory.comp_apply] at h1 h2
      rw [← h1, hcomp, h2, hy, hDz_zero]
    obtain ⟨C, hC, hK'C, hCzero⟩ :=
      TauCeti.exists_isCompact_singularHomologyMap_inclusion_eq_zero L q hK' y' hy'_zero
    obtain ⟨j₀, hj₀⟩ :=
      Compacts.exists_subset_of_iSup_eq_top hUmono.directed_le hcover ⟨C, hC⟩
    obtain ⟨j, hij, hj₀j⟩ := exists_ge_ge i j₀
    have hCUj : C ⊆ (U j : Set M) := hj₀.trans (hUmono hj₀j)
    let gij : C(↥(U i), ↥(U j)) := ContinuousMap.inclusion (hUmono hij)
    have hgij_open : IsOpenEmbedding gij := Opens.isOpenEmbedding_of_le (hUmono hij)
    let fCUj : C(↥C, ↥(U j)) :=
      ⟨fun c ↦ ⟨c.1, hCUj c.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hpush_zero : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom gij) ((o.comap (U i).isOpenEmbedding').dualityMap hn L p q h z) = 0 := by
      have hfac : TopCat.ofHom (ContinuousMap.subtypeVal K) ≫ TopCat.ofHom gij =
          TopCat.ofHom fK ≫ TopCat.ofHom (ContinuousMap.inclusion hK'C) ≫
            TopCat.ofHom fCUj := rfl
      rw [← hy]
      have h1 := ConcreteCategory.congr_hom
        (Functor.map_comp ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L)
          (TopCat.ofHom (ContinuousMap.subtypeVal K)) (TopCat.ofHom gij)) y
      have h2 := ConcreteCategory.congr_hom
        (Functor.map_comp ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L)
          (TopCat.ofHom fK)
          (TopCat.ofHom (ContinuousMap.inclusion hK'C) ≫ TopCat.ofHom fCUj)) y
      have h3 := ConcreteCategory.congr_hom
        (Functor.map_comp ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L)
          (TopCat.ofHom (ContinuousMap.inclusion hK'C)) (TopCat.ofHom fCUj)) y'
      simp only [ConcreteCategory.comp_apply] at h1 h2 h3
      rw [← h1, hfac, h2]
      change ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom (ContinuousMap.inclusion hK'C) ≫ TopCat.ofHom fCUj) y' = 0
      rw [h3, hCzero, map_zero]
    have hnat_ij := ConcreteCategory.congr_hom
      ((o.comap (U j).isOpenEmbedding').compactSupportCohomologyExtend_dualityMap hn L
        (j := gij) hgij_open p q h) z
    have hcomap_ij : (o.comap (U j).isOpenEmbedding').comap hgij_open =
        o.comap (U i).isOpenEmbedding' :=
      o.comap_comap_of_comp_eq (U j).isOpenEmbedding' hgij_open (U i).isOpenEmbedding' rfl
    rw [hcomap_ij] at hnat_ij
    have hext_ij_zero : TopCat.compactSupportCohomologyExtend (f := TopCat.ofHom gij)
        hgij_open p (R := R) (k := ℤ) (M := L) z = 0 :=
      (hU j p q h).1 (by rw [map_zero]; exact hnat_ij.trans hpush_zero)
    let ιUj : C(↥(U j), M) := ⟨Subtype.val, continuous_subtype_val⟩
    have hext_comp := TopCat.compactSupportCohomologyExtend_comp (R := R) (k := ℤ) (M := L)
      (f := TopCat.ofHom gij) (g := TopCat.ofHom ιUj)
      hgij_open (U j).isOpenEmbedding' p ((U j).isOpenEmbedding'.comp hgij_open)
    have hext_congr := TopCat.compactSupportCohomologyExtend_congr (R := R) (k := ℤ) (M := L)
      (show TopCat.ofHom gij ≫ TopCat.ofHom ιUj = TopCat.ofHom ιUi from rfl)
      ((U j).isOpenEmbedding'.comp hgij_open) (U i).isOpenEmbedding' p
    have hcomp_z : TopCat.compactSupportCohomologyExtend (f := TopCat.ofHom ιUj)
        (U j).isOpenEmbedding' p (R := R) (k := ℤ) (M := L)
        (TopCat.compactSupportCohomologyExtend (f := TopCat.ofHom gij)
          hgij_open p (R := R) (k := ℤ) (M := L) z) =
        TopCat.compactSupportCohomologyExtend (f := TopCat.ofHom ιUi)
          (U i).isOpenEmbedding' p (R := R) (k := ℤ) (M := L) z :=
      ConcreteCategory.congr_hom (hext_comp.symm.trans hext_congr) z
    exact hcomp_z.symm.trans (by rw [hext_ij_zero, map_zero])
  · -- Surjectivity via compact support of homology.
    intro α
    obtain ⟨K, hK, y, hy⟩ :=
      TauCeti.exists_isCompact_singularHomologyMap_subtypeVal_eq L q α
    obtain ⟨i, hi⟩ :=
      Compacts.exists_subset_of_iSup_eq_top hUmono.directed_le hcover ⟨K, hK⟩
    let fKUi : C(↥K, ↥(U i)) :=
      ⟨fun a ↦ ⟨a.1, hi a.2⟩, continuous_subtype_val.subtype_mk _⟩
    let β := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
      (TopCat.ofHom fKUi) y
    obtain ⟨z, hz⟩ := (hU i p q h).2 β
    let ιUi : C(↥(U i), M) := ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨TopCat.compactSupportCohomologyExtend (f := TopCat.ofHom ιUi)
      (U i).isOpenEmbedding' p z, ?_⟩
    have hnat_i := ConcreteCategory.congr_hom
      (o.compactSupportCohomologyExtend_dualityMap hn L (j := ιUi)
        (U i).isOpenEmbedding' p q h) z
    simp only [ConcreteCategory.comp_apply] at hnat_i
    rw [hnat_i, hz]
    have h1 := ConcreteCategory.congr_hom
      (Functor.map_comp ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L)
        (TopCat.ofHom fKUi) (TopCat.ofHom ιUi)) y
    simp only [ConcreteCategory.comp_apply] at h1
    rw [← h1]
    exact hy

/-- **Poincaré duality for arbitrary oriented topological manifolds** (Hatcher, Theorem 3.35):
for every Hausdorff oriented $n$-manifold $M$ without boundary (not necessarily compact or
second-countable), every $\mathbb{Z}$-module $L$, and all $p + q = n$, the duality map
$D_M \colon H^p_c(M; L) \to H_q(M; L)$ is bijective. -/
theorem bijective_dualityMap
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    {n : ℕ} (hn : finrank ℝ E = n) (o : HomologicalOrientation M E n)
    (L : ModuleCat.{0} ℤ) (p q : ℕ) (h : p + q = n) :
    Function.Bijective (o.dualityMap hn L p q h) := by
  have htop : ∀ p' q' (h' : p' + q' = n),
      Function.Bijective
        ((o.comap (⊤ : Opens M).isOpenEmbedding').dualityMap hn L p' q' h') := by
    refine open_induction_on_manifold (M := M) (E := E)
      (fun W ↦ ∀ p' q' (h' : p' + q' = n),
        Function.Bijective ((o.comap W.isOpenEmbedding').dualityMap hn L p' q' h'))
      ?_ ?_ ?_
    · rintro W ⟨j, hj, hconv⟩ p' q' h'
      exact (o.comap W.isOpenEmbedding').bijective_dualityMap_of_convex hn L h' hj hconv
    · intro U V hU hV hI
      let oUV := o.comap (U ⊔ V).isOpenEmbedding'
      let U' : Opens ↥(U ⊔ V) := openIn U (U ⊔ V)
      let V' : Opens ↥(U ⊔ V) := openIn V (U ⊔ V)
      refine bijective_dualityMap_of_sup_eq_top hn oUV L U' V' (openIn_sup_eq_top U V) ?_ ?_ ?_
      · intro p' q' h'
        have hcomp : oUV.comap U'.isOpenEmbedding' =
            (o.comap U.isOpenEmbedding').comap (openInHomeomorph le_sup_left).isOpenEmbedding := by
          rw [o.comap_comap_of_comp_eq (U ⊔ V).isOpenEmbedding' U'.isOpenEmbedding'
            (U.isOpenEmbedding'.comp (openInHomeomorph le_sup_left).isOpenEmbedding) rfl,
            o.comap_comap]
        rw [hcomp]
        exact bijective_dualityMap_of_homeomorph hn (o.comap U.isOpenEmbedding') L
          (openInHomeomorph le_sup_left) h' (hU p' q' h')
      · intro p' q' h'
        have hcomp : oUV.comap V'.isOpenEmbedding' =
            (o.comap V.isOpenEmbedding').comap
              (openInHomeomorph le_sup_right).isOpenEmbedding := by
          rw [o.comap_comap_of_comp_eq (U ⊔ V).isOpenEmbedding' V'.isOpenEmbedding'
            (V.isOpenEmbedding'.comp (openInHomeomorph le_sup_right).isOpenEmbedding) rfl,
            o.comap_comap]
        rw [hcomp]
        exact bijective_dualityMap_of_homeomorph hn (o.comap V.isOpenEmbedding') L
          (openInHomeomorph le_sup_right) h' (hV p' q' h')
      · intro p' q' h'
        have hcomp : oUV.comap (U' ⊓ V').isOpenEmbedding' =
            (o.comap (U ⊓ V).isOpenEmbedding').comap
              (openInInfHomeomorph U V).isOpenEmbedding := by
          rw [o.comap_comap_of_comp_eq (U ⊔ V).isOpenEmbedding' (U' ⊓ V').isOpenEmbedding'
            ((U ⊓ V).isOpenEmbedding'.comp (openInInfHomeomorph U V).isOpenEmbedding) rfl,
            o.comap_comap]
        rw [hcomp]
        exact bijective_dualityMap_of_homeomorph hn (o.comap (U ⊓ V).isOpenEmbedding') L
          (openInInfHomeomorph U V) h' (hI p' q' h')
    · intro ι _ _ _ U hUmono hU
      let oS := o.comap (⨆ i, U i).isOpenEmbedding'
      let U' : ι → Opens ↥(⨆ i, U i) := fun i ↦ openIn (U i) (⨆ j, U j)
      have hU'mono : Monotone U' := fun i j hij x hx ↦ hUmono hij hx
      have hcover : ⨆ i, U' i = ⊤ := by
        ext ⟨x, hx⟩
        exact ⟨fun _ ↦ trivial, fun _ ↦ by simpa [U', openIn] using hx⟩
      refine bijective_dualityMap_of_iSup_eq_top hn oS L U' hU'mono hcover ?_
      intro i p' q' h'
      have hcomp : oS.comap (U' i).isOpenEmbedding' =
          (o.comap (U i).isOpenEmbedding').comap
            (openInHomeomorph (le_iSup U i)).isOpenEmbedding := by
        rw [o.comap_comap_of_comp_eq (⨆ j, U j).isOpenEmbedding' (U' i).isOpenEmbedding'
          ((U i).isOpenEmbedding'.comp (openInHomeomorph (le_iSup U i)).isOpenEmbedding) rfl,
          o.comap_comap]
      rw [hcomp]
      exact bijective_dualityMap_of_homeomorph hn (o.comap (U i).isOpenEmbedding') L
        (openInHomeomorph (le_iSup U i)) h' (hU i p' q' h')
  let e : M ≃ₜ ↥(⊤ : Opens M) := (Homeomorph.Set.univ M).symm
  have hM : o = (o.comap (⊤ : Opens M).isOpenEmbedding').comap e.isOpenEmbedding := by
    rw [o.comap_comap_of_comp_eq (⊤ : Opens M).isOpenEmbedding' e.isOpenEmbedding
      IsOpenEmbedding.id rfl, o.comap_id]
  rw [hM]
  exact bijective_dualityMap_of_homeomorph hn (o.comap (⊤ : Opens M).isOpenEmbedding') L e h
    (htop p q h)

/-- **Poincaré duality isomorphism** $H^p_c(M; L) \cong H_q(M; L)$ for $p + q = n$ on any
Hausdorff oriented $n$-manifold $M$ without boundary. -/
def dualityIso
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    {n : ℕ} (hn : finrank ℝ E = n) (o : HomologicalOrientation M E n)
    (L : ModuleCat.{0} ℤ) (p q : ℕ) (h : p + q = n) :
    (TopCat.of M).compactSupportCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of M) :=
  have : IsIso (o.dualityMap hn L p q h) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_dualityMap hn o L p q h)
  asIso (o.dualityMap hn L p q h)

end PoincareDuality

/-! ### Pullback of a Homological Orientation along a Local Homeomorphism -/

section OrientationPullback

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Transport of local orientations along an open embedding `j : M → N` intertwines
`localOrientationEquiv`. -/
private lemma localOrientationTransport_localOrientationEquiv
    {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
    {d : ℕ} {j : M → N} (hj : IsOpenEmbedding j)
    {x y : FundamentalGroupoid M} (f : x ⟶ y) (z : LocalOrientation M x.as d) :
    localOrientationTransport N E d ((FundamentalGroupoid.map ⟨j, hj.continuous⟩).map f)
        (hj.localOrientationEquiv x.as d z) =
      hj.localOrientationEquiv y.as d (localOrientationTransport M E d f z) := by
  apply Subtype.ext
  have h : (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) hj y.as d).hom
      (localHomologyTransport (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d f z.val) =
      localHomologyTransport (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) N E d
        ((FundamentalGroupoid.map ⟨j, hj.continuous⟩).map f)
        ((localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) hj x.as d).hom z.val) :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom
        (localHomologyTransport_comp_localHomologyIsoOfIsOpenEmbedding_hom
          (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (E := E) hj d f) z.val).trans
        (ConcreteCategory.comp_apply _ _ _))
  exact (coe_localOrientationTransport N E d
      ((FundamentalGroupoid.map ⟨j, hj.continuous⟩).map f)
      (hj.localOrientationEquiv x.as d z)).trans
    ((congrArg (localHomologyTransport (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) N E d
      ((FundamentalGroupoid.map ⟨j, hj.continuous⟩).map f))
      (IsOpenEmbedding.coe_localOrientationEquiv hj x.as z)).trans
      (h.symm.trans
        ((congrArg (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) hj y.as d).hom
          (coe_localOrientationTransport M E d f z).symm).trans
          (IsOpenEmbedding.coe_localOrientationEquiv hj y.as _).symm)))

/-- Local open-embedding witness for a local homeomorphism `f : M → N` at `x : M`. -/
private lemma exists_opens_isOpenEmbedding
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {f : M → N} (hf : IsLocalHomeomorph f) (x : M) :
    ∃ U : TopologicalSpace.Opens M, x ∈ U ∧ IsOpenEmbedding (fun y : U ↦ f y.1) := by
  obtain ⟨e, hx, he⟩ := hf x
  refine ⟨⟨e.source, e.open_source⟩, hx, ?_⟩
  subst he
  exact e.isOpenEmbedding_restrict

/-- The local orientation pulled back at `x ∈ U` via an open set `U` on which `f|_U` is an open
embedding is independent of `U`. -/
private lemma localOrientation_pullback_indep
    {M N : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
    {d : ℕ} {f : M → N} {U₁ U₂ : TopologicalSpace.Opens M}
    (hf₁ : IsOpenEmbedding (fun y : U₁ ↦ f y.1))
    (hf₂ : IsOpenEmbedding (fun y : U₂ ↦ f y.1))
    {x : M} (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂) (z : LocalOrientation N (f x) d) :
    U₁.isOpenEmbedding'.localOrientationEquiv ⟨x, hx₁⟩ d
        ((hf₁.localOrientationEquiv ⟨x, hx₁⟩ d).symm z) =
      U₂.isOpenEmbedding'.localOrientationEquiv ⟨x, hx₂⟩ d
        ((hf₂.localOrientationEquiv ⟨x, hx₂⟩ d).symm z) := by
  let W : TopologicalSpace.Opens M := U₁ ⊓ U₂
  have hxW : x ∈ W := ⟨hx₁, hx₂⟩
  have hj₁ : IsOpenEmbedding (TopologicalSpace.Opens.inclusion (inf_le_left : W ≤ U₁)) :=
    TopologicalSpace.Opens.isOpenEmbedding_of_le inf_le_left
  have hj₂ : IsOpenEmbedding (TopologicalSpace.Opens.inclusion (inf_le_right : W ≤ U₂)) :=
    TopologicalSpace.Opens.isOpenEmbedding_of_le inf_le_right
  have hfW : IsOpenEmbedding (fun y : W ↦ f y.1) := hf₁.comp hj₁
  have hside (U : TopologicalSpace.Opens M) (hWU : W ≤ U)
      (hj : IsOpenEmbedding (TopologicalSpace.Opens.inclusion hWU))
      (hfU : IsOpenEmbedding (fun y : U ↦ f y.1)) (hxU : x ∈ U) :
      U.isOpenEmbedding'.localOrientationEquiv ⟨x, hxU⟩ d
          ((hfU.localOrientationEquiv ⟨x, hxU⟩ d).symm z) =
        W.isOpenEmbedding'.localOrientationEquiv ⟨x, hxW⟩ d
          ((hfW.localOrientationEquiv ⟨x, hxW⟩ d).symm z) := by
    have hcomp_val : U.isOpenEmbedding'.comp hj = W.isOpenEmbedding' := rfl
    have hcomp_f : hfU.comp hj = hfW := rfl
    have h1 := IsOpenEmbedding.localOrientationEquiv_trans hj U.isOpenEmbedding' ⟨x, hxW⟩ d
    have h2 := IsOpenEmbedding.localOrientationEquiv_trans hj hfU ⟨x, hxW⟩ d
    have hsymm : ((hfW.localOrientationEquiv ⟨x, hxW⟩ d).symm z) =
        (hj.localOrientationEquiv ⟨x, hxW⟩ d).symm
          ((hfU.localOrientationEquiv ⟨x, hxU⟩ d).symm z) := by
      rw [← hcomp_f, ← h2]
      rfl
    rw [hsymm, ← hcomp_val, ← h1]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (hside U₁ inf_le_left hj₁ hf₁ hx₁).trans (hside U₂ inf_le_right hj₂ hf₂ hx₂).symm

/-- Linear subpath of `γ : Path x y` between parameters `a, b ∈ I`. -/
private def linearSubpath {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (a b : I) : Path (γ a) (γ b) where
  toFun t := γ ⟨(1 - (t : ℝ)) * a + t * b,
    ⟨by nlinarith [t.2.1, t.2.2, a.2.1, b.2.1],
     by nlinarith [t.2.1, t.2.2, a.2.2, b.2.2]⟩⟩
  continuous_toFun := γ.continuous.comp <| Continuous.subtype_mk (by fun_prop) _
  source' := by
    congr 1
    apply Subtype.ext
    simp
  target' := by
    congr 1
    apply Subtype.ext
    simp

/-- Splitting `[0, (k+1)/(N+1)]` into `[0, k/(N+1)]` followed by `[k/(N+1), (k+1)/(N+1)]` is
homotopic rel endpoints. -/
private lemma linearSubpath_split_homotopic {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (N k : ℕ) (hk : k + 1 ≤ N + 1) :
    let a : I := ⟨0, by norm_num, by norm_num⟩
    let b : I := ⟨(k : ℝ) / (N + 1 : ℝ), by positivity, by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_of_succ_le hk⟩
    let c : I := ⟨((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ), by positivity, by
      rw [div_le_one (by positivity)]; exact_mod_cast hk⟩
    Path.Homotopic (linearSubpath γ a c) ((linearSubpath γ a b).trans (linearSubpath γ b c)) := by
  intro a b c
  let g : I → ℝ := fun t ↦
    if (t : ℝ) ≤ 1 / 2 then (2 * (t : ℝ) * (k : ℝ)) / (k + 1 : ℝ)
    else ((k : ℝ) + (2 * (t : ℝ) - 1)) / (k + 1 : ℝ)
  have hg_mem : ∀ t : I, g t ∈ I := fun t ↦ by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [g, ht, ↓reduceIte, Set.mem_Icc]
      refine ⟨div_nonneg (mul_nonneg (mul_nonneg (by norm_num) t.2.1) (Nat.cast_nonneg k))
        (by positivity), ?_⟩
      rw [div_le_one (by positivity)]
      have h2t : 2 * (t : ℝ) ≤ 1 := by linarith
      nlinarith [t.2.1, Nat.cast_nonneg (α := ℝ) k]
    · simp only [g, ht, ↓reduceIte, Set.mem_Icc]
      refine ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity), ?_⟩
      rw [div_le_one (by positivity)]
      linarith [t.2.2]
  let f : I → I := fun t ↦ ⟨g t, hg_mem t⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const ?_
    intro t ht
    rw [ht]
    ring
  have hf0 : f 0 = 0 := by
    apply Subtype.ext
    change g 0 = 0
    simp [g]
  have hf1 : f 1 = 1 := by
    apply Subtype.ext
    change g 1 = 1
    have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [g, Set.Icc.coe_one, h1, ↓reduceIte]
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hrep : (linearSubpath γ a c).reparam f hf_cont hf0 hf1 =
      (linearSubpath γ a b).trans (linearSubpath γ b c) := by
    ext t
    change linearSubpath γ a c (f t) = ((linearSubpath γ a b).trans (linearSubpath γ b c)) t
    rw [Path.trans_apply]
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dite_eq_left ht]
      change γ _ = γ _
      congr 1
      apply Subtype.ext
      change (1 - g t) * (a : ℝ) + g t * (c : ℝ) =
        (1 - 2 * (t : ℝ)) * (a : ℝ) + (2 * (t : ℝ)) * (b : ℝ)
      simp only [g, ht, ↓reduceIte, a, b, c, Nat.cast_add, Nat.cast_one]
      field_simp [hN, hk1]
      ring
    · rw [dite_eq_right ht]
      change γ _ = γ _
      congr 1
      apply Subtype.ext
      change (1 - g t) * (a : ℝ) + g t * (c : ℝ) =
        (1 - (2 * (t : ℝ) - 1)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ)
      simp only [g, ht, ↓reduceIte, a, b, c, Nat.cast_add, Nat.cast_one]
      field_simp [hN, hk1]
      ring
  rw [← hrep]
  exact ⟨Path.Homotopy.reparam (linearSubpath γ a c) f hf_cont hf0 hf1⟩

/-- Helper to transport local orientation transport across `Path.cast`. -/
private lemma localOrientationTransport_cast
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] {d : ℕ}
    {x x' y y' : M} (hx : x' = x) (hy : y' = y) (γ : Path x y)
    (o : ∀ z : M, LocalOrientation M z d)
    (h : localOrientationTransport M E d (Path.Homotopic.Quotient.mk γ) (o x) = o y) :
    localOrientationTransport M E d (Path.Homotopic.Quotient.mk (γ.cast hx hy)) (o x') =
      o y' := by
  subst hx
  subst hy
  exact h

/-- **Pullback of a homological orientation along a local homeomorphism**: if $f \colon M \to N$
is a local homeomorphism between Hausdorff manifolds modelled on $E$, any homological orientation
of $N$ in degree $d$ pulls back to a homological orientation of $M$ in degree $d$. -/
def homologicalOrientationComapOfIsLocalHomeomorph
    {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
    {d : ℕ} {f : M → N} (hf : IsLocalHomeomorph f) (o : HomologicalOrientation N E d) :
    HomologicalOrientation M E d := by
  let U_of (x : M) : TopologicalSpace.Opens M := (exists_opens_isOpenEmbedding hf x).choose
  have hU_mem (x : M) : x ∈ U_of x := (exists_opens_isOpenEmbedding hf x).choose_spec.1
  have hU_emb (x : M) : IsOpenEmbedding (fun y : U_of x ↦ f y.1) :=
    (exists_opens_isOpenEmbedding hf x).choose_spec.2
  let toFun (x : M) : LocalOrientation M x d :=
    (U_of x).isOpenEmbedding'.localOrientationEquiv ⟨x, hU_mem x⟩ d
      (((hU_emb x).localOrientationEquiv ⟨x, hU_mem x⟩ d).symm (o (f x)))
  have htoFun_eq : ∀ (U : TopologicalSpace.Opens M)
      (hfU : IsOpenEmbedding (fun y : U ↦ f y.1)) {x : M} (hx : x ∈ U),
      toFun x = U.isOpenEmbedding'.localOrientationEquiv ⟨x, hx⟩ d
        ((hfU.localOrientationEquiv ⟨x, hx⟩ d).symm (o (f x))) := fun U hfU {x} hx ↦
    localOrientation_pullback_indep (hU_emb x) hfU (hU_mem x) hx (o (f x))
  have hsub : ∀ {x y : M} (γ : Path x y) (U : TopologicalSpace.Opens M)
      (hfU : IsOpenEmbedding (fun z : U ↦ f z.1)) (hγ : ∀ t, γ t ∈ U),
      localOrientationTransport M E d (Path.Homotopic.Quotient.mk γ) (toFun x) = toFun y := by
    intro x y γ U hfU hγ
    have hx : x ∈ U := γ.source ▸ hγ 0
    have hy : y ∈ U := γ.target ▸ hγ 1
    let oU : HomologicalOrientation ↥U E d := o.comap hfU
    let γU : Path (⟨x, hx⟩ : U) (⟨y, hy⟩ : U) :=
      { toFun := fun t ↦ ⟨γ t, hγ t⟩
        continuous_toFun := γ.continuous.subtype_mk hγ
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have hmap : (FundamentalGroupoid.map ⟨Subtype.val, continuous_subtype_val⟩).map
        (Path.Homotopic.Quotient.mk γU :
          FundamentalGroupoid.mk (⟨x, hx⟩ : U) ⟶ FundamentalGroupoid.mk (⟨y, hy⟩ : U)) =
        (Path.Homotopic.Quotient.mk γ :
          FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) := by
      have hcod : γU.map continuous_subtype_val = γ := by ext t; rfl
      exact (Path.Homotopic.Quotient.mk_map γU ⟨Subtype.val, continuous_subtype_val⟩).symm.trans
        (congrArg Path.Homotopic.Quotient.mk hcod)
    have htr := localOrientationTransport_localOrientationEquiv (E := E) U.isOpenEmbedding'
      (Path.Homotopic.Quotient.mk γU) (oU ⟨x, hx⟩)
    rw [oU.localOrientationTransport_apply] at htr
    rw [htoFun_eq U hfU hx, htoFun_eq U hfU hy,
      ← HomologicalOrientation.comap_apply o hfU ⟨x, hx⟩,
      ← HomologicalOrientation.comap_apply o hfU ⟨y, hy⟩]
    exact (congrArg (fun p ↦ localOrientationTransport M E d p _) hmap.symm).trans htr
  refine ⟨toFun, ?_⟩
  intro x y q
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  have hcov : (Set.univ : Set I) ⊆ ⋃ t : I, γ ⁻¹' (U_of (γ t) : Set M) := fun t _ ↦
    Set.mem_iUnion.2 ⟨t, hU_mem (γ t)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun t : I ↦ (U_of (γ t)).isOpen.preimage γ.continuous) hcov
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let pt (k : ℕ) (hk : k ≤ N + 1) : I :=
    ⟨(k : ℝ) / (N + 1 : ℝ), by positivity, by
      rw [div_le_one (by positivity)]; exact_mod_cast hk⟩
  have h0 : pt 0 (Nat.zero_le _) = 0 := by apply Subtype.ext; simp [pt]
  have h1 : pt (N + 1) le_rfl = 1 := by
    apply Subtype.ext
    simp only [pt, Nat.cast_add, Nat.cast_one, Set.Icc.coe_one]
    exact div_self (by positivity)
  have hind : ∀ k (hk : k ≤ N + 1),
      localOrientationTransport M E d
        (Path.Homotopic.Quotient.mk (linearSubpath γ 0 (pt k hk)))
        (toFun (γ 0)) = toFun (γ (pt k hk)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : linearSubpath γ 0 (pt 0 hk) = (Path.refl (γ 0)).cast rfl (by rw [h0]) := by
        ext t
        change γ _ = γ 0
        congr 1
        apply Subtype.ext
        simp [pt]
      rw [heq]
      have hid := congrFun (congrArg DFunLike.coe
        (localOrientationTransport_id M E d (FundamentalGroupoid.mk (γ 0)))) (toFun (γ 0))
      exact localOrientationTransport_cast (E := E) rfl (by rw [h0]) (Path.refl (γ 0)) toFun hid
    | succ k ih =>
      intro hk
      have hk0 : k ≤ N + 1 := Nat.le_of_succ_le hk
      let q01 : FundamentalGroupoid.mk (γ 0) ⟶ FundamentalGroupoid.mk (γ (pt (k + 1) hk)) :=
        Path.Homotopic.Quotient.mk (linearSubpath γ 0 (pt (k + 1) hk))
      let q0k : FundamentalGroupoid.mk (γ 0) ⟶ FundamentalGroupoid.mk (γ (pt k hk0)) :=
        Path.Homotopic.Quotient.mk (linearSubpath γ 0 (pt k hk0))
      let qk1 : FundamentalGroupoid.mk (γ (pt k hk0)) ⟶
          FundamentalGroupoid.mk (γ (pt (k + 1) hk)) :=
        Path.Homotopic.Quotient.mk (linearSubpath γ (pt k hk0) (pt (k + 1) hk))
      have hsplit : q01 = q0k ≫ qk1 := by
        change Path.Homotopic.Quotient.mk _ =
          Path.Homotopic.Quotient.mk
            ((linearSubpath γ 0 (pt k hk0)).trans
              (linearSubpath γ (pt k hk0) (pt (k + 1) hk)))
        exact Path.Homotopic.Quotient.eq.2 (linearSubpath_split_homotopic γ N k hk)
      change localOrientationTransport M E d q01 _ = _
      rw [hsplit, localOrientationTransport_comp, Equiv.trans_apply, ih hk0]
      obtain ⟨t₀, ht₀⟩ := hleb (pt k hk0) (Set.mem_univ _)
      refine hsub (linearSubpath γ (pt k hk0) (pt (k + 1) hk)) (U_of (γ t₀)) (hU_emb (γ t₀)) ?_
      intro s
      apply ht₀
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hdiff : ((1 - (s : ℝ)) * (pt k hk0 : ℝ) + (s : ℝ) * (pt (k + 1) hk : ℝ)) -
          (pt k hk0 : ℝ) = (s : ℝ) * (1 / ((N : ℝ) + 1)) := by
        simp only [pt, Nat.cast_add, Nat.cast_one]
        ring
      change |((1 - (s : ℝ)) * (pt k hk0 : ℝ) + (s : ℝ) * (pt (k + 1) hk : ℝ)) -
          (pt k hk0 : ℝ)| < δ
      rw [hdiff, abs_of_nonneg (mul_nonneg s.2.1 (by positivity))]
      calc (s : ℝ) * (1 / ((N : ℝ) + 1))
          ≤ 1 * (1 / ((N : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right s.2.2 (by positivity)
        _ = 1 / ((N : ℝ) + 1) := one_mul _
        _ < δ := hN
  have hγ1 : γ (pt (N + 1) le_rfl) = y.as := by rw [h1, γ.target]
  have hcast : (linearSubpath γ 0 (pt (N + 1) le_rfl)).cast γ.source.symm hγ1.symm = γ := by
    ext t
    change γ ⟨(1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * (pt (N + 1) le_rfl : ℝ), _⟩ = γ t
    congr 1
    apply Subtype.ext
    simp [h1]
  rw [← hcast]
  exact localOrientationTransport_cast (E := E) γ.source.symm hγ1.symm
    (linearSubpath γ 0 (pt (N + 1) le_rfl)) toFun (hind (N + 1) le_rfl)

end OrientationPullback

end PaperLib.AlgebraicTopology.Duality.NoncompactPoincareDuality
