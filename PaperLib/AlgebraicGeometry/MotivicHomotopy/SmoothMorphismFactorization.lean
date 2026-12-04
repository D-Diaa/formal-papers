module

public import Mathlib.CategoryTheory.Widesubcategory
public import PaperLib.AlgebraicGeometry.Morphisms.RelativeGraph
public import PaperLib.AlgebraicGeometry.MotivicHomotopy.NisnevichExcision.SmoothSite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.GroupTheory.Perm.Fin

/-!
# Smooth-Closed Graph Factorizations, Split Tori, and Affine Parameter Operators

This module develops reusable categorical and geometric infrastructure on the category
`AlgebraicGeometry.SmoothOver S` of smooth, separated, finite-type (hence finitely presented)
schemes over an arbitrary base scheme `S : Scheme.{u}`, together with coordinate hyperplane
inclusions and monomial confluences on relative affine spaces `𝔸(ULift.{u} (Fin n); S)`.

Specifically:
1. **Smooth and closed-immersion wide subcategories**: We isolate the multiplicative morphism
   properties `SmoothOver.isSmoothMorphism S` and `SmoothOver.isClosedImmersionMorphism S` and form
   the wide subcategories `SmoothOver.SmoothSubcat S` and `SmoothOver.ClosedImmersionSubcat S`.
2. **Canonical graph factorization**: Every morphism `f : Y ⟶ X` in `SmoothOver S` factors
   canonically as `graphImmersion f ≫ graphProjection Y X`, where `graphImmersion f : Y ⟶ Y ⨯ X`
   is a closed immersion (and split monomorphism) in `SmoothOver S` and
   `graphProjection Y X : Y ⨯ X ⟶ X` is a smooth projection in `SmoothOver S`.
3. **Relative split algebraic tori and coordinate permutations**: We construct the split torus
   `SmoothOver.torus S n` as the principal open complement of all coordinate hyperplanes in
   `𝔸(ULift.{u} (Fin n); S)`, prove functorial coordinate-permutation automorphisms
   `SmoothOver.torusPerm` and `SmoothOver.torusTwistPerm` for `Equiv.Perm (Fin n)`, and establish
   smoothness of torus projections `X ⨯ torus S n ⟶ X`.
4. **Affine parameter panels and confluences**: We define the coordinate hyperplane panel inclusions
   `AffineSpace.panelInclusion S k : 𝔸(ULift.{u} (Fin n); S) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S)` (which
   are split closed immersions) and the parameter confluence morphisms
   `AffineSpace.confluenceMap S k : 𝔸(ULift.{u} (Fin (n + 1)); S) ⟶ 𝔸(ULift.{u} (Fin n); S)`, and
   compute their exact action on coordinate sections and principal basic opens.

## Main declarations

- `AlgebraicGeometry.SmoothOver.isSmoothMorphism`, `AlgebraicGeometry.SmoothOver.SmoothSubcat`,
  `AlgebraicGeometry.SmoothOver.isClosedImmersionMorphism`,
  `AlgebraicGeometry.SmoothOver.ClosedImmersionSubcat`: wide subcategories of smooth morphisms and
  closed immersions on `SmoothOver S`.
- `AlgebraicGeometry.SmoothOver.isPullback_prod`,
  `AlgebraicGeometry.SmoothOver.isSmoothMorphism_prod_fst`,
  `AlgebraicGeometry.SmoothOver.isSmoothMorphism_prod_snd`: fiber-product realization and
  smoothness of binary projections in `SmoothOver S`.
- `AlgebraicGeometry.SmoothOver.graphImmersion`, `AlgebraicGeometry.SmoothOver.graphProjection`,
  `AlgebraicGeometry.SmoothOver.isClosedImmersionMorphism_graphImmersion`,
  `AlgebraicGeometry.SmoothOver.exists_closedImmersion_smooth_factorization`: canonical graph
  factorization in `SmoothOver S`.
- `AlgebraicGeometry.AffineSpace.finCoord`, `AlgebraicGeometry.AffineSpace.torusProductSection`,
  `AlgebraicGeometry.AffineSpace.panelInclusion`, `AlgebraicGeometry.AffineSpace.panelRetraction`,
  `AlgebraicGeometry.AffineSpace.isClosedImmersion_panelInclusion`,
  `AlgebraicGeometry.AffineSpace.confluenceMap`,
  `AlgebraicGeometry.AffineSpace.preimage_basicOpen_finCoord_confluenceMap`,
  `AlgebraicGeometry.AffineSpace.preimage_torusBasicOpen_confluenceMap`: affine coordinate panels,
  split closed-immersion proof, and confluence pullback formulas.
- `AlgebraicGeometry.SmoothOver.affineFinSpace`, `AlgebraicGeometry.SmoothOver.torus`,
  `AlgebraicGeometry.SmoothOver.torusPerm`, `AlgebraicGeometry.SmoothOver.torusTwist`,
  `AlgebraicGeometry.SmoothOver.torusTwistProj`, `AlgebraicGeometry.SmoothOver.torusTwistMap`,
  `AlgebraicGeometry.SmoothOver.torusTwistPerm`: split tori and equivariant twists in
  `SmoothOver S`.

## Source correspondence

- `\label{sec:mh-smooth-morphism-factorization}`: module overview of graph factorizations, split
  tori, and affine parameter operators over general base schemes.
- `\label{def:mh-smooth-closed-wide-subcats}`: `AlgebraicGeometry.SmoothOver.isSmoothMorphism`,
  `AlgebraicGeometry.SmoothOver.SmoothSubcat`,
  `AlgebraicGeometry.SmoothOver.isClosedImmersionMorphism`,
  `AlgebraicGeometry.SmoothOver.ClosedImmersionSubcat`.
- `\label{thm:mh-smooth-graph-factorization}`: `AlgebraicGeometry.SmoothOver.isPullback_prod`,
  `AlgebraicGeometry.SmoothOver.isSmoothMorphism_prod_fst`,
  `AlgebraicGeometry.SmoothOver.isSmoothMorphism_prod_snd`,
  `AlgebraicGeometry.SmoothOver.graphImmersion`, `AlgebraicGeometry.SmoothOver.graphProjection`,
  `AlgebraicGeometry.SmoothOver.isClosedImmersionMorphism_graphImmersion`,
  `AlgebraicGeometry.SmoothOver.isSmoothMorphism_graphProjection`,
  `AlgebraicGeometry.SmoothOver.exists_closedImmersion_smooth_factorization`.
- `\label{def:mh-affine-panels-confluences}`: `AlgebraicGeometry.AffineSpace.finCoord`,
  `AlgebraicGeometry.AffineSpace.torusProductSection`,
  `AlgebraicGeometry.AffineSpace.panelInclusion`, `AlgebraicGeometry.AffineSpace.panelRetraction`,
  `AlgebraicGeometry.AffineSpace.confluenceCoordVec`, `AlgebraicGeometry.AffineSpace.confluenceMap`.
- `\label{thm:mh-panel-closed-immersion-confluence-pullback}`:
  `AlgebraicGeometry.AffineSpace.panelInclusion_comp_panelRetraction`,
  `AlgebraicGeometry.AffineSpace.isClosedImmersion_panelInclusion`,
  `AlgebraicGeometry.AffineSpace.preimage_basicOpen_finCoord_confluenceMap`,
  `AlgebraicGeometry.AffineSpace.confluenceMap_appTop_torusProductSection`,
  `AlgebraicGeometry.AffineSpace.preimage_torusBasicOpen_confluenceMap`.
- `\label{def:mh-smooth-over-torus-twist}`: `AlgebraicGeometry.SmoothOver.affineFinSpace`,
  `AlgebraicGeometry.SmoothOver.torus`, `AlgebraicGeometry.SmoothOver.torusOpenImmersion`,
  `AlgebraicGeometry.SmoothOver.torusPerm`, `AlgebraicGeometry.SmoothOver.torusTwist`,
  `AlgebraicGeometry.SmoothOver.torusTwistProj`, `AlgebraicGeometry.SmoothOver.torusTwistMap`,
  `AlgebraicGeometry.SmoothOver.torusTwistPerm`,
  `AlgebraicGeometry.SmoothOver.isSmoothMorphism_torusTwistProj`,
  `AlgebraicGeometry.SmoothOver.isSmoothMorphism_torusTwistMap`.
-/

public noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry

/-! ### Coordinate Hyperplane Panels and Monomial Confluences on Relative Affine Space -/

namespace AffineSpace

/-- The `i`-th coordinate global section $t_i \in \Gamma(\mathbb{A}^n_S, \top)$ on
`𝔸(ULift.{u} (Fin n); S)`. -/
def finCoord (S : Scheme.{u}) {n : ℕ} (i : Fin n) :
    Γ(𝔸(ULift.{u} (Fin n); S), ⊤) :=
  coord S (ULift.up i)

theorem finCoord_def (S : Scheme.{u}) {n : ℕ} (i : Fin n) :
    finCoord S i = coord S (ULift.up i) := by
  rfl

/-- The monomial product $\prod_{i=0}^{n-1} t_i \in \Gamma(\mathbb{A}^n_S, \top)$ cutting out the
union of the coordinate hyperplanes on `𝔸(ULift.{u} (Fin n); S)`. -/
def torusProductSection (S : Scheme.{u}) (n : ℕ) :
    Γ(𝔸(ULift.{u} (Fin n); S), ⊤) :=
  ∏ i : Fin n, finCoord S i

theorem torusProductSection_def (S : Scheme.{u}) (n : ℕ) :
    torusProductSection S n = ∏ i : Fin n, finCoord S i := by
  rfl

@[simp]
lemma torusProductSection_zero (S : Scheme.{u}) :
    torusProductSection S 0 = 1 := by
  simp [torusProductSection]

/-- Coordinate vector defining the `k`-th panel inclusion
$\iota_k : \mathbb{A}^n_S \to \mathbb{A}^{n+1}_S$, setting coordinate `k` to `0` and shifting all
remaining coordinates. -/
def panelCoordVec (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    ULift.{u} (Fin (n + 1)) → Γ(𝔸(ULift.{u} (Fin n); S), ⊤) :=
  fun idx ↦
    if h : idx.down = k then 0
    else
      have hne : idx.down.1 ≠ k.1 := fun hv ↦ h (Fin.ext hv)
      if hlt : idx.down.1 < k.1 then
        finCoord S ⟨idx.down.1, by omega⟩
      else
        finCoord S ⟨idx.down.1 - 1, by omega⟩

@[simp]
lemma panelCoordVec_self (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    panelCoordVec S k (ULift.up k) = 0 := by
  simp [panelCoordVec]

@[simp]
lemma panelCoordVec_succAbove (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    panelCoordVec S k (ULift.up (k.succAbove j)) = finCoord S j := by
  unfold panelCoordVec
  have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
  simp only [hne, ↓reduceDIte]
  by_cases hlt : j.castSucc < k
  · have hlt' : (k.succAbove j).1 < k.1 := by
      rw [Fin.succAbove_of_castSucc_lt k j hlt]
      exact hlt
    simp only [hlt', ↓reduceDIte]
    congr 1
    ext
    simp [Fin.succAbove_of_castSucc_lt k j hlt]
  · have hle : k ≤ j.castSucc := le_of_not_gt hlt
    have hnlt : ¬ (k.succAbove j).1 < k.1 := by
      rw [Fin.succAbove_of_le_castSucc k j hle]
      change ¬ j.1 + 1 < k.1
      have hle_val : k.1 ≤ j.1 := hle
      omega
    simp only [hnlt, ↓reduceDIte]
    congr 1
    ext
    simp [Fin.succAbove_of_le_castSucc k j hle]

/-- The `k`-th coordinate panel inclusion
$\iota_k : \mathbb{A}^n_S \hookrightarrow \mathbb{A}^{n+1}_S$ over `S`. -/
def panelInclusion (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    𝔸(ULift.{u} (Fin n); S) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S) :=
  homOfVector (𝔸(ULift.{u} (Fin n); S) ↘ S) (panelCoordVec S k)

theorem panelInclusion_def (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    panelInclusion S k = homOfVector (𝔸(ULift.{u} (Fin n); S) ↘ S) (panelCoordVec S k) := by
  rfl

@[simp]
lemma panelInclusion_over (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    panelInclusion S k ≫ 𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S =
      𝔸(ULift.{u} (Fin n); S) ↘ S :=
  homOfVector_over _ _

@[simp]
lemma panelInclusion_appTop_finCoord_self (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    (panelInclusion S k).appTop (finCoord S k) = 0 := by
  simp [panelInclusion, finCoord]

@[simp]
lemma panelInclusion_appTop_finCoord_succAbove (S : Scheme.{u}) {n : ℕ}
    (k : Fin (n + 1)) (j : Fin n) :
    (panelInclusion S k).appTop (finCoord S (k.succAbove j)) = finCoord S j := by
  simp [panelInclusion, finCoord]

/-- The projection retraction $\mathbb{A}^{n+1}_S \to \mathbb{A}^n_S$ omitting coordinate `k`,
realizing `panelInclusion S k` as a section. -/
def panelRetraction (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    𝔸(ULift.{u} (Fin (n + 1)); S) ⟶ 𝔸(ULift.{u} (Fin n); S) :=
  reindex (fun j ↦ ULift.up (k.succAbove j.down)) S

theorem panelRetraction_def (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    panelRetraction S k = reindex (fun j ↦ ULift.up (k.succAbove j.down)) S := by
  rfl

@[simp]
lemma panelRetraction_over (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    panelRetraction S k ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S =
      𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S :=
  reindex_over _ _

@[simp]
lemma panelRetraction_appTop_finCoord (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    (panelRetraction S k).appTop (finCoord S j) = finCoord S (k.succAbove j) := by
  simp [panelRetraction, finCoord]

/-- `panelInclusion S k` is a section of `panelRetraction S k`. -/
@[simp]
theorem panelInclusion_comp_panelRetraction (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    panelInclusion S k ≫ panelRetraction S k = 𝟙 𝔸(ULift.{u} (Fin n); S) := by
  apply hom_ext
  · simp
  · rintro ⟨j⟩
    change (panelInclusion S k ≫ panelRetraction S k).appTop (finCoord S j) = finCoord S j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      panelRetraction_appTop_finCoord, panelInclusion_appTop_finCoord_succAbove]

/-- Every coordinate panel inclusion $\iota_k : \mathbb{A}^n_S \to \mathbb{A}^{n+1}_S$ is a closed
immersion (as a section of the separated morphism `panelRetraction S k`). -/
theorem isClosedImmersion_panelInclusion (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    IsClosedImmersion (panelInclusion S k) := by
  let A_n := 𝔸(ULift.{u} (Fin n); S)
  let A_succ := 𝔸(ULift.{u} (Fin (n + 1)); S)
  let r : A_succ ⟶ A_n := panelRetraction S k
  let s : A_n ⟶ A_succ := panelInclusion S k
  have hsr : s ≫ r = 𝟙 A_n := panelInclusion_comp_panelRetraction S k
  have hsep_ret : IsSeparated r := by
    have : IsSeparated (r ≫ (A_n ↘ S)) := by
      change IsSeparated (panelRetraction S k ≫ (A_n ↘ S))
      rw [panelRetraction_over]
      infer_instance
    exact IsSeparated.of_comp r (A_n ↘ S)
  have hdiag : IsClosedImmersion (pullback.diagonal r) := inferInstance
  let bot : A_succ ⟶ pullback r r :=
    pullback.lift (r ≫ s) (𝟙 A_succ)
      (by rw [Category.assoc, hsr, Category.comp_id, Category.id_comp])
  have hpb : IsPullback s s (pullback.diagonal r) bot := by
    refine ⟨⟨?_⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun c ↦ c.snd ≫ r)
        (fun c ↦ ?_)
        (fun c ↦ ?_)
        (fun c m _ hm₂ ↦ ?_)⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc]
        unfold bot
        rw [pullback.lift_fst, ← Category.assoc, hsr, Category.id_comp]
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc]
        unfold bot
        rw [pullback.lift_snd, Category.comp_id]
    · have hc1 := c.condition =≫ pullback.fst r r
      simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, bot,
        pullback.lift_fst] at hc1
      exact hc1.symm
    · have hc1 := c.condition =≫ pullback.fst r r
      have hc2 := c.condition =≫ pullback.snd r r
      simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
        bot, pullback.lift_fst, pullback.lift_snd] at hc1 hc2
      exact hc1.symm.trans hc2
    · rw [← hm₂, Category.assoc, hsr, Category.comp_id]
  exact MorphismProperty.of_isPullback hpb hdiag

/-- Coordinate vector defining the `k`-th parameter confluence
$\mu_k : \mathbb{A}^{n+1}_S \to \mathbb{A}^n_S$ (`0 ≤ k ≤ n`):
for `i < k`, $u_i \mapsto t_i$; for `i = k < n`, $u_k \mapsto t_k t_{k+1}$; for `i > k`,
$u_i \mapsto t_{i+1}$. -/
def confluenceCoordVec (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    ULift.{u} (Fin n) → Γ(𝔸(ULift.{u} (Fin (n + 1)); S), ⊤) :=
  fun idx ↦
    if idx.down.1 < k.1 then
      finCoord S idx.down.castSucc
    else if idx.down.1 = k.1 then
      finCoord S idx.down.castSucc * finCoord S idx.down.succ
    else
      finCoord S idx.down.succ

theorem confluenceCoordVec_def (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1))
    (idx : ULift.{u} (Fin n)) :
    confluenceCoordVec S k idx =
      if idx.down.1 < k.1 then finCoord S idx.down.castSucc
      else if idx.down.1 = k.1 then
        finCoord S idx.down.castSucc * finCoord S idx.down.succ
      else finCoord S idx.down.succ := by
  rfl

/-- The `k`-th parameter confluence morphism $\mu_k : \mathbb{A}^{n+1}_S \to \mathbb{A}^n_S$ over
`S`. -/
def confluenceMap (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    𝔸(ULift.{u} (Fin (n + 1)); S) ⟶ 𝔸(ULift.{u} (Fin n); S) :=
  homOfVector (𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S) (confluenceCoordVec S k)

theorem confluenceMap_def (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    confluenceMap S k =
      homOfVector (𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S) (confluenceCoordVec S k) := by
  rfl

@[simp]
lemma confluenceMap_over (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    confluenceMap S k ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S =
      𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S :=
  homOfVector_over _ _

@[simp]
lemma confluenceMap_appTop_finCoord_of_lt (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1))
    (i : Fin n) (hlt : i.1 < k.1) :
    (confluenceMap S k).appTop (finCoord S i) = finCoord S i.castSucc := by
  simp [confluenceMap, finCoord, confluenceCoordVec, hlt]

@[simp]
lemma confluenceMap_appTop_finCoord_of_eq (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1))
    (i : Fin n) (heq : i.1 = k.1) :
    (confluenceMap S k).appTop (finCoord S i) =
      finCoord S i.castSucc * finCoord S i.succ := by
  change (homOfVector (𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S) (confluenceCoordVec S k)).appTop
    (coord S (ULift.up i)) = finCoord S i.castSucc * finCoord S i.succ
  rw [homOfVector_appTop_coord]
  unfold confluenceCoordVec
  simp only [heq, lt_self_iff_false, ↓reduceIte]

@[simp]
lemma confluenceMap_appTop_finCoord_of_gt (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1))
    (i : Fin n) (hgt : k.1 < i.1) :
    (confluenceMap S k).appTop (finCoord S i) = finCoord S i.succ := by
  have hnlt : ¬ i.1 < k.1 := by omega
  have hne : i.1 ≠ k.1 := by omega
  change (homOfVector (𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S) (confluenceCoordVec S k)).appTop
    (coord S (ULift.up i)) = finCoord S i.succ
  rw [homOfVector_appTop_coord]
  unfold confluenceCoordVec
  simp only [hnlt, ↓reduceIte, hne]

lemma confluenceMap_last_appTop_finCoord (S : Scheme.{u}) {n : ℕ} (i : Fin n) :
    (confluenceMap S (Fin.last n)).appTop (finCoord S i) = finCoord S i.castSucc :=
  confluenceMap_appTop_finCoord_of_lt S (Fin.last n) i i.isLt

/-- Exact preimage of principal coordinate basic opens under the confluence morphism $\mu_k$
(complement of the coordinate divisor pullback identity):
- for `i < k`, $\mu_k^{-1}(D(u_i)) = D(t_i)$;
- for `i = k < n`, $\mu_k^{-1}(D(u_k)) = D(t_k) \cap D(t_{k+1})$;
- for `i > k`, $\mu_k^{-1}(D(u_i)) = D(t_{i+1})$. -/
theorem preimage_basicOpen_finCoord_confluenceMap (S : Scheme.{u}) {n : ℕ}
    (k : Fin (n + 1)) (i : Fin n) :
    confluenceMap S k ⁻¹ᵁ (𝔸(ULift.{u} (Fin n); S)).basicOpen (finCoord S i) =
      if i.1 < k.1 then
        (𝔸(ULift.{u} (Fin (n + 1)); S)).basicOpen (finCoord S i.castSucc)
      else if i.1 = k.1 then
        (𝔸(ULift.{u} (Fin (n + 1)); S)).basicOpen (finCoord S i.castSucc) ⊓
          (𝔸(ULift.{u} (Fin (n + 1)); S)).basicOpen (finCoord S i.succ)
      else
        (𝔸(ULift.{u} (Fin (n + 1)); S)).basicOpen (finCoord S i.succ) := by
  rw [Scheme.preimage_basicOpen_top]
  split_ifs with hlt heq
  · rw [confluenceMap_appTop_finCoord_of_lt S k i hlt]
  · rw [confluenceMap_appTop_finCoord_of_eq S k i heq, Scheme.basicOpen_mul]
  · rw [confluenceMap_appTop_finCoord_of_gt S k i (by omega)]

/-- For `k < n` (`k = k₀.castSucc`), the confluence map $\mu_k$ pulls back the full coordinate
monomial $\prod_{i=0}^{n-1} u_i$ to $\prod_{j=0}^n t_j$. -/
theorem confluenceMap_appTop_torusProductSection (S : Scheme.{u}) {n : ℕ} (k₀ : Fin n) :
    (confluenceMap S k₀.castSucc).appTop (torusProductSection S n) =
      torusProductSection S (n + 1) := by
  classical
  rw [torusProductSection_def, torusProductSection_def, map_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  rw [confluenceMap_appTop_finCoord_of_eq S k₀.castSucc k₀ rfl]
  rw [Fin.prod_univ_succAbove (fun j : Fin (n + 1) ↦ finCoord S j) k₀.succ]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hcast : k₀.succ.succAbove k₀ = k₀.castSucc := by
    have hlt : k₀.castSucc < k₀.succ := Fin.castSucc_lt_succ
    exact Fin.succAbove_of_castSucc_lt k₀.succ k₀ hlt
  rw [hcast]
  have hrest :
      ∏ x ∈ Finset.univ.erase k₀,
          (confluenceMap S k₀.castSucc).appTop (finCoord S x) =
        ∏ x ∈ Finset.univ.erase k₀, finCoord S (k₀.succ.succAbove x) := by
    apply Finset.prod_congr rfl
    intro x hx
    have hne : x ≠ k₀ := (Finset.mem_erase.mp hx).1
    have hne_val : x.1 ≠ k₀.1 := fun hv ↦ hne (Fin.ext hv)
    by_cases hlt : x.1 < k₀.1
    · rw [confluenceMap_appTop_finCoord_of_lt S k₀.castSucc x hlt]
      have hlt' : x.castSucc < k₀.succ := by
        change x.1 < k₀.1 + 1
        omega
      rw [Fin.succAbove_of_castSucc_lt k₀.succ x hlt']
    · have hgt : k₀.1 < x.1 := by omega
      rw [confluenceMap_appTop_finCoord_of_gt S k₀.castSucc x hgt]
      have hle' : k₀.succ ≤ x.castSucc := by
        change k₀.1 + 1 ≤ x.1
        omega
      rw [Fin.succAbove_of_le_castSucc k₀.succ x hle']
  rw [hrest]
  ring

/-- For `0 ≤ k < n` (`k = k₀.castSucc`), the preimage under $\mu_k$ of the torus open subscheme
$D(\prod_{i=0}^{n-1} u_i) \subset \mathbb{A}^n_S$ is $D(\prod_{j=0}^n t_j) \subset
\mathbb{A}^{n+1}_S$. -/
theorem preimage_torusBasicOpen_confluenceMap (S : Scheme.{u}) {n : ℕ} (k₀ : Fin n) :
    confluenceMap S k₀.castSucc ⁻¹ᵁ
        (𝔸(ULift.{u} (Fin n); S)).basicOpen (torusProductSection S n) =
      (𝔸(ULift.{u} (Fin (n + 1)); S)).basicOpen (torusProductSection S (n + 1)) := by
  rw [Scheme.preimage_basicOpen_top, confluenceMap_appTop_torusProductSection]

end AffineSpace

/-! ### Smooth and Closed-Immersion Wide Subcategories and Graph Factorizations on `SmoothOver S` -/

namespace SmoothOver

/-- The morphism property of smooth `S`-morphisms inside `SmoothOver S`. -/
def isSmoothMorphism (S : Scheme.{u}) : MorphismProperty (SmoothOver S) :=
  fun _ _ f ↦ Smooth ((forgetToScheme S).map f)

theorem isSmoothMorphism_def (S : Scheme.{u}) :
    isSmoothMorphism S = fun _ _ f ↦ Smooth ((forgetToScheme S).map f) := by
  rfl

@[simp, grind =]
theorem isSmoothMorphism_iff {S : Scheme.{u}} {X Y : SmoothOver S} {f : X ⟶ Y} :
    isSmoothMorphism S f ↔ Smooth ((forgetToScheme S).map f) := by
  rfl

instance instContainsIdentitiesIsSmoothMorphism (S : Scheme.{u}) :
    (isSmoothMorphism S).ContainsIdentities where
  id_mem X := by
    rw [isSmoothMorphism_iff, (forgetToScheme S).map_id]
    infer_instance

instance instIsStableUnderCompositionIsSmoothMorphism (S : Scheme.{u}) :
    (isSmoothMorphism S).IsStableUnderComposition where
  comp_mem f g hf hg := by
    rw [isSmoothMorphism_iff] at hf hg ⊢
    rw [(forgetToScheme S).map_comp]
    infer_instance

instance instIsMultiplicativeIsSmoothMorphism (S : Scheme.{u}) :
    (isSmoothMorphism S).IsMultiplicative where

instance instRespectsIsoIsSmoothMorphism (S : Scheme.{u}) :
    (isSmoothMorphism S).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun X Y f (hf : IsIso f) ↦ by
    rw [isSmoothMorphism_iff]
    have hiso : IsIso ((forgetToScheme S).map f) :=
      (forgetToScheme S).map_isIso f
    infer_instance

/-- The wide subcategory $\mathrm{Sm}_S^{\mathrm{sm}} \subset \mathrm{Sm}_S$ with the same objects
as `SmoothOver S` and smooth `S`-morphisms as morphisms. -/
abbrev SmoothSubcat (S : Scheme.{u}) : Type (u + 1) :=
  WideSubcategory (isSmoothMorphism S)

/-- The wide inclusion functor $\mathrm{Sm}_S^{\mathrm{sm}} \hookrightarrow \mathrm{Sm}_S$. -/
abbrev smoothSubcatInclusion (S : Scheme.{u}) : SmoothSubcat S ⥤ SmoothOver S :=
  wideSubcategoryInclusion (isSmoothMorphism S)

/-- The morphism property of closed immersions inside `SmoothOver S`. -/
def isClosedImmersionMorphism (S : Scheme.{u}) : MorphismProperty (SmoothOver S) :=
  fun _ _ f ↦ IsClosedImmersion ((forgetToScheme S).map f)

theorem isClosedImmersionMorphism_def (S : Scheme.{u}) :
    isClosedImmersionMorphism S = fun _ _ f ↦ IsClosedImmersion ((forgetToScheme S).map f) := by
  rfl

@[simp, grind =]
theorem isClosedImmersionMorphism_iff {S : Scheme.{u}} {X Y : SmoothOver S} {f : X ⟶ Y} :
    isClosedImmersionMorphism S f ↔ IsClosedImmersion ((forgetToScheme S).map f) := by
  rfl

instance instContainsIdentitiesIsClosedImmersionMorphism (S : Scheme.{u}) :
    (isClosedImmersionMorphism S).ContainsIdentities where
  id_mem X := by
    rw [isClosedImmersionMorphism_iff, (forgetToScheme S).map_id]
    infer_instance

instance instIsStableUnderCompositionIsClosedImmersionMorphism (S : Scheme.{u}) :
    (isClosedImmersionMorphism S).IsStableUnderComposition where
  comp_mem f g hf hg := by
    rw [isClosedImmersionMorphism_iff] at hf hg ⊢
    rw [(forgetToScheme S).map_comp]
    infer_instance

instance instIsMultiplicativeIsClosedImmersionMorphism (S : Scheme.{u}) :
    (isClosedImmersionMorphism S).IsMultiplicative where

instance instRespectsIsoIsClosedImmersionMorphism (S : Scheme.{u}) :
    (isClosedImmersionMorphism S).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun X Y f (hf : IsIso f) ↦ by
    rw [isClosedImmersionMorphism_iff]
    have hiso : IsIso ((forgetToScheme S).map f) :=
      (forgetToScheme S).map_isIso f
    infer_instance

/-- The wide subcategory $\mathrm{Sm}_S^{\mathrm{imm}} \subset \mathrm{Sm}_S$ with the same objects
as `SmoothOver S` and closed immersions as morphisms. -/
abbrev ClosedImmersionSubcat (S : Scheme.{u}) : Type (u + 1) :=
  WideSubcategory (isClosedImmersionMorphism S)

/-- The wide inclusion functor $\mathrm{Sm}_S^{\mathrm{imm}} \hookrightarrow \mathrm{Sm}_S$. -/
abbrev closedImmersionSubcatInclusion (S : Scheme.{u}) :
    ClosedImmersionSubcat S ⥤ SmoothOver S :=
  wideSubcategoryInclusion (isClosedImmersionMorphism S)

/-- The binary product `Y ⨯ X` in `SmoothOver S` maps via `forget S` to a fiber-product pullback
square over `S`. -/
theorem isPullback_prod {S : Scheme.{u}} (Y X : SmoothOver S) :
    IsPullback (((forget S).map (Limits.prod.fst : Y ⨯ X ⟶ Y)).left)
      (((forget S).map (Limits.prod.snd : Y ⨯ X ⟶ X)).left)
      ((forget S).obj Y).hom ((forget S).obj X).hom := by
  let _ : CreatesLimit (pair Y X) (forget S) := createsBinaryProduct Y X
  have hpres : PreservesLimit (pair Y X) (forget S) :=
    preservesLimit_of_createsLimit_and_hasLimit (pair Y X) (forget S)
  let c : Cone (pair Y X ⋙ forget S) := (forget S).mapCone (limit.cone (pair Y X))
  have hc : IsLimit c := isLimitOfPreserves (forget S) (limit.isLimit (pair Y X))
  have hc' : IsLimit ((Cone.postcompose (diagramIsoPair (pair Y X ⋙ forget S)).hom).obj c) :=
    (IsLimit.postcomposeHomEquiv (diagramIsoPair (pair Y X ⋙ forget S)) c).symm hc
  let fan : BinaryFan ((forget S).obj Y) ((forget S).obj X) :=
    BinaryFan.mk ((forget S).map (Limits.prod.fst : Y ⨯ X ⟶ Y))
      ((forget S).map (Limits.prod.snd : Y ⨯ X ⟶ X))
  have hfan : IsLimit fan :=
    IsLimit.ofIsoLimit hc'
      (Cone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp [c, fan, prod.fst, prod.snd]))
  exact Over.isPullback_of_binaryFan_isLimit fan hfan

/-- The first projection `Y ⨯ X ⟶ Y` of a binary product in `SmoothOver S` is smooth. -/
theorem isSmoothMorphism_prod_fst {S : Scheme.{u}} (Y X : SmoothOver S) :
    isSmoothMorphism S (Limits.prod.fst : Y ⨯ X ⟶ Y) := by
  rw [isSmoothMorphism_iff, forgetToScheme_map]
  have hsmX : Smooth ((forget S).obj X).hom := inferInstance
  exact MorphismProperty.of_isPullback (isPullback_prod Y X).flip hsmX

/-- The second projection `Y ⨯ X ⟶ X` of a binary product in `SmoothOver S` is smooth. -/
theorem isSmoothMorphism_prod_snd {S : Scheme.{u}} (Y X : SmoothOver S) :
    isSmoothMorphism S (Limits.prod.snd : Y ⨯ X ⟶ X) := by
  rw [isSmoothMorphism_iff, forgetToScheme_map]
  have hsmY : Smooth ((forget S).obj Y).hom := inferInstance
  exact MorphismProperty.of_isPullback (isPullback_prod Y X) hsmY

/-- The canonical graph morphism $\Gamma_f = (\mathrm{id}_Y, f) : Y \to Y \times_S X$ in
`SmoothOver S`. -/
def graphImmersion {S : Scheme.{u}} {Y X : SmoothOver S} (f : Y ⟶ X) :
    Y ⟶ Y ⨯ X :=
  Limits.prod.lift (𝟙 Y) f

theorem graphImmersion_def {S : Scheme.{u}} {Y X : SmoothOver S} (f : Y ⟶ X) :
    graphImmersion f = Limits.prod.lift (𝟙 Y) f := by
  rfl

/-- The second projection $q_f : Y \times_S X \to X$ paired with `graphImmersion f`. -/
def graphProjection {S : Scheme.{u}} (Y X : SmoothOver S) :
    Y ⨯ X ⟶ X :=
  Limits.prod.snd

theorem graphProjection_def {S : Scheme.{u}} (Y X : SmoothOver S) :
    graphProjection Y X = Limits.prod.snd := by
  rfl

@[simp]
theorem graphImmersion_comp_fst {S : Scheme.{u}} {Y X : SmoothOver S} (f : Y ⟶ X) :
    graphImmersion f ≫ Limits.prod.fst = 𝟙 Y := by
  simp [graphImmersion]

@[simp]
theorem graphImmersion_comp_graphProjection {S : Scheme.{u}} {Y X : SmoothOver S} (f : Y ⟶ X) :
    graphImmersion f ≫ graphProjection Y X = f := by
  simp [graphImmersion, graphProjection]

/-- The graph morphism $\Gamma_f : Y \hookrightarrow Y \times_S X$ of any morphism `f : Y ⟶ X` in
`SmoothOver S` is a closed immersion. -/
theorem isClosedImmersionMorphism_graphImmersion {S : Scheme.{u}} {Y X : SmoothOver S}
    (f : Y ⟶ X) :
    isClosedImmersionMorphism S (graphImmersion f) := by
  rw [isClosedImmersionMorphism_iff, forgetToScheme_map]
  let f₀ : ((forget S).obj Y).left ⟶ ((forget S).obj X).left := ((forget S).map f).left
  let πY : ((forget S).obj Y).left ⟶ S := ((forget S).obj Y).hom
  let πX : ((forget S).obj X).left ⟶ S := ((forget S).obj X).hom
  have hw : f₀ ≫ πX = πY := Over.w ((forget S).map f)
  have hpb := isPullback_prod Y X
  have hpb' : IsPullback (((forget S).map (Limits.prod.fst : Y ⨯ X ⟶ Y)).left)
      (((forget S).map (Limits.prod.snd : Y ⨯ X ⟶ X)).left)
      (f₀ ≫ πX) πX := by
    rwa [hw]
  let e : ((forget S).obj (Y ⨯ X)).left ≅ pullback (f₀ ≫ πX) πX := hpb'.isoPullback
  have hfac : ((forget S).map (graphImmersion f)).left = f₀.graphOver πX ≫ e.inv := by
    apply hpb'.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_inv_fst, Scheme.Hom.graphOver_fst]
      have h1 := congrArg Over.Hom.left ((forget S).map_comp (graphImmersion f) Limits.prod.fst)
      simpa [graphImmersion_comp_fst] using h1.symm
    · rw [Category.assoc, IsPullback.isoPullback_inv_snd, Scheme.Hom.graphOver_snd]
      have h2 := congrArg Over.Hom.left ((forget S).map_comp (graphImmersion f) Limits.prod.snd)
      have h2' : ((forget S).map (graphImmersion f ≫ Limits.prod.snd)).left = f₀ := by
        change ((forget S).map (graphImmersion f ≫ graphProjection Y X)).left = f₀
        rw [graphImmersion_comp_graphProjection]
      exact h2.symm.trans h2'
  rw [hfac]
  have hsepX : IsSeparated πX := inferInstance
  change IsClosedImmersion (f₀.graphOver πX ≫ e.inv)
  infer_instance

/-- The graph projection $q_f : Y \times_S X \to X$ is smooth in `SmoothOver S`. -/
theorem isSmoothMorphism_graphProjection {S : Scheme.{u}} (Y X : SmoothOver S) :
    isSmoothMorphism S (graphProjection Y X) :=
  isSmoothMorphism_prod_snd Y X

/-- Every morphism `f : Y ⟶ X` in `SmoothOver S` admits a canonical factorization `f = i ≫ p` into
a closed immersion `i` in `SmoothOver S` followed by a smooth morphism `p` in `SmoothOver S`. -/
theorem exists_closedImmersion_smooth_factorization {S : Scheme.{u}} {Y X : SmoothOver S}
    (f : Y ⟶ X) :
    ∃ (P : SmoothOver S) (i : Y ⟶ P) (p : P ⟶ X),
      isClosedImmersionMorphism S i ∧ isSmoothMorphism S p ∧ i ≫ p = f :=
  ⟨Y ⨯ X, graphImmersion f, graphProjection Y X,
    isClosedImmersionMorphism_graphImmersion f, isSmoothMorphism_graphProjection Y X,
    graphImmersion_comp_graphProjection f⟩

/-! ### Finite Affine Spaces, Split Algebraic Tori, and Coordinate Permutations in `SmoothOver S` -/

/-- Standard `n`-dimensional affine space $\mathbb{A}^n_S$ in `SmoothOver S`. -/
abbrev affineFinSpace (S : Scheme.{u}) (n : ℕ) : SmoothOver S :=
  affineSpace (ULift.{u} (Fin n)) S

theorem affineFinSpace_def (S : Scheme.{u}) (n : ℕ) :
    affineFinSpace S n = affineSpace (ULift.{u} (Fin n)) S := by
  rfl

/-- The `k`-th panel inclusion $\iota_k : \mathbb{A}^n_S \hookrightarrow \mathbb{A}^{n+1}_S$ lifted
to `SmoothOver S`. -/
def panelInclusionHom (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    affineFinSpace S n ⟶ affineFinSpace S (n + 1) :=
  homMk (AffineSpace.panelInclusion S k) (AffineSpace.panelInclusion_over S k)

theorem forgetToScheme_map_panelInclusionHom (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    (forgetToScheme S).map (panelInclusionHom S k) = AffineSpace.panelInclusion S k := by
  rfl

theorem isClosedImmersionMorphism_panelInclusionHom (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    isClosedImmersionMorphism S (panelInclusionHom S k) := by
  rw [isClosedImmersionMorphism_iff, forgetToScheme_map_panelInclusionHom]
  exact AffineSpace.isClosedImmersion_panelInclusion S k

/-- The `k`-th parameter confluence $\mu_k : \mathbb{A}^{n+1}_S \to \mathbb{A}^n_S$ lifted to
`SmoothOver S`. -/
def confluenceHom (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    affineFinSpace S (n + 1) ⟶ affineFinSpace S n :=
  homMk (AffineSpace.confluenceMap S k) (AffineSpace.confluenceMap_over S k)

theorem forgetToScheme_map_confluenceHom (S : Scheme.{u}) {n : ℕ} (k : Fin (n + 1)) :
    (forgetToScheme S).map (confluenceHom S k) = AffineSpace.confluenceMap S k := by
  rfl

/-- The split `n`-torus $(\mathbb{G}_{m, S})^n = D(\prod_{i=0}^{n-1} t_i) \subseteq \mathbb{A}^n_S$
as an object of `SmoothOver S`. -/
def torus (S : Scheme.{u}) (n : ℕ) : SmoothOver S :=
  let j := ((𝔸(ULift.{u} (Fin n); S)).basicOpen (AffineSpace.torusProductSection S n)).ι
  have h1 : IsOpenImmersion j := inferInstance
  have h2 : QuasiCompact j := inferInstance
  @openSubscheme S (affineFinSpace S n) _ j h1 h2

/-- The canonical open immersion $(\mathbb{G}_{m, S})^n \hookrightarrow \mathbb{A}^n_S$ in
`SmoothOver S`. -/
def torusOpenImmersion (S : Scheme.{u}) (n : ℕ) :
    torus S n ⟶ affineFinSpace S n :=
  let j := ((𝔸(ULift.{u} (Fin n); S)).basicOpen (AffineSpace.torusProductSection S n)).ι
  have h1 : IsOpenImmersion j := inferInstance
  have h2 : QuasiCompact j := inferInstance
  @openSubschemeι S (affineFinSpace S n) _ j h1 h2

theorem isSmoothMorphism_torusOpenImmersion (S : Scheme.{u}) (n : ℕ) :
    isSmoothMorphism S (torusOpenImmersion S n) := by
  rw [isSmoothMorphism_iff, forgetToScheme_map]
  change Smooth ((𝔸(ULift.{u} (Fin n); S)).basicOpen (AffineSpace.torusProductSection S n)).ι
  infer_instance

private lemma preimage_torusBasicOpen_reindex_perm (S : Scheme.{u}) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    AffineSpace.reindex (fun i : ULift.{u} (Fin n) ↦ ULift.up (σ i.down)) S ⁻¹ᵁ
        (𝔸(ULift.{u} (Fin n); S)).basicOpen (AffineSpace.torusProductSection S n) =
      (𝔸(ULift.{u} (Fin n); S)).basicOpen (AffineSpace.torusProductSection S n) := by
  rw [Scheme.preimage_basicOpen_top]
  congr 1
  unfold AffineSpace.torusProductSection
  rw [map_prod]
  have hcoord : ∀ i : Fin n,
      (AffineSpace.reindex (fun j : ULift.{u} (Fin n) ↦ ULift.up (σ j.down)) S).appTop
        (AffineSpace.finCoord S i) = AffineSpace.finCoord S (σ i) := fun i ↦ by
    simp [AffineSpace.finCoord]
  simp_rw [hcoord]
  exact Equiv.prod_comp σ (fun i ↦ AffineSpace.finCoord S i)

/-- Coordinate permutation morphism on `affineFinSpace S n` induced by `σ : Equiv.Perm (Fin n)`. -/
def affineReindexHom (S : Scheme.{u}) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    affineFinSpace S n ⟶ affineFinSpace S n :=
  homMk (AffineSpace.reindex (fun i : ULift.{u} (Fin n) ↦ ULift.up (σ.symm i.down)) S)
    (AffineSpace.reindex_over _ _)

/-- Coordinate permutation morphism on `torus S n` induced by `σ : Equiv.Perm (Fin n)`. -/
def torusPermHom (S : Scheme.{u}) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    torus S n ⟶ torus S n := by
  let U := (𝔸(ULift.{u} (Fin n); S)).basicOpen (AffineSpace.torusProductSection S n)
  let r := AffineSpace.reindex (fun i : ULift.{u} (Fin n) ↦ ULift.up (σ.symm i.down)) S
  have hU : U ≤ r ⁻¹ᵁ U := le_of_eq (preimage_torusBasicOpen_reindex_perm S σ.symm).symm
  refine homMk (r.resLE U U hU) ?_
  change r.resLE U U hU ≫ U.ι ≫ (𝔸(ULift.{u} (Fin n); S) ↘ S) =
    U.ι ≫ (𝔸(ULift.{u} (Fin n); S) ↘ S)
  rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, AffineSpace.reindex_over]

private lemma hom_ext_left {S : Scheme.{u}} {X Y : SmoothOver S} {f g : X ⟶ Y}
    (h : ((forget S).map f).left = ((forget S).map g).left) : f = g := by
  apply (forget S).map_injective
  exact CommaMorphism.ext h (Subsingleton.elim _ _)

@[simp]
lemma torusPermHom_comp_openImmersion (S : Scheme.{u}) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    torusPermHom S σ ≫ torusOpenImmersion S n =
      torusOpenImmersion S n ≫ affineReindexHom S σ := by
  apply hom_ext_left
  exact Scheme.Hom.resLE_comp_ι _ _

private lemma mono_torusOpenImmersion (S : Scheme.{u}) (n : ℕ) :
    Mono (torusOpenImmersion S n) := by
  refine ⟨fun {Z} g h eq ↦ hom_ext_left ?_⟩
  have eq' := congrArg (fun k ↦ ((forget S).map k).left) eq
  let j := ((𝔸(ULift.{u} (Fin n); S)).basicOpen (AffineSpace.torusProductSection S n)).ι
  have hj : Mono j := inferInstance
  change ((forget S).map g).left ≫ j = ((forget S).map h).left ≫ j at eq'
  exact (cancel_mono j).mp eq'

@[simp]
lemma torusPermHom_one (S : Scheme.{u}) (n : ℕ) :
    torusPermHom S (1 : Equiv.Perm (Fin n)) = 𝟙 (torus S n) := by
  have hmono : Mono (torusOpenImmersion S n) := mono_torusOpenImmersion S n
  rw [← cancel_mono (torusOpenImmersion S n), torusPermHom_comp_openImmersion, Category.id_comp]
  have hid : affineReindexHom S (1 : Equiv.Perm (Fin n)) = 𝟙 (affineFinSpace S n) := by
    apply hom_ext_left
    have hfun : (fun i : ULift.{u} (Fin n) ↦ ULift.up ((1 : Equiv.Perm (Fin n)).symm i.down)) =
        id := rfl
    change AffineSpace.reindex _ S = 𝟙 _
    rw [hfun, AffineSpace.reindex_id]
  rw [hid, Category.comp_id]

@[simp]
lemma torusPermHom_mul (S : Scheme.{u}) {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    torusPermHom S (σ * τ) = torusPermHom S τ ≫ torusPermHom S σ := by
  have hmono : Mono (torusOpenImmersion S n) := mono_torusOpenImmersion S n
  have hmul : affineReindexHom S (σ * τ) = affineReindexHom S τ ≫ affineReindexHom S σ := by
    apply hom_ext_left
    let fσ : ULift.{u} (Fin n) ⟶ ULift.{u} (Fin n) :=
      TypeCat.ofHom (fun i ↦ ULift.up (σ.symm i.down))
    let fτ : ULift.{u} (Fin n) ⟶ ULift.{u} (Fin n) :=
      TypeCat.ofHom (fun i ↦ ULift.up (τ.symm i.down))
    have hcomp : (fun i : ULift.{u} (Fin n) ↦ ULift.up ((σ * τ).symm i.down)) = ⇑(fσ ≫ fτ) := by
      funext i
      ext
      simp [fσ, fτ, Equiv.Perm.mul_def]
    change AffineSpace.reindex _ S = AffineSpace.reindex ⇑fτ S ≫ AffineSpace.reindex ⇑fσ S
    rw [hcomp, AffineSpace.reindex_comp]
  rw [← cancel_mono (torusOpenImmersion S n)]
  calc
    torusPermHom S (σ * τ) ≫ torusOpenImmersion S n
        = torusOpenImmersion S n ≫ affineReindexHom S (σ * τ) :=
      torusPermHom_comp_openImmersion S (σ * τ)
    _ = torusOpenImmersion S n ≫ (affineReindexHom S τ ≫ affineReindexHom S σ) := by
      rw [hmul]
    _ = (torusOpenImmersion S n ≫ affineReindexHom S τ) ≫ affineReindexHom S σ :=
      (Category.assoc _ _ _).symm
    _ = (torusPermHom S τ ≫ torusOpenImmersion S n) ≫ affineReindexHom S σ := by
      rw [← torusPermHom_comp_openImmersion]
    _ = torusPermHom S τ ≫ (torusOpenImmersion S n ≫ affineReindexHom S σ) :=
      Category.assoc _ _ _
    _ = torusPermHom S τ ≫ (torusPermHom S σ ≫ torusOpenImmersion S n) := by
      rw [← torusPermHom_comp_openImmersion]
    _ = (torusPermHom S τ ≫ torusPermHom S σ) ≫ torusOpenImmersion S n :=
      (Category.assoc _ _ _).symm

/-- Coordinate permutation automorphism of `torus S n` associated to `σ : Equiv.Perm (Fin n)`. -/
def torusPerm (S : Scheme.{u}) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    torus S n ≅ torus S n where
  hom := torusPermHom S σ
  inv := torusPermHom S σ⁻¹
  hom_inv_id := by rw [← torusPermHom_mul, inv_mul_cancel, torusPermHom_one]
  inv_hom_id := by rw [← torusPermHom_mul, mul_inv_cancel, torusPermHom_one]

/-- The torus-twisted object $X \times_S (\mathbb{G}_{m, S})^n$ in `SmoothOver S`. -/
abbrev torusTwist {S : Scheme.{u}} (X : SmoothOver S) (n : ℕ) : SmoothOver S :=
  X ⨯ torus S n

theorem torusTwist_def {S : Scheme.{u}} (X : SmoothOver S) (n : ℕ) :
    torusTwist X n = (X ⨯ torus S n) := by
  rfl

/-- The canonical smooth projection $q_n : X \times_S (\mathbb{G}_{m, S})^n \to X$. -/
def torusTwistProj {S : Scheme.{u}} (X : SmoothOver S) (n : ℕ) :
    torusTwist X n ⟶ X :=
  Limits.prod.fst

theorem isSmoothMorphism_torusTwistProj {S : Scheme.{u}} (X : SmoothOver S) (n : ℕ) :
    isSmoothMorphism S (torusTwistProj X n) :=
  isSmoothMorphism_prod_fst X (torus S n)

/-- Functorial action $f \times \mathrm{id}_{(\mathbb{G}_m)^n}$ on `torusTwist`. -/
def torusTwistMap {S : Scheme.{u}} {Y X : SmoothOver S} (f : Y ⟶ X) (n : ℕ) :
    torusTwist Y n ⟶ torusTwist X n :=
  Limits.prod.map f (𝟙 (torus S n))

@[simp]
lemma torusTwistMap_id {S : Scheme.{u}} (X : SmoothOver S) (n : ℕ) :
    torusTwistMap (𝟙 X) n = 𝟙 (torusTwist X n) := by
  unfold torusTwistMap
  ext <;> simp

@[simp]
lemma torusTwistMap_comp {S : Scheme.{u}} {Z Y X : SmoothOver S}
    (g : Z ⟶ Y) (f : Y ⟶ X) (n : ℕ) :
    torusTwistMap (g ≫ f) n = torusTwistMap g n ≫ torusTwistMap f n := by
  unfold torusTwistMap
  ext <;> simp

@[simp]
lemma torusTwistMap_comp_proj {S : Scheme.{u}} {Y X : SmoothOver S} (f : Y ⟶ X) (n : ℕ) :
    torusTwistMap f n ≫ torusTwistProj X n = torusTwistProj Y n ≫ f := by
  unfold torusTwistMap torusTwistProj
  simp

/-- If `f : Y ⟶ X` is smooth in `SmoothOver S`, then $f \times \mathrm{id}_{(\mathbb{G}_m)^n}$ is
smooth. -/
theorem isSmoothMorphism_torusTwistMap {S : Scheme.{u}} {Y X : SmoothOver S}
    {f : Y ⟶ X} (hf : isSmoothMorphism S f) (n : ℕ) :
    isSmoothMorphism S (torusTwistMap f n) := by
  rw [isSmoothMorphism_iff, forgetToScheme_map] at hf ⊢
  have hpbY := isPullback_prod Y (torus S n)
  have hpbX := isPullback_prod X (torus S n)
  have hcomm : ((forget S).map (torusTwistMap f n)).left ≫
      ((forget S).map (Limits.prod.fst : X ⨯ torus S n ⟶ X)).left =
      ((forget S).map (Limits.prod.fst : Y ⨯ torus S n ⟶ Y)).left ≫ ((forget S).map f).left := by
    have h1 := congrArg Over.Hom.left ((forget S).map_comp (torusTwistMap f n) (torusTwistProj X n))
    have h2 := congrArg Over.Hom.left ((forget S).map_comp (torusTwistProj Y n) f)
    exact h1.symm.trans ((congrArg (fun k ↦ ((forget S).map k).left)
      (torusTwistMap_comp_proj f n)).trans h2)
  have hsnd : ((forget S).map (torusTwistMap f n)).left ≫
      ((forget S).map (Limits.prod.snd : X ⨯ torus S n ⟶ torus S n)).left =
      ((forget S).map (Limits.prod.snd : Y ⨯ torus S n ⟶ torus S n)).left := by
    have h1 := congrArg Over.Hom.left
      ((forget S).map_comp (torusTwistMap f n) (Limits.prod.snd : X ⨯ torus S n ⟶ torus S n))
    have h2 : torusTwistMap f n ≫ (Limits.prod.snd : X ⨯ torus S n ⟶ torus S n) =
        (Limits.prod.snd : Y ⨯ torus S n ⟶ torus S n) := by
      unfold torusTwistMap
      simp
    exact h1.symm.trans (congrArg (fun k ↦ ((forget S).map k).left) h2)
  have hpb_rel : IsPullback
      (((forget S).map (torusTwistMap f n)).left)
      (((forget S).map (Limits.prod.fst : Y ⨯ torus S n ⟶ Y)).left)
      (((forget S).map (Limits.prod.fst : X ⨯ torus S n ⟶ X)).left)
      (((forget S).map f).left) := by
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ hpbY.lift s.snd
        (s.fst ≫ ((forget S).map (Limits.prod.snd : X ⨯ torus S n ⟶ torus S n)).left) ?_)
      (fun s ↦ ?_)
      (fun s ↦ hpbY.lift_fst _ _ _)
      (fun s m hm₁ hm₂ ↦ ?_)⟩⟩
    · rw [← Over.w ((forget S).map f), ← Category.assoc, ← s.condition, Category.assoc, hpbX.w,
        ← Category.assoc]
    · apply hpbX.hom_ext
      · rw [Category.assoc, hcomm, ← Category.assoc, hpbY.lift_fst, s.condition]
      · rw [Category.assoc, hsnd, hpbY.lift_snd]
    · apply hpbY.hom_ext
      · rw [hm₂, hpbY.lift_fst]
      · rw [hpbY.lift_snd, ← hm₁, Category.assoc, hsnd]
  exact MorphismProperty.of_isPullback hpb_rel.flip hf

/-- Coordinate permutation automorphism on $X \times_S (\mathbb{G}_{m, S})^n$ induced by
`σ : Equiv.Perm (Fin n)`. -/
def torusTwistPerm {S : Scheme.{u}} (X : SmoothOver S) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    torusTwist X n ≅ torusTwist X n :=
  Limits.prod.mapIso (Iso.refl X) (torusPerm S σ)

@[simp]
lemma torusTwistPerm_one {S : Scheme.{u}} (X : SmoothOver S) (n : ℕ) :
    (torusTwistPerm X (1 : Equiv.Perm (Fin n))).hom = 𝟙 (torusTwist X n) := by
  unfold torusTwistPerm torusPerm
  ext <;> simp

@[simp]
lemma torusTwistPerm_mul {S : Scheme.{u}} (X : SmoothOver S) {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) :
    (torusTwistPerm X (σ * τ)).hom =
      (torusTwistPerm X τ).hom ≫ (torusTwistPerm X σ).hom := by
  unfold torusTwistPerm torusPerm
  ext <;> simp

@[simp]
lemma torusTwistPerm_comp_proj {S : Scheme.{u}} (X : SmoothOver S) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (torusTwistPerm X σ).hom ≫ torusTwistProj X n = torusTwistProj X n := by
  unfold torusTwistPerm torusTwistProj
  simp

/-- Adjacent transposition $s_r$ (`0 ≤ r ≤ n - 2`) swapping the `r`-th and `(r + 1)`-st factors of
$(\mathbb{G}_{m, S})^n$ on `torusTwist X n`. -/
def torusTwistAdjSwap {S : Scheme.{u}} (X : SmoothOver S) {n : ℕ}
    (r : ℕ) (hr : r + 1 < n) :
    torusTwist X n ≅ torusTwist X n :=
  torusTwistPerm X (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩)

@[simp]
lemma torusTwistAdjSwap_involutive {S : Scheme.{u}} (X : SmoothOver S) {n : ℕ}
    (r : ℕ) (hr : r + 1 < n) :
    (torusTwistAdjSwap X r hr).hom ≫ (torusTwistAdjSwap X r hr).hom = 𝟙 (torusTwist X n) := by
  unfold torusTwistAdjSwap
  rw [← torusTwistPerm_mul, Equiv.swap_mul_self, torusTwistPerm_one]

/-- When `n = 0`, $X \times_S (\mathbb{G}_{m, S})^0$ is canonically isomorphic to `X` via
`torusTwistProj X 0`. -/
theorem isIso_torusTwistProj_zero {S : Scheme.{u}} (X : SmoothOver S) :
    IsIso (torusTwistProj X 0) := by
  let A0 := 𝔸(ULift.{u} (Fin 0); S)
  let U0 := A0.basicOpen (AffineSpace.torusProductSection S 0)
  have hU_top : U0 = ⊤ := by
    change A0.basicOpen (AffineSpace.torusProductSection S 0) = ⊤
    rw [AffineSpace.torusProductSection_zero]
    exact Scheme.basicOpen_of_isUnit (X := A0) (f := (1 : Γ(A0, ⊤))) isUnit_one
  have h_open_iso : IsIso U0.ι := by
    have hrange : Set.range U0.ι.base = Set.range (𝟙 A0 : A0 ⟶ A0).base := by
      simp [hU_top]
    let eOpen : U0.toScheme ≅ A0 := IsOpenImmersion.isoOfRangeEq U0.ι (𝟙 A0) hrange
    have heq : U0.ι = eOpen.hom := by
      simpa [eOpen] using (IsOpenImmersion.isoOfRangeEq_hom_fac U0.ι (𝟙 A0) hrange).symm
    rw [heq]
    infer_instance
  have h_base_iso : IsIso (A0 ↘ S) := inferInstance
  have h_torus_hom_iso : IsIso ((forget S).obj (torus S 0)).hom := by
    change IsIso (U0.ι ≫ (A0 ↘ S))
    infer_instance
  have hpb := isPullback_prod X (torus S 0)
  have h_fst_iso : IsIso (((forget S).map (torusTwistProj X 0)).left) :=
    IsPullback.isIso_fst_of_isIso hpb
  let g := ((forget S).map (torusTwistProj X 0)).left
  let gInv : ((forget S).obj X).left ⟶ ((forget S).obj (torusTwist X 0)).left := inv g
  have hgInv_over : gInv ≫ ((forget S).obj (torusTwist X 0)).hom = ((forget S).obj X).hom := by
    rw [← cancel_epi g]
    have hw := Over.w ((forget S).map (torusTwistProj X 0))
    calc
      g ≫ gInv ≫ ((forget S).obj (torusTwist X 0)).hom
          = (g ≫ gInv) ≫ ((forget S).obj (torusTwist X 0)).hom := (Category.assoc _ _ _).symm
      _ = ((forget S).obj (torusTwist X 0)).hom := by simp [gInv]
      _ = g ≫ ((forget S).obj X).hom := hw.symm
  refine ⟨⟨homMk gInv hgInv_over, hom_ext_left ?_, hom_ext_left ?_⟩⟩
  · have h1 := congrArg Over.Hom.left
      ((forget S).map_comp (torusTwistProj X 0) (homMk gInv hgInv_over))
    exact h1.trans (IsIso.hom_inv_id g)
  · have h2 := congrArg Over.Hom.left
      ((forget S).map_comp (homMk gInv hgInv_over) (torusTwistProj X 0))
    exact h2.trans (IsIso.inv_hom_id g)

/-! ### Non-Degenerate Witnesses over $\mathrm{Spec}(\mathbb{Q})$ -/

/-- Non-degenerate witness over $\mathrm{Spec}(\mathbb{Q})$: the panel inclusion
$\iota_0 : \mathbb{A}^1_{\mathbb{Q}} \hookrightarrow \mathbb{A}^2_{\mathbb{Q}}$ is a closed
immersion in `SmoothOver (Spec (.of ℚ))`, and the graph projection on
$\mathbb{A}^1_{\mathbb{Q}} \times \mathbb{A}^2_{\mathbb{Q}}$ is smooth. -/
theorem exists_nontrivial_panelInclusion_closedImmersion_over_rat :
    ∃ (S : Scheme.{0}) (_ : Nonempty S) (Z X : SmoothOver S) (i : Z ⟶ X),
      isClosedImmersionMorphism S i ∧ isSmoothMorphism S (graphProjection Z X) := by
  refine ⟨Spec (.of ℚ), inferInstance, affineFinSpace (Spec (.of ℚ)) 1,
    affineFinSpace (Spec (.of ℚ)) 2, panelInclusionHom (Spec (.of ℚ)) 0,
    isClosedImmersionMorphism_panelInclusionHom (Spec (.of ℚ)) 0,
    isSmoothMorphism_graphProjection _ _⟩

end SmoothOver

end AlgebraicGeometry
