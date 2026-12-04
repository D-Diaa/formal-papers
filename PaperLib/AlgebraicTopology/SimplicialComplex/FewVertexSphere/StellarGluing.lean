module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.NewmanBall

import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Combinatorial
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Link
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Manifold

/-!
# Combinatorial Ball Gluing and Newman's Theorem

Culminates the stellar-equivalence gluing tower for combinatorial balls and spheres over arbitrary
decidable-equality vertex types:

1. `PreAbstractSimplicialComplex.IsCombinatorialSphere.isCombinatorialBall_eraseFacets`
   (`Newman(k)`): deleting any combinatorial `k`-ball `B ≤ S` (`1 ≤ k`) from a combinatorial
   `k`-sphere `S` yields a combinatorial `k`-ball `sdiffFacets S B k`.
2. `PreAbstractSimplicialComplex.IsCombinatorialSphere.of_sup_isCombinatorialBall`
   (`TwoBallsSphere(k)`): gluing two combinatorial `k`-balls `B₁, B₂` (`1 ≤ k`) along their entire
   common `(k - 1)`-dimensional pseudomanifold boundary `B₁ ⊓ B₂ = ∂_k B₁ = ∂_k B₂` yields a
   combinatorial `k`-sphere `B₁ ⊔ B₂`.
3. `PreAbstractSimplicialComplex.IsCombinatorialBall.sup_of_inf_isCombinatorialBall`
   (`TwoBallsBall(d + 1)`): gluing two combinatorial `(d + 1)`-balls `B₁, B₂` along a common
   combinatorial `d`-ball `B₁ ⊓ B₂` contained in both boundaries yields a combinatorial
   `(d + 1)`-ball `B₁ ⊔ B₂`.

## Main results

- `PreAbstractSimplicialComplex.eraseFacets_sup_self`:
  absorbing simp rule `sdiffFacets (S ⊔ A) A m = sdiffFacets S A m`.
- `PreAbstractSimplicialComplex.IsCombinatorialSphere.isCombinatorialBall_eraseFacets`:
  Newman's theorem over arbitrary decidable-equality vertex types.
- `PreAbstractSimplicialComplex.IsCombinatorialSphere.of_sup_isCombinatorialBall`:
  gluing two combinatorial `k`-balls along their full common boundary yields a combinatorial
  `k`-sphere.
- `PreAbstractSimplicialComplex.IsCombinatorialBall.sup_of_inf_isCombinatorialBall`:
  gluing two combinatorial `(d + 1)`-balls along a combinatorial `d`-ball in both boundaries yields
  a combinatorial `(d + 1)`-ball.
- `PreAbstractSimplicialComplex.stellarGluing_fin_four_witness`:
  concrete `Fin 4` witness verifying both codimension-zero ball-to-ball gluing along a shared
  boundary edge and full-boundary ball-to-ball gluing into the tetrahedral `2`-sphere.

## References

* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*,
  Geom. Topol. Monogr. 2 (1999), 299–320, doi:10.2140/gtm.1999.2.299.
* M. H. A. Newman, *A Theorem in Combinatory Topology*,
  J. London Math. Soc. s1-6 (1931), 186–192, doi:10.1112/jlms/s1-6.3.186.
* E. C. Zeeman, *Unknotting Combinatorial Balls*,
  Ann. of Math. (2) 78 (1963), 501–526, doi:10.2307/1970538.
-/

public section

open Finset
open PaperLib.PreAbstractSimplicialComplex

universe u

namespace PreAbstractSimplicialComplex

/-! ### 1. Newman's theorem and internal boundary-cone spheres -/

section NewmanAndBoundaryCone

private lemma finite_faces_sup_sg {κ : Type*} {X Y : PreAbstractSimplicialComplex κ}
    (hX : X.faces.Finite) (hY : Y.faces.Finite) : (X ⊔ Y).faces.Finite :=
  (hX.union hY).subset fun _ h ↦ mem_sup.mp h

private lemma finite_faces_point_sg {κ : Type*} (v : κ) : (point v).faces.Finite := by
  rw [← simplex_singleton]
  exact finite_faces_simplex {v}

private lemma map_sup_sg {α β : Type*} [DecidableEq β]
    (K L : PreAbstractSimplicialComplex α) (f : α → β) :
    (K ⊔ L).map f = K.map f ⊔ L.map f := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_sup, mem_map_iff]
  exact ⟨fun ⟨σ, hσ, hEq⟩ ↦ hσ.elim (fun h ↦ Or.inl ⟨σ, h, hEq⟩) (fun h ↦ Or.inr ⟨σ, h, hEq⟩),
    fun h ↦ h.elim (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inl h, hEq⟩) (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inr h, hEq⟩)⟩

private lemma map_inf_sg {α β : Type*} [DecidableEq β]
    (K L : PreAbstractSimplicialComplex α) {f : α → β} (hf : Function.Injective f) :
    (K ⊓ L).map f = K.map f ⊓ L.map f :=
  SetLike.ext fun _ ↦ by
    rw [mem_map_iff, mem_inf, mem_map_iff, mem_map_iff]
    exact ⟨fun ⟨σ, hσ, e⟩ ↦ ⟨⟨σ, (mem_inf.mp hσ).1, e⟩, ⟨σ, (mem_inf.mp hσ).2, e⟩⟩,
      fun ⟨⟨σ₁, h₁, e₁⟩, ⟨σ₂, h₂, e₂⟩⟩ ↦
        ⟨σ₁, mem_inf.mpr ⟨h₁, image_injective hf (e₁.trans e₂.symm) ▸ h₂⟩, e₁⟩⟩

private lemma map_point_sg {α β : Type*} [DecidableEq β] (a : α) (f : α → β) :
    (point a).map f = point (f a) := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_map_iff, mem_point]
  exact ⟨fun ⟨σ, hσ, hEq⟩ ↦ by rw [← hEq, hσ, image_singleton],
    fun hτ ↦ ⟨{a}, rfl, by rw [hτ, image_singleton]⟩⟩

private lemma map_eq_of_eqOn_sg {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {f g : α → β}
    (h : ∀ v : α, ({v} : Finset α) ∈ K → f v = g v) : K.map f = K.map g :=
  SetLike.ext fun _ ↦ by
    rw [mem_map_iff, mem_map_iff]
    exact exists_congr fun _ ↦ and_congr_right fun hσ ↦ by
      rw [image_congr fun x hx ↦ h x (singleton_mem_of_mem hσ hx)]

private lemma exists_fresh_sg {κ : Type*} [Infinite κ]
    {K : PreAbstractSimplicialComplex κ} (hK : K.faces.Finite) (avoid : Finset κ) :
    ∃ v : κ, v ∉ avoid ∧ ({v} : Finset κ) ∉ K := by
  classical
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (avoid ∪ hK.toFinset.biUnion id)
  refine ⟨v, fun h ↦ hv (mem_union_left _ h), fun h ↦ hv (mem_union_right _ ?_)⟩
  exact mem_biUnion.mpr ⟨{v}, hK.mem_toFinset.mpr h, mem_singleton_self v⟩

/-- Taking `sdiffFacets` of `S ⊔ A` relative to `A` absorbs the `A` summand. -/
@[simp]
theorem eraseFacets_sup_self {ι : Type*} (S A : PreAbstractSimplicialComplex ι) (m : ℕ) :
    sdiffFacets (S ⊔ A) A m = sdiffFacets S A m := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_sdiffFacets_iff, mem_sup]
  exact and_congr_right fun _ ↦ exists_congr fun F ↦
    ⟨fun ⟨hF, hc, hnA, hs⟩ ↦ ⟨hF.resolve_right hnA, hc, hnA, hs⟩,
      fun ⟨hFS, hc, hnA, hs⟩ ↦ ⟨Or.inl hFS, hc, hnA, hs⟩⟩

/-- **Newman's Theorem (`Newman(k)`)**: for `1 ≤ k`, deleting the `k`-facets of any combinatorial
`k`-ball `B ≤ S` from a combinatorial `k`-sphere `S` yields a combinatorial `k`-ball
`sdiffFacets S B k`. -/
theorem IsCombinatorialSphere.isCombinatorialBall_eraseFacets {ι : Type*} [DecidableEq ι]
    {S B : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (hS : IsCombinatorialSphere S k) (hB : IsCombinatorialBall B k) (hle : B ≤ S) :
    IsCombinatorialBall (sdiffFacets S B k) k := by
  let f : ι → ℕ ⊕ ι := Sum.inr
  have hf : Function.Injective f := Sum.inr_injective
  have hle' : B.map f ≤ S.map f := fun τ hτ ↦ by
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
    exact mem_map_iff.mpr ⟨σ, hle hσ, rfl⟩
  have hball := isCombinatorialBall_eraseFacets_infinite hk
    ((isCombinatorialSphere_map_iff hf).mpr hS)
    ((PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff hf).mpr hB) hle'
  rw [← map_eraseFacets S B k hf] at hball
  exact (PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff hf).mp hball

private lemma isCombinatorialSphere_sup_disjJoin_point_pseudomanifoldBoundary
    {κ : Type*} [DecidableEq κ] {B : PreAbstractSimplicialComplex κ} {v₀ : κ} {k : ℕ}
    (hk : 1 ≤ k) (hB : IsCombinatorialBall B k) (hv₀ : ({v₀} : Finset κ) ∉ B) :
    IsCombinatorialSphere (B ⊔ disjJoin (point v₀) (B.pseudomanifoldBoundary k)) k := by
  let f : κ → Unit ⊕ κ := fun x ↦ if x = v₀ then Sum.inl () else Sum.inr x
  have hf : Function.Injective f := fun a b hab ↦ by
    dsimp only [f] at hab
    by_cases ha : a = v₀
    · by_cases hb : b = v₀
      · exact ha.trans hb.symm
      · simp only [ha, hb, ↓reduceIte] at hab
        exact absurd hab Sum.inl_ne_inr
    · by_cases hb : b = v₀
      · simp only [ha, hb, ↓reduceIte] at hab
        exact absurd hab Sum.inr_ne_inl
      · simp only [ha, hb, ↓reduceIte] at hab
        exact Sum.inr.inj hab
  have hB_map : B.map f = B.map Sum.inr :=
    map_eq_of_eqOn_sg fun x hx ↦ by
      have hne : x ≠ v₀ := fun e ↦ hv₀ (e ▸ hx)
      simp [f, hne]
  have hbdry_map : (B.pseudomanifoldBoundary k).map f =
      (B.pseudomanifoldBoundary k).map Sum.inr :=
    map_eq_of_eqOn_sg fun x hx ↦ by
      have hne : x ≠ v₀ := fun e ↦ hv₀ (pseudomanifoldBoundary_le B k (e ▸ hx))
      simp [f, hne]
  have hp_map : (point v₀).map f = point (Sum.inl ()) := by
    rw [map_point_sg]
    simp [f]
  have htoL_inr : ∀ β : Finset κ, (β.image (Sum.inr : κ → Unit ⊕ κ)).toLeft = ∅ := fun β ↦ by
    ext u
    simp
  have htoR_inr : ∀ β : Finset κ, (β.image (Sum.inr : κ → Unit ⊕ κ)).toRight = β := fun β ↦ by
    ext y
    simp
  have hcone_eq :
      disjJoin (point (Sum.inl ())) ((B.pseudomanifoldBoundary k).map Sum.inr) =
        join (point ()) (B.pseudomanifoldBoundary k) := by
    refine SetLike.ext fun ω ↦ ?_
    rw [mem_disjJoin_iff, mem_join_iff]
    constructor
    · rintro (h1 | ⟨β, hβ, rfl⟩ | ⟨α, hα, _, ⟨β, hβ, rfl⟩, rfl⟩)
      · rw [mem_point.mp h1]
        have hL0 : ({Sum.inl ()} : Finset (Unit ⊕ κ)).toLeft = {()} := by
          ext u
          simp
        have hR0 : ({Sum.inl ()} : Finset (Unit ⊕ κ)).toRight = ∅ := by
          ext y
          simp
        exact ⟨singleton_nonempty _, Or.inr (mem_point.mpr hL0), Or.inl hR0⟩
      · exact ⟨((B.pseudomanifoldBoundary k).isRelLowerSet_faces hβ).1.image Sum.inr,
          Or.inl (htoL_inr β), Or.inr ((htoR_inr β).symm ▸ hβ)⟩
      · rw [mem_point.mp hα]
        have hL : (({Sum.inl ()} : Finset (Unit ⊕ κ)) ∪ β.image Sum.inr).toLeft = {()} := by
          ext u
          simp
        have hR : (({Sum.inl ()} : Finset (Unit ⊕ κ)) ∪ β.image Sum.inr).toRight = β := by
          ext y
          simp
        exact ⟨(singleton_nonempty _).mono subset_union_left,
          Or.inr (mem_point.mpr hL), Or.inr (hR.symm ▸ hβ)⟩
    · rintro ⟨hωne, hl, hr⟩
      have hsplit := ω.toLeft_disjSum_toRight
      rcases hl with hl0 | hl1
      · rcases hr with hr0 | hrB
        · rw [hl0, hr0, empty_disjSum, Finset.map_empty] at hsplit
          exact absurd hsplit.symm hωne.ne_empty
        · refine Or.inr (Or.inl ⟨ω.toRight, hrB, ?_⟩)
          rw [hl0, empty_disjSum, Finset.map_eq_image] at hsplit
          exact hsplit
      · rw [mem_point.mp hl1] at hsplit
        rcases hr with hr0 | hrB
        · rw [hr0, disjSum_empty, Finset.map_singleton] at hsplit
          exact Or.inl (mem_point.mpr hsplit.symm)
        · refine Or.inr (Or.inr ⟨{Sum.inl ()}, mem_point.mpr rfl,
            ω.toRight.image Sum.inr, ⟨ω.toRight, hrB, rfl⟩, ?_⟩)
          ext z
          conv_rhs => rw [← hsplit]
          cases z
          · simp [mem_disjSum]
          · simp [mem_disjSum]
  have htot_map :
      (B ⊔ disjJoin (point v₀) (B.pseudomanifoldBoundary k)).map f = boundaryCone B k := by
    rw [map_sup_sg, hB_map, map_disjJoin, hp_map, hbdry_map, hcone_eq, boundaryCone_def]
  refine (isCombinatorialSphere_map_iff hf).mp ?_
  rw [htot_map]
  exact hB.isCombinatorialSphere_boundaryCone hk

end NewmanAndBoundaryCone

/-! ### 2. Gluing two combinatorial `k`-balls along their entire common boundary -/

section TwoBallsSphere

private def GlueSphereProp {κ : Type*} [DecidableEq κ] (k : ℕ)
    (X : PreAbstractSimplicialComplex κ) : Prop :=
  ∀ B : PreAbstractSimplicialComplex κ,
    IsCombinatorialBall B k →
    B ⊓ X = X.pseudomanifoldBoundary k →
    B.pseudomanifoldBoundary k = X.pseudomanifoldBoundary k →
    IsCombinatorialSphere (B ⊔ X) k

private lemma glueSphereProp_simplex {κ : Type*} [DecidableEq κ] [Infinite κ]
    {V : Finset κ} {k : ℕ} (hk : 1 ≤ k) (hV : V.card = k + 1) :
    GlueSphereProp k (simplex V) := by
  intro B hB hBX hB_bdry
  have hVne : V.Nonempty := card_pos.mp (by omega)
  have hsb_eq : (simplex V).pseudomanifoldBoundary k = simplexBoundary V :=
    pseudomanifoldBoundary_simplex hk hV
  have hV_not_B : V ∉ B := fun hVB ↦ by
    have hmem : V ∈ simplexBoundary V :=
      hsb_eq ▸ hBX ▸ mem_inf.mpr ⟨hVB, self_mem_simplex.mpr hVne⟩
    exact (mem_simplexBoundary.mp hmem).2.ne rfl
  obtain ⟨v₀, hv₀V, hv₀_not⟩ :=
    exists_fresh_sg (finite_faces_sup_sg hB.finite_faces (finite_faces_simplex V)) V
  have hv₀B : ({v₀} : Finset κ) ∉ B := fun h ↦ hv₀_not (Or.inl h)
  have hsd_eq : stellarSubdivision (B ⊔ simplex V) V v₀ =
      B ⊔ disjJoin (point v₀) (B.pseudomanifoldBoundary k) := by
    rw [stellarSubdivision_sup,
      stellarSubdivision_eq_self_of_notMem hv₀B hVne hV_not_B,
      stellarSubdivision_simplex_self hVne hv₀V,
      disjJoin_comm (simplexBoundary V) (point v₀), ← hsb_eq, ← hB_bdry]
  have hsph_cone := isCombinatorialSphere_sup_disjJoin_point_pseudomanifoldBoundary hk hB hv₀B
  have hse := hsd_eq ▸ stellarEquivalent_stellarSubdivision
    (Or.inr (self_mem_simplex.mpr hVne) : V ∈ B ⊔ simplex V) hv₀_not
  exact IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling
    hse.stellarEquivalentUpToRelabeling hsph_cone

private lemma glueSphereProp_map_equiv {κ : Type*} [DecidableEq κ] {k : ℕ}
    {X : PreAbstractSimplicialComplex κ} (e : κ ≃ κ) (h : GlueSphereProp k X) :
    GlueSphereProp k (X.map e) := by
  intro B hB hBX hB_bdry
  have hXe : (X.map e).map e.symm = X := by
    rw [map_map, e.symm_comp_self, map_id]
  have hBe : (B.map e.symm).map e = B := by
    rw [map_map, e.self_comp_symm, map_id]
  have hBX' : B.map e.symm ⊓ X = X.pseudomanifoldBoundary k := calc
    B.map e.symm ⊓ X = B.map e.symm ⊓ (X.map e).map e.symm := by rw [hXe]
    _ = (B ⊓ X.map e).map e.symm := (map_inf_sg B (X.map e) e.symm.injective).symm
    _ = X.pseudomanifoldBoundary k := by
      rw [hBX, PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary (X.map e) k
        e.symm.injective, hXe]
  have hB'_bdry : (B.map e.symm).pseudomanifoldBoundary k = X.pseudomanifoldBoundary k := by
    rw [← PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary B k e.symm.injective,
      hB_bdry,
      PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary (X.map e) k
        e.symm.injective, hXe]
  have hsph := h (B.map e.symm)
    ((PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff e.symm.injective).mpr hB)
    hBX' hB'_bdry
  have hsph' : IsCombinatorialSphere ((B.map e.symm ⊔ X).map e) k :=
    (isCombinatorialSphere_map_iff e.injective).mpr hsph
  rwa [map_sup_sg, hBe] at hsph'

private lemma glueSphereProp_of_stellarSubdivision {κ : Type*} [DecidableEq κ] [Infinite κ]
    {X : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ} {k : ℕ}
    (hk : 1 ≤ k) (hX : IsCombinatorialBall X k) (hτ : τ ∈ X) (hz : ({z} : Finset κ) ∉ X)
    (hY : GlueSphereProp k (stellarSubdivision X τ z)) :
    GlueSphereProp k X := by
  intro B hB hBX hB_bdry
  have hτne : τ.Nonempty := (X.isRelLowerSet_faces hτ).1
  obtain ⟨z', _, hz'_not⟩ :=
    exists_fresh_sg (finite_faces_sup_sg hB.finite_faces hX.finite_faces) {z}
  have hz'B : ({z'} : Finset κ) ∉ B := fun h ↦ hz'_not (Or.inl h)
  have hz'X : ({z'} : Finset κ) ∉ X := fun h ↦ hz'_not (Or.inr h)
  let e : κ ≃ κ := Equiv.swap z z'
  have hX_fix : X.map e = X :=
    (map_eq_of_eqOn_sg (f := e) (g := id) fun v hv ↦
      Equiv.swap_apply_of_ne_of_ne (fun ev : v = z ↦ hz (ev ▸ hv))
        (fun ev : v = z' ↦ hz'X (ev ▸ hv))).trans map_id
  have hτ_fix : τ.image e = τ := (image_congr (g := id) fun v hv ↦
    Equiv.swap_apply_of_ne_of_ne (fun ev : v = z ↦ hz (ev ▸ singleton_mem_of_mem hτ hv))
      (fun ev : v = z' ↦ hz'X (ev ▸ singleton_mem_of_mem hτ hv))).trans image_id
  have hY_swap : (stellarSubdivision X τ z).map e = stellarSubdivision X τ z' := by
    rw [map_stellarSubdivision e e.injective, hX_fix, hτ_fix, Equiv.swap_apply_left]
  have hY'_prop : GlueSphereProp k (stellarSubdivision X τ z') :=
    hY_swap ▸ glueSphereProp_map_equiv e hY
  let B' := stellarSubdivision B τ z'
  let X' := stellarSubdivision X τ z'
  have hB'_ball : IsCombinatorialBall B' k := by
    by_cases hτB : τ ∈ B
    · exact hB.of_stellarEquivalentUpToRelabeling
        (stellarEquivalent_stellarSubdivision hτB hz'B).symm.stellarEquivalentUpToRelabeling
    · rw [show B' = B from stellarSubdivision_eq_self_of_notMem hz'B hτne hτB]
      exact hB
  have hB'X' : B' ⊓ X' = X'.pseudomanifoldBoundary k := by
    rw [show B' ⊓ X' = stellarSubdivision (B ⊓ X) τ z' from (stellarSubdivision_inf B X τ z').symm,
      hBX,
      ← PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision hk hX.isPure
        hz'X]
  have hB'_bdry : B'.pseudomanifoldBoundary k = X'.pseudomanifoldBoundary k := by
    rw [PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision hk hB.isPure
        hz'B, hB_bdry,
      ← PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision hk hX.isPure
        hz'X]
  have hsph' : IsCombinatorialSphere (stellarSubdivision (B ⊔ X) τ z') k := by
    rw [stellarSubdivision_sup]
    exact hY'_prop B' hB'_ball hB'X' hB'_bdry
  exact IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling
    (stellarEquivalent_stellarSubdivision (Or.inr hτ : τ ∈ B ⊔ X)
      hz'_not).stellarEquivalentUpToRelabeling hsph'

private lemma glueSphereProp_stellarSubdivision_edge {κ : Type*} [DecidableEq κ] [Infinite κ]
    {X : PreAbstractSimplicialComplex κ} {a b z : κ} {k : ℕ}
    (hk : 1 ≤ k) (hX : IsCombinatorialBall X k) (hab : a ≠ b)
    (hτ : ({a, b} : Finset κ) ∈ X) (hz : ({z} : Finset κ) ∉ X)
    (hX_prop : GlueSphereProp k X) :
    GlueSphereProp k (stellarSubdivision X {a, b} z) := by
  intro B hB hBY hB_bdry
  let τ : Finset κ := {a, b}
  let Y := stellarSubdivision X τ z
  have hτne : τ.Nonempty := insert_nonempty a {b}
  have hτ_not_Y : τ ∉ Y := by
    rw [show Y = stellarSubdivision X τ z from rfl,
      mem_stellarSubdivision_iff_of_notMem (notMem_of_singleton_notMem hz hτ)]
    exact fun h ↦ h.2 Subset.rfl
  have hex_B₁ : ∃ B₁ : PreAbstractSimplicialComplex κ,
      IsCombinatorialBall B₁ k ∧ τ ∉ B₁ ∧
      B₁.pseudomanifoldBoundary k = Y.pseudomanifoldBoundary k ∧
      B₁ ⊓ Y = Y.pseudomanifoldBoundary k ∧ StellarEquivalent (B ⊔ Y) (B₁ ⊔ Y) := by
    by_cases hτB : τ ∈ B
    · obtain ⟨q₀, _, hq₀_not⟩ := exists_fresh_sg
        (finite_faces_sup_sg (finite_faces_sup_sg hB.finite_faces hX.finite_faces)
          (finite_faces_point_sg z)) {z, a, b}
      have hq₀B : ({q₀} : Finset κ) ∉ B := fun h ↦ hq₀_not (Or.inl (Or.inl h))
      have hq₀X : ({q₀} : Finset κ) ∉ X := fun h ↦ hq₀_not (Or.inl (Or.inr h))
      have hq₀z : q₀ ≠ z := fun e ↦ hq₀_not (Or.inr (mem_point.mpr (e ▸ rfl)))
      have hq₀Y : ({q₀} : Finset κ) ∉ Y := by
        rw [show Y = stellarSubdivision X τ z from rfl,
          mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using hq₀z)]
        exact fun h ↦ hq₀X h.1
      let B₁ := stellarSubdivision B τ q₀
      have hse₁ : StellarEquivalent B B₁ := stellarEquivalent_stellarSubdivision hτB hq₀B
      have hτ_not_bdryY : τ ∉ Y.pseudomanifoldBoundary k :=
        fun h ↦ hτ_not_Y (pseudomanifoldBoundary_le Y k h)
      have hB₁_bdry : B₁.pseudomanifoldBoundary k = Y.pseudomanifoldBoundary k :=
        (PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision_of_notMem
          hk hB.isPure hτB hq₀B (hB_bdry ▸ hτ_not_bdryY)).trans hB_bdry
      have hY_sd : stellarSubdivision Y τ q₀ = Y :=
        stellarSubdivision_eq_self_of_notMem hq₀Y hτne hτ_not_Y
      have hbdryY_sd : stellarSubdivision (Y.pseudomanifoldBoundary k) τ q₀ =
          Y.pseudomanifoldBoundary k :=
        stellarSubdivision_eq_self_of_notMem (fun h ↦ hq₀Y (pseudomanifoldBoundary_le Y k h))
          hτne hτ_not_bdryY
      have hB₁_inf : B₁ ⊓ Y = Y.pseudomanifoldBoundary k := calc
        B₁ ⊓ Y = stellarSubdivision B τ q₀ ⊓ stellarSubdivision Y τ q₀ := by rw [hY_sd]
        _ = stellarSubdivision (B ⊓ Y) τ q₀ := (stellarSubdivision_inf B Y τ q₀).symm
        _ = Y.pseudomanifoldBoundary k := by rw [hBY, hbdryY_sd]
      have hBY_sd : stellarSubdivision (B ⊔ Y) τ q₀ = B₁ ⊔ Y := by
        rw [stellarSubdivision_sup, hY_sd]
      have hse_BY : StellarEquivalent (B ⊔ Y) (B₁ ⊔ Y) :=
        hBY_sd ▸ stellarEquivalent_stellarSubdivision (Or.inl hτB)
          (fun h ↦ (mem_sup.mp h).elim hq₀B hq₀Y)
      have hq₀_τ : q₀ ∉ τ := fun h ↦ hq₀X (singleton_mem_of_mem hτ h)
      have hτ_not_B₁ : τ ∉ B₁ := by
        rw [show B₁ = stellarSubdivision B τ q₀ from rfl,
          mem_stellarSubdivision_iff_of_notMem hq₀_τ]
        exact fun h ↦ h.2 Subset.rfl
      exact ⟨B₁, hB.of_stellarEquivalentUpToRelabeling hse₁.symm.stellarEquivalentUpToRelabeling,
        hτ_not_B₁, hB₁_bdry, hB₁_inf, hse_BY⟩
    · exact ⟨B, hB, hτB, hB_bdry, hBY, .refl _⟩
  obtain ⟨B₁, hB₁_ball, hτ_not_B₁, hB₁_bdry, hB₁_inf, hse_BY⟩ := hex_B₁
  by_cases hab_bdryX : τ ∈ X.pseudomanifoldBoundary k
  · obtain ⟨hse_pil, hbdry_pil, hinter_pil⟩ :=
      sup_boundary_pillow_props hk hX
        (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold
          hB₁_ball)
        hB₁_ball.finite_faces hab hab_bdryX hz hτ_not_B₁ hB₁_bdry hB₁_inf
    let B₂ := B₁ ⊔ disjJoin (simplex {a, b, z}) (ballBoundary (link X {a, b}) (k - 2))
    have hB₂_ball : IsCombinatorialBall B₂ k :=
      hB₁_ball.of_stellarEquivalentUpToRelabeling hse_pil.symm.stellarEquivalentUpToRelabeling
    have hsph₂ : IsCombinatorialSphere (B₂ ⊔ X) k :=
      hX_prop B₂ hB₂_ball hinter_pil hbdry_pil
    have hse_glued := stellarEquivalent_sup_pillow_stellarSubdivision_edge hk hX
      hB₁_ball.finite_faces hab hab_bdryX hz hτ_not_B₁ hB₁_inf
    exact IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling
      (hse_BY.trans hse_glued).stellarEquivalentUpToRelabeling hsph₂
  · have hY_bdry_eq : Y.pseudomanifoldBoundary k = X.pseudomanifoldBoundary k :=
      PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision_of_notMem
        hk hX.isPure hτ hz hab_bdryX
    have hz_not_B₁ : ({z} : Finset κ) ∉ B₁ := fun hzB₁ ↦ by
      have hzY : ({z} : Finset κ) ∈ Y := singleton_mem_stellarSubdivision_iff.mpr hτ
      have hz_bx : ({z} : Finset κ) ∈ X.pseudomanifoldBoundary k :=
        hY_bdry_eq ▸ hB₁_inf ▸ mem_inf.mpr ⟨hzB₁, hzY⟩
      exact hz (pseudomanifoldBoundary_le X k hz_bx)
    have hB₁X_inf : B₁ ⊓ X = X.pseudomanifoldBoundary k := by
      refine le_antisymm (fun σ hσ ↦ ?_) ?_
      · obtain ⟨hσB₁, hσX⟩ := mem_inf.mp hσ
        have hzσ : z ∉ σ := notMem_of_singleton_notMem hz hσX
        have hnot_τ : ¬ τ ⊆ σ := fun hs ↦
          hτ_not_B₁ ((B₁.isRelLowerSet_faces hσB₁).2 hs hτne)
        have hσY : σ ∈ Y := (mem_stellarSubdivision_iff_of_notMem hzσ).mpr ⟨hσX, hnot_τ⟩
        exact hY_bdry_eq ▸ hB₁_inf ▸ mem_inf.mpr ⟨hσB₁, hσY⟩
      · exact le_inf (hY_bdry_eq ▸ hB₁_inf ▸ inf_le_left) (pseudomanifoldBoundary_le X k)
    have hsph_X : IsCombinatorialSphere (B₁ ⊔ X) k :=
      hX_prop B₁ hB₁_ball hB₁X_inf (hB₁_bdry.trans hY_bdry_eq)
    have hsd_B₁X : stellarSubdivision (B₁ ⊔ X) τ z = B₁ ⊔ Y := by
      rw [stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hz_not_B₁ hτne hτ_not_B₁]
    have hse_B₁X : StellarEquivalent (B₁ ⊔ X) (B₁ ⊔ Y) :=
      hsd_B₁X ▸ stellarEquivalent_stellarSubdivision (Or.inr hτ)
        (fun h ↦ (mem_sup.mp h).elim hz_not_B₁ hz)
    exact IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling
      (hse_BY.trans hse_B₁X.symm).stellarEquivalentUpToRelabeling hsph_X

private lemma isCombinatorialSphere_of_sup_infinite {κ : Type*} [DecidableEq κ] [Infinite κ]
    {B₁ B₂ : PreAbstractSimplicialComplex κ} {k : ℕ} (hk : 1 ≤ k)
    (hB₁ : IsCombinatorialBall B₁ k) (hB₂ : IsCombinatorialBall B₂ k)
    (hbdry₁ : B₁ ⊓ B₂ = B₁.pseudomanifoldBoundary k)
    (hbdry₂ : B₁ ⊓ B₂ = B₂.pseudomanifoldBoundary k) :
    IsCombinatorialSphere (B₁ ⊔ B₂) k := by
  obtain ⟨V₁, hV₁, hse⟩ := hB₂.exists_simplex_stellarEquivalent
  have heqv := (stellarEquivalent_card_le_two hB₂.finite_faces).mp hse
  have hchain : ∀ X Y : PreAbstractSimplicialComplex κ,
      Relation.EqvGen IsEdgeOrVertexStellarMove X Y →
      (IsCombinatorialBall X k ↔ IsCombinatorialBall Y k) ∧
      ((IsCombinatorialBall X k → GlueSphereProp k X) ↔
        (IsCombinatorialBall Y k → GlueSphereProp k Y)) := by
    intro X Y hXY
    induction hXY with
    | rel X Y hM =>
      obtain ⟨τ, z, hτ, hcard, hz, rfl⟩ := isEdgeOrVertexStellarMove_iff.mp hM
      have hb_iff : IsCombinatorialBall X k ↔
          IsCombinatorialBall (stellarSubdivision X τ z) k :=
        ⟨fun hXb ↦ hXb.of_stellarEquivalentUpToRelabeling
            (stellarEquivalent_stellarSubdivision hτ hz).symm.stellarEquivalentUpToRelabeling,
          IsCombinatorialBall.of_stellarEquivalentUpToRelabeling
            (stellarEquivalent_stellarSubdivision hτ hz).stellarEquivalentUpToRelabeling⟩
      refine ⟨hb_iff, ⟨fun hX hY ↦ ?_, fun hY hX ↦ ?_⟩⟩
      · have hXb := hb_iff.mpr hY
        have hpos : 1 ≤ τ.card := card_pos.mpr (X.isRelLowerSet_faces hτ).1
        rcases eq_or_lt_of_le hpos with hc1 | hc2
        · obtain ⟨x, rfl⟩ := card_eq_one.mp hc1.symm
          rw [stellarSubdivision_singleton_eq_map_swap hτ hz]
          exact glueSphereProp_map_equiv (Equiv.swap x z) (hX hXb)
        · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (le_antisymm hcard hc2)
          exact glueSphereProp_stellarSubdivision_edge hk hXb hab hτ hz (hX hXb)
      · exact glueSphereProp_of_stellarSubdivision hk hX hτ hz (hY (hb_iff.mp hX))
    | refl _ => exact ⟨Iff.rfl, Iff.rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  exact (((hchain B₂ (simplex V₁) heqv).2.mpr fun _ ↦ glueSphereProp_simplex hk hV₁) hB₂)
    B₁ hB₁ hbdry₂ (hbdry₁.symm.trans hbdry₂)

/-- **Gluing Two Combinatorial `k`-Balls Along Their Full Boundary (`TwoBallsSphere(k)`)**: if
`1 ≤ k` and two combinatorial `k`-balls `B₁, B₂` meet along their entire common `(k - 1)`-boundary
(`B₁ ⊓ B₂ = B₁.pseudomanifoldBoundary k = B₂.pseudomanifoldBoundary k`), then `B₁ ⊔ B₂` is a
combinatorial `k`-sphere. -/
theorem IsCombinatorialSphere.of_sup_isCombinatorialBall {ι : Type*} [DecidableEq ι]
    {B₁ B₂ : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (hB₁ : IsCombinatorialBall B₁ k) (hB₂ : IsCombinatorialBall B₂ k)
    (hbdry₁ : B₁ ⊓ B₂ = B₁.pseudomanifoldBoundary k)
    (hbdry₂ : B₁ ⊓ B₂ = B₂.pseudomanifoldBoundary k) :
    IsCombinatorialSphere (B₁ ⊔ B₂) k := by
  let f : ι → ℕ ⊕ ι := Sum.inr
  have hf : Function.Injective f := Sum.inr_injective
  have h1 : B₁.map f ⊓ B₂.map f = (B₁.map f).pseudomanifoldBoundary k := by
    rw [← map_inf_sg B₁ B₂ hf, hbdry₁,
      PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary B₁ k hf]
  have h2 : B₁.map f ⊓ B₂.map f = (B₂.map f).pseudomanifoldBoundary k := by
    rw [← map_inf_sg B₁ B₂ hf, hbdry₂,
      PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary B₂ k hf]
  refine (isCombinatorialSphere_map_iff hf).mp ?_
  rw [map_sup_sg]
  exact isCombinatorialSphere_of_sup_infinite hk
    ((PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff hf).mpr hB₁)
    ((PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff hf).mpr hB₂) h1 h2

end TwoBallsSphere

/-! ### 3. Gluing two `(d + 1)`-balls along a boundary `d`-ball and Bagchi--Datta Lemma 2 -/

section TwoBallsBallAndDerivedBall

private lemma inf_disjJoin_point_of_notMem {κ : Type*} [DecidableEq κ]
    {M A : PreAbstractSimplicialComplex κ} {v₀ : κ} (hv₀M : ({v₀} : Finset κ) ∉ M) :
    M ⊓ disjJoin (point v₀) A = M ⊓ A := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_inf, mem_inf, mem_disjJoin_iff]
  refine and_congr_right fun hσM ↦ ⟨fun h ↦ ?_, fun hA ↦ Or.inr (Or.inl hA)⟩
  have hv₀σ : v₀ ∉ σ := notMem_of_singleton_notMem hv₀M hσM
  rcases h with hp | hA | ⟨α, hα, _, _, rfl⟩
  · exact absurd (mem_point.mp hp ▸ mem_singleton_self v₀) hv₀σ
  · exact hA
  · exact absurd (mem_union_left _ (mem_point.mp hα ▸ mem_singleton_self v₀)) hv₀σ

private lemma disjJoin_point_inf {κ : Type*} [DecidableEq κ]
    {A B : PreAbstractSimplicialComplex κ} {v₀ : κ}
    (hv₀A : ({v₀} : Finset κ) ∉ A) (hv₀B : ({v₀} : Finset κ) ∉ B) :
    disjJoin (point v₀) A ⊓ disjJoin (point v₀) B = disjJoin (point v₀) (A ⊓ B) := by
  have hmem_cone : ∀ {X : PreAbstractSimplicialComplex κ}, ({v₀} : Finset κ) ∉ X →
      ∀ {ρ : Finset κ}, v₀ ∉ ρ → ρ.Nonempty → (insert v₀ ρ ∈ disjJoin (point v₀) X ↔ ρ ∈ X) :=
    fun {X} hvX {ρ} hvρ hρne ↦ by
      rw [mem_disjJoin_iff]
      refine ⟨fun h ↦ ?_, fun hρX ↦
        Or.inr (Or.inr ⟨{v₀}, mem_point.mpr rfl, ρ, hρX, singleton_union v₀ ρ⟩)⟩
      rcases h with hp | hX | ⟨α, hα, β, hβ, hEq⟩
      · obtain ⟨x, hx⟩ := hρne
        exact absurd (mem_singleton.mp (mem_point.mp hp ▸ mem_insert_of_mem hx))
          (fun e : x = v₀ ↦ hvρ (e ▸ hx))
      · exact absurd (mem_insert_self v₀ ρ) (notMem_of_singleton_notMem hvX hX)
      · rw [mem_point.mp hα, singleton_union] at hEq
        have hvβ : v₀ ∉ β := notMem_of_singleton_notMem hvX hβ
        have hβρ : β = ρ := by
          have her := congrArg (fun s : Finset κ ↦ s.erase v₀) hEq
          rwa [erase_insert hvβ, erase_insert hvρ] at her
        exact hβρ ▸ hβ
  refine SetLike.ext fun σ ↦ ?_
  by_cases hv₀σ : v₀ ∈ σ
  · rcases (σ.erase v₀).eq_empty_or_nonempty with her0 | herne
    · have hσ_eq : σ = {v₀} := by
        rw [← insert_erase hv₀σ, her0, insert_empty_eq]
      rw [hσ_eq, mem_inf]
      exact ⟨fun _ ↦ left_le_disjJoin _ _ (mem_point.mpr rfl),
        fun _ ↦ ⟨left_le_disjJoin _ _ (mem_point.mpr rfl),
          left_le_disjJoin _ _ (mem_point.mpr rfl)⟩⟩
    · have hv_er : v₀ ∉ σ.erase v₀ := notMem_erase v₀ σ
      rw [← insert_erase hv₀σ, mem_inf, hmem_cone hv₀A hv_er herne,
        hmem_cone hv₀B hv_er herne,
        hmem_cone (fun h ↦ hv₀A (mem_inf.mp h).1) hv_er herne, mem_inf]
  · have hno_v : ∀ {X : PreAbstractSimplicialComplex κ},
        (σ ∈ disjJoin (point v₀) X ↔ σ ∈ X) := fun {X} ↦ by
      rw [mem_disjJoin_iff]
      refine ⟨fun h ↦ ?_, fun hX ↦ Or.inr (Or.inl hX)⟩
      rcases h with hp | hX | ⟨α, hα, _, _, rfl⟩
      · exact absurd (mem_point.mp hp ▸ mem_singleton_self v₀) hv₀σ
      · exact hX
      · exact absurd (mem_union_left _ (mem_point.mp hα ▸ mem_singleton_self v₀)) hv₀σ
    rw [mem_inf, hno_v, hno_v, hno_v, mem_inf]

private lemma pseudomanifoldBoundary_disjJoin_point_ballBoundary
    {κ : Type*} [DecidableEq κ] {J : PreAbstractSimplicialComplex κ} {v₀ : κ} {d : ℕ}
    (hJ : IsCombinatorialBall J d) (hv₀J : ({v₀} : Finset κ) ∉ J) :
    (disjJoin (point v₀) J).pseudomanifoldBoundary (d + 1) =
      J ⊔ disjJoin (point v₀) (ballBoundary J d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · obtain ⟨x, rfl⟩ := isCombinatorialBall_zero_iff.mp hJ
    have hv₀x : v₀ ≠ x := fun e ↦ hv₀J (e ▸ self_mem_simplex.mpr (singleton_nonempty v₀))
    rw [ballBoundary_zero, disjJoin_bot_right, disjJoin_point_simplex,
      pseudomanifoldBoundary_simplex (by decide) (card_pair hv₀x),
      simplexBoundary_pair_eq_sup_point hv₀x, simplex_singleton, sup_comm]
  · rw [ballBoundary_of_ne_zero J (by omega)]
    exact hJ.pseudomanifoldBoundary_disjJoin_point hd1 hv₀J

private lemma isPure_sup_sg {ι : Type*} {A B : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hA : A.IsPure m) (hB : B.IsPure m) : (A ⊔ B).IsPure m :=
  isPure_iff.mpr fun _ hσ ↦ (mem_sup.mp hσ).elim
    (fun h1 ↦ let ⟨F, hF, hs, hc⟩ := hA.exists_coface h1
      ⟨F, Or.inl hF, hs, hc⟩)
    (fun h2 ↦ let ⟨F, hF, hs, hc⟩ := hB.exists_coface h2
      ⟨F, Or.inr hF, hs, hc⟩)

private lemma exists_boundary_ball_complements {κ : Type*} [DecidableEq κ]
    {B₁ B₂ : PreAbstractSimplicialComplex κ} {d : ℕ}
    (hB₁ : IsCombinatorialBall B₁ (d + 1)) (hB₂ : IsCombinatorialBall B₂ (d + 1))
    (hJ : IsCombinatorialBall (B₁ ⊓ B₂) d)
    (hle₁ : B₁ ⊓ B₂ ≤ B₁.pseudomanifoldBoundary (d + 1))
    (hle₂ : B₁ ⊓ B₂ ≤ B₂.pseudomanifoldBoundary (d + 1)) :
    ∃ J₁' J₂' : PreAbstractSimplicialComplex κ,
      IsCombinatorialBall J₁' d ∧ IsCombinatorialBall J₂' d ∧
      (B₁ ⊓ B₂) ⊔ J₁' = B₁.pseudomanifoldBoundary (d + 1) ∧
      (B₁ ⊓ B₂) ⊔ J₂' = B₂.pseudomanifoldBoundary (d + 1) ∧
      J₁' ⊓ (B₁ ⊓ B₂) = ballBoundary (B₁ ⊓ B₂) d ∧
      J₂' ⊓ (B₁ ⊓ B₂) = ballBoundary (B₁ ⊓ B₂) d ∧
      J₁' ≤ B₁.pseudomanifoldBoundary (d + 1) ∧
      J₂' ≤ B₂.pseudomanifoldBoundary (d + 1) ∧
      IsCombinatorialSphere (J₁' ⊔ J₂') d := by
  let J := B₁ ⊓ B₂
  let bdry₁ := B₁.pseudomanifoldBoundary (d + 1)
  let bdry₂ := B₂.pseudomanifoldBoundary (d + 1)
  have hs₁ : IsCombinatorialSphere bdry₁ d :=
    open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall
      (isCombinatorialSphere_pseudomanifoldBoundary) in
    isCombinatorialSphere_pseudomanifoldBoundary hB₁ (by omega)
  have hs₂ : IsCombinatorialSphere bdry₂ d :=
    open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall
      (isCombinatorialSphere_pseudomanifoldBoundary) in
    isCombinatorialSphere_pseudomanifoldBoundary hB₂ (by omega)
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · obtain ⟨x, hxJ⟩ := isCombinatorialBall_zero_iff.mp hJ
    have hxJ' : J = simplex {x} := hxJ
    have hsplit : ∀ (S : PreAbstractSimplicialComplex κ), IsCombinatorialSphere S 0 → J ≤ S →
        ∃ y : κ, y ≠ x ∧ S = J ⊔ simplex {y} ∧ simplex {y} ≤ S := fun S hS hJS ↦ by
      obtain ⟨u, w, huw, rfl⟩ := isCombinatorialSphere_zero_iff.mp hS
      have hx_mem : ({x} : Finset κ) ∈ simplexBoundary {u, w} :=
        hJS (hxJ'.symm ▸ self_mem_simplex.mpr (singleton_nonempty x))
      have hx_uw : x ∈ ({u, w} : Finset κ) :=
        (mem_simplexBoundary.mp hx_mem).2.subset (mem_singleton_self x)
      let y := if x = u then w else u
      have hyx : y ≠ x := by
        dsimp only [y]
        split_ifs with hxu
        · exact hxu ▸ huw.symm
        · exact Ne.symm hxu
      have hpair : ({u, w} : Finset κ) = {x, y} := by
        dsimp only [y]
        split_ifs with hxu
        · rw [hxu]
        · have hxw : x = w := mem_singleton.mp ((mem_insert.mp hx_uw).resolve_left hxu)
          rw [hxw, pair_comm]
      have hS_eq : simplexBoundary {u, w} = J ⊔ simplex {y} := by
        rw [hpair, simplexBoundary_pair_eq_sup_point hyx.symm, hxJ',
          simplex_singleton, simplex_singleton]
      exact ⟨y, hyx, hS_eq, hS_eq ▸ le_sup_right⟩
    obtain ⟨y₁, hy₁x, hbdry₁_eq, hy₁_le⟩ := hsplit bdry₁ hs₁ hle₁
    obtain ⟨y₂, hy₂x, hbdry₂_eq, hy₂_le⟩ := hsplit bdry₂ hs₂ hle₂
    have hy₁₂ : y₁ ≠ y₂ := fun e ↦ hy₁x <| by
      have hy₁B₁ : ({y₁} : Finset κ) ∈ B₁ :=
        pseudomanifoldBoundary_le B₁ 1 (hy₁_le (self_mem_simplex.mpr (singleton_nonempty y₁)))
      have hy₁B₂ : ({y₁} : Finset κ) ∈ B₂ := e ▸
        pseudomanifoldBoundary_le B₂ 1 (hy₂_le (self_mem_simplex.mpr (singleton_nonempty y₂)))
      have hy₁J : ({y₁} : Finset κ) ∈ simplex {x} := hxJ ▸ mem_inf.mpr ⟨hy₁B₁, hy₁B₂⟩
      exact mem_singleton.mp (singleton_mem_simplex.mp hy₁J)
    have hinf1 : simplex {y₁} ⊓ J = ⊥ := by
      rw [hxJ']
      refine inf_eq_bot_iff_forall_singleton.mpr fun z hz1 hz2 ↦ hy₁x ?_
      rw [← mem_singleton.mp (singleton_mem_simplex.mp hz1),
        mem_singleton.mp (singleton_mem_simplex.mp hz2)]
    have hinf2 : simplex {y₂} ⊓ J = ⊥ := by
      rw [hxJ']
      refine inf_eq_bot_iff_forall_singleton.mpr fun z hz1 hz2 ↦ hy₂x ?_
      rw [← mem_singleton.mp (singleton_mem_simplex.mp hz1),
        mem_singleton.mp (singleton_mem_simplex.mp hz2)]
    have hSJ : IsCombinatorialSphere (simplex {y₁} ⊔ simplex {y₂}) 0 := by
      rw [simplex_singleton, simplex_singleton, ← simplexBoundary_pair_eq_sup_point hy₁₂]
      exact isCombinatorialSphere_simplexBoundary (card_pair hy₁₂)
    exact ⟨simplex {y₁}, simplex {y₂}, isCombinatorialBall_simplex (card_singleton y₁),
      isCombinatorialBall_simplex (card_singleton y₂), hbdry₁_eq.symm, hbdry₂_eq.symm,
      hinf1.trans (ballBoundary_zero J).symm, hinf2.trans (ballBoundary_zero J).symm,
      hy₁_le, hy₂_le, hSJ⟩
  · let J₁' := sdiffFacets bdry₁ J d
    let J₂' := sdiffFacets bdry₂ J d
    have hJ₁'_ball : IsCombinatorialBall J₁' d := hs₁.isCombinatorialBall_eraseFacets hd1 hJ hle₁
    have hJ₂'_ball : IsCombinatorialBall J₂' d := hs₂.isCombinatorialBall_eraseFacets hd1 hJ hle₂
    have hsup₁ : J ⊔ J₁' = bdry₁ := sup_eraseFacets_eq_self hs₁.isPure hle₁
    have hsup₂ : J ⊔ J₂' = bdry₂ := sup_eraseFacets_eq_self hs₂.isPure hle₂
    have hinf₁ : J₁' ⊓ J = J.pseudomanifoldBoundary d :=
      inf_eraseFacets_eq_pseudomanifoldBoundary hd1 hs₁
        (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold hJ)
        hle₁
    have hinf₂ : J₂' ⊓ J = J.pseudomanifoldBoundary d :=
      inf_eraseFacets_eq_pseudomanifoldBoundary hd1 hs₂
        (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold hJ)
        hle₂
    have hbdry_J₁' : J₁'.pseudomanifoldBoundary d = J.pseudomanifoldBoundary d :=
      pseudomanifoldBoundary_eraseFacets hd1 hs₁ hle₁
    have hbdry_J₂' : J₂'.pseudomanifoldBoundary d = J.pseudomanifoldBoundary d :=
      pseudomanifoldBoundary_eraseFacets hd1 hs₂ hle₂
    have hle_J₁' : J₁' ≤ bdry₁ := sdiffFacets_le bdry₁ J d
    have hle_J₂' : J₂' ≤ bdry₂ := sdiffFacets_le bdry₂ J d
    have hJ₁₂_inf : J₁' ⊓ J₂' = J.pseudomanifoldBoundary d := by
      refine le_antisymm (fun σ hσ ↦ ?_) (le_inf (hinf₁ ▸ inf_le_left) (hinf₂ ▸ inf_le_left))
      obtain ⟨h1, h2⟩ := mem_inf.mp hσ
      have hσJ : σ ∈ J := mem_inf.mpr
        ⟨pseudomanifoldBoundary_le B₁ (d + 1) (hle_J₁' h1),
         pseudomanifoldBoundary_le B₂ (d + 1) (hle_J₂' h2)⟩
      exact hinf₁ ▸ mem_inf.mpr ⟨h1, hσJ⟩
    have hSJ : IsCombinatorialSphere (J₁' ⊔ J₂') d :=
      IsCombinatorialSphere.of_sup_isCombinatorialBall hd1 hJ₁'_ball hJ₂'_ball
        (hJ₁₂_inf.trans hbdry_J₁'.symm) (hJ₁₂_inf.trans hbdry_J₂'.symm)
    rw [ballBoundary_of_ne_zero J (by omega)]
    exact ⟨J₁', J₂', hJ₁'_ball, hJ₂'_ball, hsup₁, hsup₂, hinf₁, hinf₂, hle_J₁', hle_J₂', hSJ⟩

private lemma isCombinatorialBall_sup_infinite {κ : Type*} [DecidableEq κ] [Infinite κ]
    {B₁ B₂ : PreAbstractSimplicialComplex κ} {d : ℕ}
    (hB₁ : IsCombinatorialBall B₁ (d + 1)) (hB₂ : IsCombinatorialBall B₂ (d + 1))
    (hB₁₂ : IsCombinatorialBall (B₁ ⊓ B₂) d)
    (hle₁ : B₁ ⊓ B₂ ≤ B₁.pseudomanifoldBoundary (d + 1))
    (hle₂ : B₁ ⊓ B₂ ≤ B₂.pseudomanifoldBoundary (d + 1)) :
    IsCombinatorialBall (B₁ ⊔ B₂) (d + 1) := by
  let k := d + 1
  have hk : 1 ≤ k := by omega
  let J := B₁ ⊓ B₂
  obtain ⟨J₁', J₂', hJ₁'_ball, hJ₂'_ball, hsup₁, hsup₂, hinf₁, hinf₂, hle_J₁', hle_J₂', hSJ⟩ :=
    exists_boundary_ball_complements hB₁ hB₂ hB₁₂ hle₁ hle₂
  obtain ⟨v₀, -, hv₀_not⟩ :=
    exists_fresh_sg (finite_faces_sup_sg hB₁.finite_faces hB₂.finite_faces) ∅
  have hv₀B₁ : ({v₀} : Finset κ) ∉ B₁ := fun h ↦ hv₀_not (Or.inl h)
  have hv₀B₂ : ({v₀} : Finset κ) ∉ B₂ := fun h ↦ hv₀_not (Or.inr h)
  have hv₀J : ({v₀} : Finset κ) ∉ J := fun h ↦ hv₀B₁ (mem_inf.mp h).1
  have hv₀J₁' : ({v₀} : Finset κ) ∉ J₁' :=
    fun h ↦ hv₀B₁ (pseudomanifoldBoundary_le B₁ k (hle_J₁' h))
  have hv₀J₂' : ({v₀} : Finset κ) ∉ J₂' :=
    fun h ↦ hv₀B₂ (pseudomanifoldBoundary_le B₂ k (hle_J₂' h))
  have hv₀SJ : ({v₀} : Finset κ) ∉ J₁' ⊔ J₂' := fun h ↦ (mem_sup.mp h).elim hv₀J₁' hv₀J₂'
  let C_J := disjJoin (point v₀) J
  let C₁ := disjJoin (point v₀) J₁'
  let C₂ := disjJoin (point v₀) J₂'
  let C_top := disjJoin (point v₀) (J₁' ⊔ J₂')
  have hCJ_ball : IsCombinatorialBall C_J k := hB₁₂.disjJoin_point hv₀J
  have hC₁_ball : IsCombinatorialBall C₁ k := hJ₁'_ball.disjJoin_point hv₀J₁'
  have hC₂_ball : IsCombinatorialBall C₂ k := hJ₂'_ball.disjJoin_point hv₀J₂'
  have hCtop_ball : IsCombinatorialBall C_top k := hSJ.disjJoin_point hv₀SJ
  have hCJ_bdry : C_J.pseudomanifoldBoundary k = J ⊔ disjJoin (point v₀) (ballBoundary J d) :=
    pseudomanifoldBoundary_disjJoin_point_ballBoundary hB₁₂ hv₀J
  have hCtop_bdry : C_top.pseudomanifoldBoundary k = J₁' ⊔ J₂' :=
    hSJ.pseudomanifoldBoundary_disjJoin_point hv₀SJ
  let B₁_ext := B₁ ⊔ C₁
  let B₂_ext := B₂ ⊔ C₂
  have hS₁_eq : B₁ ⊔ disjJoin (point v₀) (B₁.pseudomanifoldBoundary k) = B₁_ext ⊔ C_J := by
    rw [← hsup₁, disjJoin_sup_right]
    dsimp only [B₁_ext, C₁, C_J, J]
    ac_rfl
  have hS₂_eq : B₂ ⊔ disjJoin (point v₀) (B₂.pseudomanifoldBoundary k) = B₂_ext ⊔ C_J := by
    rw [← hsup₂, disjJoin_sup_right]
    dsimp only [B₂_ext, C₂, C_J, J]
    ac_rfl
  have hS₁_sph : IsCombinatorialSphere (B₁_ext ⊔ C_J) k :=
    hS₁_eq ▸ isCombinatorialSphere_sup_disjJoin_point_pseudomanifoldBoundary hk hB₁ hv₀B₁
  have hS₂_sph : IsCombinatorialSphere (B₂_ext ⊔ C_J) k :=
    hS₂_eq ▸ isCombinatorialSphere_sup_disjJoin_point_pseudomanifoldBoundary hk hB₂ hv₀B₂
  have hB₁ext_inf_CJ : B₁_ext ⊓ C_J ≤ C_J.pseudomanifoldBoundary k := by
    intro σ hσ
    obtain ⟨h1, hCJ⟩ := mem_inf.mp hσ
    rw [hCJ_bdry]
    rcases mem_sup.mp h1 with hσB₁ | hσC₁
    · have hσJ : σ ∈ B₁ ⊓ J :=
        inf_disjJoin_point_of_notMem hv₀B₁ ▸ mem_inf.mpr ⟨hσB₁, hCJ⟩
      exact Or.inl (mem_inf.mp hσJ).2
    · have hσ_join : σ ∈ disjJoin (point v₀) (J₁' ⊓ J) :=
        disjJoin_point_inf hv₀J₁' hv₀J ▸ mem_inf.mpr ⟨hσC₁, hCJ⟩
      exact Or.inr (hinf₁ ▸ hσ_join)
  have hB₂ext_inf_CJ : B₂_ext ⊓ C_J ≤ C_J.pseudomanifoldBoundary k := by
    intro σ hσ
    obtain ⟨h2, hCJ⟩ := mem_inf.mp hσ
    rw [hCJ_bdry]
    rcases mem_sup.mp h2 with hσB₂ | hσC₂
    · have hσJ : σ ∈ B₂ ⊓ J :=
        inf_disjJoin_point_of_notMem hv₀B₂ ▸ mem_inf.mpr ⟨hσB₂, hCJ⟩
      exact Or.inl (mem_inf.mp hσJ).2
    · have hσ_join : σ ∈ disjJoin (point v₀) (J₂' ⊓ J) :=
        disjJoin_point_inf hv₀J₂' hv₀J ▸ mem_inf.mpr ⟨hσC₂, hCJ⟩
      exact Or.inr (hinf₂ ▸ hσ_join)
  have hB₁ext_eq : sdiffFacets (B₁_ext ⊔ C_J) C_J k = B₁_ext :=
    eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary hk
      (isPure_sup_sg hB₁.isPure hC₁_ball.isPure) hB₁ext_inf_CJ
  have hB₂ext_eq : sdiffFacets (B₂_ext ⊔ C_J) C_J k = B₂_ext :=
    eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary hk
      (isPure_sup_sg hB₂.isPure hC₂_ball.isPure) hB₂ext_inf_CJ
  have hB₁ext_ball : IsCombinatorialBall B₁_ext k :=
    hB₁ext_eq ▸ hS₁_sph.isCombinatorialBall_eraseFacets hk hCJ_ball le_sup_right
  have hB₂ext_ball : IsCombinatorialBall B₂_ext k :=
    hB₂ext_eq ▸ hS₂_sph.isCombinatorialBall_eraseFacets hk hCJ_ball le_sup_right
  have hB₁ext_bdry : B₁_ext.pseudomanifoldBoundary k = C_J.pseudomanifoldBoundary k :=
    hB₁ext_eq ▸ pseudomanifoldBoundary_eraseFacets hk hS₁_sph le_sup_right
  have hB₂ext_bdry : B₂_ext.pseudomanifoldBoundary k = C_J.pseudomanifoldBoundary k :=
    hB₂ext_eq ▸ pseudomanifoldBoundary_eraseFacets hk hS₂_sph le_sup_right
  have hJ₁₂_inf : J₁' ⊓ J₂' = ballBoundary J d := by
    refine le_antisymm (fun σ hσ ↦ ?_) (le_inf (hinf₁ ▸ inf_le_left) (hinf₂ ▸ inf_le_left))
    obtain ⟨h1, h2⟩ := mem_inf.mp hσ
    have hσJ : σ ∈ J := mem_inf.mpr
      ⟨pseudomanifoldBoundary_le B₁ k (hle_J₁' h1),
       pseudomanifoldBoundary_le B₂ k (hle_J₂' h2)⟩
    exact hinf₁ ▸ mem_inf.mpr ⟨h1, hσJ⟩
  have hBext_inf : B₁_ext ⊓ B₂_ext = C_J.pseudomanifoldBoundary k := by
    rw [hCJ_bdry]
    refine le_antisymm (fun σ hσ ↦ ?_) (sup_le ?_ ?_)
    · obtain ⟨h1, h2⟩ := mem_inf.mp hσ
      rcases mem_sup.mp h1 with hσB₁ | hσC₁
      · rcases mem_sup.mp h2 with hσB₂ | hσC₂
        · exact Or.inl (mem_inf.mpr ⟨hσB₁, hσB₂⟩)
        · have hσJ₂' : σ ∈ B₁ ⊓ J₂' :=
            inf_disjJoin_point_of_notMem hv₀B₁ ▸ mem_inf.mpr ⟨hσB₁, hσC₂⟩
          exact Or.inl (mem_inf.mpr ⟨(mem_inf.mp hσJ₂').1,
            pseudomanifoldBoundary_le B₂ k (hle_J₂' (mem_inf.mp hσJ₂').2)⟩)
      · rcases mem_sup.mp h2 with hσB₂ | hσC₂
        · have hσJ₁' : σ ∈ B₂ ⊓ J₁' :=
            inf_disjJoin_point_of_notMem hv₀B₂ ▸ mem_inf.mpr ⟨hσB₂, hσC₁⟩
          exact Or.inl (mem_inf.mpr
            ⟨pseudomanifoldBoundary_le B₁ k (hle_J₁' (mem_inf.mp hσJ₁').2),
             (mem_inf.mp hσJ₁').1⟩)
        · have hσ_join : σ ∈ disjJoin (point v₀) (J₁' ⊓ J₂') :=
            disjJoin_point_inf hv₀J₁' hv₀J₂' ▸ mem_inf.mpr ⟨hσC₁, hσC₂⟩
          exact Or.inr (hJ₁₂_inf ▸ hσ_join)
    · exact le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left)
    · rw [← hJ₁₂_inf, ← disjJoin_point_inf hv₀J₁' hv₀J₂']
      exact le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)
  have hStot_sph : IsCombinatorialSphere (B₁_ext ⊔ B₂_ext) k :=
    IsCombinatorialSphere.of_sup_isCombinatorialBall hk hB₁ext_ball hB₂ext_ball
      (hBext_inf.trans hB₁ext_bdry.symm) (hBext_inf.trans hB₂ext_bdry.symm)
  have hStot_eq : B₁_ext ⊔ B₂_ext = (B₁ ⊔ B₂) ⊔ C_top := by
    have hCtop_eq : C_top = C₁ ⊔ C₂ := disjJoin_sup_right _ _ _
    rw [hCtop_eq]
    dsimp only [B₁_ext, B₂_ext]
    ac_rfl
  have hStot_sph' : IsCombinatorialSphere ((B₁ ⊔ B₂) ⊔ C_top) k := hStot_eq ▸ hStot_sph
  have hBB_inf_Ctop : (B₁ ⊔ B₂) ⊓ C_top ≤ C_top.pseudomanifoldBoundary k := by
    rw [inf_disjJoin_point_of_notMem hv₀_not, hCtop_bdry]
    exact inf_le_right
  have hBB_eq : sdiffFacets ((B₁ ⊔ B₂) ⊔ C_top) C_top k = B₁ ⊔ B₂ :=
    eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary hk
      (isPure_sup_sg hB₁.isPure hB₂.isPure) hBB_inf_Ctop
  exact hBB_eq ▸ hStot_sph'.isCombinatorialBall_eraseFacets hk hCtop_ball le_sup_right

/-- **Gluing Two Combinatorial `(d + 1)`-Balls Along a Boundary `d`-Ball (`TwoBallsBall(d + 1)`)**:
if `B₁` and `B₂` are combinatorial `(d + 1)`-balls whose intersection `B₁ ⊓ B₂` is a combinatorial
`d`-ball contained in both `∂_{d + 1} B₁` and `∂_{d + 1} B₂`, then `B₁ ⊔ B₂` is a combinatorial
`(d + 1)`-ball. -/
theorem IsCombinatorialBall.sup_of_inf_isCombinatorialBall {ι : Type*} [DecidableEq ι]
    {B₁ B₂ : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB₁ : IsCombinatorialBall B₁ (d + 1))
    (hB₂ : IsCombinatorialBall B₂ (d + 1))
    (hB₁₂ : IsCombinatorialBall (B₁ ⊓ B₂) d)
    (hle₁ : B₁ ⊓ B₂ ≤ B₁.pseudomanifoldBoundary (d + 1))
    (hle₂ : B₁ ⊓ B₂ ≤ B₂.pseudomanifoldBoundary (d + 1)) :
    IsCombinatorialBall (B₁ ⊔ B₂) (d + 1) := by
  let f : ι → ℕ ⊕ ι := Sum.inr
  have hf : Function.Injective f := Sum.inr_injective
  have hB₁₂' : IsCombinatorialBall (B₁.map f ⊓ B₂.map f) d := by
    rw [← map_inf_sg B₁ B₂ hf]
    exact (PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff hf).mpr hB₁₂
  have hle₁' : B₁.map f ⊓ B₂.map f ≤ (B₁.map f).pseudomanifoldBoundary (d + 1) := by
    rw [← map_inf_sg B₁ B₂ hf,
      ← PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary B₁ (d + 1) hf]
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
    exact mem_map_iff.mpr ⟨σ, hle₁ hσ, rfl⟩
  have hle₂' : B₁.map f ⊓ B₂.map f ≤ (B₂.map f).pseudomanifoldBoundary (d + 1) := by
    rw [← map_inf_sg B₁ B₂ hf,
      ← PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary B₂ (d + 1) hf]
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
    exact mem_map_iff.mpr ⟨σ, hle₂ hσ, rfl⟩
  refine (PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff hf).mp ?_
  rw [map_sup_sg]
  exact isCombinatorialBall_sup_infinite
    ((PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff hf).mpr hB₁)
    ((PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff hf).mpr hB₂)
    hB₁₂' hle₁' hle₂'

/-- Concrete `[Nontrivial]` witness on `Fin 4`:
1. gluing the two `2`-balls `simplex {0, 1, 2}` and `simplex {0, 1, 3}` along their shared boundary
   `1`-ball `simplex {0, 1}` produces a combinatorial `2`-ball, and
2. gluing the complementary `2`-balls `B = simplex {0, 1, 2}` and
   `sdiffFacets (simplexBoundary {0, 1, 2, 3}) B 2` along their full common `1`-boundary produces a
   combinatorial `2`-sphere. -/
theorem stellarGluing_fin_four_witness :
    let S : PreAbstractSimplicialComplex (Fin 4) := simplexBoundary {0, 1, 2, 3}
    let B₁ : PreAbstractSimplicialComplex (Fin 4) := simplex {0, 1, 2}
    let B₂ : PreAbstractSimplicialComplex (Fin 4) := simplex {0, 1, 3}
    IsCombinatorialBall (B₁ ⊔ B₂) 2 ∧
      IsCombinatorialSphere (B₁ ⊔ sdiffFacets S B₁ 2) 2 := by
  intro S B₁ B₂
  have hB₁ : IsCombinatorialBall B₁ 2 := isCombinatorialBall_simplex (by decide)
  have hB₂ : IsCombinatorialBall B₂ 2 := isCombinatorialBall_simplex (by decide)
  have hinf : B₁ ⊓ B₂ = simplex ({0, 1} : Finset (Fin 4)) := by
    change simplex {0, 1, 2} ⊓ simplex {0, 1, 3} = simplex {0, 1}
    rw [simplex_inf_simplex]
    rfl
  have hB₁₂ : IsCombinatorialBall (B₁ ⊓ B₂) 1 := by
    rw [hinf]
    exact isCombinatorialBall_simplex (by decide)
  have hle₁ : B₁ ⊓ B₂ ≤ B₁.pseudomanifoldBoundary 2 := by
    rw [hinf]
    change simplex {0, 1} ≤ (simplex {0, 1, 2}).pseudomanifoldBoundary 2
    rw [pseudomanifoldBoundary_simplex (by decide) (by decide)]
    intro σ hσ
    obtain ⟨hne, hsub⟩ := mem_simplex.mp hσ
    refine mem_simplexBoundary.mpr ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun e ↦ ?_⟩⟩
    · exact hsub.trans (by decide)
    · exact absurd (hsub (e ▸ by decide : (2 : Fin 4) ∈ σ)) (by decide)
  have hle₂ : B₁ ⊓ B₂ ≤ B₂.pseudomanifoldBoundary 2 := by
    rw [hinf]
    change simplex {0, 1} ≤ (simplex {0, 1, 3}).pseudomanifoldBoundary 2
    rw [pseudomanifoldBoundary_simplex (by decide) (by decide)]
    intro σ hσ
    obtain ⟨hne, hsub⟩ := mem_simplex.mp hσ
    refine mem_simplexBoundary.mpr ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun e ↦ ?_⟩⟩
    · exact hsub.trans (by decide)
    · exact absurd (hsub (e ▸ by decide : (3 : Fin 4) ∈ σ)) (by decide)
  have hball_sup : IsCombinatorialBall (B₁ ⊔ B₂) 2 :=
    hB₁.sup_of_inf_isCombinatorialBall hB₂ hB₁₂ hle₁ hle₂
  have hS : IsCombinatorialSphere S 2 := isCombinatorialSphere_simplexBoundary (by decide)
  have hB₁S : B₁ ≤ S := fun σ hσ ↦ by
    obtain ⟨hne, hsub⟩ := mem_simplex.mp hσ
    refine mem_simplexBoundary.mpr ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun e ↦ ?_⟩⟩
    · exact hsub.trans (by decide)
    · exact absurd (hsub (e ▸ by decide : (3 : Fin 4) ∈ σ)) (by decide)
  let E := sdiffFacets S B₁ 2
  have hE_ball : IsCombinatorialBall E 2 := hS.isCombinatorialBall_eraseFacets (by decide) hB₁ hB₁S
  have hbdry₁ : B₁ ⊓ E = B₁.pseudomanifoldBoundary 2 :=
    (inf_comm B₁ E).trans
      (inf_eraseFacets_eq_pseudomanifoldBoundary (by decide) hS
        (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold hB₁)
        hB₁S)
  have hbdry₂ : B₁ ⊓ E = E.pseudomanifoldBoundary 2 :=
    hbdry₁.trans (pseudomanifoldBoundary_eraseFacets (by decide) hS hB₁S).symm
  exact ⟨hball_sup,
    IsCombinatorialSphere.of_sup_isCombinatorialBall (by decide) hB₁ hE_ball hbdry₁ hbdry₂⟩

end TwoBallsBallAndDerivedBall

end PreAbstractSimplicialComplex
