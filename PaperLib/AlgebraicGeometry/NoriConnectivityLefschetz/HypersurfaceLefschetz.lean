module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SemialgebraicTriangulation
public import TauCeti.AlgebraicTopology.Singular.Relative

import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative
import TauCeti.Geometry.Manifold.Complex.SquaredDistance
import TauCeti.Geometry.Manifold.Instances.Comap
import TauCeti.Geometry.Manifold.Morse.Exhaustion
import TauCeti.Geometry.Manifold.Projectivization.AffineDistance
import TauCeti.Geometry.Manifold.Projectivization.Veronese

/-!
# Relative Homology Vanishing for Complex Projective Complete Intersections

Proves that for any `c ≥ 1` nonzero homogeneous polynomials `F₀, …, F_{c-1} ∈ ℂ[Z₀, …, Z_N]` of
positive degrees, the relative singular homology `H_j(ℙ^N(ℂ), V(F); R)` vanishes whenever
`j + c ≤ N`, for any coefficient object `R` in an abelian category with coproducts.

For a single hypersurface `c = 1` of degree `d ≥ 1`, the degree-`d` Veronese embedding composed with
a linear automorphism placing `F` in coordinate `0` realizes `V(F)` as the hyperplane section
`{y₀ = 0}` of the smooth complex projective image `X ⊆ ℙ^M(ℂ)`. Pulling back the complex manifold
structure of `ℙ^N(ℂ) \ V(F)` to the affine chart image `Z ⊆ ℂ^M` gives a holomorphic immersion into
`ℂ^M`, hence a generic squared-distance Morse function on `Z` whose critical points all have Morse
index at most `N`. Sandwiching a regular reciprocal-distance sublevel `A_ε` between `V(F)` and the
open simplicial neighborhood `W` of `V(F)` in a semialgebraic triangulation of `(ℙ^N(ℂ), V(F))`
factors the homology isomorphism `H_j(ℙ^N, V(F)) ≅ H_j(ℙ^N, W)` through `H_j(ℙ^N, A_ε) = 0` for
`j < N`.

For `c ≥ 2`, simultaneous triangulation of `(ℙ^N(ℂ); V(F_init), V(F_last))` produces open
simplicial neighborhoods `U₁, U₂` whose intersection and union deformation-retract onto
`V(F_init) ∩ V(F_last) = V(F)` and `V(F_init) ∪ V(F_last) = V(F_init · F_last)`, and the relative
Mayer–Vietoris exact sequence completes the induction on `c`.

## Main declarations

* `AlgebraicGeometry.isZero_singularHomology_complexProjectiveZeroLocus_hypersurface`: vanishing of
  `H_j(ℙ^N(ℂ), V(F); R)` for `j < N` and any nonzero homogeneous `F` of degree `d ≥ 1`.
* `AlgebraicGeometry.isZero_singularHomology_complexProjectiveZeroLocus`: vanishing of
  `H_j(ℙ^N(ℂ), V(F₀, …, F_{c-1}); R)` for `j + c ≤ N` and any `c ≥ 1` nonzero homogeneous
  polynomials of positive degrees.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Manifold Projectivization TauCeti AbstractSimplicialComplex
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace AlgebraicGeometry

/-! ### Homological helpers for topological pairs -/

private def ofSubsetIncl {X : TopCat.{0}} {s t : Set X} (hst : s ⊆ t) :
    TopPair.ofSubset s ⟶ TopPair.ofSubset t :=
  TopPair.ofSubsetMap (𝟙 X) ((fun _ hx ↦ hst hx) : Set.MapsTo (𝟙 X) s t)

private lemma isZero_biprod {C : Type*} [Category* C] [Preadditive C]
    {A B : C} [HasBinaryBiproduct A B] (hA : IsZero A) (hB : IsZero B) :
    IsZero (A ⊞ B) := by
  rw [IsZero.iff_id_eq_zero, ← biprod.total, hA.eq_of_tgt biprod.fst 0, hB.eq_of_tgt biprod.snd 0]
  simp

private lemma isZero_of_isIso_comp_of_isZero {C : Type*} [Category* C] [HasZeroMorphisms C]
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D) [IsIso (f ≫ g)] (hB : IsZero B) : IsZero A := by
  rw [IsZero.iff_id_eq_zero]
  have hfg : f ≫ g = 0 := by rw [hB.eq_of_tgt f 0, Limits.zero_comp]
  calc 𝟙 A = (f ≫ g) ≫ inv (f ≫ g) := (IsIso.hom_inv_id _).symm
    _ = 0 ≫ inv (f ≫ g) := congrArg (· ≫ inv (f ≫ g)) hfg
    _ = 0 := Limits.zero_comp

private lemma isIso_singularHomologyMap_of_iso {P Q : TopPair.{0}} (e : P ≅ Q)
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C] (R : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap e.hom R n) :=
  ⟨TopPair.singularHomologyMap e.inv R n,
    by rw [← TopPair.singularHomologyMap_comp, e.hom_inv_id, TopPair.singularHomologyMap_id],
    by rw [← TopPair.singularHomologyMap_comp, e.inv_hom_id, TopPair.singularHomologyMap_id]⟩

private lemma isZero_singularHomology_ofSubset_univ (X : TopCat.{0})
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C] (R : C) (n : ℕ) :
    IsZero ((TopPair.ofSubset (X := X) Set.univ).singularHomology R n) := by
  rw [IsZero.iff_id_eq_zero, ← TopPair.singularHomologyMap_id]
  let g : (TopPair.ofSubset (X := X) Set.univ).fst ⟶ (TopPair.ofSubset (X := X) Set.univ).snd :=
    TopCat.ofHom ⟨fun x ↦ ⟨x, trivial⟩, continuous_id.subtype_mk _⟩
  exact TopPair.singularHomologyMap_eq_zero_of_fac (f := 𝟙 _) R g (by ext x; rfl) n

private lemma isIso_singularHomologyMap_ofSubsetMap_of_homotopyRel {X : TopCat.{0}}
    {s t : Set X} (hst : s ⊆ t) (r : C(t, s))
    (G : (ContinuousMap.id t).HomotopyRel ((ContinuousMap.inclusion hst).comp r)
      {x | (x : X) ∈ s})
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C] (R : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofSubsetIncl hst) R n) := by
  have hret : r.comp (ContinuousMap.inclusion hst) = ContinuousMap.id s := by
    ext x
    have hx := G.fst_eq_snd (x := ⟨x.1, hst x.2⟩) x.2
    exact (congrArg Subtype.val hx).symm
  let e : ContinuousMap.HomotopyEquiv s t := {
    toFun := ContinuousMap.inclusion hst
    invFun := r
    left_inv := ⟨hret ▸ ContinuousMap.Homotopy.refl (ContinuousMap.id s)⟩
    right_inv := ⟨G.symm.toHomotopy⟩ }
  have hfst (k : ℕ) :
      IsIso (SSet.homologyMap (TopCat.toSSet.map
        (TopPair.Hom.fst (ofSubsetIncl hst))) R k) := by
    have hfst_eq : (TopPair.Hom.fst (ofSubsetIncl hst) : X ⟶ X) = 𝟙 X :=
      TopPair.ofSubsetMap_fst (𝟙 X) ((fun _ hx ↦ hst hx) : Set.MapsTo (𝟙 X) s t)
    rw [← TauCeti.singularHomologyFunctor_obj_map]
    have hiso : IsIso (((AlgebraicTopology.singularHomologyFunctor C k).obj R).map (𝟙 X)) :=
      Functor.map_isIso _ (𝟙 X)
    exact hfst_eq.symm ▸ hiso
  have hsnd (k : ℕ) :
      IsIso (SSet.homologyMap (TopCat.toSSet.map
        (TopPair.Hom.snd (ofSubsetIncl hst))) R k) := by
    rw [← TauCeti.singularHomologyFunctor_obj_map]
    have hEq :
        (TopPair.Hom.snd (ofSubsetIncl hst) : TopCat.of s ⟶ TopCat.of t) =
          TopCat.ofHom e.toFun := by
      ext x
      exact Subtype.ext
        (TopPair.ofSubsetMap_snd_apply (𝟙 X) ((fun _ hx ↦ hst hx) : Set.MapsTo (𝟙 X) s t) x)
    have hiso : IsIso (((AlgebraicTopology.singularHomologyFunctor C k).obj R).map
        (TopCat.ofHom e.toFun)) := by
      rw [← e.singularHomologyIso_hom R k]
      infer_instance
    exact hEq.symm ▸ hiso
  exact TopPair.isIso_singularHomologyMap_of_isIso R (ofSubsetIncl hst) n
    (hfst n) (hsnd n) (fun m _ ↦ hfst m) (fun m _ ↦ hsnd m)

private lemma isIso_singularHomologyMap_ofSubsetMap_openSimplicialNeighborhood
    {m : ℕ} (K : AbstractSimplicialComplex (Fin m)) {X : Type} [TopologicalSpace X]
    (Φ : Realization K ≃ₜ X) (P : PreAbstractSimplicialComplex (Fin m))
    {Y : Set X} (hY : ∀ y : Realization K, Φ y ∈ Y ↔ y.1.support ∈ P)
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C] (R : C) :
    IsOpen (Φ '' K.openSimplicialNeighborhood P) ∧
    ∃ hYW : Y ⊆ Φ '' K.openSimplicialNeighborhood P,
      ∀ n, IsIso (TopPair.singularHomologyMap
        (ofSubsetIncl (X := TopCat.of X) hYW) R n) := by
  let Y₀ : Set (Realization K) := {y | y.1.support ∈ P}
  let W₀ : Set (Realization K) := K.openSimplicialNeighborhood P
  have hW_open : IsOpen (Φ '' W₀) := Φ.isOpenMap _ (K.isOpen_openSimplicialNeighborhood P)
  have hsub₀ : Y₀ ⊆ W₀ := K.setOf_support_mem_subset_openSimplicialNeighborhood P
  have hY_iff (y : Realization K) : y ∈ Y₀ ↔ Φ y ∈ Y := (hY y).symm
  have hW_iff (y : Realization K) : y ∈ W₀ ↔ Φ y ∈ Φ '' W₀ := Φ.injective.mem_set_image.symm
  have hYW : Y ⊆ Φ '' W₀ := by
    intro x hx
    obtain ⟨y, rfl⟩ := Φ.surjective x
    exact ⟨y, hsub₀ ((hY_iff y).mpr hx), rfl⟩
  refine ⟨hW_open, hYW, fun n ↦ ?_⟩
  have hiso₀ :
      IsIso (TopPair.singularHomologyMap
        (ofSubsetIncl (X := TopCat.of (Realization K)) hsub₀) R n) :=
    isIso_singularHomologyMap_ofSubsetMap_of_homotopyRel hsub₀
      (K.openSimplicialNeighborhoodRetraction P)
      (K.openSimplicialNeighborhoodDeformation P) R n
  let eY : TopPair.ofSubset (X := TopCat.of (Realization K)) Y₀ ≅
      TopPair.ofSubset (X := TopCat.of X) Y :=
    TopPair.ofSubsetIso (X := TopCat.of (Realization K)) (Y := TopCat.of X) Φ hY_iff
  let eW : TopPair.ofSubset (X := TopCat.of (Realization K)) W₀ ≅
      TopPair.ofSubset (X := TopCat.of X) (Φ '' W₀) :=
    TopPair.ofSubsetIso (X := TopCat.of (Realization K)) (Y := TopCat.of X) Φ hW_iff
  have hcomm :
      eY.hom ≫ ofSubsetIncl (X := TopCat.of X) hYW =
        ofSubsetIncl (X := TopCat.of (Realization K)) hsub₀ ≫ eW.hom := by
    rw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetIso_hom, ofSubsetIncl, ofSubsetIncl]
    refine TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ ?_
    rw [Category.comp_id, Category.id_comp]
  have hmap :
      TopPair.singularHomologyMap eY.hom R n ≫
          TopPair.singularHomologyMap (ofSubsetIncl (X := TopCat.of X) hYW) R n =
        TopPair.singularHomologyMap
          (ofSubsetIncl (X := TopCat.of (Realization K)) hsub₀) R n ≫
          TopPair.singularHomologyMap eW.hom R n := by
    rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, hcomm]
  have := isIso_singularHomologyMap_of_iso eY R n
  have := isIso_singularHomologyMap_of_iso eW R n
  have hcomp_iso :
      IsIso (TopPair.singularHomologyMap eY.hom R n ≫
        TopPair.singularHomologyMap (ofSubsetIncl (X := TopCat.of X) hYW) R n) := by
    rw [hmap]
    infer_instance
  exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap eY.hom R n) _

/-! ### Linear coordinate change for Veronese linear forms -/

private lemma exists_linearEquiv_veroneseLinearForm {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) ℂ} (hF : F.IsHomogeneous d) (hFne : F ≠ 0) :
    ∃ e : (Fin (veroneseDim (N + 1) d) → ℂ) ≃ₗ[ℂ] Fin (veroneseDim (N + 1) d - 1 + 1) → ℂ,
      ∀ v : Fin (N + 1) → ℂ, e (veroneseMonomials d v) 0 = MvPolynomial.eval v F := by
  let D : ℕ := veroneseDim (N + 1) d
  have hDpos : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hDeq : D - 1 + 1 = D := Nat.sub_add_cancel hDpos
  let α : Fin D → ℂ := fun k ↦
    F.coeff (Finsupp.equivFunOnFinite.symm (veroneseExponent (N + 1) d k))
  have hsupp_ne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hFne
  obtain ⟨β, hβ⟩ := hsupp_ne
  have hβdeg : ∑ i, Finsupp.equivFunOnFinite β i = d := by
    have hdeg : β.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF (MvPolynomial.mem_support_iff.mp hβ)
    simpa [Finsupp.degree_eq_sum] using hdeg
  let k₀ : Fin D := (veroneseExponentEquiv (N + 1) d).symm ⟨Finsupp.equivFunOnFinite β, hβdeg⟩
  have hα₀ : α k₀ ≠ 0 := by
    have heq : Finsupp.equivFunOnFinite.symm (veroneseExponent (N + 1) d k₀) = β := by
      simp [k₀]
    simpa [α, heq] using MvPolynomial.mem_support_iff.mp hβ
  let L : (Fin D → ℂ) ≃ₗ[ℂ] (Fin D → ℂ) := {
    toFun := fun y k ↦ if k = k₀ then ∑ j, α j * y j else y k
    map_add' := fun y z ↦ by
      ext k
      by_cases hk : k = k₀
      · simp [hk, mul_add, Finset.sum_add_distrib]
      · simp [hk]
    map_smul' := fun c y ↦ by
      ext k
      by_cases hk : k = k₀
      · simp [hk, Finset.mul_sum, mul_left_comm]
      · simp [hk]
    invFun := fun z k ↦
      if k = k₀ then (α k₀)⁻¹ * (z k₀ - ∑ j ∈ Finset.univ.erase k₀, α j * z j) else z k
    left_inv := fun y ↦ by
      ext k
      by_cases hk : k = k₀
      · subst hk
        have hsum :
            ∑ j ∈ Finset.univ.erase k₀, α j * (if j = k₀ then ∑ i, α i * y i else y j) =
              ∑ j ∈ Finset.univ.erase k₀, α j * y j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        have hsplit : ∑ j, α j * y j = α k₀ * y k₀ + ∑ j ∈ Finset.univ.erase k₀, α j * y j :=
          (Finset.add_sum_erase Finset.univ (fun j ↦ α j * y j) (Finset.mem_univ k₀)).symm
        dsimp only
        simp only [↓reduceIte]
        rw [hsum, hsplit, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hα₀, one_mul]
      · simp [hk]
    right_inv := fun z ↦ by
      ext k
      by_cases hk : k = k₀
      · subst hk
        have hsplit :=
          (Finset.add_sum_erase Finset.univ
            (fun j ↦ α j *
              (if j = k₀ then (α k₀)⁻¹ * (z k₀ - ∑ i ∈ Finset.univ.erase k₀, α i * z i)
                else z j))
            (Finset.mem_univ k₀)).symm
        have hsum : ∑ j ∈ Finset.univ.erase k₀, α j *
            (if j = k₀ then (α k₀)⁻¹ * (z k₀ - ∑ i ∈ Finset.univ.erase k₀, α i * z i) else z j) =
            ∑ j ∈ Finset.univ.erase k₀, α j * z j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        simp only [↓reduceIte, hsplit, hsum]
        rw [← mul_assoc, mul_inv_cancel₀ hα₀, one_mul, sub_add_cancel]
      · simp [hk] }
  let eIdx : Fin (D - 1 + 1) ≃ Fin D :=
    (finCongr hDeq).trans (Equiv.swap (Fin.cast hDeq 0) k₀)
  let e : (Fin D → ℂ) ≃ₗ[ℂ] (Fin (D - 1 + 1) → ℂ) :=
    L.trans (LinearEquiv.funCongrLeft ℂ ℂ eIdx)
  refine ⟨e, fun v ↦ ?_⟩
  have heIdx0 : eIdx 0 = k₀ := by simp [eIdx]
  change (L (veroneseMonomials d v)) (eIdx 0) = MvPolynomial.eval v F
  rw [heIdx0]
  have hL0 : L (veroneseMonomials d v) k₀ = ∑ k, α k * veroneseMonomials d v k := by
    simp [L]
  rw [hL0]
  simpa [α, eval_veroneseLinearForm] using eval_veroneseMonomials_veroneseLinearForm hF v

/-! ### Hypersurface case (`c = 1`) -/

/-- **Hypersurface relative homology vanishing.** For any nonzero homogeneous polynomial
`F ∈ ℂ[Z₀, …, Z_N]` of degree `d ≥ 1` and any coefficient object `R` in an abelian category with
small coproducts, the relative singular homology `H_j(ℙ^N(ℂ), V(F); R)` vanishes for all
`j < N`. -/
theorem isZero_singularHomology_complexProjectiveZeroLocus_hypersurface
    {N d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous d) (hFne : F ≠ 0)
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C] (R : C)
    {j : ℕ} (hj : j < N) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
      (complexProjectiveZeroLocus ![F])).singularHomology R j) := by
  have hd0 : d ≠ 0 := by omega
  let D : ℕ := veroneseDim (N + 1) d
  let M : ℕ := D - 1
  obtain ⟨e, he⟩ := exists_linearEquiv_veroneseLinearForm hF hFne
  let fLin : (Fin D → ℂ) →ₗ[ℂ] Fin (M + 1) → ℂ := e.toLinearMap
  have hfInj : Function.Injective fLin := e.injective
  let ψ : ℙ ℂ (Fin (N + 1) → ℂ) → ℙ ℂ (Fin (M + 1) → ℂ) :=
    Projectivization.map fLin hfInj ∘ Projectivization.veronese ℂ d
  have hψ_cl : IsClosedEmbedding ψ :=
    Projectivization.isClosedEmbedding_map_comp_veronese hd0 fLin hfInj
  have hψ_imm : IsImmersion 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ) ∞ ψ :=
    Projectivization.isImmersion_map_comp_veronese hd0 fLin hfInj (by simp)
  have hψ_smooth : ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ) ∞ ψ :=
    Projectivization.contMDiff_map_comp_veronese fLin hfInj ∞
  let Y : Set (ℙ ℂ (Fin (N + 1) → ℂ)) := complexProjectiveZeroLocus ![F]
  have hψ_affine (x : ℙ ℂ (Fin (N + 1) → ℂ)) : ψ x ∈ affineOpen 0 ↔ x ∉ Y := by
    induction x using Projectivization.ind with | h v hv => ?_
    have hFvec : ∀ i : Fin 1, ((![F] : Fin 1 → MvPolynomial (Fin (N + 1)) ℂ) i).IsHomogeneous d :=
      fun i ↦ by fin_cases i; exact hF
    simp only [ψ, Function.comp_apply, veronese_mk, map_mk, mk_mem_affineOpen_iff, Y,
      complexProjectiveZeroLocus_mk_iff hFvec, fLin, LinearEquiv.coe_coe, he v]
    constructor
    · intro h0 hall
      exact h0 (hall 0)
    · intro hne h0
      exact hne fun i ↦ by fin_cases i; exact h0
  let X : Set (ℙ ℂ (Fin (M + 1) → ℂ)) := range ψ
  have hX_closed : IsClosed X := hψ_cl.isClosed_range
  let Z : Set (Fin M → ℂ) := affineChart 0 '' (X ∩ affineOpen 0)
  -- Homeomorphisms identifying `U = ψ ⁻¹' affineOpen 0`, `X ∩ affineOpen 0`, and `Z`.
  let U : Set (ℙ ℂ (Fin (N + 1) → ℂ)) := ψ ⁻¹' affineOpen 0
  have hU_open : IsOpen U := (isOpen_affineOpen 0).preimage hψ_cl.continuous
  let eX : ℙ ℂ (Fin (N + 1) → ℂ) ≃ₜ X := hψ_cl.isEmbedding.toHomeomorph
  have heX_val (x : ℙ ℂ (Fin (N + 1) → ℂ)) : (eX x : ℙ ℂ (Fin (M + 1) → ℂ)) = ψ x := rfl
  have heU_inv_mem (y : ↥(X ∩ affineOpen 0)) : eX.symm ⟨y.1, y.2.1⟩ ∈ U := by
    have hy : ψ (eX.symm ⟨y.1, y.2.1⟩) = y.1 :=
      congrArg Subtype.val (eX.apply_symm_apply ⟨y.1, y.2.1⟩)
    change ψ (eX.symm ⟨y.1, y.2.1⟩) ∈ affineOpen 0
    rw [hy]
    exact y.2.2
  let eU : U ≃ₜ ↥(X ∩ affineOpen 0) := {
    toFun := fun x ↦ ⟨ψ x.1, ⟨x.1, rfl⟩, x.2⟩
    invFun := fun y ↦ ⟨eX.symm ⟨y.1, y.2.1⟩, heU_inv_mem y⟩
    left_inv := fun x ↦ Subtype.ext (eX.symm_apply_apply x.1)
    right_inv := fun y ↦ by
      have h := congrArg Subtype.val (eX.apply_symm_apply ⟨y.1, y.2.1⟩)
      exact Subtype.ext h
    continuous_toFun := (hψ_cl.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun :=
      (eX.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun y : ↥(X ∩ affineOpen 0) ↦ y.2.1)).subtype_mk
        heU_inv_mem }
  let eUZ : U ≃ₜ Z :=
    eU.trans (interAffineOpenHomeomorph (rfl : affineChart 0 '' (X ∩ affineOpen 0) = Z))
  let p : Z → ℙ ℂ (Fin (N + 1) → ℂ) := fun z ↦ (eUZ.symm z).1
  have hp_openEmb : IsOpenEmbedding p :=
    hU_open.isOpenEmbedding_subtypeVal.comp eUZ.symm.isOpenEmbedding
  have hp_loc : IsLocalHomeomorph p := hp_openEmb.isLocalHomeomorph
  have hp_mem (z : Z) : ψ (p z) ∈ affineOpen 0 := (eUZ.symm z).2
  have hz_eq (z : Z) : (z : Fin M → ℂ) = affineChart 0 (ψ (p z)) := by
    have h1 := congrArg Subtype.val (eUZ.apply_symm_apply z)
    change (interAffineOpenHomeomorph (rfl : affineChart 0 '' (X ∩ affineOpen 0) = Z)
      (eU (eUZ.symm z)) : Fin M → ℂ) = z.1 at h1
    rw [coe_interAffineOpenHomeomorph_apply] at h1
    exact h1.symm
  -- Pull back the complex manifold structure of `ℙ^N(ℂ)` to `Z` along `p`.
  let _ : ChartedSpace (Fin N → ℂ) Z := hp_loc.chartedSpaceComap
  have hmanℂ : IsManifold 𝓘(ℂ, Fin N → ℂ) ∞ Z := hp_loc.isManifold_chartedSpaceComap
  have : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ Z := IsManifold.restrictScalars ℝ hmanℂ
  have : IsManifold 𝓘(ℝ, Fin N → ℂ) 1 Z := IsManifold.of_le (n := ∞) (by norm_cast)
  have hp_locDiff : IsLocalDiffeomorph 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) ∞ p :=
    hp_loc.isLocalDiffeomorph_chartedSpaceComap
  have hp_smooth : ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) ∞ p :=
    hp_loc.contMDiff_chartedSpaceComap
  -- Show `z ↦ WithLp.toLp 2 z.1` is a holomorphic immersion `Z → EuclideanSpace ℂ (Fin M)`.
  have hval_smooth : ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ) ∞ (Subtype.val : Z → Fin M → ℂ) := by
    intro z
    have hchart : ContMDiffAt 𝓘(ℂ, Fin M → ℂ) 𝓘(ℂ, Fin M → ℂ) ∞ (affineChart 0) (ψ (p z)) :=
      (contMDiffOn_affineChart 0 ∞).contMDiffAt ((isOpen_affineOpen 0).mem_nhds (hp_mem z))
    have hcomp : ContMDiffAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ) ∞ (affineChart 0 ∘ ψ ∘ p) z :=
      hchart.comp z ((hψ_smooth.comp hp_smooth) z)
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ hz_eq w)
  have hval_inj (z : Z) :
      Function.Injective
        (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ) (Subtype.val : Z → Fin M → ℂ) z) := by
    have hglob : (affineChart (K := ℂ) 0).symm ∘ (Subtype.val : Z → Fin M → ℂ) = ψ ∘ p := by
      ext w
      simp only [Function.comp_apply, hz_eq w]
      exact (affineChart 0).left_inv (by simpa using hp_mem w)
    have hdiff_val :
        MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ) (Subtype.val : Z → Fin M → ℂ) z :=
      (hval_smooth z).mdifferentiableAt (by simp)
    have hdiff_symm : MDifferentiableAt 𝓘(ℂ, Fin M → ℂ) 𝓘(ℂ, Fin M → ℂ)
        (affineChart (K := ℂ) 0).symm (z : Fin M → ℂ) :=
      ((contMDiff_affineChart_symm 0 ∞) z.1).mdifferentiableAt (by simp)
    have hdiff_p : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) p z :=
      (hp_smooth z).mdifferentiableAt (by simp)
    have hdiff_ψ : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ) ψ (p z) :=
      (hψ_smooth (p z)).mdifferentiableAt (by simp)
    have hderiv_eq :
        (mfderiv 𝓘(ℂ, Fin M → ℂ) 𝓘(ℂ, Fin M → ℂ) (affineChart (K := ℂ) 0).symm z.1).comp
          (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ) (Subtype.val : Z → Fin M → ℂ) z) =
        (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ) ψ (p z)).comp
          (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) p z) := by
      rw [← mfderiv_comp z hdiff_symm hdiff_val, ← mfderiv_comp z hdiff_ψ hdiff_p, hglob]
    have hψ_inj : Function.Injective (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ) ψ (p z)) :=
      (hψ_imm.isImmersionAt (p z)).mfderiv_injective (by simp)
    have hp_inj : Function.Injective (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) p z) := by
      rw [← hp_locDiff.mfderivToContinuousLinearEquiv_coe (by simp) z]
      exact (hp_locDiff.mfderivToContinuousLinearEquiv (by simp) z).injective
    have hrhs : Function.Injective
        ((mfderiv 𝓘(ℂ, Fin M → ℂ) 𝓘(ℂ, Fin M → ℂ) (affineChart (K := ℂ) 0).symm z.1).comp
          (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ) (Subtype.val : Z → Fin M → ℂ) z)) := by
      rw [hderiv_eq]
      exact hψ_inj.comp hp_inj
    exact Function.Injective.of_comp hrhs
  let toEuc : (Fin M → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin M) := (EuclideanSpace.equiv (Fin M) ℂ).symm
  let iMap : Z → EuclideanSpace ℂ (Fin M) := fun z ↦ WithLp.toLp 2 (z : Fin M → ℂ)
  have hiMap_eq : iMap = toEuc ∘ (Subtype.val : Z → Fin M → ℂ) := rfl
  have hiMap_smooth : ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin M)) ∞ iMap := by
    rw [hiMap_eq]
    exact toEuc.toContinuousLinearMap.contMDiff.comp hval_smooth
  have hiMap_inj (z : Z) : Function.Injective (mvfderiv 𝓘(ℂ, Fin N → ℂ) iMap z) := by
    rw [injective_mvfderiv_iff, hiMap_eq]
    have hdiff_val : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin M → ℂ)
        (Subtype.val : Z → Fin M → ℂ) z :=
      (hval_smooth z).mdifferentiableAt (by simp)
    have hdiff_euc : MDifferentiableAt 𝓘(ℂ, Fin M → ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin M)) toEuc z.1 :=
      (toEuc.toContinuousLinearMap.contMDiff (n := ∞)).mdifferentiable (by simp) z.1
    rw [mfderiv_comp z hdiff_euc hdiff_val]
    have heuc_deriv :
        mfderiv 𝓘(ℂ, Fin M → ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin M)) toEuc z.1 =
          toEuc.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      exact toEuc.toContinuousLinearMap.fderiv
    rw [heuc_deriv]
    exact toEuc.injective.comp (hval_inj z)
  -- Pick a generic center `a` whose squared distance on `Z` is Morse with index ≤ `N`.
  obtain ⟨a, hρ, hidx⟩ :=
    exists_isMorse_and_manifoldMorseIndex_norm_sq_sub_comp_le hiMap_smooth hiMap_inj
  have hfin_c : Module.finrank ℂ (Fin N → ℂ) = N := Module.finrank_fin_fun ℂ
  have hfin_r : Module.finrank ℝ (Fin N → ℂ) = 2 * N := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have hidxN : ∀ z ∈ criticalPoints 𝓘(ℝ, Fin N → ℂ) (fun z : Z ↦ ‖iMap z - a‖ ^ 2),
      manifoldMorseIndex 𝓘(ℝ, Fin N → ℂ) (fun z : Z ↦ ‖iMap z - a‖ ^ 2) z ≤ N := by
    intro z hz
    simpa [hfin_c] using hidx z hz
  -- Simultaneously triangulate `(ℙ^N(ℂ), Y)` and take the open simplicial neighborhood `W` of `Y`.
  obtain ⟨m, K, Φ, P, _, hP_iff⟩ :=
    exists_triangulation_complexProjectiveZeroLoci (N := N) (k := 1) (c := fun _ ↦ 1)
      (F := fun _ ↦ ![F]) (deg := fun _ ↦ ![d]) (fun _ i ↦ by fin_cases i; exact hF)
  let W : Set (ℙ ℂ (Fin (N + 1) → ℂ)) := Φ '' K.openSimplicialNeighborhood (P 0)
  obtain ⟨hW_open, hYW, hYW_iso⟩ :=
    isIso_singularHomologyMap_ofSubsetMap_openSimplicialNeighborhood K Φ (P 0) (hP_iff 0) R
  -- If `W = univ`, `(ℙ^N, Y) ⟶ (ℙ^N, univ)` is an isomorphism on `H_j`, so `H_j(ℙ^N, Y) = 0`.
  rcases Wᶜ.eq_empty_or_nonempty with hWc_empty | hWc_ne
  · have hW_univ : W = Set.univ := compl_empty_iff.mp hWc_empty
    have hzeroW :
        IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ))) W).singularHomology
          R j) := by
      rw [hW_univ]
      exact isZero_singularHomology_ofSubset_univ (TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ))) R j
    have := hYW_iso j
    exact hzeroW.of_iso (asIso (TopPair.singularHomologyMap (ofSubsetIncl hYW) R j))
  -- Otherwise, minimize `fDist x = affineChartInvOneAddDistSq 0 a (ψ x)` on the compact set `Wᶜ`.
  let fDist : ℙ ℂ (Fin (N + 1) → ℂ) → ℝ := fun x ↦ affineChartInvOneAddDistSq 0 a (ψ x)
  have hfDist_cont : Continuous fDist :=
    (continuous_affineChartInvOneAddDistSq 0 a).comp hψ_cl.continuous
  obtain ⟨x₀, hx₀W, hx₀min⟩ := hW_open.isClosed_compl.isCompact.exists_isMinOn hWc_ne
    hfDist_cont.continuousOn
  let δ : ℝ := fDist x₀
  have hδ_pos : 0 < δ := by
    have hx₀notY : x₀ ∉ Y := fun h ↦ hx₀W (hYW h)
    exact (affineChartInvOneAddDistSq_pos_iff 0 a).mpr ((hψ_affine x₀).mpr hx₀notY)
  -- Find a regular value `ε ∈ (δ / 2, δ)` of `g = (1 + ‖iMap z - a‖²)⁻¹` on `Z`.
  let g : Z → ℝ := fun z ↦ (1 + ‖iMap z - a‖ ^ 2)⁻¹
  have hg_morse : IsMorse 𝓘(ℝ, Fin N → ℂ) g := hρ.inv_one_add fun z ↦ by positivity
  have hg_eq (y : ↥(X ∩ affineOpen 0)) :
      g (interAffineOpenHomeomorph (rfl : affineChart 0 '' (X ∩ affineOpen 0) = Z) y) =
        affineChartInvOneAddDistSq 0 a y.1 := by
    simp only [g, iMap, coe_interAffineOpenHomeomorph_apply,
      affineChartInvOneAddDistSq_of_mem y.2.2, dist_eq_norm]
  have hband_comp : IsCompact (g ⁻¹' Icc (δ / 2) δ) := by
    have hK_sub :
        IsCompact {y : ↥(X ∩ affineOpen 0) | δ / 2 ≤ affineChartInvOneAddDistSq 0 a y.1} := by
      rw [Subtype.isCompact_iff]
      convert (isCompact_setOf_le_affineChartInvOneAddDistSq 0 a (δ / 2)).inter_left hX_closed
        using 1
      ext y
      exact ⟨fun ⟨w, hw, hwy⟩ ↦ hwy ▸ ⟨w.2.1, hw⟩, fun hy ↦
        ⟨⟨y, hy.1, setOf_le_affineChartInvOneAddDistSq_subset_affineOpen 0 a (by linarith) hy.2⟩,
          hy.2, rfl⟩⟩
    have hIci_comp : IsCompact (g ⁻¹' Ici (δ / 2)) := by
      convert hK_sub.image
        (interAffineOpenHomeomorph (rfl : affineChart 0 '' (X ∩ affineOpen 0) = Z)).continuous
        using 1
      ext z
      obtain ⟨y, rfl⟩ :=
        (interAffineOpenHomeomorph (rfl : affineChart 0 '' (X ∩ affineOpen 0) = Z)).surjective z
      simp only [mem_preimage, mem_Ici, mem_image, mem_ofPred_eq,
        (interAffineOpenHomeomorph _).injective.eq_iff, exists_eq_right, hg_eq y]
    have hg_cont : Continuous g :=
      (continuous_const.add (((PiLp.continuous_toLp 2 _).comp continuous_subtype_val).sub
        continuous_const |>.norm.pow 2)).inv₀ fun _ ↦
          ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
    exact hIci_comp.of_isClosed_subset (isClosed_Icc.preimage hg_cont) (fun z hz ↦ hz.1)
  obtain ⟨ε, hεIoo, hεreg⟩ := hg_morse.exists_isRegularValue_mem_Ioo (by linarith : δ / 2 < δ)
    hband_comp
  have hε_pos : 0 < ε := by linarith [hεIoo.1]
  -- Sandwich `Y ⊆ A_ε ⊆ W` with `A_ε = {x | fDist x ≤ ε}`.
  let Aε : Set (ℙ ℂ (Fin (N + 1) → ℂ)) := {x | fDist x ≤ ε}
  have hYA : Y ⊆ Aε := by
    intro x hx
    have hnot : ψ x ∉ affineOpen 0 := fun h ↦ (hψ_affine x).mp h hx
    change fDist x ≤ ε
    simp only [fDist, affineChartInvOneAddDistSq_of_notMem hnot]
    exact hε_pos.le
  have hAW : Aε ⊆ W := by
    intro x hx
    by_contra hxW
    have hle : δ ≤ fDist x := hx₀min hxW
    have hlt : fDist x < δ := lt_of_le_of_lt hx hεIoo.2
    linarith
  -- Transfer `H_j(X, X ∩ {f ≤ ε}) = 0` to `H_j(ℙ^N, A_ε) = 0`.
  have hzeroX :
      IsZero ((TopPair.ofInclusion (X := TopCat.of (ℙ ℂ (Fin (M + 1) → ℂ)))
        (inter_subset_left : X ∩ {y | affineChartInvOneAddDistSq 0 a y ≤ ε} ⊆ X)).singularHomology
          R j) :=
    isZero_singularHomology_inter_setOf_affineChartInvOneAddDistSq_le
      (I := 𝓘(ℝ, Fin N → ℂ)) hX_closed rfl hρ hidxN hε_pos hεreg R (by rw [hfin_r]; omega)
  let ePair :
      TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ))) Aε ≅
        TopPair.ofInclusion (X := TopCat.of (ℙ ℂ (Fin (M + 1) → ℂ)))
          (inter_subset_left : X ∩ {y | affineChartInvOneAddDistSq 0 a y ≤ ε} ⊆ X) :=
    (TopPair.ofSubsetIso (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ))) (Y := TopCat.of X) eX
      (B' := Subtype.val ⁻¹' (X ∩ {y | affineChartInvOneAddDistSq 0 a y ≤ ε}))
      fun x ↦ ⟨fun hx ↦ ⟨⟨x, rfl⟩, hx⟩, fun hx ↦ hx.2⟩).trans
      (TopPair.ofSubsetPreimageValIso
        (X := TopCat.of (ℙ ℂ (Fin (M + 1) → ℂ)))
        (inter_subset_left : X ∩ {y | affineChartInvOneAddDistSq 0 a y ≤ ε} ⊆ X))
  have := isIso_singularHomologyMap_of_iso ePair R j
  have hzeroA :
      IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ))) Aε).singularHomology
        R j) :=
    hzeroX.of_iso (asIso (TopPair.singularHomologyMap ePair.hom R j))
  -- Factor the isomorphism `H_j(ℙ^N, Y) ⟶ H_j(ℙ^N, W)` through `H_j(ℙ^N, A_ε) = 0`.
  let PN : TopCat.{0} := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ))
  have hfac :
      TopPair.singularHomologyMap (ofSubsetIncl (X := PN) hYA) R j ≫
          TopPair.singularHomologyMap (ofSubsetIncl (X := PN) hAW) R j =
        TopPair.singularHomologyMap (ofSubsetIncl (X := PN) hYW) R j := by
    rw [← TopPair.singularHomologyMap_comp]
    congr 1
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _)
  have : IsIso (TopPair.singularHomologyMap (ofSubsetIncl (X := PN) hYA) R j ≫
      TopPair.singularHomologyMap (ofSubsetIncl (X := PN) hAW) R j) := by
    rw [hfac]
    exact hYW_iso j
  exact isZero_of_isIso_comp_of_isZero
    (TopPair.singularHomologyMap (ofSubsetIncl (X := PN) hYA) R j)
    (TopPair.singularHomologyMap (ofSubsetIncl (X := PN) hAW) R j) hzeroA

/-! ### Complete-intersection induction (`c ≥ 1`) -/

/-- **Complete-intersection relative homology vanishing.** For any `c ≥ 1` nonzero homogeneous
polynomials `F₀, …, F_{c-1} ∈ ℂ[Z₀, …, Z_N]` of degrees `≥ 1` and any coefficient object `R` in an
abelian category with small coproducts, the relative singular homology `H_j(ℙ^N(ℂ), V(F); R)`
vanishes whenever `j + c ≤ N`. -/
theorem isZero_singularHomology_complexProjectiveZeroLocus
    {N c : ℕ} (hc : 1 ≤ c) {F : Fin c → MvPolynomial (Fin (N + 1)) ℂ} {deg : Fin c → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (hF : ∀ i, (F i).IsHomogeneous (deg i)) (hFne : ∀ i, F i ≠ 0)
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C] (R : C)
    {j : ℕ} (hj : j + c ≤ N) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
      (complexProjectiveZeroLocus F)).singularHomology R j) := by
  induction c generalizing j with
  | zero => omega
  | succ c' ih =>
    cases c' with
    | zero =>
      have hFeq : F = ![F 0] := by
        ext i
        fin_cases i
        rfl
      rw [hFeq]
      exact isZero_singularHomology_complexProjectiveZeroLocus_hypersurface
        (hdeg 0) (hF 0) (hFne 0) R (by omega)
    | succ c'' =>
      let F_init : Fin (c'' + 1) → MvPolynomial (Fin (N + 1)) ℂ := fun i ↦ F i.castSucc
      let deg_init : Fin (c'' + 1) → ℕ := fun i ↦ deg i.castSucc
      have hF_init : ∀ i, (F_init i).IsHomogeneous (deg_init i) := fun i ↦ hF i.castSucc
      let F_last : MvPolynomial (Fin (N + 1)) ℂ := F (Fin.last (c'' + 1))
      let d_last : ℕ := deg (Fin.last (c'' + 1))
      have hF_last : F_last.IsHomogeneous d_last := hF (Fin.last (c'' + 1))
      let F_prod : Fin (c'' + 1) → MvPolynomial (Fin (N + 1)) ℂ := fun i ↦ F_init i * F_last
      let deg_prod : Fin (c'' + 1) → ℕ := fun i ↦ deg_init i + d_last
      have hF_prod : ∀ i, (F_prod i).IsHomogeneous (deg_prod i) :=
        fun i ↦ (hF_init i).mul hF_last
      have hF_prod_ne : ∀ i, F_prod i ≠ 0 :=
        fun i ↦ mul_ne_zero (hFne i.castSucc) (hFne (Fin.last (c'' + 1)))
      have hdeg_prod : ∀ i, 1 ≤ deg_prod i := fun i ↦ by
        have := hdeg i.castSucc
        dsimp only [deg_prod, deg_init]
        omega
      let Y₁ : Set (ℙ ℂ (Fin (N + 1) → ℂ)) := complexProjectiveZeroLocus F_init
      let Y₂ : Set (ℙ ℂ (Fin (N + 1) → ℂ)) := complexProjectiveZeroLocus ![F_last]
      have hF_last_vec : ∀ i : Fin 1, ((![F_last] : Fin 1 → _ ) i).IsHomogeneous d_last :=
        fun i ↦ by fin_cases i; exact hF_last
      have hY_inter : Y₁ ∩ Y₂ = complexProjectiveZeroLocus F := by
        ext x
        induction x using Projectivization.ind with | h v hv => ?_
        simp only [Y₁, Y₂, mem_inter_iff, complexProjectiveZeroLocus_mk_iff hF_init,
          complexProjectiveZeroLocus_mk_iff hF_last_vec, complexProjectiveZeroLocus_mk_iff hF]
        constructor
        · rintro ⟨h1, h2⟩ i
          refine Fin.lastCases ?_ (fun i' ↦ h1 i') i
          simpa using h2 0
        · intro hall
          exact ⟨fun i' ↦ hall i'.castSucc, fun i ↦ by fin_cases i; exact hall (Fin.last _)⟩
      have hY_union : Y₁ ∪ Y₂ = complexProjectiveZeroLocus F_prod := by
        ext x
        induction x using Projectivization.ind with | h v hv => ?_
        simp only [Y₁, Y₂, mem_union, complexProjectiveZeroLocus_mk_iff hF_init,
          complexProjectiveZeroLocus_mk_iff hF_last_vec, complexProjectiveZeroLocus_mk_iff hF_prod,
          F_prod, map_mul, mul_eq_zero]
        constructor
        · rintro (h1 | h2) i
          · exact Or.inl (h1 i)
          · exact Or.inr (by simpa using h2 0)
        · intro hall
          by_cases hlast : MvPolynomial.eval v F_last = 0
          · exact Or.inr fun i ↦ by fin_cases i; exact hlast
          · exact Or.inl fun i ↦ (hall i).resolve_right hlast
      -- Simultaneously triangulate `(ℙ^N(ℂ); Y₁, Y₂)`.
      let cFam : Fin 2 → ℕ := ![c'' + 1, 1]
      let FFam : ∀ idx : Fin 2, Fin (cFam idx) → MvPolynomial (Fin (N + 1)) ℂ :=
        fun idx ↦ match idx with | ⟨0, _⟩ => F_init | ⟨1, _⟩ => ![F_last]
      let degFam : ∀ idx : Fin 2, Fin (cFam idx) → ℕ :=
        fun idx ↦ match idx with | ⟨0, _⟩ => deg_init | ⟨1, _⟩ => ![d_last]
      have hFFam : ∀ idx i, (FFam idx i).IsHomogeneous (degFam idx i) := by
        intro idx i
        fin_cases idx
        · exact hF_init i
        · fin_cases i; exact hF_last
      obtain ⟨m, K, Φ, P, hP_le, hP_iff⟩ :=
        exists_triangulation_complexProjectiveZeroLoci hFFam
      have hP0_iff (y : Realization K) : Φ y ∈ Y₁ ↔ y.1.support ∈ P 0 := hP_iff 0 y
      have hP1_iff (y : Realization K) : Φ y ∈ Y₂ ↔ y.1.support ∈ P 1 := hP_iff 1 y
      have hPinf_iff (y : Realization K) : Φ y ∈ Y₁ ∩ Y₂ ↔ y.1.support ∈ P 0 ⊓ P 1 := by
        simp only [mem_inter_iff, hP0_iff, hP1_iff]
        rfl
      have hPsup_iff (y : Realization K) : Φ y ∈ Y₁ ∪ Y₂ ↔ y.1.support ∈ P 0 ⊔ P 1 := by
        simp only [mem_union, hP0_iff, hP1_iff]
        rfl
      let U₁ : Set (ℙ ℂ (Fin (N + 1) → ℂ)) := Φ '' K.openSimplicialNeighborhood (P 0)
      let U₂ : Set (ℙ ℂ (Fin (N + 1) → ℂ)) := Φ '' K.openSimplicialNeighborhood (P 1)
      have hU_inter : U₁ ∩ U₂ = Φ '' K.openSimplicialNeighborhood (P 0 ⊓ P 1) := by
        rw [openSimplicialNeighborhood_inf, Set.image_inter Φ.injective]
      have hU_union : U₁ ∪ U₂ = Φ '' K.openSimplicialNeighborhood (P 0 ⊔ P 1) := by
        rw [openSimplicialNeighborhood_sup, Set.image_union]
      obtain ⟨hU₁_open, hYU₁, hYU₁_iso⟩ :=
        isIso_singularHomologyMap_ofSubsetMap_openSimplicialNeighborhood K Φ (P 0) hP0_iff R
      obtain ⟨hU₂_open, hYU₂, hYU₂_iso⟩ :=
        isIso_singularHomologyMap_ofSubsetMap_openSimplicialNeighborhood K Φ (P 1) hP1_iff R
      obtain ⟨_, hYinterU, hYinterU_iso⟩ :=
        isIso_singularHomologyMap_ofSubsetMap_openSimplicialNeighborhood K Φ (P 0 ⊓ P 1)
          hPinf_iff R
      obtain ⟨_, hYunionU, hYunionU_iso⟩ :=
        isIso_singularHomologyMap_ofSubsetMap_openSimplicialNeighborhood K Φ (P 0 ⊔ P 1)
          hPsup_iff R
      -- Induction hypotheses give vanishing for `Y₁`, `Y₂`, and `Y₁ ∪ Y₂`.
      have hzeroY₁ : IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
          Y₁).singularHomology R j) :=
        ih (by omega) (fun i ↦ hdeg i.castSucc) hF_init (fun i ↦ hFne i.castSucc) (by omega)
      have hzeroY₂ : IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
          Y₂).singularHomology R j) :=
        isZero_singularHomology_complexProjectiveZeroLocus_hypersurface
          (hdeg (Fin.last (c'' + 1))) hF_last (hFne (Fin.last (c'' + 1))) R (by omega)
      have hzeroYunion : IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
          (Y₁ ∪ Y₂)).singularHomology R (j + 1)) := by
        rw [hY_union]
        exact ih (by omega) hdeg_prod hF_prod hF_prod_ne (by omega)
      -- Transfer vanishing to `U₁`, `U₂`, and `U₁ ∪ U₂`.
      have := hYU₁_iso j
      have hzeroU₁ : IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
          U₁).singularHomology R j) :=
        hzeroY₁.of_iso (asIso (TopPair.singularHomologyMap (ofSubsetIncl hYU₁) R j)).symm
      have := hYU₂_iso j
      have hzeroU₂ : IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
          U₂).singularHomology R j) :=
        hzeroY₂.of_iso (asIso (TopPair.singularHomologyMap (ofSubsetIncl hYU₂) R j)).symm
      have := hYunionU_iso (j + 1)
      have hzeroUunion : IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
          (U₁ ∪ U₂)).singularHomology R (j + 1)) := by
        rw [hU_union]
        exact hzeroYunion.of_iso
          (asIso (TopPair.singularHomologyMap (ofSubsetIncl hYunionU) R (j + 1))).symm
      -- Relative Mayer–Vietoris yields `H_j(ℙ^N, U₁ ∩ U₂) = 0`, hence `H_j(ℙ^N, Y₁ ∩ Y₂) = 0`.
      have hzeroUinter : IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
          (U₁ ∩ U₂)).singularHomology R j) :=
        (TopCat.relativeMayerVietoris_exact₁ (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
          R hU₁_open hU₂_open (j + 1) j).isZero_of_both_isZero hzeroUunion
          (isZero_biprod hzeroU₁ hzeroU₂)
      rw [← hY_inter]
      rw [hU_inter] at hzeroUinter
      have := hYinterU_iso j
      exact hzeroUinter.of_iso
        (asIso (TopPair.singularHomologyMap (ofSubsetIncl hYinterU) R j))

end AlgebraicGeometry

end
