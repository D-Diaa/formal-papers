module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Linear.Biproduct
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.HomDifferential

import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import TauCeti.RepresentationTheory.Quiver.OneLoop.FiniteRepType
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Acyclic

/-!
# Standard Two-Term Projective Resolution and Unconditional Ringel–Euler Identity

For any finite quiver `Q` over a field `k` (allowing loops and oriented cycles), this module builds
Crawley-Boevey's standard two-term projective resolution of every `M : QuiverRep k Q`, proves its
exactness via an explicit first-arrow contracting homotopy, deduces that `QuiverRep k Q` and
`ModuleCat (pathAlgebra k Q)` are hereditary, identifies `Ext¹(M, N)` `k`-linearly with the cokernel
of `homDifferential`, and proves the unconditional Ringel–Euler formula and brick self-Euler bound.

## Main declarations
* `projTensorRep`, `projTensorRepHomEquiv`, `instProjectiveProjTensorRep`: multiples `P_i ⊗_k U`.
* `standardP0`, `standardP1`, `standardAugmentation`, `standardDifferential`, `standardHomotopy`,
  `standardResolutionComplex_shortExact`: Crawley-Boevey's standard projective resolution.
* `enoughProjectives_quiverRep`, `hasProjectiveDimensionLT_two`,
  `hasProjectiveDimensionLT_two_of_small`, `hasProjectiveDimensionLT_two_moduleCat`,
  `projectiveDimension_le_one`, `projectiveDimension_moduleCat_le_one`,
  `subsingleton_ext_add_two`, `ext_add_two_eq_zero`: hereditariness (`proj.dim ≤ 1`).
* `extOneLinearEquivCoker`, `eulerForm_eq_finrank_hom_sub_finrank_ext_one`,
  `titsForm_le_one_of_finrank_end_eq_one`, `exists_cyclic_brick_witness_oneLoop`,
  `exists_rigid_brick_witness_kronecker`: `Ext¹` cokernel, Ringel–Euler formula, brick bound.
-/
public section

namespace TauCeti.Quiver.OneLoop

open _root_.Quiver in
/-- Every arrow space of `TauCeti.Quiver.OneLoop` is canonically finite (`PUnit`). -/
instance instFintypeHom (a b : OneLoop) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype PUnit)

end TauCeti.Quiver.OneLoop

namespace TauCeti.QuiverRep
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti
open scoped BigOperators ModuleCat
universe u v w t
section Helpers
variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]
private theorem homVertex_id (M : QuiverRep.{u, v, w, t} k Q) (i : Q) :
    homVertex M M (𝟙 M) i = LinearMap.id := LinearMap.ext (homVertex_apply M M (𝟙 M) i)

private theorem homVertex_zero (M N : QuiverRep.{u, v, w, t} k Q) (i : Q) :
    homVertex M N 0 i = 0 := LinearMap.ext (homVertex_apply M N 0 i)

private theorem homVertex_add {M N : QuiverRep.{u, v, w, t} k Q} (f g : M ⟶ N) (i : Q) :
    homVertex M N (f + g) i = homVertex M N f i + homVertex M N g i := by
  ext x; let x' : M.obj ((Paths.of Q).obj i) := x
  have h : ((f + g).app ((Paths.of Q).obj i)).hom x' =
      (f.app ((Paths.of Q).obj i)).hom x' + (g.app ((Paths.of Q).obj i)).hom x' := by
    rw [NatTrans.app_add, ModuleCat.hom_add, LinearMap.add_apply]
  exact (homVertex_apply M N (f + g) i x).trans
    (h.trans (congrArg₂ (· + ·) (homVertex_apply M N f i x).symm (homVertex_apply M N g i x).symm))

private theorem homVertex_smul {M N : QuiverRep.{u, v, w, t} k Q} (c : k) (f : M ⟶ N) (i : Q) :
    homVertex M N (c • f) i = c • homVertex M N f i := by
  ext x; let x' : M.obj ((Paths.of Q).obj i) := x
  have h : ((c • f).app ((Paths.of Q).obj i)).hom x' = c • (f.app ((Paths.of Q).obj i)).hom x' := by
    rw [NatTrans.app_smul, ModuleCat.hom_smul, LinearMap.smul_apply]
  exact (homVertex_apply M N (c • f) i x).trans
    (h.trans (congrArg (c • ·) (homVertex_apply M N f i x).symm))

private theorem homVertex_comp {L M N : QuiverRep.{u, v, w, t} k Q} (f : L ⟶ M) (g : M ⟶ N)
    (i : Q) : homVertex L N (f ≫ g) i = (homVertex M N g i).comp (homVertex L M f i) := by
  ext x; let x' : L.obj ((Paths.of Q).obj i) := x
  have h : ((f ≫ g).app ((Paths.of Q).obj i)).hom x' =
      (g.app ((Paths.of Q).obj i)).hom ((f.app ((Paths.of Q).obj i)).hom x') := by
    rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact (homVertex_apply L N (f ≫ g) i x).trans (h.trans
    ((congrArg (fun y ↦ (g.app ((Paths.of Q).obj i)).hom y) (homVertex_apply L M f i x).symm).trans
      (homVertex_apply M N g i (homVertex L M f i x)).symm))

private theorem biproduct_homVertex_ext {J : Type*} [Finite J]
    {X : J → QuiverRep.{u, v, w, t} k Q} {W : Type*} [AddCommGroup W] [Module k W] {b : Q}
    {L₁ L₂ : vertexSpace k Q (⨁ X) b →ₗ[k] W}
    (h : ∀ j : J, L₁.comp (homVertex (X j) (⨁ X) (biproduct.ι X j) b) =
      L₂.comp (homVertex (X j) (⨁ X) (biproduct.ι X j) b)) : L₁ = L₂ := by
  let _ := Fintype.ofFinite J
  ext z; let z' : (⨁ X).obj ((Paths.of Q).obj b) := z
  have htot := congrArg (fun φ : ⨁ X ⟶ ⨁ X ↦ ((φ.app ((Paths.of Q).obj b)).hom z'))
    (biproduct.total (f := X))
  rw [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply, NatTrans.id_app,
    ModuleCat.hom_id, LinearMap.id_apply] at htot
  have hz : z = ∑ j : J, homVertex (X j) (⨁ X) (biproduct.ι X j) b
      (homVertex (⨁ X) (X j) (biproduct.π X j) b z) :=
    htot.symm.trans (Finset.sum_congr rfl fun j _ ↦
      (homVertex_apply _ _ (biproduct.π X j ≫ biproduct.ι X j) b z).symm.trans
        (LinearMap.congr_fun (homVertex_comp (biproduct.π X j) (biproduct.ι X j) b) z))
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ LinearMap.congr_fun (h j) _
end Helpers
section ProjTensorRep
variable (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q]
/-- Projective tensor-multiple representation `P_i ⊗_k U` sending `b` to `Path i b →₀ U`. -/
@[expose] noncomputable def projTensorRep (i : Q) (U : Type t) [AddCommGroup U] [Module k U] :
    QuiverRep.{u, v, w, max v w t} k Q := Paths.lift
  { obj := fun b ↦ ModuleCat.of k (Quiver.Path i b →₀ U)
    map := fun {_ _} e ↦ ModuleCat.ofHom (Finsupp.lmapDomain U k fun p ↦ p.cons e) }
variable {k Q}
/-- Definitional unfolding of `projTensorRep k Q i U`. -/
theorem projTensorRep_def (i : Q) (U : Type t) [AddCommGroup U] [Module k U] :
    projTensorRep k Q i U = Paths.lift
      { obj := fun b ↦ ModuleCat.of k (Quiver.Path i b →₀ U)
        map := fun {_ _} e ↦ ModuleCat.ofHom (Finsupp.lmapDomain U k fun p ↦ p.cons e) } := rfl

/-- Generator insertion `ι_p : U →ₗ[k] (P_i ⊗_k U)_b` placing `u : U` along `p : Path i b`. -/
@[expose] noncomputable def projTensorSingle {i b : Q} (p : Quiver.Path i b)
    {U : Type t} [AddCommGroup U] [Module k U] :
    U →ₗ[k] vertexSpace k Q (projTensorRep k Q i U) b := Finsupp.lsingle p

/-- Definitional unfolding of `projTensorSingle p`. -/
theorem projTensorSingle_def {i b : Q} (p : Quiver.Path i b)
    {U : Type t} [AddCommGroup U] [Module k U] :
    projTensorSingle (k := k) (Q := Q) (U := U) p = Finsupp.lsingle p := rfl

/-- Right concatenation along `p : a ⟶ b` sends `ι_q(u)` in `(P_i ⊗_k U)_a` to `ι_{q.comp p}(u)`. -/
@[simp] theorem projTensorRep_mapₗ_single (i : Q) {U : Type t} [AddCommGroup U] [Module k U]
    {a b : Q} (p : Quiver.Path a b) (q : Quiver.Path i a) (u : U) :
    mapₗ k Q (projTensorRep k Q i U) p (projTensorSingle q u) = projTensorSingle (q.comp p) u := by
  induction p with
  | nil => rw [mapₗ_nil, LinearMap.id_apply, Quiver.Path.comp_nil]
  | cons p e ih =>
    rw [show mapₗ k Q (projTensorRep k Q i U) (p.cons e) =
      (mapₗ k Q (projTensorRep k Q i U) e.toPath).comp (mapₗ k Q (projTensorRep k Q i U) p) from
      mapₗ_comp k Q (projTensorRep k Q i U) p e.toPath, LinearMap.comp_apply, ih]
    change ((projTensorRep k Q i U).map e.toPath).hom (Finsupp.single (q.comp p) u) =
      Finsupp.single (q.comp (p.cons e)) u
    have he : (projTensorRep k Q i U).map e.toPath =
        ModuleCat.ofHom (Finsupp.lmapDomain U k fun r ↦ r.cons e) := Paths.lift_toPath _ e
    rw [he, Quiver.Path.comp_cons]; exact Finsupp.mapDomain_single

/-- The morphism `P_i ⊗_k U ⟶ N` induced by `ψ : U →ₗ[k] N_i`, sending `ι_p(u)` to `N(p)(ψ(u))`. -/
@[expose] noncomputable def projTensorRepHom (i : Q) {U : Type t} [AddCommGroup U] [Module k U]
    (N : QuiverRep.{u, v, w, max v w t} k Q) (ψ : U →ₗ[k] vertexSpace k Q N i) :
    projTensorRep k Q i U ⟶ N where
  app b := ModuleCat.ofHom (Finsupp.lsum k fun p : Quiver.Path i b ↦ (N.map p).hom.comp ψ)
  naturality {a b} p := by
    change Q at a b; refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun q ↦ LinearMap.ext fun u ↦ ?_)
    change (Finsupp.lsum k fun r : Quiver.Path i b ↦ (mapₗ k Q N r).comp ψ)
        (mapₗ k Q (projTensorRep k Q i U) p (projTensorSingle q u)) =
      mapₗ k Q N p ((Finsupp.lsum k fun r : Quiver.Path i a ↦ (mapₗ k Q N r).comp ψ)
        (Finsupp.single q u))
    rw [projTensorRep_mapₗ_single]
    change (Finsupp.lsum k fun r : Quiver.Path i b ↦ (mapₗ k Q N r).comp ψ)
      (Finsupp.single (q.comp p) u) = _; simp [mapₗ_comp]

/-- Action of `projTensorRepHom i N ψ` on a path generator `projTensorSingle p u`. -/
@[simp] theorem projTensorRepHom_homVertex_single (i : Q) {U : Type t} [AddCommGroup U] [Module k U]
    (N : QuiverRep.{u, v, w, max v w t} k Q) (ψ : U →ₗ[k] vertexSpace k Q N i)
    {b : Q} (p : Quiver.Path i b) (u : U) :
    homVertex (projTensorRep k Q i U) N (projTensorRepHom i N ψ) b (projTensorSingle p u) =
      mapₗ k Q N p (ψ u) := by
  rw [homVertex_apply]
  change (Finsupp.lsum k fun r : Quiver.Path i b ↦ (mapₗ k Q N r).comp ψ) (Finsupp.single p u) = _
  simp

/-- Universal evaluation adjunction `(P_i ⊗_k U ⟶ N) ≃ₗ[k] (U →ₗ[k] N_i)` via `ι_{nil_i}(u)`. -/
@[expose] noncomputable def projTensorRepHomEquiv (i : Q) (U : Type t) [AddCommGroup U] [Module k U]
    (N : QuiverRep.{u, v, w, max v w t} k Q) :
    (projTensorRep k Q i U ⟶ N) ≃ₗ[k] (U →ₗ[k] vertexSpace k Q N i) where
  toFun f := (homVertex (projTensorRep k Q i U) N f i).comp (projTensorSingle Quiver.Path.nil)
  invFun ψ := projTensorRepHom i N ψ
  left_inv f := by
    let ψ := (homVertex (projTensorRep k Q i U) N f i).comp (projTensorSingle Quiver.Path.nil)
    refine NatTrans.ext (funext fun b ↦ ?_); change Q at b
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun p ↦ LinearMap.ext fun u ↦ ?_)
    have hnat := congrArg (fun g ↦ g.hom (projTensorSingle (k := k) (Q := Q) Quiver.Path.nil u))
      (f.naturality p)
    have hl : ((projTensorRepHom i N ψ).app ((Paths.of Q).obj b)).hom (projTensorSingle p u) =
        mapₗ k Q N p (ψ u) := by
      rw [← homVertex_apply (projTensorRep k Q i U) N (projTensorRepHom i N ψ) b,
        projTensorRepHom_homVertex_single]
    have hr : (f.app i ≫ N.map p).hom (projTensorSingle Quiver.Path.nil u) =
        mapₗ k Q N p (ψ u) := by
      change mapₗ k Q N p ((f.app ((Paths.of Q).obj i)).hom (projTensorSingle Quiver.Path.nil u)) =
        mapₗ k Q N p (homVertex _ N f i (projTensorSingle Quiver.Path.nil u)); rw [homVertex_apply]
    have hnl : ((projTensorRep k Q i U).map p ≫ f.app b).hom (projTensorSingle Quiver.Path.nil u) =
        (f.app ((Paths.of Q).obj b)).hom (projTensorSingle p u) := by
      change (f.app ((Paths.of Q).obj b)).hom
        (mapₗ k Q (projTensorRep k Q i U) p (projTensorSingle Quiver.Path.nil u)) = _
      rw [projTensorRep_mapₗ_single, Quiver.Path.nil_comp]
    exact hl.trans (hr.symm.trans (hnat.symm.trans hnl))
  right_inv ψ := LinearMap.ext fun u ↦ (projTensorRepHom_homVertex_single i N ψ .nil u).trans
    (by rw [mapₗ_nil, LinearMap.id_apply])
  map_add' f g := by ext u; simp [homVertex_add]
  map_smul' c f := by ext u; simp [homVertex_smul]

/-- Forward evaluation of `projTensorRepHomEquiv` evaluates at the trivial-path generator. -/
@[simp] theorem projTensorRepHomEquiv_apply (i : Q) (U : Type t) [AddCommGroup U] [Module k U]
    (N : QuiverRep.{u, v, w, max v w t} k Q) (f : projTensorRep k Q i U ⟶ N) (u : U) :
    projTensorRepHomEquiv i U N f u = homVertex _ N f i (projTensorSingle .nil u) := rfl

/-- Inverse of `projTensorRepHomEquiv` is `projTensorRepHom`. -/
@[simp] theorem projTensorRepHomEquiv_symm_apply (i : Q) (U : Type t) [AddCommGroup U] [Module k U]
    (N : QuiverRep.{u, v, w, max v w t} k Q) (ψ : U →ₗ[k] vertexSpace k Q N i) :
    (projTensorRepHomEquiv i U N).symm ψ = projTensorRepHom i N ψ := rfl

/-- Naturality of `TauCeti.QuiverRep.projTensorRepHomEquiv` in the target representation `N`. -/
theorem projTensorRepHomEquiv_comp (i : Q) (U : Type t) [AddCommGroup U] [Module k U]
    {N N' : QuiverRep.{u, v, w, max v w t} k Q} (f : projTensorRep k Q i U ⟶ N) (g : N ⟶ N') :
    projTensorRepHomEquiv i U N' (f ≫ g) =
      (homVertex N N' g i).comp (projTensorRepHomEquiv i U N f) := by
  ext u; simp [projTensorRepHomEquiv_apply, homVertex_comp]

/-- Over a field `k`, every tensor multiple `P_i ⊗_k U` is projective in `QuiverRep k Q`. -/
instance instProjectiveProjTensorRep (i : Q) (U : Type t) [AddCommGroup U] [Module k U] :
    Projective (projTensorRep k Q i U) where
  factors {E X} f e he := by
    rw [NatTrans.epi_iff_epi_app] at he; have hsurj : Function.Surjective (homVertex E X e i) := by
      rw [LinearMap.ext (homVertex_apply E X e i)]
      exact (ModuleCat.epi_iff_surjective (e.app ((Paths.of Q).obj i))).mp (he _)
    obtain ⟨g₀, hg₀⟩ := Module.projective_lifting_property (homVertex E X e i)
      (projTensorRepHomEquiv i U X f) hsurj
    refine ⟨(projTensorRepHomEquiv i U E).symm g₀, (projTensorRepHomEquiv i U X).injective ?_⟩
    rw [projTensorRepHomEquiv_comp, LinearEquiv.apply_symm_apply, hg₀]
end ProjTensorRep
/-- Total arrow index of a quiver `Q`, bundling `src`, `tgt`, and `hom : src ⟶ tgt`. -/
@[ext] structure ArrowIndex (Q : Type v) [Quiver.{w} Q] : Type (max v w) where
  /-- Source vertex of the indexed arrow. -/ src : Q
  /-- Target vertex of the indexed arrow. -/ tgt : Q
  /-- Underlying quiver arrow from `src` to `tgt`. -/ hom : src ⟶ tgt

/-- Default total arrow of a quiver with a distinguished vertex and endomorphism arrow. -/
instance instInhabitedArrowIndex {Q : Type v} [Quiver.{w} Q] [Inhabited Q]
    [Inhabited ((default : Q) ⟶ default)] : Inhabited (ArrowIndex Q) :=
  ⟨⟨default, default, default⟩⟩

/-- Equivalence between `ArrowIndex Q` and `Σ i j : Q, (i ⟶ j)`. -/
@[expose] def arrowIndexEquivSigma (Q : Type v) [Quiver.{w} Q] :
    ArrowIndex Q ≃ Σ i j : Q, (i ⟶ j) :=
  { toFun := fun a ↦ ⟨a.src, a.tgt, a.hom⟩, invFun := fun a ↦ ⟨a.1, a.2.1, a.2.2⟩
    left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Forward evaluation of `arrowIndexEquivSigma Q`. -/
@[simp, grind =] theorem arrowIndexEquivSigma_apply {Q : Type v} [Quiver.{w} Q] (a : ArrowIndex Q) :
    arrowIndexEquivSigma Q a = ⟨a.src, a.tgt, a.hom⟩ := rfl

/-- Inverse evaluation of `arrowIndexEquivSigma Q`. -/
@[simp, grind =] theorem arrowIndexEquivSigma_symm_apply {Q : Type v} [Quiver.{w} Q]
    (a : Σ i j : Q, (i ⟶ j)) : (arrowIndexEquivSigma Q).symm a = ⟨a.1, a.2.1, a.2.2⟩ := rfl

/-- A finite quiver has finitely many total arrows. -/
instance instFiniteArrowIndex {Q : Type v} [Quiver.{w} Q] [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] :
    Finite (ArrowIndex Q) := Finite.of_equiv _ (arrowIndexEquivSigma Q).symm
section StandardP0
variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q] [Finite Q]
variable (M : QuiverRep.{u, v, w, max u v w t} k Q)
private noncomputable abbrev p0Summand (i : Q) : QuiverRep.{u, v, w, max u v w t} k Q :=
  projTensorRep k Q i (vertexSpace k Q M i)

/-- The degree-zero term `P₀(M) = ⨁_{i ∈ Q₀} (P_i ⊗_k M_i)` of the standard resolution of `M`. -/
@[expose] noncomputable def standardP0 : QuiverRep.{u, v, w, max u v w t} k Q :=
  ⨁ (fun i : Q ↦ projTensorRep k Q i (vertexSpace k Q M i))

/-- Definitional unfolding of `standardP0 M`. -/
theorem standardP0_def : standardP0.{u, v, w, t} M =
    ⨁ (fun i : Q ↦ projTensorRep k Q i (vertexSpace k Q M i)) := rfl

/-- The degree-zero term `P₀(M)` is projective in `QuiverRep k Q`. -/
instance instProjectiveStandardP0 : Projective (standardP0.{u, v, w, t} M) :=
  Projective.of_isColimit_cofan (biproduct.isColimit (p0Summand.{u, v, w, t} M))

/-- Canonical biproduct inclusion of `P_i ⊗_k M_i` into `P₀(M)`. -/
@[expose] noncomputable def standardP0In (i : Q) :
    projTensorRep k Q i (vertexSpace k Q M i) ⟶ standardP0.{u, v, w, t} M :=
  biproduct.ι (fun i : Q ↦ projTensorRep k Q i (vertexSpace k Q M i)) i

/-- Vertexwise `k`-linear generator map placing `x : M_i` along `p : Path i b` inside `P₀(M)_b`. -/
@[expose] noncomputable def standardP0Gen {i b : Q} (p : Quiver.Path i b) :
    vertexSpace k Q M i →ₗ[k] vertexSpace k Q (standardP0.{u, v, w, t} M) b :=
  (homVertex _ (standardP0.{u, v, w, t} M) (standardP0In.{u, v, w, t} M i) b).comp
    (projTensorSingle p)

/-- The *standard augmentation* `ε_M : P₀(M) ⟶ M`, sending `ι_p(x)` to `M(p)(x)`. -/
@[expose] noncomputable def standardAugmentation : standardP0.{u, v, w, t} M ⟶ M :=
  biproduct.desc fun i ↦ projTensorRepHom.{u, v, w, max u v w t} i M LinearMap.id

/-- Definitional unfolding of `standardAugmentation M`. -/
theorem standardAugmentation_def : standardAugmentation.{u, v, w, t} M =
    biproduct.desc fun i ↦ projTensorRepHom.{u, v, w, max u v w t} i M LinearMap.id := rfl

/-- Action of `standardAugmentation M` on a generator `standardP0Gen M p x`. -/
@[simp] theorem standardAugmentation_apply_gen {i b : Q} (p : Quiver.Path i b)
    (x : vertexSpace k Q M i) :
    homVertex (standardP0.{u, v, w, t} M) M (standardAugmentation.{u, v, w, t} M) b
      (standardP0Gen.{u, v, w, t} M p x) = mapₗ k Q M p x := by
  have hv := congrArg (fun φ ↦ homVertex _ M φ b (projTensorSingle p x))
    (biproduct.ι_desc (fun i ↦ projTensorRepHom.{u, v, w, max u v w t} i M LinearMap.id) i)
  rw [homVertex_comp] at hv
  exact hv.trans (by rw [projTensorRepHom_homVertex_single, LinearMap.id_apply])

/-- Path action on `standardP0 M` sends `standardP0Gen M p x` to `standardP0Gen M (p.comp q) x`. -/
@[simp] theorem standardP0Gen_mapₗ {i b c : Q} (p : Quiver.Path i b) (q : Quiver.Path b c)
    (x : vertexSpace k Q M i) :
    mapₗ k Q (standardP0.{u, v, w, t} M) q (standardP0Gen.{u, v, w, t} M p x) =
      standardP0Gen.{u, v, w, t} M (p.comp q) x := by
  have hnat := congrArg (fun g ↦ g.hom (projTensorSingle (k := k) (Q := Q) p x))
    ((standardP0In.{u, v, w, t} M i).naturality q)
  have hl : ((((p0Summand.{u, v, w, t} M i).map q) ≫
      (standardP0In.{u, v, w, t} M i).app c).hom) (projTensorSingle p x) =
        standardP0Gen.{u, v, w, t} M (p.comp q) x := by
    change ((standardP0In.{u, v, w, t} M i).app ((Paths.of Q).obj c)).hom
      (mapₗ k Q _ q (projTensorSingle p x)) = _
    rw [projTensorRep_mapₗ_single]
    exact (homVertex_apply _ _ (standardP0In.{u, v, w, t} M i) c _).symm
  have hr : (((standardP0In.{u, v, w, t} M i).app b ≫
      (standardP0.{u, v, w, t} M).map q).hom) (projTensorSingle p x) =
        mapₗ k Q (standardP0.{u, v, w, t} M) q (standardP0Gen.{u, v, w, t} M p x) := by
    change mapₗ k Q (standardP0.{u, v, w, t} M) q
      (((standardP0In.{u, v, w, t} M i).app ((Paths.of Q).obj b)).hom (projTensorSingle p x)) = _
    rw [← homVertex_apply]; rfl
  exact (hr.symm.trans hnat.symm).trans hl

/-- The standard augmentation `ε_M : P₀(M) ⟶ M` is an epimorphism in `QuiverRep k Q`. -/
instance instEpiStandardAugmentation : Epi (standardAugmentation.{u, v, w, t} M) := by
  rw [NatTrans.epi_iff_epi_app]; intro b; change Q at b; rw [ModuleCat.epi_iff_surjective]; intro y
  change vertexSpace k Q M b at y; refine ⟨standardP0Gen.{u, v, w, t} M Quiver.Path.nil y, ?_⟩
  have h := standardAugmentation_apply_gen.{u, v, w, t} M (Quiver.Path.nil : Quiver.Path b b) y
  rw [homVertex_apply, mapₗ_nil, LinearMap.id_apply] at h; exact h

/-- Constructive `EnoughProjectives` on `QuiverRep.{u, v, w, max u v w t} k Q` via `standardP0`. -/
theorem enoughProjectives_quiverRep :
    EnoughProjectives (QuiverRep.{u, v, w, max u v w t} k Q) where
  presentation M := ⟨{ p := standardP0.{u, v, w, t} M, f := standardAugmentation.{u, v, w, t} M }⟩

private noncomputable def standardP0Proj (i b : Q) :
    vertexSpace k Q (standardP0.{u, v, w, t} M) b →ₗ[k] (Quiver.Path i b →₀ vertexSpace k Q M i) :=
  homVertex (standardP0.{u, v, w, t} M) (p0Summand.{u, v, w, t} M i)
    (biproduct.π (p0Summand.{u, v, w, t} M) i) b

private theorem standardP0Proj_in_self (i b : Q)
    (z : vertexSpace k Q (p0Summand.{u, v, w, t} M i) b) :
    standardP0Proj.{u, v, w, t} M i b
      (homVertex _ (standardP0.{u, v, w, t} M) (standardP0In.{u, v, w, t} M i) b z) = z := by
  have h := congrArg (fun φ ↦ homVertex _ _ φ b z) (biproduct.ι_π_self (p0Summand.{u, v, w, t} M) i)
  rw [homVertex_comp, homVertex_id, LinearMap.comp_apply, LinearMap.id_apply] at h; exact h

private theorem standardP0Proj_in_of_ne {i j : Q} (h : i ≠ j) (b : Q)
    (z : vertexSpace k Q (p0Summand.{u, v, w, t} M i) b) :
    standardP0Proj.{u, v, w, t} M j b
      (homVertex _ (standardP0.{u, v, w, t} M) (standardP0In.{u, v, w, t} M i) b z) = 0 := by
  have h0 := congrArg (fun φ ↦ homVertex _ _ φ b z) (biproduct.ι_π_ne (p0Summand.{u, v, w, t} M) h)
  rw [homVertex_comp, homVertex_zero, LinearMap.comp_apply, LinearMap.zero_apply] at h0; exact h0

/-- Universal `k`-linear identification `(P₀(M) ⟶ N) ≃ₗ[k] HomVertex M N`. -/
@[expose] noncomputable def standardP0HomEquiv (N : QuiverRep.{u, v, w, max u v w t} k Q) :
    (standardP0.{u, v, w, t} M ⟶ N) ≃ₗ[k] HomVertex M N :=
  (homBiproductLinearEquiv k (fun i : Q ↦ projTensorRep k Q i (vertexSpace k Q M i)) N).trans
    (LinearEquiv.piCongrRight fun i ↦
      projTensorRepHomEquiv.{u, v, w, max u v w t} i (vertexSpace k Q M i) N)

/-- Forward evaluation of `standardP0HomEquiv M N` on a morphism `F : P₀(M) ⟶ N`. -/
@[simp] theorem standardP0HomEquiv_apply (N : QuiverRep.{u, v, w, max u v w t} k Q)
    (F : standardP0.{u, v, w, t} M ⟶ N) (i : Q) (x : vertexSpace k Q M i) :
    standardP0HomEquiv.{u, v, w, t} M N F i x = homVertex (standardP0.{u, v, w, t} M) N F i
      (standardP0Gen.{u, v, w, t} M Quiver.Path.nil x) := by
  let F' : ⨁ (p0Summand.{u, v, w, t} M) ⟶ N := F; change LinearEquiv.piCongrRight
    (fun j ↦ projTensorRepHomEquiv.{u, v, w, max u v w t} j (vertexSpace k Q M j) N)
    (homBiproductLinearEquiv k (p0Summand.{u, v, w, t} M) N F') i x = _
  rw [LinearEquiv.piCongrRight_apply, homBiproductLinearEquiv_apply, projTensorRepHomEquiv_apply,
    homVertex_comp, LinearMap.comp_apply]; rfl

/-- Inverse of `standardP0HomEquiv M N` assembles `projTensorRepHom` on each vertex summand. -/
@[simp] theorem standardP0HomEquiv_symm_apply (N : QuiverRep.{u, v, w, max u v w t} k Q)
    (f : HomVertex M N) : (standardP0HomEquiv.{u, v, w, t} M N).symm f =
      biproduct.desc fun i ↦ projTensorRepHom.{u, v, w, max u v w t} i N (f i) := by
  change (homBiproductLinearEquiv k (p0Summand.{u, v, w, t} M) N).symm
    ((LinearEquiv.piCongrRight fun j ↦
      projTensorRepHomEquiv.{u, v, w, max u v w t} j (vertexSpace k Q M j) N).symm f) = _
  rw [homBiproductLinearEquiv_symm_apply]; rfl
end StandardP0
section StandardComplex
variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q] [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
variable (M : QuiverRep.{u, v, w, max u v w t} k Q)
private noncomputable abbrev p1Summand (idx : ArrowIndex Q) :
    QuiverRep.{u, v, w, max u v w t} k Q :=
  projTensorRep k Q idx.tgt (vertexSpace k Q M idx.src)

/-- The degree-one term `P₁(M) = ⨁_{a : i ⟶ j} (P_j ⊗_k M_i)` of the standard resolution of `M`. -/
@[expose] noncomputable def standardP1 : QuiverRep.{u, v, w, max u v w t} k Q :=
  ⨁ (fun a : ArrowIndex Q ↦ projTensorRep k Q a.tgt (vertexSpace k Q M a.src))

/-- Definitional unfolding of `standardP1 M`. -/
theorem standardP1_def : standardP1.{u, v, w, t} M =
    ⨁ (fun a : ArrowIndex Q ↦ projTensorRep k Q a.tgt (vertexSpace k Q M a.src)) := rfl

/-- The degree-one term `P₁(M)` is projective in `QuiverRep k Q`. -/
instance instProjectiveStandardP1 : Projective (standardP1.{u, v, w, t} M) :=
  Projective.of_isColimit_cofan (biproduct.isColimit (p1Summand.{u, v, w, t} M))

/-- Canonical biproduct inclusion of `P_j ⊗_k M_i` indexed by `a : i ⟶ j` into `P₁(M)`. -/
@[expose] noncomputable def standardP1In {i j : Q} (a : i ⟶ j) :
    projTensorRep k Q j (vertexSpace k Q M i) ⟶ standardP1.{u, v, w, t} M :=
  biproduct.ι (fun idx : ArrowIndex Q ↦ projTensorRep k Q idx.tgt (vertexSpace k Q M idx.src))
    ⟨i, j, a⟩

/-- Vertexwise `k`-linear generator map placing `x : M_i` along `q : Path j b` in `P₁(M)_b`. -/
@[expose] noncomputable def standardP1Gen {i j b : Q} (a : i ⟶ j) (q : Quiver.Path j b) :
    vertexSpace k Q M i →ₗ[k] vertexSpace k Q (standardP1.{u, v, w, t} M) b :=
  (homVertex _ (standardP1.{u, v, w, t} M) (standardP1In.{u, v, w, t} M a) b).comp
    (projTensorSingle q)

/-- Component `d_{M, a} : P_j ⊗_k M_i ⟶ P₀(M)` along `a : i ⟶ j`. -/
@[expose] noncomputable def standardDifferentialArrow {i j : Q} (a : i ⟶ j) :
    projTensorRep k Q j (vertexSpace k Q M i) ⟶ standardP0.{u, v, w, t} M :=
  projTensorRepHom.{u, v, w, max u v w t} j (standardP0.{u, v, w, t} M)
    ((standardP0Gen.{u, v, w, t} M Quiver.Path.nil).comp (mapₗ k Q M a.toPath) -
      standardP0Gen.{u, v, w, t} M a.toPath)

/-- The *standard differential* `d_M : P₁(M) ⟶ P₀(M)` assembled across all arrows of `Q`. -/
@[expose] noncomputable def standardDifferential :
    standardP1.{u, v, w, t} M ⟶ standardP0.{u, v, w, t} M :=
  biproduct.desc fun a : ArrowIndex Q ↦ standardDifferentialArrow.{u, v, w, t} M a.hom

/-- Definitional unfolding of `standardDifferential M`. -/
theorem standardDifferential_def : standardDifferential.{u, v, w, t} M =
    biproduct.desc fun a : ArrowIndex Q ↦ standardDifferentialArrow.{u, v, w, t} M a.hom := rfl

/-- Action of `standardDifferential M` on a generator `standardP1Gen M a q x`. -/
@[simp] theorem standardDifferential_apply_gen {i j b : Q} (a : i ⟶ j) (q : Quiver.Path j b)
    (x : vertexSpace k Q M i) :
    homVertex (standardP1.{u, v, w, t} M) (standardP0.{u, v, w, t} M)
        (standardDifferential.{u, v, w, t} M) b (standardP1Gen.{u, v, w, t} M a q x) =
      standardP0Gen.{u, v, w, t} M q (mapₗ k Q M a.toPath x) -
        standardP0Gen.{u, v, w, t} M (a.toPath.comp q) x := by
  have hv := congrArg (fun φ ↦ homVertex _ (standardP0.{u, v, w, t} M) φ b (projTensorSingle q x))
    (biproduct.ι_desc (fun idx : ArrowIndex Q ↦
      standardDifferentialArrow.{u, v, w, t} M idx.hom) ⟨i, j, a⟩)
  rw [homVertex_comp] at hv; change homVertex _ _ (standardDifferential.{u, v, w, t} M) b
      (standardP1Gen.{u, v, w, t} M a q x) =
    homVertex _ _ (standardDifferentialArrow.{u, v, w, t} M a) b (projTensorSingle q x) at hv
  rw [hv, standardDifferentialArrow, projTensorRepHom_homVertex_single, LinearMap.sub_apply,
    LinearMap.comp_apply, map_sub, standardP0Gen_mapₗ, standardP0Gen_mapₗ, Quiver.Path.nil_comp]

/-- The composite `d_M ≫ ε_M : P₁(M) ⟶ M` vanishes identically. -/
@[reassoc (attr := simp)] theorem standardDifferential_comp_standardAugmentation :
    standardDifferential.{u, v, w, t} M ≫ standardAugmentation.{u, v, w, t} M = 0 := by
  refine biproduct.hom_ext' _ _ fun ⟨i, j, a⟩ ↦ ?_
  have hdesc : biproduct.ι (p1Summand.{u, v, w, t} M) ⟨i, j, a⟩ ≫
      (standardDifferential.{u, v, w, t} M :
        ⨁ (p1Summand.{u, v, w, t} M) ⟶ standardP0.{u, v, w, t} M) =
      standardDifferentialArrow.{u, v, w, t} M a := biproduct.ι_desc (fun idx : ArrowIndex Q ↦
      standardDifferentialArrow.{u, v, w, t} M idx.hom) ⟨i, j, a⟩
  have hcomp : biproduct.ι (p1Summand.{u, v, w, t} M) ⟨i, j, a⟩ ≫
      ((standardDifferential.{u, v, w, t} M ≫ standardAugmentation.{u, v, w, t} M) :
        ⨁ (p1Summand.{u, v, w, t} M) ⟶ M) =
      standardDifferentialArrow.{u, v, w, t} M a ≫ standardAugmentation.{u, v, w, t} M := by
    change (biproduct.ι (p1Summand.{u, v, w, t} M) ⟨i, j, a⟩ ≫
      (standardDifferential.{u, v, w, t} M : _ ⟶ _)) ≫ standardAugmentation.{u, v, w, t} M = _
    rw [hdesc]
  refine hcomp.trans (.trans ?_ (comp_zero (f := biproduct.ι (p1Summand.{u, v, w, t} M) _)).symm)
  refine (projTensorRepHomEquiv.{u, v, w, max u v w t} j (vertexSpace k Q M i) M).injective ?_
  ext x; rw [projTensorRepHomEquiv_comp, map_zero, LinearMap.zero_apply, LinearMap.comp_apply,
    projTensorRepHomEquiv_apply, standardDifferentialArrow, projTensorRepHom_homVertex_single,
    mapₗ_nil, LinearMap.id_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
    standardAugmentation_apply_gen, standardAugmentation_apply_gen, mapₗ_nil, LinearMap.id_apply,
    sub_self]

/-- Crawley-Boevey's *standard short complex* `0 ⟶ P₁(M) ⟶ P₀(M) ⟶ M ⟶ 0` in `QuiverRep k Q`. -/
@[expose] noncomputable def standardResolutionComplex :
    ShortComplex (QuiverRep.{u, v, w, max u v w t} k Q) :=
  ShortComplex.mk (standardDifferential.{u, v, w, t} M) (standardAugmentation.{u, v, w, t} M)
    (standardDifferential_comp_standardAugmentation.{u, v, w, t} M)

/-- First object of `standardResolutionComplex M` is `standardP1 M`. -/
@[simp] theorem standardResolutionComplex_X₁ :
    (standardResolutionComplex.{u, v, w, t} M).X₁ = standardP1.{u, v, w, t} M := rfl

/-- Second object of `standardResolutionComplex M` is `standardP0 M`. -/
@[simp] theorem standardResolutionComplex_X₂ :
    (standardResolutionComplex.{u, v, w, t} M).X₂ = standardP0.{u, v, w, t} M := rfl

/-- Third object of `standardResolutionComplex M` is `M`. -/
@[simp] theorem standardResolutionComplex_X₃ :
    (standardResolutionComplex.{u, v, w, t} M).X₃ = M := rfl

/-- First morphism of `standardResolutionComplex M` is `standardDifferential M`. -/
@[simp] theorem standardResolutionComplex_f :
    (standardResolutionComplex.{u, v, w, t} M).f = standardDifferential.{u, v, w, t} M := rfl

/-- Second morphism of `standardResolutionComplex M` is `standardAugmentation M`. -/
@[simp] theorem standardResolutionComplex_g :
    (standardResolutionComplex.{u, v, w, t} M).g = standardAugmentation.{u, v, w, t} M := rfl

private noncomputable def homotopyStep (b : Q) {i : Q}
    (rec : ∀ {j : Q}, Quiver.Path j b →
      (vertexSpace k Q M j →ₗ[k] vertexSpace k Q (standardP1.{u, v, w, t} M) b)) :
    (PLift (i = b) ⊕ Σ j : Q, (i ⟶ j) × Quiver.Path j b) →
      (vertexSpace k Q M i →ₗ[k] vertexSpace k Q (standardP1.{u, v, w, t} M) b)
  | Sum.inl _ => 0
  | Sum.inr ⟨_, a, q⟩ => standardP1Gen.{u, v, w, t} M a q + (rec q).comp (mapₗ k Q M a.toPath)

private noncomputable def homotopyAux (b : Q) : ℕ → ∀ {i : Q}, Quiver.Path i b →
    (vertexSpace k Q M i →ₗ[k] vertexSpace k Q (standardP1.{u, v, w, t} M) b)
  | 0, _, _ => 0
  | n + 1, i, p => homotopyStep.{u, v, w, t} M b (homotopyAux b n) (pathFirstArrowEquiv i b p)

private theorem homotopyAux_stabilizes (b : Q) :
    ∀ {n m : ℕ} {i : Q} (p : Quiver.Path i b), p.length ≤ n → p.length ≤ m →
      homotopyAux.{u, v, w, t} M b n p = homotopyAux.{u, v, w, t} M b m p
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, _, p, hn, _ => by
    have h0 := Nat.eq_zero_of_le_zero hn; obtain rfl := Quiver.Path.eq_of_length_zero p h0
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p h0; simp [homotopyAux, homotopyStep]
  | _ + 1, 0, _, p, _, hm => by
    have h0 := Nat.eq_zero_of_le_zero hm; obtain rfl := Quiver.Path.eq_of_length_zero p h0
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p h0; simp [homotopyAux, homotopyStep]
  | n + 1, m + 1, i, p, hn, hm => by
    simp only [homotopyAux]
    have hp : p = (pathFirstArrowEquiv i b).symm (pathFirstArrowEquiv i b p) := by simp
    rcases hsplit : pathFirstArrowEquiv i b p with ⟨⟨⟩⟩ | ⟨j, a, q⟩
    · rfl
    · rw [hsplit, pathFirstArrowEquiv_symm_inr] at hp
      have hlen : p.length = q.length + 1 := by
        rw [hp, Quiver.Path.length_comp, Quiver.Path.length_toPath]; omega
      simp only [homotopyStep]
      rw [homotopyAux_stabilizes b (n := n) (m := m) q (by omega) (by omega)]

private noncomputable def homotopyGen (b : Q) {i : Q} (p : Quiver.Path i b) :
    vertexSpace k Q M i →ₗ[k] vertexSpace k Q (standardP1.{u, v, w, t} M) b :=
  homotopyAux.{u, v, w, t} M b p.length p

private theorem homotopyGen_comp (b : Q) {i j : Q} (a : i ⟶ j) (q : Quiver.Path j b) :
    homotopyGen.{u, v, w, t} M b (a.toPath.comp q) = standardP1Gen.{u, v, w, t} M a q +
      (homotopyGen.{u, v, w, t} M b q).comp (mapₗ k Q M a.toPath) := by
  have hlen : (a.toPath.comp q).length = q.length + 1 := by
    rw [Quiver.Path.length_comp, Quiver.Path.length_toPath]; omega
  rw [homotopyGen, homotopyAux_stabilizes.{u, v, w, t} M b (n := (a.toPath.comp q).length)
    (m := q.length + 1) (a.toPath.comp q) (le_refl _) (le_of_eq hlen),
    homotopyAux, pathFirstArrowEquiv_toPath_comp, homotopyStep, homotopyGen]

/-- Explicit vertexwise `k`-linear contracting homotopy `h_b : P₀(M)_b →ₗ[k] P₁(M)_b`. -/
noncomputable def standardHomotopy (b : Q) :
    vertexSpace k Q (standardP0.{u, v, w, t} M) b →ₗ[k]
      vertexSpace k Q (standardP1.{u, v, w, t} M) b :=
  let _ := Fintype.ofFinite Q
  ∑ i : Q, (Finsupp.lsum k fun p : Quiver.Path i b ↦ homotopyGen.{u, v, w, t} M b p).comp
    (standardP0Proj.{u, v, w, t} M i b)

private theorem standardHomotopy_apply_gen (b : Q) {i : Q} (p : Quiver.Path i b)
    (x : vertexSpace k Q M i) :
    standardHomotopy.{u, v, w, t} M b (standardP0Gen.{u, v, w, t} M p x) =
      homotopyGen.{u, v, w, t} M b p x := by
  classical
  let _ := Fintype.ofFinite Q; rw [standardHomotopy, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [LinearMap.comp_apply, standardP0Gen, LinearMap.comp_apply, standardP0Proj_in_self]
    exact Finsupp.lsum_single _ _ _ _
  · intro j _ hji; rw [LinearMap.comp_apply, standardP0Gen, LinearMap.comp_apply,
      standardP0Proj_in_of_ne.{u, v, w, t} M hji.symm, map_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- `standardHomotopy M b` vanishes on trivial-path generators `standardP0Gen M Path.nil y`. -/
@[simp] theorem standardHomotopy_apply_gen_nil (b : Q) (y : vertexSpace k Q M b) :
    standardHomotopy.{u, v, w, t} M b (standardP0Gen.{u, v, w, t} M Quiver.Path.nil y) = 0 := by
  rw [standardHomotopy_apply_gen]; rfl

/-- Recursive evaluation of `standardHomotopy M b` on a non-empty path `a.toPath.comp q`. -/
@[simp] theorem standardHomotopy_apply_gen_comp (b : Q) {i j : Q} (a : i ⟶ j) (q : Quiver.Path j b)
    (x : vertexSpace k Q M i) :
    standardHomotopy.{u, v, w, t} M b (standardP0Gen.{u, v, w, t} M (a.toPath.comp q) x) =
      standardP1Gen.{u, v, w, t} M a q x + standardHomotopy.{u, v, w, t} M b
        (standardP0Gen.{u, v, w, t} M q (mapₗ k Q M a.toPath x)) := by
  rw [standardHomotopy_apply_gen, standardHomotopy_apply_gen, homotopyGen_comp,
    LinearMap.add_apply, LinearMap.comp_apply]

/-- Left contracting-homotopy identity `h_b ∘ d_{M, b} = -id_{P₁(M)_b}` at every vertex `b : Q`. -/
theorem standardHomotopy_comp_standardDifferential (b : Q)
    (w : vertexSpace k Q (standardP1.{u, v, w, t} M) b) :
    standardHomotopy.{u, v, w, t} M b
      (homVertex _ _ (standardDifferential.{u, v, w, t} M) b w) = -w := by
  let lhs : vertexSpace k Q (⨁ (p1Summand.{u, v, w, t} M)) b →ₗ[k]
      vertexSpace k Q (standardP1.{u, v, w, t} M) b :=
    (standardHomotopy.{u, v, w, t} M b).comp (homVertex _ _ (standardDifferential.{u, v, w, t} M) b)
  have hmap : lhs = -LinearMap.id := biproduct_homVertex_ext fun ⟨i, j, a⟩ ↦
    Finsupp.lhom_ext' fun q ↦ LinearMap.ext fun x ↦ by
      change standardHomotopy.{u, v, w, t} M b
        (homVertex _ _ (standardDifferential.{u, v, w, t} M) b
          (standardP1Gen.{u, v, w, t} M a q x)) = -standardP1Gen.{u, v, w, t} M a q x
      rw [standardDifferential_apply_gen, map_sub, standardHomotopy_apply_gen_comp]; abel
  exact LinearMap.congr_fun hmap w

/-- Middle contracting-homotopy identity `d_{M, b} ∘ h_b = σ_b ∘ ε_{M, b} - id_{P₀(M)_b}` at `b`. -/
theorem standardDifferential_comp_standardHomotopy (b : Q)
    (z : vertexSpace k Q (standardP0.{u, v, w, t} M) b) :
    homVertex _ _ (standardDifferential.{u, v, w, t} M) b (standardHomotopy.{u, v, w, t} M b z) =
      standardP0Gen.{u, v, w, t} M Quiver.Path.nil
        (homVertex _ _ (standardAugmentation.{u, v, w, t} M) b z) - z := by
  have hgen : ∀ (n : ℕ) {i : Q} (p : Quiver.Path i b), p.length = n → ∀ x : vertexSpace k Q M i,
      homVertex _ _ (standardDifferential.{u, v, w, t} M) b (homotopyGen.{u, v, w, t} M b p x) =
        standardP0Gen.{u, v, w, t} M Quiver.Path.nil (mapₗ k Q M p x) -
          standardP0Gen.{u, v, w, t} M p x := by
    intro n; induction n with
    | zero =>
      intro i p hp x; obtain rfl := Quiver.Path.eq_of_length_zero p hp
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p hp
      change homVertex _ _ (standardDifferential.{u, v, w, t} M) i 0 = _
      rw [map_zero, mapₗ_nil, LinearMap.id_apply, sub_self]
    | succ n ih =>
      intro i p hp x
      obtain ⟨j, a, q, rfl, -⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp p).mp (by omega)
      have hq : q.length = n := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_toPath] at hp; omega
      rw [homotopyGen_comp, LinearMap.add_apply, LinearMap.comp_apply, map_add,
        standardDifferential_apply_gen, ih q hq (mapₗ k Q M a.toPath x), mapₗ_comp,
        LinearMap.comp_apply]; abel
  let lhs : vertexSpace k Q (⨁ (p0Summand.{u, v, w, t} M)) b →ₗ[k]
      vertexSpace k Q (standardP0.{u, v, w, t} M) b :=
    (homVertex _ _ (standardDifferential.{u, v, w, t} M) b).comp (standardHomotopy.{u, v, w, t} M b)
  let rhs : vertexSpace k Q (⨁ (p0Summand.{u, v, w, t} M)) b →ₗ[k]
      vertexSpace k Q (standardP0.{u, v, w, t} M) b :=
    (standardP0Gen.{u, v, w, t} M Quiver.Path.nil).comp
      (homVertex _ _ (standardAugmentation.{u, v, w, t} M) b) - LinearMap.id
  have hmap : lhs = rhs := biproduct_homVertex_ext fun i ↦
    Finsupp.lhom_ext' fun p ↦ LinearMap.ext fun x ↦ by
      change homVertex _ _ (standardDifferential.{u, v, w, t} M) b
          (standardHomotopy.{u, v, w, t} M b (standardP0Gen.{u, v, w, t} M p x)) =
        standardP0Gen.{u, v, w, t} M Quiver.Path.nil (homVertex _ _
          (standardAugmentation.{u, v, w, t} M) b (standardP0Gen.{u, v, w, t} M p x)) -
          standardP0Gen.{u, v, w, t} M p x
      rw [standardHomotopy_apply_gen, standardAugmentation_apply_gen]; exact hgen p.length p rfl x
  exact LinearMap.congr_fun hmap z

/-- The standard differential `d_M : P₁(M) ⟶ P₀(M)` is a monomorphism in `QuiverRep k Q`. -/
instance instMonoStandardDifferential : Mono (standardDifferential.{u, v, w, t} M) := by
  rw [NatTrans.mono_iff_mono_app]; intro b; change Q at b; rw [ModuleCat.mono_iff_injective]
  intro w₁ w₂ hw; have h1 := standardHomotopy_comp_standardDifferential.{u, v, w, t} M b w₁
  have h2 := standardHomotopy_comp_standardDifferential.{u, v, w, t} M b w₂
  have heq : homVertex _ _ (standardDifferential.{u, v, w, t} M) b w₁ =
      homVertex _ _ (standardDifferential.{u, v, w, t} M) b w₂ :=
    (homVertex_apply _ _ _ b w₁).trans (hw.trans (homVertex_apply _ _ _ b w₂).symm)
  rw [heq, h2] at h1; exact neg_injective h1.symm

/-- Unconditional exactness of `0 ⟶ P₁(M) ⟶ P₀(M) ⟶ M ⟶ 0` over any finite quiver `Q`. -/
theorem standardResolutionComplex_shortExact :
    (standardResolutionComplex.{u, v, w, t} M).ShortExact where
  mono_f := instMonoStandardDifferential.{u, v, w, t} M
  epi_g := instEpiStandardAugmentation.{u, v, w, t} M
  exact := by
    rw [ShortComplex.exact_iff_isZero_homology]; refine Functor.isZero _ fun b ↦ IsZero.of_iso ?_
      (ShortComplex.mapHomologyIso _ ((evaluation _ _).obj b)).symm
    rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.moduleCat_exact_iff]; intro z hz
    change Q at b; change vertexSpace k Q (standardP0.{u, v, w, t} M) b at z
    have hz' : homVertex _ _ (standardAugmentation.{u, v, w, t} M) b z = 0 :=
      (homVertex_apply _ _ (standardAugmentation.{u, v, w, t} M) b z).trans hz
    refine ⟨-standardHomotopy.{u, v, w, t} M b z,
      (homVertex_apply _ _ (standardDifferential.{u, v, w, t} M) b _).symm.trans ?_⟩
    rw [map_neg, standardDifferential_comp_standardHomotopy, hz', map_zero, zero_sub, neg_neg]
end StandardComplex
section Hereditary
variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]
/-- Over a finite-vertex quiver, `QuiverRep.{u, v, w, t} k Q` is locally `t`-small. -/
instance instLocallySmall [Finite Q] : LocallySmall.{t} (QuiverRep.{u, v, w, t} k Q) where
  hom_small _ _ := small_of_injective (quiverRepEquivalence.{u, v, w, t} k Q).functor.map_injective

/-- Over a finite-vertex quiver with `t`-small `pathAlgebra k Q`, `QuiverRep k Q` has enough
projectives. -/
instance instEnoughProjectives [Finite Q] [Small.{t} (pathAlgebra k Q)] :
    EnoughProjectives (QuiverRep.{u, v, w, t} k Q) :=
  ⟨fun M ↦ ⟨(quiverRepEquivalence.{u, v, w, t} k Q
    ).projectivePresentationOfMapProjectivePresentation M (Classical.arbitrary _)⟩⟩

/-- Over a finite-vertex quiver with `t`-small `pathAlgebra k Q`, `QuiverRep k Q` has `t`-small
`Ext` groups. -/
instance instHasExt [Finite Q] [Small.{t} (pathAlgebra k Q)] :
    HasExt.{t} (QuiverRep.{u, v, w, t} k Q) :=
  hasExt_of_enoughProjectives.{t} (QuiverRep.{u, v, w, t} k Q)

/-- Over any finite quiver `Q`, every `M : QuiverRep k Q` has `HasProjectiveDimensionLT M 2`. -/
instance hasProjectiveDimensionLT_two [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (M : QuiverRep.{u, v, w, max u v w t} k Q) : HasProjectiveDimensionLT M 2 :=
  have _ : Projective (standardResolutionComplex.{u, v, w, t} M).X₁ :=
    instProjectiveStandardP1.{u, v, w, t} M
  have _ : Projective (standardResolutionComplex.{u, v, w, t} M).X₂ :=
    instProjectiveStandardP0.{u, v, w, t} M
  (standardResolutionComplex_shortExact.{u, v, w, t} M).hasProjectiveDimensionLT_X₃ (n := 1)
    (hasProjectiveDimensionLT_of_ge _ 1 1 (le_refl 1))
    (hasProjectiveDimensionLT_of_ge _ 1 2 (by omega))

private theorem hasProjectiveDimensionLT_two_moduleCat_max [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (X : ModuleCat.{max u v w t} (pathAlgebra k Q)) : HasProjectiveDimensionLT X 2 := by
  let E := quiverRepEquivalence.{u, v, w, max u v w t} k Q; let M := E.inverse.obj X
  let S := (standardResolutionComplex.{u, v, w, t} M).map E.functor
  have _ : Projective S.X₁ :=
    E.functor.projective_obj_of_projective (instProjectiveStandardP1.{u, v, w, t} M)
  have _ : Projective S.X₂ :=
    E.functor.projective_obj_of_projective (instProjectiveStandardP0.{u, v, w, t} M)
  have hS := (standardResolutionComplex_shortExact.{u, v, w, t} M).map_of_exact E.functor
  exact @hasProjectiveDimensionLT_of_iso _ _ _ S.X₃ X (E.counitIso.app X) 2
    (hS.hasProjectiveDimensionLT_X₃ (n := 1) (hasProjectiveDimensionLT_of_ge _ 1 1 (le_refl 1))
      (hasProjectiveDimensionLT_of_ge _ 1 2 (by omega)))

/-- Over any finite quiver `Q` with `t`-small `pathAlgebra k Q`, every
`X : ModuleCat.{t} (pathAlgebra k Q)` satisfies `HasProjectiveDimensionLT X 2`. -/
instance hasProjectiveDimensionLT_two_moduleCat [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] (X : ModuleCat.{t} (pathAlgebra k Q)) :
    HasProjectiveDimensionLT X 2 := by
  let F := ModuleCat.uliftFunctor.{max u v w, t} (pathAlgebra k Q)
  have _ : HasProjectiveDimensionLT (F.obj X) 2 :=
    hasProjectiveDimensionLT_two_moduleCat_max.{u, v, w, t} _
  rw [hasProjectiveDimensionLT_iff]; intro n hn Y e
  apply (F.mapExt_bijective_of_preservesProjectiveObjects X Y n).injective
  rw [map_zero]; exact (F.mapExtAddHom X Y n e).eq_zero_of_hasProjectiveDimensionLT 2 hn

/-- Over any finite quiver `Q` with `t`-small `pathAlgebra k Q`, every `M : QuiverRep.{u, v, w, t}
k Q` satisfies `HasProjectiveDimensionLT M 2`. -/
instance hasProjectiveDimensionLT_two_of_small [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] (M : QuiverRep.{u, v, w, t} k Q) :
    HasProjectiveDimensionLT M 2 := by
  let E := quiverRepEquivalence.{u, v, w, t} k Q; let G := quiverRepFunctor.{u, v, w, t} k Q
  rw [hasProjectiveDimensionLT_iff]; intro n hn N e
  let isoM : G.obj (E.functor.obj M) ≅ M := eqToIso (congrArg (fun F ↦ F.obj (E.functor.obj M))
    (quiverRepEquivalence_inverse.{u, v, w, t} k Q).symm) ≪≫ E.unitIso.symm.app M
  let isoN : G.obj (E.functor.obj N) ≅ N := eqToIso (congrArg (fun F ↦ F.obj (E.functor.obj N))
    (quiverRepEquivalence_inverse.{u, v, w, t} k Q).symm) ≪≫ E.unitIso.symm.app N
  let eIso := (((linearExtFunctor k (QuiverRep.{u, v, w, t} k Q) n).flip.obj N).mapIso
    isoM.op).toLinearEquiv.trans
    ((linearExtFunctorObj k (G.obj (E.functor.obj M)) n).mapIso isoN).toLinearEquiv.symm
  apply eIso.injective; rw [map_zero]
  obtain ⟨e₀, he₀⟩ := (G.mapExt_bijective_of_preservesProjectiveObjects (E.functor.obj M)
    (E.functor.obj N) n).surjective (eIso e)
  rw [← he₀, e₀.eq_zero_of_hasProjectiveDimensionLT 2 hn, map_zero]

/-- Over any finite quiver `Q` with `t`-small `pathAlgebra k Q`, every representation
`M : QuiverRep.{u, v, w, t} k Q` has `projectiveDimension M ≤ 1`. -/
theorem projectiveDimension_le_one [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] (M : QuiverRep.{u, v, w, t} k Q) :
    projectiveDimension M ≤ 1 :=
  (projectiveDimension_le_iff M 1).mpr (hasProjectiveDimensionLT_two_of_small M)

/-- Over any finite quiver `Q` with `t`-small `pathAlgebra k Q`, every module
`X : ModuleCat.{t} (pathAlgebra k Q)` has `projectiveDimension X ≤ 1`. -/
theorem projectiveDimension_moduleCat_le_one [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] (X : ModuleCat.{t} (pathAlgebra k Q)) :
    projectiveDimension X ≤ 1 :=
  (projectiveDimension_le_iff X 1).mpr (hasProjectiveDimensionLT_two_moduleCat X)

/-- Over any finite quiver `Q` with `t`-small `pathAlgebra k Q`, higher `Ext` groups
`Ext^(m + 2)(M, N)` in `QuiverRep k Q` are subsingletons. -/
theorem subsingleton_ext_add_two [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] (M N : QuiverRep.{u, v, w, t} k Q) (m : ℕ) :
    Subsingleton (Ext M N (m + 2)) := HasProjectiveDimensionLT.subsingleton M 2 (m + 2) (by omega) N

/-- Over any finite quiver `Q` with `t`-small `pathAlgebra k Q`, every element of
`Ext^(m + 2)(M, N)` in `QuiverRep k Q` is zero. -/
theorem ext_add_two_eq_zero [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] {M N : QuiverRep.{u, v, w, t} k Q} {m : ℕ}
    (e : Ext M N (m + 2)) : e = 0 := e.eq_zero_of_hasProjectiveDimensionLT 2 (by omega)
end Hereditary
section ExtOneAndRingelEuler
variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]
/-- Curried `k`-linear equivalence between families indexed by `ArrowIndex Q` and `HomArrow M N`. -/
@[expose] noncomputable def arrowIndexPiEquiv (M N : QuiverRep.{u, v, w, t} k Q) :
    (∀ idx : ArrowIndex Q, vertexSpace k Q M idx.src →ₗ[k] vertexSpace k Q N idx.tgt) ≃ₗ[k]
      HomArrow M N :=
  { toFun := fun g i j a ↦ g ⟨i, j, a⟩, invFun := fun g idx ↦ g idx.src idx.tgt idx.hom
    left_inv := fun _ ↦ by funext ⟨_, _, _⟩; rfl, right_inv := fun _ ↦ by funext _ _ _; rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Forward evaluation of `arrowIndexPiEquiv M N`. -/
@[simp, grind =] theorem arrowIndexPiEquiv_apply (M N : QuiverRep.{u, v, w, t} k Q)
    (g : ∀ idx : ArrowIndex Q, vertexSpace k Q M idx.src →ₗ[k] vertexSpace k Q N idx.tgt)
    {i j : Q} (a : i ⟶ j) : arrowIndexPiEquiv M N g i j a = g ⟨i, j, a⟩ := rfl

/-- Inverse evaluation of `arrowIndexPiEquiv M N`. -/
@[simp, grind =] theorem arrowIndexPiEquiv_symm_apply (M N : QuiverRep.{u, v, w, t} k Q)
    (g : HomArrow M N) (idx : ArrowIndex Q) :
    (arrowIndexPiEquiv M N).symm g idx = g idx.src idx.tgt idx.hom := rfl
section StandardAdjunction
variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] (M N : QuiverRep.{u, v, w, max u v w t} k Q)
/-- Universal `k`-linear identification `(P₁(M) ⟶ N) ≃ₗ[k] HomArrow M N`. -/
@[expose] noncomputable def standardP1HomEquiv :
    (standardP1.{u, v, w, t} M ⟶ N) ≃ₗ[k] HomArrow M N :=
  ((homBiproductLinearEquiv k
      (fun idx : ArrowIndex Q ↦ projTensorRep k Q idx.tgt (vertexSpace k Q M idx.src)) N).trans
    (LinearEquiv.piCongrRight fun idx ↦
      projTensorRepHomEquiv.{u, v, w, max u v w t} idx.tgt (vertexSpace k Q M idx.src) N)).trans
    (arrowIndexPiEquiv M N)

/-- Forward evaluation of `standardP1HomEquiv M N` on a morphism `G : P₁(M) ⟶ N`. -/
@[simp] theorem standardP1HomEquiv_apply (G : standardP1.{u, v, w, t} M ⟶ N) {i j : Q} (a : i ⟶ j)
    (x : vertexSpace k Q M i) :
    standardP1HomEquiv.{u, v, w, t} M N G i j a x = homVertex (standardP1.{u, v, w, t} M) N G j
      (standardP1Gen.{u, v, w, t} M a Quiver.Path.nil x) := by
  let G' : ⨁ (p1Summand.{u, v, w, t} M) ⟶ N := G; change LinearEquiv.piCongrRight
    (fun idx : ArrowIndex Q ↦
      projTensorRepHomEquiv.{u, v, w, max u v w t} idx.tgt (vertexSpace k Q M idx.src) N)
    (homBiproductLinearEquiv k (p1Summand.{u, v, w, t} M) N G') ⟨i, j, a⟩ x = _
  rw [LinearEquiv.piCongrRight_apply, homBiproductLinearEquiv_apply, projTensorRepHomEquiv_apply,
    homVertex_comp, LinearMap.comp_apply]; rfl

/-- Inverse of `standardP1HomEquiv M N` assembles `projTensorRepHom` on each arrow summand. -/
@[simp] theorem standardP1HomEquiv_symm_apply (g : HomArrow M N) :
    (standardP1HomEquiv.{u, v, w, t} M N).symm g = biproduct.desc fun idx : ArrowIndex Q ↦
      projTensorRepHom.{u, v, w, max u v w t} idx.tgt N (g idx.src idx.tgt idx.hom) := by
  change (homBiproductLinearEquiv k (p1Summand.{u, v, w, t} M) N).symm
    ((LinearEquiv.piCongrRight fun idx : ArrowIndex Q ↦
      projTensorRepHomEquiv.{u, v, w, max u v w t} idx.tgt (vertexSpace k Q M idx.src) N).symm
      ((arrowIndexPiEquiv M N).symm g)) = _; rw [homBiproductLinearEquiv_symm_apply]; rfl

/-- Precomposition with `standardDifferential M` corresponds to `-homDifferential M N`. -/
theorem standardP1HomEquiv_precomp_standardDifferential (F : standardP0.{u, v, w, t} M ⟶ N) :
    standardP1HomEquiv.{u, v, w, t} M N (standardDifferential.{u, v, w, t} M ≫ F) =
      -homDifferential M N (standardP0HomEquiv.{u, v, w, t} M N F) := by
  funext i j a; ext x; rw [standardP1HomEquiv_apply, homVertex_comp, LinearMap.comp_apply,
    standardDifferential_apply_gen, Quiver.Path.comp_nil, map_sub]
  have ha : standardP0Gen.{u, v, w, t} M a.toPath x = mapₗ k Q (standardP0.{u, v, w, t} M) a.toPath
      (standardP0Gen.{u, v, w, t} M Quiver.Path.nil x) := by
    rw [standardP0Gen_mapₗ, Quiver.Path.nil_comp]
  rw [ha, homVertex_naturality]
  simp only [Pi.neg_apply, homDifferential_apply, LinearMap.neg_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, standardP0HomEquiv_apply]; abel

/-- The `k`-linear precomposition operator `F ↦ d_M ≫ F` from `P₀(M) ⟶ N` to `P₁(M) ⟶ N`. -/
@[expose] noncomputable def standardDifferentialPrecomp :
    (standardP0.{u, v, w, t} M ⟶ N) →ₗ[k] (standardP1.{u, v, w, t} M ⟶ N) :=
  CategoryTheory.Linear.leftComp k N (standardDifferential.{u, v, w, t} M)

/-- Evaluation of `standardDifferentialPrecomp M N` sends `F` to `d_M ≫ F`. -/
@[simp] theorem standardDifferentialPrecomp_apply (F : standardP0.{u, v, w, t} M ⟶ N) :
    standardDifferentialPrecomp.{u, v, w, t} M N F = standardDifferential.{u, v, w, t} M ≫ F := rfl

/-- `standardP0HomEquiv` identifies `ker (d_M ≫ ·)` with `ker (homDifferential M N)`. -/
theorem ker_precomp_standardDifferential_eq :
    (LinearMap.ker (standardDifferentialPrecomp.{u, v, w, t} M N)).map
      (standardP0HomEquiv.{u, v, w, t} M N).toLinearMap = LinearMap.ker (homDifferential M N) := by
  ext f; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe,
    standardDifferentialPrecomp_apply]
  refine ⟨?_, fun hf ↦ ⟨(standardP0HomEquiv.{u, v, w, t} M N).symm f, ?_,
    LinearEquiv.apply_symm_apply _ f⟩⟩
  · rintro ⟨F, hF, rfl⟩
    have h0 := standardP1HomEquiv_precomp_standardDifferential.{u, v, w, t} M N F
    rw [hF, map_zero] at h0; exact neg_eq_zero.mp h0.symm
  · apply (standardP1HomEquiv.{u, v, w, t} M N).injective
    rw [map_zero, standardP1HomEquiv_precomp_standardDifferential, LinearEquiv.apply_symm_apply,
      hf, neg_zero]

/-- `standardP1HomEquiv` identifies `range (d_M ≫ ·)` with `range (homDifferential M N)`. -/
theorem range_precomp_standardDifferential_eq :
    (LinearMap.range (standardDifferentialPrecomp.{u, v, w, t} M N)).map
      (standardP1HomEquiv.{u, v, w, t} M N).toLinearMap =
        LinearMap.range (homDifferential M N) := by
  ext g; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe,
    standardDifferentialPrecomp_apply]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨F, rfl⟩, rfl⟩; exact ⟨-standardP0HomEquiv.{u, v, w, t} M N F,
      by rw [map_neg, ← standardP1HomEquiv_precomp_standardDifferential]⟩
  · rintro ⟨f, rfl⟩; refine ⟨standardDifferential.{u, v, w, t} M ≫
      (standardP0HomEquiv.{u, v, w, t} M N).symm (-f), ⟨_, rfl⟩, ?_⟩
    rw [standardP1HomEquiv_precomp_standardDifferential, LinearEquiv.apply_symm_apply, map_neg,
      neg_neg]
end StandardAdjunction
private noncomputable def extOneEquivOfShortExact [Finite Q] [Small.{t} (pathAlgebra k Q)]
    {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)} (hS : S.ShortExact) [Projective S.X₂]
    (N : QuiverRep.{u, v, w, t} k Q) {V₀ V₁ : Type*} [AddCommGroup V₀] [Module k V₀]
    [AddCommGroup V₁] [Module k V₁] (e₀ : (S.X₂ ⟶ N) ≃ₗ[k] V₀) (e₁ : (S.X₁ ⟶ N) ≃ₗ[k] V₁)
    (d : V₀ →ₗ[k] V₁) (hd : ∀ F : S.X₂ ⟶ N, e₁ (S.f ≫ F) = -d (e₀ F)) :
    Ext S.X₃ N 1 ≃ₗ[k] (V₁ ⧸ LinearMap.range d) := by
  let conn : V₁ →ₗ[k] Ext S.X₃ N 1 := (Ext.precompOfLinear hS.extClass k N (add_zero 1)).comp
    ((Ext.linearEquiv₀ (R := k)).symm.toLinearMap.comp e₁.symm.toLinearMap)
  have hsurj : Function.Surjective conn := fun y ↦ by
    obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS N y
      (Ext.eq_zero_of_projective ((Ext.mk₀ S.g).comp y (zero_add 1))) (add_zero 1)
    exact ⟨e₁ (Ext.linearEquiv₀ (R := k) x₁), by simp [conn]⟩
  have hker : LinearMap.ker conn = LinearMap.range d := by
    ext v; rw [LinearMap.mem_ker, LinearMap.mem_range]; refine ⟨fun hv ↦ ?_, ?_⟩
    · obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS N _ (add_zero 1) hv
      let F : S.X₂ ⟶ N := Ext.linearEquiv₀ (R := k) x₂
      rw [← Ext.mk₀_linearEquiv₀_apply (R := k) x₂, Ext.mk₀_comp_mk₀] at hx₂
      have hF : S.f ≫ F = e₁.symm v := (Ext.linearEquiv₀ (R := k)).symm.injective hx₂
      exact ⟨-e₀ F, by rw [map_neg, ← hd F, hF, LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨u, rfl⟩; let F : S.X₂ ⟶ N := e₀.symm (-u)
      have hdu : e₁.symm (d u) = S.f ≫ F := e₁.injective (by
        rw [LinearEquiv.apply_symm_apply, hd F, LinearEquiv.apply_symm_apply, map_neg, neg_neg])
      change hS.extClass.comp (Ext.mk₀ (e₁.symm (d u))) (add_zero 1) = 0
      rw [hdu, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1),
        hS.extClass_comp, Ext.zero_comp]
  exact ((Submodule.quotEquivOfEq _ _ hker).symm.trans (conn.quotKerEquivOfSurjective hsurj)).symm

private noncomputable def extOneLinearEquivCokerMax [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (M N : QuiverRep.{u, v, w, max u v w t} k Q) :
    Ext M N 1 ≃ₗ[k] (HomArrow M N ⧸ (homDifferential M N).range) :=
  have _ : Projective (standardResolutionComplex.{u, v, w, t} M).X₂ :=
    instProjectiveStandardP0.{u, v, w, t} M
  extOneEquivOfShortExact (standardResolutionComplex_shortExact.{u, v, w, t} M) N
    (standardP0HomEquiv.{u, v, w, t} M N) (standardP1HomEquiv.{u, v, w, t} M N)
    (homDifferential M N) (standardP1HomEquiv_precomp_standardDifferential.{u, v, w, t} M N)

private instance instLinearUliftPathAlgebra [Finite Q] :
    (ModuleCat.uliftFunctor.{max u v w, t} (pathAlgebra k Q)).Linear k where
  map_smul {_ _} _ _ := by apply ModuleCat.hom_ext; ext ⟨_⟩; rfl

private noncomputable abbrev uliftRep (M : QuiverRep.{u, v, w, t} k Q) :
    QuiverRep.{u, v, w, max t (max u v w)} k Q := M ⋙ ModuleCat.uliftFunctor.{max u v w, t} k

private noncomputable def uliftModObjIso [Finite Q] (X : ModuleCat.{t} (pathAlgebra k Q)) :
    (ModuleCat.uliftFunctor.{max u v w, t} (pathAlgebra k Q) ⋙
        quiverRepFunctor.{u, v, w, max t (max u v w)} k Q).obj X ≅
      (quiverRepFunctor.{u, v, w, t} k Q ⋙
        (Functor.whiskeringRight (Paths Q) (ModuleCat.{t} k)
          (ModuleCat.{max t (max u v w)} k)).obj (ModuleCat.uliftFunctor.{max u v w, t} k)).obj X :=
  let vEquiv (b : Q) :
      vertexComponent k ((ModuleCat.uliftFunctor.{max u v w, t} (pathAlgebra k Q)).obj X) b ≃ₗ[k]
        ULift.{max u v w} (vertexComponent k X b) :=
    { toFun := fun y ↦ ULift.up ⟨ULift.down y.1, mem_vertexComponent_iff_smul_eq_self.mpr
        (congrArg ULift.down (mem_vertexComponent_iff_smul_eq_self.mp y.2))⟩
      invFun := fun y ↦ ⟨ULift.up (ULift.down y).1, mem_vertexComponent_iff_smul_eq_self.mpr
        (congrArg ULift.up (mem_vertexComponent_iff_smul_eq_self.mp (ULift.down y).2))⟩
      left_inv := fun _ ↦ by ext; rfl, right_inv := fun ⟨_⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  NatIso.ofComponents (fun b ↦ by change Q at b; exact (vEquiv b).toModuleIso) fun {a b} p ↦ by
    change Q at a b; refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_); let y' : vertexComponent k
      ((ModuleCat.uliftFunctor.{max u v w, t} (pathAlgebra k Q)).obj X) a := y
    change vEquiv b (pathMap k _ p y') = ULift.up (pathMap k X p (ULift.down (vEquiv a y')))
    apply ULift.ext; apply Subtype.ext
    change ULift.down ((pathMap k _ p y') :
      (ModuleCat.uliftFunctor.{max u v w, t} (pathAlgebra k Q)).obj X) =
        (pathMap k X p (ULift.down (vEquiv a y')) : X)
    rw [coe_pathMap_apply, coe_pathMap_apply]; rfl

private noncomputable def extModEquivRep [Finite Q] [Small.{t} (pathAlgebra k Q)]
    (X Y : ModuleCat.{t} (pathAlgebra k Q)) (n : ℕ) :
    Ext X Y n ≃ₗ[k] Ext ((quiverRepFunctor.{u, v, w, t} k Q).obj X)
      ((quiverRepFunctor.{u, v, w, t} k Q).obj Y) n :=
  LinearEquiv.ofBijective ((quiverRepFunctor.{u, v, w, t} k Q).mapExtLinearMap k X Y n)
    ((quiverRepFunctor.{u, v, w, t} k Q).mapExt_bijective_of_preservesProjectiveObjects X Y n)

private noncomputable def extUliftLinearEquiv [Finite Q] [Small.{t} (pathAlgebra k Q)]
    (M N : QuiverRep.{u, v, w, t} k Q) (n : ℕ) :
    Ext (uliftRep.{u, v, w, t} M) (uliftRep.{u, v, w, t} N) n ≃ₗ[k] Ext M N n := by
  let E := quiverRepEquivalence.{u, v, w, t} k Q; let G := quiverRepFunctor.{u, v, w, t} k Q
  let U := ModuleCat.uliftFunctor.{max u v w, t} (pathAlgebra k Q)
  let G_max := quiverRepFunctor.{u, v, w, max t (max u v w)} k Q
  let X := E.functor.obj M; let Y := E.functor.obj N
  let baseM : G.obj X ≅ M := eqToIso (congrArg (fun F ↦ F.obj X)
    (quiverRepEquivalence_inverse.{u, v, w, t} k Q).symm) ≪≫ E.unitIso.symm.app M
  let baseN : G.obj Y ≅ N := eqToIso (congrArg (fun F ↦ F.obj Y)
    (quiverRepEquivalence_inverse.{u, v, w, t} k Q).symm) ≪≫ E.unitIso.symm.app N
  let isoM : G_max.obj (U.obj X) ≅ uliftRep.{u, v, w, t} M := uliftModObjIso.{u, v, w, t} X ≪≫
    Functor.isoWhiskerRight baseM (ModuleCat.uliftFunctor.{max u v w, t} k)
  let isoN : G_max.obj (U.obj Y) ≅ uliftRep.{u, v, w, t} N := uliftModObjIso.{u, v, w, t} Y ≪≫
    Functor.isoWhiskerRight baseN (ModuleCat.uliftFunctor.{max u v w, t} k)
  let eBase := ((((linearExtFunctor k (QuiverRep.{u, v, w, t} k Q) n).flip.obj N).mapIso
    baseM.op).toLinearEquiv.trans ((linearExtFunctorObj k (G.obj X) n).mapIso
      baseN).toLinearEquiv.symm).trans (extModEquivRep X Y n).symm
  let eU := LinearEquiv.ofBijective (U.mapExtLinearMap k X Y n)
    (U.mapExt_bijective_of_preservesProjectiveObjects X Y n)
  let eN' := ((linearExtFunctorObj k (G_max.obj (U.obj X)) n).mapIso isoN).toLinearEquiv
  let eM' := (((linearExtFunctor k _ n).flip.obj (uliftRep.{u, v, w, t} N)).mapIso
    isoM.op).toLinearEquiv
  exact ((eM'.trans eN'.symm).trans (extModEquivRep (U.obj X) (U.obj Y) n).symm).trans
    (eU.symm.trans eBase.symm)

private noncomputable def cokerHomDifferentialUliftEquiv (M N : QuiverRep.{u, v, w, t} k Q) :
    (HomArrow (uliftRep.{u, v, w, t} M) (uliftRep.{u, v, w, t} N) ⧸
      (homDifferential (uliftRep.{u, v, w, t} M) (uliftRep.{u, v, w, t} N)).range) ≃ₗ[k]
        (HomArrow M N ⧸ (homDifferential M N).range) := by
  let uV (R : QuiverRep.{u, v, w, t} k Q) (i : Q) :
      vertexSpace k Q (uliftRep.{u, v, w, t} R) i ≃ₗ[k] vertexSpace k Q R i :=
    { toFun := ULift.down, invFun := ULift.up, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eV : HomVertex (uliftRep.{u, v, w, t} M) (uliftRep.{u, v, w, t} N) ≃ₗ[k] HomVertex M N :=
    LinearEquiv.piCongrRight fun i ↦ (uV M i).arrowCongr (uV N i)
  let eA : HomArrow (uliftRep.{u, v, w, t} M) (uliftRep.{u, v, w, t} N) ≃ₗ[k] HomArrow M N :=
    LinearEquiv.piCongrRight fun i ↦ LinearEquiv.piCongrRight fun j ↦
      LinearEquiv.piCongrRight fun _ ↦ (uV M i).arrowCongr (uV N j)
  have hcomm : ∀ f, eA (homDifferential (uliftRep.{u, v, w, t} M) (uliftRep.{u, v, w, t} N) f) =
      homDifferential M N (eV f) := fun f ↦ by
    funext i j a; ext x; simp only [eA, eV, uV, homDifferential_apply,
      LinearEquiv.piCongrRight_apply, LinearEquiv.arrowCongr_apply, LinearMap.comp_apply,
      LinearMap.sub_apply]; rfl
  refine Submodule.Quotient.equiv _ _ eA ?_; ext g
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨eV f, (hcomm f).symm⟩
  · rintro ⟨f, rfl⟩; exact ⟨_, ⟨eV.symm f, rfl⟩, by rw [hcomm, LinearEquiv.apply_symm_apply]⟩

/-- Derived `k`-linear isomorphism `Ext¹(M, N) ≃ₗ[k] HomArrow M N ⧸ (homDifferential M N).range`
over a finite quiver `Q` with `t`-small `pathAlgebra k Q`. -/
noncomputable def extOneLinearEquivCoker [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] (M N : QuiverRep.{u, v, w, t} k Q) :
    Ext M N 1 ≃ₗ[k] (HomArrow M N ⧸ (homDifferential M N).range) :=
  (extUliftLinearEquiv.{u, v, w, t} M N 1).symm.trans
    ((extOneLinearEquivCokerMax.{u, v, w, t} (uliftRep.{u, v, w, t} M)
      (uliftRep.{u, v, w, t} N)).trans (cokerHomDifferentialUliftEquiv.{u, v, w, t} M N))

/-- Over a finite quiver `Q` with `t`-small `pathAlgebra k Q`, `Ext¹(M, N)` is a subsingleton if
and only if `homDifferential M N` is surjective. -/
theorem subsingleton_ext_one_iff_surjective_homDifferential [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] (M N : QuiverRep.{u, v, w, t} k Q) :
    Subsingleton (Ext M N 1) ↔ Function.Surjective (homDifferential M N) := by
  rw [(extOneLinearEquivCoker M N).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]

/-- Pointwise finite-dimensional representations `M, N` over a finite quiver `Q` with `t`-small
`pathAlgebra k Q` have finite-dimensional `Ext¹(M, N)`. -/
theorem finiteDimensional_ext_one [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) : FiniteDimensional k (Ext M N 1) := by
  let _ := Fintype.ofFinite Q; let _ := fun i j : Q ↦ Fintype.ofFinite (i ⟶ j)
  let _ : ∀ i : Q, FiniteDimensional k (vertexSpace k Q M i) := fun i ↦ isFinDim_iff.mp hM i
  let _ : ∀ i : Q, FiniteDimensional k (vertexSpace k Q N i) := fun i ↦ isFinDim_iff.mp hN i
  exact (extOneLinearEquivCoker M N).symm.finiteDimensional

/-- Unconditional Ringel–Euler formula `⟨dim M, dim N⟩_Q = dim_k Hom(M, N) - dim_k Ext¹(M, N)` for
pointwise finite-dimensional representations `M, N` over a finite quiver `Q` with `t`-small `kQ`. -/
theorem eulerForm_eq_finrank_hom_sub_finrank_ext_one [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) :
    eulerForm Q (fun i ↦ (dimVector M i : ℤ)) (fun i ↦ (dimVector N i : ℤ)) =
      (Module.finrank k (M ⟶ N) : ℤ) - Module.finrank k (Ext M N 1) := by
  rw [eulerForm_eq_finrank_hom_sub_finrank_coker M N (fun i ↦ isFinDim_iff.mp hM i)
    (fun i ↦ isFinDim_iff.mp hN i), (extOneLinearEquivCoker M N).finrank_eq]

/-- Brick self-Euler identity for a pointwise finite-dimensional `M` over a finite quiver `Q` with
`t`-small `kQ`: `dim_k End(M) = 1` implies `q_Q(dim M) = 1 - dim_k Ext¹(M, M)`. -/
theorem titsForm_eq_one_sub_finrank_ext_one_of_finrank_end_eq_one [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] [Small.{t} (pathAlgebra k Q)] {M : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hend : Module.finrank k (End M) = 1) :
    titsForm Q (fun i ↦ (dimVector M i : ℤ)) = 1 - (Module.finrank k (Ext M M 1) : ℤ) := by
  have hend' : Module.finrank k (M ⟶ M) = 1 :=
    ((CategoryTheory.End.linearEquiv (R := k) (X := M)).symm.finrank_eq).trans hend
  rw [titsForm_def, eulerForm_eq_finrank_hom_sub_finrank_ext_one hM hM, hend', Nat.cast_one]

/-- Crawley-Boevey's brick self-Euler bound for a pointwise finite-dimensional `M` over a finite
quiver `Q` with `t`-small `kQ`: `dim_k End(M) = 1` implies `q_Q(dim M) ≤ 1`. -/
theorem titsForm_le_one_of_finrank_end_eq_one [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] {M : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M)
    (hend : Module.finrank k (End M) = 1) : titsForm Q (fun i ↦ (dimVector M i : ℤ)) ≤ 1 := by
  rw [titsForm_eq_one_sub_finrank_ext_one_of_finrank_end_eq_one hM hend]; omega

/-- Over a finite quiver `Q` with `t`-small `kQ`, if `IsFinDim k Q M` and `dim_k End(M) = 1`, then
`q_Q(dim M) = 1 ↔ Subsingleton (Ext M M 1)`. -/
theorem titsForm_eq_one_iff_subsingleton_ext_one_of_finrank_end_eq_one [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] [Small.{t} (pathAlgebra k Q)] {M : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hend : Module.finrank k (End M) = 1) :
    titsForm Q (fun i ↦ (dimVector M i : ℤ)) = 1 ↔ Subsingleton (Ext M M 1) := by
  have _ : FiniteDimensional k (Ext M M 1) := finiteDimensional_ext_one hM hM
  rw [titsForm_eq_one_sub_finrank_ext_one_of_finrank_end_eq_one hM hend]
  have hzero : (1 - (Module.finrank k (Ext M M 1) : ℤ) = 1) ↔
    Module.finrank k (Ext M M 1) = 0 := by omega
  rw [hzero, Module.finrank_zero_iff]
end ExtOneAndRingelEuler
section Witnesses
/-- Cyclic `OneLoop` witness: `¬IsAcyclic`, `finrank End = 1`, `finrank Ext¹ = 1`, `tits = 0`. -/
theorem exists_cyclic_brick_witness_oneLoop : ¬ Quiver.IsAcyclic Quiver.OneLoop ∧
    ∃ M : QuiverRep.{0, 0, 0, 0} ℚ Quiver.OneLoop,
      Nontrivial (M.obj ((Paths.of Quiver.OneLoop).obj .vertex)) ∧ IsFinDim ℚ Quiver.OneLoop M ∧
      Module.finrank ℚ (End M) = 1 ∧ Module.finrank ℚ (Ext M M 1) = 1 ∧
      titsForm.{0, 0} Quiver.OneLoop (fun i ↦ (dimVector M i : ℤ)) = 0 := by
  have hnot_acyc : ¬ Quiver.IsAcyclic Quiver.OneLoop := fun hacyc ↦ by
    have hlen := hacyc.length_eq_zero Quiver.OneLoop.loop.toPath; simp at hlen
  let M₀ : QuiverRep.{0, 0, 0, 0} ℚ Quiver.OneLoop := oneLoopRep.{0, 0} ℚ 0
  have hfd : IsFinDim ℚ Quiver.OneLoop M₀ :=
    isFinDim_iff.mpr fun v ↦ by cases v; exact inferInstanceAs (FiniteDimensional ℚ ℚ)
  let v₀ : Paths Quiver.OneLoop := Quiver.OneLoop.vertex; let oneV : M₀.obj v₀ := (1 : ℚ)
  have hsc : ∀ φ : M₀ ⟶ M₀, oneLoopRepScalar φ = (φ.app v₀).hom oneV := fun φ ↦ by
    have h := oneLoopRepScalar_apply φ (1 : ℚ); rw [mul_one] at h; exact h.symm
  have hhom_equiv : (M₀ ⟶ M₀) ≃ₗ[ℚ] ℚ :=
    { toFun := oneLoopRepScalar
      invFun := fun s ↦ oneLoopRepHom (c := (0 : ℚ)) (d := (0 : ℚ)) s (by simp)
      left_inv := fun f ↦ oneLoopRep_hom_ext (oneLoopRepScalar_oneLoopRepHom _ (by simp))
      right_inv := fun s ↦ oneLoopRepScalar_oneLoopRepHom s (by simp)
      map_add' := fun f g ↦ by
        rw [hsc (f + g), hsc f, hsc g, NatTrans.app_add, ModuleCat.hom_add]
        exact LinearMap.add_apply ((f.app v₀).hom) ((g.app v₀).hom) oneV
      map_smul' := fun r f ↦ by
        rw [hsc (r • f), hsc f, NatTrans.app_smul, ModuleCat.hom_smul]
        exact LinearMap.smul_apply r ((f.app v₀).hom) oneV }
  have hend : Module.finrank ℚ (End M₀) = 1 :=
    (((CategoryTheory.End.linearEquiv (R := ℚ) (X := M₀)).trans hhom_equiv).finrank_eq).trans
      (Module.finrank_self ℚ)
  have htits : titsForm.{0, 0} Quiver.OneLoop (fun i ↦ (dimVector M₀ i : ℤ)) = 0 := by
    have hd : ∀ v : Quiver.OneLoop, dimVector M₀ v = 1 := dimVector_oneLoopRep 0
    have hcard : Fintype.card ((default : Quiver.OneLoop) ⟶ default) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨Quiver.OneLoop.loop, fun x ↦ Subsingleton.elim x _⟩
    rw [titsForm_def, eulerForm_eq_sum_card]
    simp only [Fintype.univ_ofSubsingleton, Finset.sum_singleton, hd, Nat.cast_one]
    rw [hcard]; norm_num
  have hext : Module.finrank ℚ (Ext M₀ M₀ 1) = 1 := by
    have hrel := titsForm_eq_one_sub_finrank_ext_one_of_finrank_end_eq_one hfd hend
    rw [htits] at hrel; omega
  exact ⟨hnot_acyc, M₀, inferInstanceAs (Nontrivial ℚ), hfd, hend, hext, htits⟩

/-- Rigid witness on `Kronecker Bool`: `finrank End = 1`, `titsForm = 1`, `Subsingleton Ext¹`. -/
theorem exists_rigid_brick_witness_kronecker :
    ∃ M : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker Bool),
      Nontrivial (M.obj ((Paths.of (Quiver.Kronecker Bool)).obj .src)) ∧
      IsFinDim ℚ (Quiver.Kronecker Bool) M ∧ Module.finrank ℚ (End M) = 1 ∧
      titsForm (Quiver.Kronecker Bool) (fun i ↦ (dimVector M i : ℤ)) = 1 ∧
      Subsingleton (Ext M M 1) := by
  let P : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker Bool) :=
    indecProjRep ℚ (Quiver.Kronecker Bool) .src
  have hacyc : Quiver.IsAcyclic (Quiver.Kronecker Bool) := Quiver.Kronecker.isAcyclic
  have _ := finite_paths_of_isAcyclic hacyc
  have hfd : IsFinDim ℚ (Quiver.Kronecker Bool) P := by
    refine isFinDim_iff.mpr fun j ↦ ?_; change Quiver.Kronecker Bool at j
    have : Finite (Quiver.Path (Quiver.Kronecker.src : Quiver.Kronecker Bool) j) :=
      Finite.of_injective (fun p ↦ (⟨.src, j, p⟩ : Σ a b : Quiver.Kronecker Bool, Quiver.Path a b))
        fun _ _ h ↦ by simpa using h
    exact finiteDimensional_indecProjRep_obj Quiver.Kronecker.src j
  have hend : Module.finrank ℚ (End P) = 1 :=
    ((CategoryTheory.End.linearEquiv (R := ℚ) (X := P)).finrank_eq).trans
      (finrank_end_indecProjRep_of_isAcyclic (k := ℚ) hacyc .src)
  have hfr_src : Module.finrank ℚ (P.obj ((Paths.of (Quiver.Kronecker Bool)).obj .src)) = 1 := by
    rw [← dimVector_apply, dimVector_indecProjRep, hacyc.card_path_self]
  have hnontriv : Nontrivial (P.obj ((Paths.of (Quiver.Kronecker Bool)).obj .src)) :=
    Module.nontrivial_of_finrank_eq_succ hfr_src
  have hsub : Subsingleton (Ext P P 1) :=
    ⟨fun a b ↦ by rw [Ext.eq_zero_of_projective a, Ext.eq_zero_of_projective b]⟩
  have htits : titsForm (Quiver.Kronecker Bool) (fun i ↦ (dimVector P i : ℤ)) = 1 :=
    (titsForm_eq_one_iff_subsingleton_ext_one_of_finrank_end_eq_one hfd hend).mpr hsub
  exact ⟨P, hnontriv, hfd, hend, htits, hsub⟩
end Witnesses
end TauCeti.QuiverRep
