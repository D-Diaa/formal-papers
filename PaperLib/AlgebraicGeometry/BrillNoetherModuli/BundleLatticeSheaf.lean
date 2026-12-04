module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.DvrMatrixFactor
public import PaperLib.AlgebraicGeometry.Stability.CurveVectorBundle
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ResidueSequence.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Bundle Lattice Sheaves and Adelic Degree Formula on Curves

For a proper integral curve `C` over a field `k` whose codimension-one local rings are discrete
valuation rings, this file builds the sheaf-theoretic foundation of `BundleLattice C r`, local
trivializations into `FixedRank C r`, and the exact adelic degree formula via elementary
modifications and Cartan/Smith diagonalization.

## Main declarations

* `TauCeti.AlgebraicGeometry.CurveBundleLattice.rationalVec`, `rationalVecπ`, `rationalVecι`,
  `rationalVecEquiv`, `rationalVecMulMat`: ambient rational-vector sheaf `𝒦_C^r` and matrix action.
* `BundleLattice`, `BundleLattice.trivial`, `BundleLattice.detDivisor`,
  `BundleLattice.latticeDegree`, `BundleLattice.sections`, `BundleLattice.submodule`,
  `BundleLattice.toSheaf`, `BundleLattice.ι`, `BundleLattice.sectionMk`, `BundleLattice.sectionVec`:
  adelic bundle lattices, determinant Weil divisors, and lattice sheaves.
* `BundleLattice.trivializeOver`, `BundleLattice.isFiniteLocallyFree_toSheaf`,
  `BundleLattice.toFixedRank`, `BundleLattice.trivialIsoFree`, `BundleLattice.leftMul`,
  `BundleLattice.leftMulIso`: local trivializations, constant-rank bundles, and global basis change.
* `BundleLattice.elemModPoint`, `BundleLattice.vectorBundleDegree_elemModPoint`,
  `BundleLattice.vectorBundleDegree_toFixedRank`, `BundleLattice.latticeDegree_leftMul`:
  elementary modifications and the exact adelic degree formula
  `vectorBundleDegree k Λ.toFixedRank = Λ.latticeDegree k`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Order TopologicalSpace Opposite
open scoped BigOperators Matrix

namespace TauCeti.AlgebraicGeometry.CurveBundleLattice

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

universe u

noncomputable section

/-! ### Section 1: Ambient Constant Sheaf `𝒦_C^r` and `BundleLattice` -/

section RationalVec

local instance (C : Scheme.{u}) : HasFiniteBiproducts C.Modules :=
  .of_hasFiniteProducts

variable (C : Scheme.{u}) [IsIntegral C] (r : ℕ)

/-- The sheaf of `𝒪_C`-modules `𝒦_C^r` of `r`-tuples of rational functions on `C`, defined as
the `r`-fold biproduct of `Scheme.rationalFunctions C`. -/
def rationalVec : C.Modules :=
  ⨁ fun _ : Fin r ↦ Scheme.rationalFunctions C

variable {C r}

/-- The `j`-th projection `rationalVec C r ⟶ Scheme.rationalFunctions C`. -/
def rationalVecπ (j : Fin r) : rationalVec C r ⟶ Scheme.rationalFunctions C :=
  biproduct.π (fun _ : Fin r ↦ Scheme.rationalFunctions C) j

/-- The `j`-th inclusion `Scheme.rationalFunctions C ⟶ rationalVec C r`. -/
def rationalVecι (j : Fin r) : Scheme.rationalFunctions C ⟶ rationalVec C r :=
  biproduct.ι (fun _ : Fin r ↦ Scheme.rationalFunctions C) j

private lemma rationalVec_ι_π (i j : Fin r) :
    rationalVecι (C := C) i ≫ rationalVecπ j =
      if h : i = j then eqToHom (by subst h; rfl) else 0 :=
  biproduct.ι_π (fun _ : Fin r ↦ Scheme.rationalFunctions C) i j

private lemma rationalVec_total :
    ∑ j : Fin r, rationalVecπ (C := C) j ≫ rationalVecι j = 𝟙 (rationalVec C r) :=
  biproduct.total

private lemma app_sum_rationalVec (U : C.Opens) (v : Γ(rationalVec C r, U)) :
    ∑ j : Fin r, Scheme.Modules.Hom.app (rationalVecι (C := C) j) U
      (Scheme.Modules.Hom.app (rationalVecπ j) U v) = v := by
  let ev : (rationalVec C r ⟶ rationalVec C r) →+ Γ(rationalVec C r, U) :=
    { toFun := fun f ↦ Scheme.Modules.Hom.app f U v, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have htot := congrArg ev (rationalVec_total (C := C) (r := r))
  rwa [map_sum] at htot

/-- Over any nonempty open `U`, sections of `rationalVec C r` identify `Γ(C, U)`-linearly with
`Fin r → C.functionField`. -/
def rationalVecEquiv (U : C.Opens) [Nonempty U] :
    Γ(rationalVec C r, U) ≃ₗ[Γ(C, U)] (Fin r → C.functionField) where
  toFun v j := Scheme.rationalFunctionsEquiv U (Scheme.Modules.Hom.app (rationalVecπ j) U v)
  map_add' v w := funext fun j ↦ by simp
  map_smul' a v := funext fun j ↦ by
    change Scheme.rationalFunctionsEquiv U (Scheme.Modules.Hom.app (rationalVecπ j) U (a • v)) = _
    rw [Scheme.Modules.Hom.app_smul, map_smul]; rfl
  invFun w := ∑ j : Fin r,
    Scheme.Modules.Hom.app (rationalVecι j) U ((Scheme.rationalFunctionsEquiv U).symm (w j))
  left_inv v := by simp only [LinearEquiv.symm_apply_apply]; exact app_sum_rationalVec U v
  right_inv w := by
    funext i; simp only [map_sum]
    rw [Finset.sum_eq_single i]
    · have h := congrArg (fun f ↦ Scheme.Modules.Hom.app f U
        ((Scheme.rationalFunctionsEquiv U).symm (w i))) (rationalVec_ι_π (C := C) i i)
      rw [show Scheme.Modules.Hom.app (rationalVecπ (C := C) i) U
        (Scheme.Modules.Hom.app (rationalVecι i) U ((Scheme.rationalFunctionsEquiv U).symm (w i))) =
        (Scheme.rationalFunctionsEquiv U).symm (w i) by simpa using h, LinearEquiv.apply_symm_apply]
    · intro j _ hji
      have h := congrArg (fun f ↦ Scheme.Modules.Hom.app f U
        ((Scheme.rationalFunctionsEquiv U).symm (w j))) (rationalVec_ι_π (C := C) j i)
      rw [show Scheme.Modules.Hom.app (rationalVecπ (C := C) i) U
        (Scheme.Modules.Hom.app (rationalVecι j) U ((Scheme.rationalFunctionsEquiv U).symm (w j))) =
        0 by simpa [hji] using h, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
lemma rationalVecEquiv_apply (U : C.Opens) [Nonempty U] (v : Γ(rationalVec C r, U)) (j : Fin r) :
    rationalVecEquiv U v j =
      Scheme.rationalFunctionsEquiv U (Scheme.Modules.Hom.app (rationalVecπ j) U v) := rfl

/-- `rationalVecEquiv` is compatible with restriction maps between nonempty opens. -/
lemma rationalVecEquiv_map {U V : C.Opens} [Nonempty U] [Nonempty V] (i : V ⟶ U)
    (v : Γ(rationalVec C r, U)) :
    rationalVecEquiv V ((rationalVec C r).presheaf.map i.op v) = rationalVecEquiv U v := by
  funext j
  have hnat := NatTrans.naturality_apply (rationalVecπ (C := C) j).mapPresheaf i.op v
  exact (congrArg (Scheme.rationalFunctionsEquiv V) hnat).trans
    (Scheme.rationalFunctionsEquiv_map i _)

/-- Over the empty open `⊥`, the module of sections of `rationalVec C r` is a subsingleton. -/
lemma subsingleton_rationalVec (U : C.Opens) (hU : U = ⊥) :
    Subsingleton Γ(rationalVec C r, U) := by
  have hsubK := Scheme.subsingleton_rationalFunctions U hU
  refine ⟨fun v w ↦ ?_⟩
  rw [← app_sum_rationalVec U v, ← app_sum_rationalVec U w]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hsubK.elim _ _)

/-- Multiplication by a matrix `A : Matrix (Fin m) (Fin n) K` as a morphism
`rationalVec C n ⟶ rationalVec C m`. -/
def rationalVecMulMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) C.functionField) :
    rationalVec C n ⟶ rationalVec C m :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun := fun v ↦ by
            classical
            exact if hU : Nonempty U.unop then
              have : Nonempty U.unop := hU
              (rationalVecEquiv U.unop).symm (A *ᵥ rationalVecEquiv U.unop v)
            else 0
          map_zero' := by
            classical
            by_cases hU : Nonempty U.unop
            · have : Nonempty U.unop := hU
              change (if _ : Nonempty U.unop then (rationalVecEquiv U.unop).symm
                (A *ᵥ rationalVecEquiv U.unop (0 : Γ(rationalVec C n, U.unop))) else 0) = 0
              simp [hU]
            · simp [hU]
          map_add' := fun v₁ v₂ ↦ by
            classical
            by_cases hU : Nonempty U.unop
            · have : Nonempty U.unop := hU
              let u₁ : Γ(rationalVec C n, U.unop) := v₁; let u₂ : Γ(rationalVec C n, U.unop) := v₂
              change (if _ : Nonempty U.unop then
                (rationalVecEquiv U.unop).symm (A *ᵥ rationalVecEquiv U.unop (u₁ + u₂)) else 0) =
                (if _ : Nonempty U.unop then
                  (rationalVecEquiv U.unop).symm (A *ᵥ rationalVecEquiv U.unop u₁) else 0) +
                (if _ : Nonempty U.unop then
                  (rationalVecEquiv U.unop).symm (A *ᵥ rationalVecEquiv U.unop u₂) else 0)
              simp [hU, Matrix.mulVec_add]
            · simp [hU] }
      naturality {U V} f := by
        classical
        ext v
        by_cases hV : Nonempty V.unop
        · have : Nonempty V.unop := hV
          have hU : Nonempty U.unop := ⟨⟨hV.some.1, f.unop.le hV.some.2⟩⟩
          have : Nonempty U.unop := hU
          let v' : Γ(rationalVec C n, U.unop) := v
          apply (rationalVecEquiv V.unop).injective
          change rationalVecEquiv V.unop (if _ : Nonempty V.unop then
            (rationalVecEquiv V.unop).symm (A *ᵥ rationalVecEquiv V.unop
              ((rationalVec C n).presheaf.map f.unop.op v')) else 0) =
            rationalVecEquiv V.unop ((rationalVec C m).presheaf.map f.unop.op
              (if _ : Nonempty U.unop then
                (rationalVecEquiv U.unop).symm (A *ᵥ rationalVecEquiv U.unop v') else 0))
          simp only [hV, hU, ↓reduceDIte, LinearEquiv.apply_symm_apply]
          rw [rationalVecEquiv_map f.unop v', rationalVecEquiv_map f.unop,
            LinearEquiv.apply_symm_apply]
        · have hbot : V.unop = ⊥ := by ext y; simpa using fun hy ↦ hV ⟨⟨y, hy⟩⟩
          exact (subsingleton_rationalVec (C := C) (r := m) V.unop hbot).elim _ _ }
    (fun U a v ↦ by
      classical
      by_cases hU : Nonempty U.unop
      · have : Nonempty U.unop := hU
        let a' : Γ(C, U.unop) := a; let v' : Γ(rationalVec C n, U.unop) := v
        apply (rationalVecEquiv U.unop).injective
        change rationalVecEquiv U.unop (if _ : Nonempty U.unop then
          (rationalVecEquiv U.unop).symm (A *ᵥ rationalVecEquiv U.unop (a' • v')) else 0) =
          rationalVecEquiv U.unop (a' • if _ : Nonempty U.unop then
            (rationalVecEquiv U.unop).symm (A *ᵥ rationalVecEquiv U.unop v') else 0)
        simp only [hU, ↓reduceDIte, map_smul, LinearEquiv.apply_symm_apply]
        ext i; change (A *ᵥ (a' • rationalVecEquiv U.unop v')) i =
          (a' • (A *ᵥ rationalVecEquiv U.unop v')) i
        rw [Matrix.mulVec_smul]
      · have hbot : U.unop = ⊥ := by ext y; simpa using fun hy ↦ hU ⟨⟨y, hy⟩⟩
        exact (subsingleton_rationalVec (C := C) (r := m) U.unop hbot).elim _ _)⟩

/-- On sections over a nonempty open `U`, `rationalVecMulMat A` acts by left multiplication
`A *ᵥ ·` under `rationalVecEquiv U`. -/
lemma rationalVecEquiv_mulMat_app {m n : ℕ} (A : Matrix (Fin m) (Fin n) C.functionField)
    (U : C.Opens) [Nonempty U] (v : Γ(rationalVec C n, U)) :
    rationalVecEquiv U (Scheme.Modules.Hom.app (rationalVecMulMat A) U v) =
      A *ᵥ rationalVecEquiv U v := by
  classical
  have hU : Nonempty U := inferInstance
  change rationalVecEquiv U (if _ : Nonempty U then
    (rationalVecEquiv U).symm (A *ᵥ rationalVecEquiv U v) else 0) = _
  simp [hU]

end RationalVec

section BundleLatticeDef

/-- An adelic lattice for a rank-`r` vector bundle on an integral locally Noetherian scheme `C`:
at each codimension-one point `x`, a local frame `frame x ∈ GL_r(K)` spanning the stalk lattice
`(frame x) · 𝒪_{C, x}^r ⊆ K^r`, unimodular outside a finite set of points. -/
@[ext]
structure BundleLattice (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C] (r : ℕ) where
  /-- The local frame `g_x ∈ GL_r(K)` spanning the stalk lattice `g_x · 𝒪_{C, x}^r` at `x`. -/
  frame : CodimensionOnePoint C → GL (Fin r) C.functionField
  /-- Only finitely many codimension-one points have a non-unimodular frame. -/
  finite_nonunimodular : {x : CodimensionOnePoint C | ¬ IsUnimodularAt (frame x) x}.Finite

namespace BundleLattice

/-- The trivial lattice `𝒪_C^r ⊆ 𝒦_C^r` with identity frame everywhere. -/
def trivial (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C] (r : ℕ) :
    BundleLattice C r where
  frame _ := 1
  finite_nonunimodular := by simp

variable {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]

@[simp]
lemma trivial_frame (r : ℕ) (x : CodimensionOnePoint C) :
    (trivial C r).frame x = 1 := rfl

variable [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]

/-- The determinant Weil divisor `detDivisor Λ` of a bundle lattice, with coefficient
`-C.ord (det (Λ.frame x)) x` at each codimension-one point `x`. -/
def detDivisor {r : ℕ} (Λ : BundleLattice C r) : SchemeWeilDivisor C :=
  Finsupp.onFinset Λ.finite_nonunimodular.toFinset
    (fun x ↦ -C.ord (Λ.frame x).1.det (x : C))
    (fun x hx ↦ Set.Finite.mem_toFinset _ |>.mpr fun huni ↦
      hx (by rw [ord_det_eq_zero_of_isUnimodularAt huni, neg_zero]))

@[simp]
lemma detDivisor_apply {r : ℕ} (Λ : BundleLattice C r) (x : CodimensionOnePoint C) :
    WeilDivisor.coeff Λ.detDivisor x = -C.ord (Λ.frame x).1.det (x : C) := rfl

/-- The adelic degree of a bundle lattice over a base field `k`:
`deg_k(Λ) = -∑_x [κ(x) : k] · ord_x(det (Λ.frame x))`. -/
def latticeDegree (k : Type u) [Field k] [C.Over (Spec (.of k))] {r : ℕ}
    (Λ : BundleLattice C r) : ℤ :=
  SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of k)) Λ.detDivisor

/-- Definitional unfolding of `BundleLattice.latticeDegree` via `relativeDegree`. -/
lemma latticeDegree_def (k : Type u) [Field k] [C.Over (Spec (.of k))] {r : ℕ}
    (Λ : BundleLattice C r) :
    Λ.latticeDegree k = SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of k)) Λ.detDivisor := rfl

@[simp]
lemma latticeDegree_trivial (k : Type u) [Field k] [C.Over (Spec (.of k))] (r : ℕ) :
    (trivial C r).latticeDegree k = 0 := by
  have h0 : (trivial C r).detDivisor = 0 := by ext x; simp [detDivisor_apply]
  rw [latticeDegree_def, h0, map_zero]

/-- The `Γ(C, U)`-submodule of sections of `Λ` over an open subset `U ⊆ C`: rational vector
functions `v ∈ 𝒦_C^r(U)` such that `(Λ.frame x)⁻¹ *ᵥ v` is integral at every codimension-one
point `x ∈ U`. -/
def sections {r : ℕ} (Λ : BundleLattice C r) (U : C.Opens) :
    Submodule Γ(C, U) Γ(rationalVec C r, U) where
  carrier := {v | ∀ (x : CodimensionOnePoint C), (x : C) ∈ U → ∀ [Nonempty U] (i : Fin r),
    0 ≤ C.ord (((Λ.frame x)⁻¹.1 *ᵥ rationalVecEquiv U v) i) (x : C)}
  zero_mem' x hx _ i := by simp
  add_mem' {v₁ v₂} hv₁ hv₂ x hx _ i := by
    rw [map_add, Matrix.mulVec_add, Pi.add_apply]
    set a := ((Λ.frame x)⁻¹.1 *ᵥ rationalVecEquiv U v₁) i
    set b := ((Λ.frame x)⁻¹.1 *ᵥ rationalVecEquiv U v₂) i
    rcases eq_or_ne (a + b) 0 with hab | hab
    · simp [hab]
    exact le_trans (le_min (hv₁ x hx i) (hv₂ x hx i)) (C.ord_add hab)
  smul_mem' a {v} hv x hx _ i := by
    set w := ((Λ.frame x)⁻¹.1 *ᵥ rationalVecEquiv U v) i
    have hsmul : ((Λ.frame x)⁻¹.1 *ᵥ rationalVecEquiv U (a • v)) i =
        C.germToFunctionField U a * w := by
      rw [map_smul, Matrix.mulVec_smul, Pi.smul_apply]; rfl
    rw [hsmul]
    rcases eq_or_ne (C.germToFunctionField U a) 0 with ha | ha
    · simp [ha]
    rcases eq_or_ne w 0 with hw | hw
    · simp [hw]
    rw [C.ord_mul ha hw]
    exact add_nonneg (Scheme.ord_germToFunctionField_nonneg a hx) (hv x hx i)

/-- Membership in `Λ.sections U` on a nonempty open `U` is integrality of `(Λ.frame x)⁻¹ *ᵥ v`
at all codimension-one points `x ∈ U`. -/
lemma mem_sections_iff {r : ℕ} {Λ : BundleLattice C r} {U : C.Opens} [Nonempty U]
    {v : Γ(rationalVec C r, U)} :
    v ∈ Λ.sections U ↔ ∀ (x : CodimensionOnePoint C), (x : C) ∈ U → ∀ i : Fin r,
      0 ≤ C.ord (((Λ.frame x)⁻¹.1 *ᵥ rationalVecEquiv U v) i) (x : C) :=
  ⟨fun h x hx i ↦ h x hx i, fun h x hx _ i ↦ h x hx i⟩

/-- The lattice `Λ` as a `SheafOfModules.Submodule` of `rationalVec C r`. -/
def submodule {r : ℕ} (Λ : BundleLattice C r) : (rationalVec C r).Submodule where
  obj U := Λ.sections U.unop
  map {U V} f v hv x hx _ i := by
    have : Nonempty U.unop := ⟨⟨x, f.unop.le hx⟩⟩
    rw [show rationalVecEquiv V.unop ((rationalVec C r).val.restrictₛₗ f v) =
      rationalVecEquiv U.unop v from rationalVecEquiv_map f.unop v]
    exact hv x (f.unop.le hx) i
  isSheaf {U} v hv x hx _ i := by
    obtain ⟨V, f, hfV, hxV⟩ := hv (x : C) hx
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have hfV' : (rationalVec C r).presheaf.map f.op v ∈ Λ.sections V := hfV
    have hmap : rationalVecEquiv V ((rationalVec C r).presheaf.map f.op v) =
        rationalVecEquiv U.unop v := rationalVecEquiv_map f v
    have h := (mem_sections_iff.mp hfV') x hxV i
    rwa [hmap] at h

@[simp]
lemma submodule_obj_unop {r : ℕ} (Λ : BundleLattice C r) (U : C.Opensᵒᵖ) :
    Λ.submodule.toSubmodule.obj U = Λ.sections U.unop := by
  induction U using Opposite.rec; rfl

/-- The sheaf of `𝒪_C`-modules attached to a bundle lattice `Λ`. -/
def toSheaf {r : ℕ} (Λ : BundleLattice C r) : C.Modules :=
  Λ.submodule.toSheafOfModules

/-- Canonical monomorphism `Λ.toSheaf ⟶ rationalVec C r`. -/
def ι {r : ℕ} (Λ : BundleLattice C r) : Λ.toSheaf ⟶ rationalVec C r :=
  Λ.submodule.ι

/-- The canonical morphism `Λ.ι : Λ.toSheaf ⟶ rationalVec C r` is a monomorphism. -/
instance instMonoIota {r : ℕ} (Λ : BundleLattice C r) : Mono Λ.ι :=
  SheafOfModules.Submodule.instMonoι Λ.submodule

/-- Construct a section of `Λ.toSheaf` over `U` from a rational vector section lying in
`Λ.sections U`. -/
def sectionMk {r : ℕ} (Λ : BundleLattice C r) {U : C.Opens} (v : Γ(rationalVec C r, U))
    (hv : v ∈ Λ.sections U) : Γ(Λ.toSheaf, U) :=
  ⟨v, hv⟩

@[simp]
lemma ι_app_sectionMk {r : ℕ} (Λ : BundleLattice C r) {U : C.Opens} (v : Γ(rationalVec C r, U))
    (hv : v ∈ Λ.sections U) :
    Scheme.Modules.Hom.app Λ.ι U (Λ.sectionMk v hv) = v := rfl

/-- The image of a section of `Λ.toSheaf` under `Λ.ι` lies in `Λ.sections U`. -/
lemma ι_app_mem {r : ℕ} (Λ : BundleLattice C r) (U : C.Opens) (s : Γ(Λ.toSheaf, U)) :
    Scheme.Modules.Hom.app Λ.ι U s ∈ Λ.sections U :=
  Λ.submodule.toSubmodule.ι_app_mem (op U) s

/-- The section map of `Λ.ι` over any open `U` is injective. -/
lemma ι_app_injective {r : ℕ} (Λ : BundleLattice C r) (U : C.Opens) :
    Function.Injective (Scheme.Modules.Hom.app Λ.ι U) :=
  PresheafOfModules.injective_of_mono Λ.submodule.toSubmodule.ι (op U)

/-- Coordinate vector in `Fin r → K` of a section of `Λ.toSheaf` over a nonempty open `U`. -/
def sectionVec {r : ℕ} (Λ : BundleLattice C r) (U : C.Opens) [Nonempty U] (s : Γ(Λ.toSheaf, U)) :
    Fin r → C.functionField :=
  rationalVecEquiv U (Scheme.Modules.Hom.app Λ.ι U s)

/-- Sections of `Λ.toSheaf` over a nonempty open `U` are determined by `Λ.sectionVec U`. -/
lemma sectionVec_injective {r : ℕ} (Λ : BundleLattice C r) (U : C.Opens) [Nonempty U] :
    Function.Injective (Λ.sectionVec U) :=
  (rationalVecEquiv U).injective.comp (Λ.ι_app_injective U)

@[simp]
lemma sectionVec_zero {r : ℕ} (Λ : BundleLattice C r) (U : C.Opens) [Nonempty U] :
    Λ.sectionVec U 0 = 0 := by simp [sectionVec]

@[simp]
lemma sectionVec_add {r : ℕ} (Λ : BundleLattice C r) (U : C.Opens) [Nonempty U]
    (s t : Γ(Λ.toSheaf, U)) :
    Λ.sectionVec U (s + t) = Λ.sectionVec U s + Λ.sectionVec U t := by simp [sectionVec]

@[simp]
lemma sectionVec_smul {r : ℕ} (Λ : BundleLattice C r) (U : C.Opens) [Nonempty U]
    (a : Γ(C, U)) (s : Γ(Λ.toSheaf, U)) :
    Λ.sectionVec U (a • s) = C.germToFunctionField U a • Λ.sectionVec U s := by
  unfold sectionVec; rw [Scheme.Modules.Hom.app_smul, map_smul]; rfl

/-- `Λ.sectionVec U` commutes with finite sums of sections. -/
lemma sectionVec_sum {r : ℕ} {ι : Type*} (Λ : BundleLattice C r) (U : C.Opens) [Nonempty U]
    (S : Finset ι) (f : ι → Γ(Λ.toSheaf, U)) :
    Λ.sectionVec U (∑ j ∈ S, f j) = ∑ j ∈ S, Λ.sectionVec U (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sectionVec_add, ih]

/-- `Λ.sectionVec` is invariant under restriction between nonempty opens. -/
lemma sectionVec_map {r : ℕ} (Λ : BundleLattice C r) {U V : C.Opens} [Nonempty U] [Nonempty V]
    (i : V ⟶ U) (s : Γ(Λ.toSheaf, U)) :
    Λ.sectionVec V (Λ.toSheaf.presheaf.map i.op s) = Λ.sectionVec U s := by
  unfold sectionVec
  have hnat : Scheme.Modules.Hom.app Λ.ι V (Λ.toSheaf.presheaf.map i.op s) =
      (rationalVec C r).presheaf.map i.op (Scheme.Modules.Hom.app Λ.ι U s) :=
    NatTrans.naturality_apply Λ.ι.mapPresheaf i.op s
  rw [hnat, rationalVecEquiv_map]

/-- For every section `s` of `Λ.toSheaf` over `U`, `(Λ.frame x)⁻¹ *ᵥ Λ.sectionVec U s` has
nonnegative order at every codimension-one point `x ∈ U`. -/
lemma sectionVec_ord_nonneg {r : ℕ} (Λ : BundleLattice C r) {U : C.Opens} [Nonempty U]
    (s : Γ(Λ.toSheaf, U)) {x : CodimensionOnePoint C} (hx : (x : C) ∈ U) (i : Fin r) :
    0 ≤ C.ord (((Λ.frame x)⁻¹.1 *ᵥ Λ.sectionVec U s) i) (x : C) :=
  (mem_sections_iff.mp (Λ.ι_app_mem U s)) x hx i

/-- Two lattices with unimodular transition matrix `(Λ₁.frame x)⁻¹ * Λ₂.frame x` at every
codimension-one point define the same submodule of `rationalVec C r`. -/
lemma submodule_eq_of_unimodular {r : ℕ} {Λ₁ Λ₂ : BundleLattice C r}
    (h : ∀ x : CodimensionOnePoint C, IsUnimodularAt ((Λ₁.frame x)⁻¹ * Λ₂.frame x) x) :
    Λ₁.submodule = Λ₂.submodule := by
  ext U v
  rw [submodule_obj_unop, submodule_obj_unop]
  constructor
  · intro hv x hx _
    rw [show (Λ₂.frame x)⁻¹.1 *ᵥ rationalVecEquiv U.unop v =
      ((Λ₁.frame x)⁻¹ * Λ₂.frame x)⁻¹.1 *ᵥ ((Λ₁.frame x)⁻¹.1 *ᵥ rationalVecEquiv U.unop v) by
      rw [Matrix.mulVec_mulVec]; congr 1; simp]
    exact (forall_ord_mulVec_nonneg_iff (isUnimodularAt_inv (h x)) _).mpr
      (mem_sections_iff.mp hv x hx)
  · intro hv x hx _
    rw [show (Λ₁.frame x)⁻¹.1 *ᵥ rationalVecEquiv U.unop v =
      ((Λ₁.frame x)⁻¹ * Λ₂.frame x).1 *ᵥ ((Λ₂.frame x)⁻¹.1 *ᵥ rationalVecEquiv U.unop v) by
      rw [Matrix.mulVec_mulVec]; congr 1; simp]
    exact (forall_ord_mulVec_nonneg_iff (h x) _).mpr (mem_sections_iff.mp hv x hx)

/-- Two lattices with unimodular transition matrix everywhere have isomorphic sheaves. -/
def isoOfUnimodular {r : ℕ} {Λ₁ Λ₂ : BundleLattice C r}
    (h : ∀ x : CodimensionOnePoint C, IsUnimodularAt ((Λ₁.frame x)⁻¹ * Λ₂.frame x) x) :
    Λ₁.toSheaf ≅ Λ₂.toSheaf :=
  eqToIso (congrArg SheafOfModules.Submodule.toSheafOfModules (submodule_eq_of_unimodular h))

/-- Two lattices with unimodular transition matrix everywhere have the same determinant divisor. -/
lemma detDivisor_eq_of_unimodular {r : ℕ} {Λ₁ Λ₂ : BundleLattice C r}
    (h : ∀ x : CodimensionOnePoint C, IsUnimodularAt ((Λ₁.frame x)⁻¹ * Λ₂.frame x) x) :
    Λ₁.detDivisor = Λ₂.detDivisor := by
  ext x
  change -C.ord (Λ₁.frame x).1.det (x : C) = -C.ord (Λ₂.frame x).1.det (x : C)
  rw [show (Λ₂.frame x).1 = (Λ₁.frame x).1 * ((Λ₁.frame x)⁻¹ * Λ₂.frame x).1 by simp,
    Matrix.det_mul, C.ord_mul (det_gl_ne_zero _) (det_gl_ne_zero _),
    ord_det_eq_zero_of_isUnimodularAt (h x), add_zero]

/-! ### Section 2: Local Trivializations and Constant-Rank Bundle `toFixedRank` -/

/-- Over an open `U` where `g₀⁻¹ * Λ.frame x` is unimodular at every codimension-one point
`x ∈ U`, the `j`-th column of `g₀` is a section of `Λ.toSheaf` over `U`. -/
def frameColSection {r : ℕ} (Λ : BundleLattice C r) {U : C.Opens} (g₀ : GL (Fin r) C.functionField)
    (hU : ∀ x : CodimensionOnePoint C, (x : C) ∈ U → IsUnimodularAt (g₀⁻¹ * Λ.frame x) x)
    (j : Fin r) : Γ(Λ.toSheaf, U) := by
  classical
  exact if hne : Nonempty U then
    have : Nonempty U := hne
    Λ.sectionMk ((rationalVecEquiv U).symm fun i ↦ g₀.1 i j) <|
      mem_sections_iff.mpr fun x hx ↦ by
        have hvec : (Λ.frame x)⁻¹.1 *ᵥ rationalVecEquiv U
            ((rationalVecEquiv U).symm fun i ↦ g₀.1 i j) =
            (g₀⁻¹ * Λ.frame x)⁻¹.1 *ᵥ Pi.single j 1 := by
          rw [LinearEquiv.apply_symm_apply]
          ext i
          rw [show (g₀⁻¹ * Λ.frame x)⁻¹.1 = (Λ.frame x)⁻¹.1 * g₀.1 by simp [mul_inv_rev],
            Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
          simp [Matrix.mul_apply, Pi.single_apply]
        rw [hvec]
        refine ord_mulVec_nonneg (isUnimodularAt_inv (hU x hx)).1 fun k ↦ ?_
        by_cases hkj : k = j <;> simp [hkj]
  else 0

/-- The coordinate vector of `Λ.frameColSection g₀ hU j` is the `j`-th column of `g₀`. -/
lemma sectionVec_frameColSection {r : ℕ} (Λ : BundleLattice C r) {U : C.Opens} [Nonempty U]
    (g₀ : GL (Fin r) C.functionField)
    (hU : ∀ x : CodimensionOnePoint C, (x : C) ∈ U → IsUnimodularAt (g₀⁻¹ * Λ.frame x) x)
    (j : Fin r) :
    Λ.sectionVec U (Λ.frameColSection g₀ hU j) = fun i ↦ g₀.1 i j := by
  classical
  have hne : Nonempty U := inferInstance
  simp only [sectionVec, frameColSection, hne, ↓reduceDIte, ι_app_sectionMk,
    LinearEquiv.apply_symm_apply]

/-- Over an open `U` of dimension `≤ 1` on which `g₀⁻¹ * Λ.frame x` is unimodular at every
codimension-one point, the columns of `g₀` give an explicit `Γ(C, U)`-linear trivialization
`(Fin r → Γ(C, U)) ≃ₗ[Γ(C, U)] Γ(Λ.toSheaf, U)`. -/
def sectionsEquivOfFrame {r : ℕ} (Λ : BundleLattice C r) {U : C.Opens}
    (hdim : ∀ y ∈ U, coheight y ≤ 1) (g₀ : GL (Fin r) C.functionField)
    (hU : ∀ x : CodimensionOnePoint C, (x : C) ∈ U → IsUnimodularAt (g₀⁻¹ * Λ.frame x) x) :
    (Fin r → Γ(C, U)) ≃ₗ[Γ(C, U)] Γ(Λ.toSheaf, U) :=
  LinearEquiv.ofBijective
    { toFun := fun a ↦ ∑ j : Fin r, a j • Λ.frameColSection g₀ hU j
      map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by simp [Finset.smul_sum, smul_smul] }
    (by
      rcases isEmpty_or_nonempty U with hempty | hne
      · have hbot : U = ⊥ := by
          ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
        have hsubR : Subsingleton Γ(C, U) := by
          subst hbot
          have ht : IsTerminal (C.sheaf.obj.obj (op (⊥ : C.Opens))) :=
            TopCat.Sheaf.isTerminalOfEmpty C.sheaf
          refine ⟨fun x y ↦ ?_⟩
          have heq : ∀ z : Γ(C, (⊥ : C.Opens)), z = 0 := fun z ↦ by
            let ev (w : Γ(C, (⊥ : C.Opens))) :
                CommRingCat.of (ULift.{u} (Polynomial ℤ)) ⟶ C.sheaf.obj.obj (op (⊥ : C.Opens)) :=
              CommRingCat.ofHom
                ((Polynomial.eval₂RingHom (Int.castRingHom _) w).comp ULift.ringEquiv.toRingHom)
            have h := ConcreteCategory.congr_hom (ht.hom_ext (ev z) (ev 0)) (ULift.up Polynomial.X)
            change Polynomial.eval₂ (Int.castRingHom _) z Polynomial.X =
              Polynomial.eval₂ (Int.castRingHom _) 0 Polynomial.X at h
            simpa only [Polynomial.eval₂_X] using h
          rw [heq x, heq y]
        have hsubV : Subsingleton Γ(rationalVec C r, U) := subsingleton_rationalVec U hbot
        have hsubΛ : Subsingleton Γ(Λ.toSheaf, U) := (Λ.ι_app_injective U).subsingleton
        exact ⟨fun _ _ _ ↦ Pi.instSubsingleton.elim _ _, fun _ ↦ ⟨0, hsubΛ.elim _ _⟩⟩
      · constructor
        · intro a b hab
          have hvec : Λ.sectionVec U (∑ j : Fin r, a j • Λ.frameColSection g₀ hU j) =
              Λ.sectionVec U (∑ j : Fin r, b j • Λ.frameColSection g₀ hU j) :=
            congrArg (Λ.sectionVec U) hab
          rw [sectionVec_sum, sectionVec_sum] at hvec
          simp only [sectionVec_smul, sectionVec_frameColSection] at hvec
          have hmul : g₀.1 *ᵥ (fun j ↦ C.germToFunctionField U (a j)) =
              g₀.1 *ᵥ (fun j ↦ C.germToFunctionField U (b j)) := by
            ext i
            have hi := congrFun hvec i
            simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
          have hgerm := congrArg (g₀⁻¹.1.mulVec) hmul
          simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at hgerm
          funext j
          exact C.germToFunctionField_injective U (congrFun hgerm j)
        · intro s
          let w : Fin r → C.functionField := g₀⁻¹.1 *ᵥ Λ.sectionVec U s
          have hw_ord : ∀ j : Fin r, ∀ x : CodimensionOnePoint C, (x : C) ∈ U →
              0 ≤ C.ord (w j) (x : C) := by
            intro j x hx
            have hsw : w = (g₀⁻¹ * Λ.frame x).1 *ᵥ ((Λ.frame x)⁻¹.1 *ᵥ Λ.sectionVec U s) := by
              rw [Matrix.mulVec_mulVec, Units.val_mul, Matrix.mul_assoc, Units.mul_inv,
                Matrix.mul_one]
            rw [hsw]
            exact ord_mulVec_nonneg (hU x hx).1 (Λ.sectionVec_ord_nonneg s hx) j
          have hex : ∀ j : Fin r, ∃ a : Γ(C, U), C.germToFunctionField U a = w j :=
            fun j ↦ Scheme.exists_germToFunctionField_eq_of_ord_nonneg
              (fun _ _ ↦ inferInstance) hdim (hw_ord j)
          choose a ha using hex
          refine ⟨a, Λ.sectionVec_injective U ?_⟩
          change Λ.sectionVec U (∑ j : Fin r, a j • Λ.frameColSection g₀ hU j) = Λ.sectionVec U s
          rw [sectionVec_sum]
          simp only [sectionVec_smul, sectionVec_frameColSection]
          ext i
          have hsum : (∑ j : Fin r, C.germToFunctionField U (a j) • fun k ↦ g₀.1 k j) i =
              (g₀.1 *ᵥ w) i := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ha, Matrix.mulVec,
              dotProduct, mul_comm]
          rw [hsum, show g₀.1 *ᵥ w = Λ.sectionVec U s by
            simp [w, Matrix.mulVec_mulVec]] )

/-- Explicit evaluation of `Λ.sectionsEquivOfFrame` on a coefficient tuple. -/
lemma sectionsEquivOfFrame_apply {r : ℕ} (Λ : BundleLattice C r) {U : C.Opens}
    (hdim : ∀ y ∈ U, coheight y ≤ 1) (g₀ : GL (Fin r) C.functionField)
    (hU : ∀ x : CodimensionOnePoint C, (x : C) ∈ U → IsUnimodularAt (g₀⁻¹ * Λ.frame x) x)
    (a : Fin r → Γ(C, U)) :
    Λ.sectionsEquivOfFrame hdim g₀ hU a = ∑ j : Fin r, a j • Λ.frameColSection g₀ hU j := rfl

/-- Explicit local trivialization `free (ULift (Fin r)) ≅ Λ.toSheaf.over U` on any open `U`
of dimension `≤ 1` where `g₀⁻¹ * Λ.frame x` is unimodular at every codimension-one point. -/
def trivializeOver {r : ℕ} (Λ : BundleLattice C r) {U : C.Opens}
    (hdim : ∀ y ∈ U, coheight y ≤ 1) (g₀ : GL (Fin r) C.functionField)
    (hU : ∀ x : CodimensionOnePoint C, (x : C) ∈ U → IsUnimodularAt (g₀⁻¹ * Λ.frame x) x) :
    _root_.SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
      (Λ.toSheaf : SheafOfModules C.ringCatSheaf).over U := by
  let M : SheafOfModules C.ringCatSheaf := Λ.toSheaf
  let colSec (j : Fin r) : M.val.obj (op U) := Λ.frameColSection g₀ hU j
  let cols : ULift.{u} (Fin r) → (M.over U).sections :=
    fun k ↦ (M.overSectionsEquiv U).symm (colSec k.down)
  let φ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin r)) ⟶
      M.over U :=
    (_root_.SheafOfModules.freeHomEquiv (M.over U)).symm cols
  have : IsIso φ := by
    rw [← isIso_iff_of_reflects_iso _ (_root_.SheafOfModules.forget _)]
    have happ : ∀ W : (Over U)ᵒᵖ, IsIso (φ.val.app W) := fun W ↦ by
      induction W using Opposite.rec with | op Y =>
      rw [ConcreteCategory.isIso_iff_bijective]
      let V : C.Opens := Y.left
      have hVU : V ≤ U := Y.hom.le
      have hdimV : ∀ y ∈ V, coheight y ≤ 1 := fun y hy ↦ hdim y (hVU hy)
      have hV : ∀ x : CodimensionOnePoint C, (x : C) ∈ V → IsUnimodularAt (g₀⁻¹ * Λ.frame x) x :=
        fun x hx ↦ hU x (hVU hx)
      have hcol_res : ∀ j : Fin r, (cols (ULift.up j)).eval (op Y) = Λ.frameColSection g₀ hV j := by
        intro j
        dsimp only [cols]
        rw [SheafOfModules.overSectionsEquiv_symm_apply_eval]
        rcases isEmpty_or_nonempty V with hempty | hneV
        · have hbot : V = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
          have hsubV := subsingleton_rationalVec (C := C) (r := r) V hbot
          exact (Λ.ι_app_injective V).subsingleton.elim _ _
        · have : Nonempty U := ⟨⟨hneV.some.1, hVU hneV.some.2⟩⟩
          apply Λ.sectionVec_injective V
          change Λ.sectionVec V (Λ.toSheaf.presheaf.map Y.hom.op (Λ.frameColSection g₀ hU j)) =
            Λ.sectionVec V (Λ.frameColSection g₀ hV j)
          rw [Λ.sectionVec_map Y.hom, Λ.sectionVec_frameColSection, Λ.sectionVec_frameColSection]
      let b := TauCeti.SheafOfModules.freeBasis (R := C.sheaf.over U) (ULift.{u} (Fin r)) (op Y)
      let eSec := Λ.sectionsEquivOfFrame hdimV g₀ hV
      let ψ : ((_root_.SheafOfModules.free (R := C.ringCatSheaf.over U)
          (ULift.{u} (Fin r))).val.obj (op Y) : Type u) ≃ Γ(Λ.toSheaf, V) :=
        b.equivFun.toEquiv.trans ((Equiv.arrowCongr Equiv.ulift (Equiv.refl _)).trans eSec.toEquiv)
      have hfun : (φ.val.app (op Y) : _ → _) = ψ := funext fun c ↦ by
        let a : ULift.{u} (Fin r) → (C.ringCatSheaf.over U).obj.obj (op Y) :=
          fun k ↦ b.equivFun c k
        have hc : c = ∑ k : ULift.{u} (Fin r),
            a k • (_root_.SheafOfModules.freeSection k).eval (op Y) := by
          conv_lhs => rw [← b.sum_repr c]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hb : b k = (_root_.SheafOfModules.freeSection k).eval (op Y) :=
            TauCeti.SheafOfModules.freeBasis_apply (R := C.sheaf.over U) (ULift.{u} (Fin r))
              (op Y) k
          rw [hb]; rfl
        conv_lhs => rw [hc]
        rw [TauCeti.SheafOfModules.freeHomEquiv_symm_val_app_sum_smul]
        let aV (j : Fin r) : Γ(C, V) := a (ULift.up j)
        change ∑ k : ULift.{u} (Fin r), a k • (cols k).eval (op Y) =
          ∑ j : Fin r, aV j • Λ.frameColSection g₀ hV j
        rw [← Equiv.sum_comp Equiv.ulift.symm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Equiv.ulift_symm_apply, hcol_res j]; rfl
      rw [hfun]
      exact ψ.bijective
    exact (PresheafOfModules.isoMk (fun W ↦ asIso (φ.val.app W))
      fun _ _ f ↦ φ.val.naturality f).isIso_hom
  exact asIso φ

end BundleLattice

end BundleLatticeDef

namespace BundleLattice

section OpenCompl

variable {C : Scheme.{u}}

/-- On a scheme of dimension `≤ 1`, the complement of any finite set of codimension-one points
is open. -/
def openComplFinset (hdim : ∀ y : C, coheight y ≤ 1) (S : Finset (CodimensionOnePoint C)) :
    C.Opens :=
  ⟨((fun x : CodimensionOnePoint C ↦ (x : C)) '' (S : Set (CodimensionOnePoint C)))ᶜ, by
    rw [isOpen_compl_iff]
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S _ ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union]
      exact (isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hdim x.property).union
        ih⟩

/-- A point `y : C` lies in `openComplFinset hdim S` iff it is distinct from every `x ∈ S`. -/
lemma mem_openComplFinset_iff (hdim : ∀ y : C, coheight y ≤ 1)
    (S : Finset (CodimensionOnePoint C)) (y : C) :
    y ∈ openComplFinset hdim S ↔ ∀ x ∈ S, (x : C) ≠ y := by
  change y ∉ (fun x : CodimensionOnePoint C ↦ (x : C)) '' (S : Set (CodimensionOnePoint C)) ↔ _
  simp only [Set.mem_image, Finset.mem_coe, not_exists, not_and]

end OpenCompl

section CurveBundle

variable {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
  [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]

/-- Near any codimension-one point `x₀`, `Λ.frame x₀` gives a unimodular trivialization on an
open neighborhood `U` of `x₀`. -/
lemma exists_frame_open_at (hdim : ∀ y : C, coheight y ≤ 1) {r : ℕ}
    (Λ : BundleLattice C r) (x₀ : CodimensionOnePoint C) :
    ∃ (U : C.Opens) (_ : (x₀ : C) ∈ U),
      ∀ x : CodimensionOnePoint C, (x : C) ∈ U →
        IsUnimodularAt ((Λ.frame x₀)⁻¹ * Λ.frame x) x := by
  classical
  let S := Λ.finite_nonunimodular.toFinset
  let T := (finite_not_isUnimodularAt (C := C) (Λ.frame x₀)).toFinset
  let U := openComplFinset hdim ((S ∪ T).erase x₀)
  have hx₀U : (x₀ : C) ∈ U := (mem_openComplFinset_iff hdim _ _).mpr fun x hx heq ↦
    (Finset.mem_erase.mp hx).1 (Subtype.ext heq)
  refine ⟨U, hx₀U, fun x hxU ↦ ?_⟩
  by_cases hxx₀ : x = x₀
  · subst hxx₀; simp
  · rw [mem_openComplFinset_iff] at hxU
    have hΛx : IsUnimodularAt (Λ.frame x) x := by
      by_contra h; exact hxU x (Finset.mem_erase.mpr
        ⟨hxx₀, Finset.mem_union_left T (Λ.finite_nonunimodular.mem_toFinset.mpr h)⟩) rfl
    have hg₀x : IsUnimodularAt (Λ.frame x₀) x := by
      by_contra h; exact hxU x (Finset.mem_erase.mpr ⟨hxx₀, Finset.mem_union_right S
        ((finite_not_isUnimodularAt (C := C) (Λ.frame x₀)).mem_toFinset.mpr h)⟩) rfl
    exact isUnimodularAt_mul (isUnimodularAt_inv hg₀x) hΛx

/-- Every point `y` of a curve has an open neighborhood `U` and a frame `g₀ ∈ GL_r(K)` such that
`g₀⁻¹ * Λ.frame x` is unimodular at every codimension-one point `x ∈ U`. -/
lemma exists_mem_trivializing_open (hdim : ∀ y : C, coheight y ≤ 1) {r : ℕ}
    (Λ : BundleLattice C r) (y : C) :
    ∃ (U : C.Opens) (_ : y ∈ U) (g₀ : GL (Fin r) C.functionField),
      ∀ x : CodimensionOnePoint C, (x : C) ∈ U → IsUnimodularAt (g₀⁻¹ * Λ.frame x) x := by
  classical
  let S := Λ.finite_nonunimodular.toFinset
  by_cases hy : ∃ x₀ ∈ S, (x₀ : C) = y
  · obtain ⟨x₀, _, rfl⟩ := hy
    obtain ⟨U, hx₀U, hU⟩ := Λ.exists_frame_open_at hdim x₀
    exact ⟨U, hx₀U, Λ.frame x₀, hU⟩
  · refine ⟨openComplFinset hdim S, (mem_openComplFinset_iff hdim _ _).mpr fun x hx h ↦
        hy ⟨x, hx, h⟩, 1, fun x hxU ↦ ?_⟩
    rw [mem_openComplFinset_iff] at hxU
    have hΛx : IsUnimodularAt (Λ.frame x) x := by
      by_contra h; exact hxU x (Λ.finite_nonunimodular.mem_toFinset.mpr h) rfl
    simpa using hΛx

/-- The sheaf `Λ.toSheaf` of a bundle lattice on a curve is finite locally free. -/
theorem isFiniteLocallyFree_toSheaf (hdim : ∀ y : C, coheight y ≤ 1) {r : ℕ}
    (Λ : BundleLattice C r) : Scheme.Modules.isFiniteLocallyFree C Λ.toSheaf := by
  let M : SheafOfModules C.ringCatSheaf := Λ.toSheaf
  refine (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType M).mpr ?_
  choose U hyU g₀ hU using fun y : C ↦ Λ.exists_mem_trivializing_open hdim y
  let e (y : C) : _root_.SheafOfModules.free (R := C.ringCatSheaf.over (U y)) (ULift.{u} (Fin r)) ≅
      M.over (U y) := Λ.trivializeOver (fun z _ ↦ hdim z) (g₀ y) (hU y)
  let q : SheafOfModules.LocalGeneratorsData.{u} (R := C.ringCatSheaf) M :=
    { I := C, X := U
      coversTop := (Opens.coversTop_iff _ _).mpr
        (TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hyU y⟩))
      generators y := (_root_.SheafOfModules.free.generatingSections (ULift.{u} (Fin r))).ofEpi
        (e y).hom }
  refine ⟨q, ?_, ?_⟩
  · constructor; intro y
    exact (_root_.SheafOfModules.free.generatingSections (ULift.{u} (Fin r))).isIso_ofEpi_π
      (e y).hom inferInstance
  · constructor; intro y
    exact ⟨by change Finite (ULift.{u} (Fin r)); infer_instance⟩

/-- The sheaf `Λ.toSheaf` of a bundle lattice on a curve, packaged as a constant-rank vector
bundle `FixedRank C r`. -/
def toFixedRank (hdim : ∀ y : C, coheight y ≤ 1) {r : ℕ} (Λ : BundleLattice C r) :
    FixedRank C r :=
  ⟨⟨Λ.toSheaf, Λ.isFiniteLocallyFree_toSheaf hdim⟩, (isConstantRank_iff _ _).mpr fun y ↦ by
    obtain ⟨U, hyU, g₀, hU⟩ := Λ.exists_mem_trivializing_open hdim y
    let e := Λ.trivializeOver (fun z _ ↦ hdim z) g₀ hU
    let σ := (_root_.SheafOfModules.free.generatingSections (ULift.{u} (Fin r))).ofEpi e.hom
    have : IsIso σ.π :=
      (_root_.SheafOfModules.free.generatingSections (ULift.{u} (Fin r))).isIso_ofEpi_π
        e.hom inferInstance
    rw [FiniteLocallyFreeSheaf.rank_apply_eq_natCard
      ⟨Λ.toSheaf, Λ.isFiniteLocallyFree_toSheaf hdim⟩ hyU σ,
      SheafOfModules.GeneratingSections.ofEpi_I]
    change Nat.card (ULift.{u} (Fin r)) = r
    simp⟩

@[simp]
lemma toFixedRank_obj_obj (hdim : ∀ y : C, coheight y ≤ 1) {r : ℕ} (Λ : BundleLattice C r) :
    (Λ.toFixedRank hdim).obj.obj = Λ.toSheaf := rfl

/-- The trivial bundle lattice realizes the free bundle `FixedRank.free C r`. -/
def trivialIsoFree (hdim : ∀ y : C, coheight y ≤ 1) (r : ℕ) :
    (FixedRank.free C r).obj.obj ≅ (trivial C r).toSheaf := by
  let M : SheafOfModules C.ringCatSheaf := (trivial C r).toSheaf
  let cols : ULift.{u} (Fin r) → M.sections :=
    fun k ↦ ⟨fun U ↦ (trivial C r).frameColSection (U := U.unop) 1 (fun _ _ ↦ by simp) k.down,
      fun {U V} f ↦ by
        rcases isEmpty_or_nonempty V.unop with hempty | hneV
        · have hbot : V.unop = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
          have hsubV := subsingleton_rationalVec (C := C) (r := r) V.unop hbot
          exact ((trivial C r).ι_app_injective V.unop).subsingleton.elim _ _
        · have : Nonempty U.unop := ⟨⟨hneV.some.1, f.unop.le hneV.some.2⟩⟩
          apply (trivial C r).sectionVec_injective V.unop
          change (trivial C r).sectionVec V.unop ((trivial C r).toSheaf.presheaf.map f.unop.op _) =
            (trivial C r).sectionVec V.unop _
          rw [(trivial C r).sectionVec_map f.unop, (trivial C r).sectionVec_frameColSection,
            (trivial C r).sectionVec_frameColSection]⟩
  let φ : _root_.SheafOfModules.free (R := C.ringCatSheaf) (ULift.{u} (Fin r)) ⟶ M :=
    (_root_.SheafOfModules.freeHomEquiv M).symm cols
  have : IsIso φ := by
    rw [← isIso_iff_of_reflects_iso _ (_root_.SheafOfModules.forget _)]
    have happ : ∀ W : C.Opensᵒᵖ, IsIso (φ.val.app W) := fun W ↦ by
      rw [ConcreteCategory.isIso_iff_bijective]
      let b := TauCeti.SheafOfModules.freeBasis (R := C.sheaf) (ULift.{u} (Fin r)) W
      have hV : ∀ x : CodimensionOnePoint C, (x : C) ∈ W.unop →
          IsUnimodularAt ((1 : GL (Fin r) C.functionField)⁻¹ * (trivial C r).frame x) x :=
        fun _ _ ↦ by simp
      let eSec := (trivial C r).sectionsEquivOfFrame (fun y _ ↦ hdim y) 1 hV
      let ψ : ((_root_.SheafOfModules.free (R := C.ringCatSheaf)
          (ULift.{u} (Fin r))).val.obj W : Type u) ≃ Γ((trivial C r).toSheaf, W.unop) :=
        b.equivFun.toEquiv.trans ((Equiv.arrowCongr Equiv.ulift (Equiv.refl _)).trans eSec.toEquiv)
      have hfun : (φ.val.app W : _ → _) = ψ := funext fun c ↦ by
        let a : ULift.{u} (Fin r) → C.ringCatSheaf.obj.obj W := fun k ↦ b.equivFun c k
        have hc : c = ∑ k : ULift.{u} (Fin r),
            a k • (_root_.SheafOfModules.freeSection k).eval W := by
          conv_lhs => rw [← b.sum_repr c]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hb : b k = (_root_.SheafOfModules.freeSection k).eval W :=
            TauCeti.SheafOfModules.freeBasis_apply (R := C.sheaf) (ULift.{u} (Fin r)) W k
          rw [hb]; rfl
        conv_lhs => rw [hc]
        rw [TauCeti.SheafOfModules.freeHomEquiv_symm_val_app_sum_smul]
        let aW (j : Fin r) : Γ(C, W.unop) := a (ULift.up j)
        change ∑ k : ULift.{u} (Fin r), a k • (cols k).eval W =
          ∑ j : Fin r, aW j • (trivial C r).frameColSection 1 hV j
        rw [← Equiv.sum_comp Equiv.ulift.symm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Equiv.ulift_symm_apply]; rfl
      rw [hfun]
      exact ψ.bijective
    exact (PresheafOfModules.isoMk (fun W ↦ asIso (φ.val.app W))
      fun _ _ f ↦ φ.val.naturality f).isIso_hom
  let e : _root_.SheafOfModules.free (R := C.ringCatSheaf) (ULift.{u} (Fin r)) ≅ M := asIso φ
  exact eqToIso (by rw [FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj]) ≪≫ e

/-- Global basis change `P * Λ.frame x` of a bundle lattice by `P ∈ GL_r(K)`. -/
def leftMul {r : ℕ} (Λ : BundleLattice C r) (P : GL (Fin r) C.functionField) :
    BundleLattice C r where
  frame x := P * Λ.frame x
  finite_nonunimodular := by
    have hsub : {x : CodimensionOnePoint C | ¬ IsUnimodularAt (P * Λ.frame x) x} ⊆
        {x : CodimensionOnePoint C | ¬ IsUnimodularAt P x} ∪
          {x : CodimensionOnePoint C | ¬ IsUnimodularAt (Λ.frame x) x} := by
      intro x hx
      by_contra h
      rw [Set.mem_union, not_or] at h
      exact hx (isUnimodularAt_mul (not_not.mp h.1) (not_not.mp h.2))
    exact ((finite_not_isUnimodularAt (C := C) P).union Λ.finite_nonunimodular).subset hsub

@[simp]
lemma leftMul_frame {r : ℕ} (Λ : BundleLattice C r) (P : GL (Fin r) C.functionField)
    (x : CodimensionOnePoint C) : (Λ.leftMul P).frame x = P * Λ.frame x := rfl

/-- Left multiplication by `P ∈ GL_r(K)` gives `Λ.toSheaf ≅ (Λ.leftMul P).toSheaf`. -/
def leftMulIso {r : ℕ} (Λ : BundleLattice C r) (P : GL (Fin r) C.functionField) :
    Λ.toSheaf ≅ (Λ.leftMul P).toSheaf := by
  have hmem : ∀ (U : C.Opensᵒᵖ) (s : Λ.toSheaf.val.obj U),
      (Λ.ι ≫ rationalVecMulMat P.1).val.app U s ∈ (Λ.leftMul P).submodule.toSubmodule.obj U := by
    intro U s
    rw [submodule_obj_unop]
    intro x hx _
    have hvec : rationalVecEquiv U.unop ((Λ.ι ≫ rationalVecMulMat P.1).val.app U s) =
        P.1 *ᵥ Λ.sectionVec U.unop s :=
      rationalVecEquiv_mulMat_app P.1 U.unop (Scheme.Modules.Hom.app Λ.ι U.unop s)
    rw [hvec, leftMul_frame, mul_inv_rev]
    intro i
    have hcancel : ((Λ.frame x)⁻¹ * P⁻¹).1 *ᵥ (P.1 *ᵥ Λ.sectionVec U.unop s) =
        (Λ.frame x)⁻¹.1 *ᵥ Λ.sectionVec U.unop s := by
      rw [Matrix.mulVec_mulVec]; congr 1; simp
    rw [hcancel]
    exact Λ.sectionVec_ord_nonneg s hx i
  let ψ : Λ.toSheaf ⟶ (Λ.leftMul P).toSheaf :=
    (Λ.leftMul P).submodule.lift (Λ.ι ≫ rationalVecMulMat P.1) hmem
  have : IsIso ψ := by
    refine SheafOfModules.Submodule.isIso_lift _ _ hmem (fun U s₁ s₂ h ↦ ?_) (fun U v hv ↦ ?_)
    · rcases isEmpty_or_nonempty U.unop with hempty | hne
      · have hbot : U.unop = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
        have hsubV := subsingleton_rationalVec (C := C) (r := r) U.unop hbot
        exact (Λ.ι_app_injective U.unop).subsingleton.elim s₁ s₂
      · apply Λ.sectionVec_injective U.unop
        have h1 := congrArg (rationalVecEquiv U.unop) h
        change rationalVecEquiv U.unop (Scheme.Modules.Hom.app (rationalVecMulMat P.1) U.unop
          (Scheme.Modules.Hom.app Λ.ι U.unop s₁)) =
          rationalVecEquiv U.unop (Scheme.Modules.Hom.app (rationalVecMulMat P.1) U.unop
            (Scheme.Modules.Hom.app Λ.ι U.unop s₂)) at h1
        rw [rationalVecEquiv_mulMat_app, rationalVecEquiv_mulMat_app] at h1
        have h2 := congrArg (P⁻¹.1.mulVec) h1
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
          Matrix.one_mulVec] at h2
        exact h2
    · rw [submodule_obj_unop] at hv
      rcases isEmpty_or_nonempty U.unop with hempty | hne
      · have hbot : U.unop = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
        have hsubV := subsingleton_rationalVec (C := C) (r := r) U.unop hbot
        exact ⟨0, hsubV.elim _ _⟩
      · let w : Γ(rationalVec C r, U.unop) :=
          (rationalVecEquiv U.unop).symm (P⁻¹.1 *ᵥ rationalVecEquiv U.unop v)
        have hw : w ∈ Λ.sections U.unop := mem_sections_iff.mpr fun x hx i ↦ by
          have hveq : (Λ.frame x)⁻¹.1 *ᵥ rationalVecEquiv U.unop w =
              ((Λ.leftMul P).frame x)⁻¹.1 *ᵥ rationalVecEquiv U.unop v := by
            rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, leftMul_frame, mul_inv_rev]
            rfl
          rw [hveq]
          exact (mem_sections_iff.mp hv) x hx i
        refine ⟨Λ.sectionMk w hw, (rationalVecEquiv U.unop).injective ?_⟩
        change rationalVecEquiv U.unop (Scheme.Modules.Hom.app (rationalVecMulMat P.1) U.unop w) = _
        rw [rationalVecEquiv_mulMat_app]
        simp [w, Matrix.mulVec_mulVec]
  exact asIso ψ

end CurveBundle

/-! ### Section 3: Elementary Modifications and the Degree Formula -/

section ElemModDef

variable {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]

/-- Single-point elementary modification of `Λ` at `x₀` along coordinate `j₀` by a uniformizer
`ϖ` of order `1` at `x₀`: multiplies column `j₀` of `Λ.frame x₀` by `ϖ`. -/
def elemModPoint {r : ℕ} (Λ : BundleLattice C r) (x₀ : CodimensionOnePoint C) (j₀ : Fin r)
    (ϖ : C.functionFieldˣ) : BundleLattice C r where
  frame x := by
    classical
    exact if x = x₀ then Λ.frame x₀ * diagGL (fun j ↦ if j = j₀ then ϖ else 1) else Λ.frame x
  finite_nonunimodular := by
    classical
    refine (Λ.finite_nonunimodular.union (Set.finite_singleton x₀)).subset fun x hx ↦ ?_
    by_cases h : x = x₀
    · exact Or.inr h
    · left; simpa [h] using hx

/-- At the modified point `x₀`, `elemModPoint` multiplies column `j₀` of `Λ.frame x₀` by `ϖ`. -/
lemma elemModPoint_frame_self {r : ℕ} (Λ : BundleLattice C r) (x₀ : CodimensionOnePoint C)
    (j₀ : Fin r) (ϖ : C.functionFieldˣ) :
    (Λ.elemModPoint x₀ j₀ ϖ).frame x₀ = Λ.frame x₀ * diagGL (fun j ↦ if j = j₀ then ϖ else 1) := by
  classical simp [elemModPoint]

/-- Away from `x₀`, `elemModPoint` leaves the local frame of `Λ` unchanged. -/
lemma elemModPoint_frame_ne {r : ℕ} (Λ : BundleLattice C r) {x₀ x : CodimensionOnePoint C}
    (hx : x ≠ x₀) (j₀ : Fin r) (ϖ : C.functionFieldˣ) :
    (Λ.elemModPoint x₀ j₀ ϖ).frame x = Λ.frame x := by
  classical simp [elemModPoint, hx]

variable [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]

/-- For a uniformizer `ϖ` of order `1` at `x₀`, sections of `Λ.elemModPoint x₀ j₀ ϖ` over `U`
form a submodule of `Λ.sections U`. -/
lemma elemModPoint_sections_le {r : ℕ} (Λ : BundleLattice C r) (x₀ : CodimensionOnePoint C)
    (j₀ : Fin r) {ϖ : C.functionFieldˣ} (hϖ : C.ord (ϖ : C.functionField) (x₀ : C) = 1)
    (U : C.Opens) : (Λ.elemModPoint x₀ j₀ ϖ).sections U ≤ Λ.sections U := by
  intro v hv x hx _
  by_cases hxx₀ : x = x₀
  · subst hxx₀
    have hdiag : IsIntegralMatrix (diagGL (fun j : Fin r ↦ if j = j₀ then ϖ else 1)).1 x := by
      intro i j; rw [diagGL_val]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs
        · rw [hϖ]; decide
        · simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [show (Λ.frame x)⁻¹.1 *ᵥ rationalVecEquiv U v =
        (diagGL (fun j : Fin r ↦ if j = j₀ then ϖ else 1)).1 *ᵥ
          (((Λ.elemModPoint x j₀ ϖ).frame x)⁻¹.1 *ᵥ rationalVecEquiv U v) by
      rw [Matrix.mulVec_mulVec, elemModPoint_frame_self, mul_inv_rev]; congr 1
      rw [← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]]
    exact fun i ↦ ord_mulVec_nonneg hdiag (mem_sections_iff.mp hv x hx) i
  · intro i; have h := mem_sections_iff.mp hv x hx i; rwa [elemModPoint_frame_ne Λ hxx₀] at h

/-- Local residue of the `j₀`-th coordinate of `(Λ.frame x₀)⁻¹ *ᵥ s` at `x₀`. -/
private def elemModResidueApp {r : ℕ} (Λ : BundleLattice C r) (x₀ : CodimensionOnePoint C)
    (j₀ : Fin r) (U : C.Opens) :
    Γ(Λ.toSheaf, U) →+ Γ(Scheme.skyscraperResidueField (x₀ : C), U) := by
  classical
  by_cases hx : (x₀ : C) ∈ U
  · have : Nonempty U := ⟨⟨x₀, hx⟩⟩
    have hlifts : ∀ s : Γ(Λ.toSheaf, U), ∃ a : C.presheaf.stalk (x₀ : C),
        algebraMap (C.presheaf.stalk (x₀ : C)) C.functionField a =
          ((Λ.frame x₀)⁻¹.1 *ᵥ Λ.sectionVec U s) j₀ :=
      fun s ↦ Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (Λ.sectionVec_ord_nonneg s hx j₀)
    let toRes : Γ(Λ.toSheaf, U) →+ C.residueField (x₀ : C) :=
      { toFun := fun s ↦ C.residue (x₀ : C) (hlifts s).choose
        map_zero' := by
          have h0 : (hlifts 0).choose = 0 :=
            IsFractionRing.injective (C.presheaf.stalk (x₀ : C)) C.functionField
              (by rw [(hlifts 0).choose_spec]; simp)
          rw [h0, map_zero]
        map_add' := fun s t ↦ by
          have hadd : (hlifts (s + t)).choose = (hlifts s).choose + (hlifts t).choose :=
            IsFractionRing.injective (C.presheaf.stalk (x₀ : C)) C.functionField
              (by rw [(hlifts (s + t)).choose_spec, map_add, (hlifts s).choose_spec,
                (hlifts t).choose_spec]; simp [Matrix.mulVec_add])
          rw [hadd, map_add] }
    exact (Scheme.skyscraperResidueFieldEquiv (x₀ : C) hx).symm.toAddMonoidHom.comp toRes
  · exact 0

private lemma skyscraperResidueFieldEquiv_elemModResidueApp {r : ℕ} (Λ : BundleLattice C r)
    (x₀ : CodimensionOnePoint C) (j₀ : Fin r) {U : C.Opens} [Nonempty U] (hx : (x₀ : C) ∈ U)
    (s : Γ(Λ.toSheaf, U)) {a : C.presheaf.stalk (x₀ : C)}
    (ha : algebraMap (C.presheaf.stalk (x₀ : C)) C.functionField a =
      ((Λ.frame x₀)⁻¹.1 *ᵥ Λ.sectionVec U s) j₀) :
    Scheme.skyscraperResidueFieldEquiv (x₀ : C) hx (elemModResidueApp Λ x₀ j₀ U s) =
      C.residue (x₀ : C) a := by
  classical
  simp only [elemModResidueApp, hx, ↓reduceDIte, AddMonoidHom.coe_comp,
    AddEquiv.coe_toAddMonoidHom, Function.comp_apply, AddEquiv.apply_symm_apply]
  change C.residue (x₀ : C)
    (Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (Λ.sectionVec_ord_nonneg s hx j₀)).choose =
    C.residue (x₀ : C) a
  congr 1
  exact IsFractionRing.injective (C.presheaf.stalk (x₀ : C)) C.functionField
    ((Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg
      (Λ.sectionVec_ord_nonneg s hx j₀)).choose_spec.trans ha.symm)

private lemma elemModResidueApp_naturality {r : ℕ} (Λ : BundleLattice C r)
    (x₀ : CodimensionOnePoint C) (j₀ : Fin r) {U V : C.Opens} (i : V ⟶ U)
    (s : Γ(Λ.toSheaf, U)) :
    elemModResidueApp Λ x₀ j₀ V (Λ.toSheaf.presheaf.map i.op s) =
      (Scheme.skyscraperResidueField (x₀ : C)).presheaf.map i.op
        (elemModResidueApp Λ x₀ j₀ U s) := by
  by_cases hxV : (x₀ : C) ∈ V
  · have hxU : (x₀ : C) ∈ U := i.le hxV
    have : Nonempty V := ⟨⟨x₀, hxV⟩⟩
    have : Nonempty U := ⟨⟨x₀, hxU⟩⟩
    obtain ⟨a, ha⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg
      (Λ.sectionVec_ord_nonneg s hxU j₀)
    refine (Scheme.skyscraperResidueFieldEquiv (x₀ : C) hxV).injective ?_
    rw [Scheme.skyscraperResidueFieldEquiv_map,
      skyscraperResidueFieldEquiv_elemModResidueApp Λ x₀ j₀ hxU s ha,
      skyscraperResidueFieldEquiv_elemModResidueApp Λ x₀ j₀ hxV _ (a := a)]
    rwa [Λ.sectionVec_map i]
  · have hsub := Scheme.subsingleton_skyscraperResidueField (x₀ : C) hxV
    exact hsub.elim _ _

private lemma elemModResidueApp_smul {r : ℕ} (Λ : BundleLattice C r)
    (x₀ : CodimensionOnePoint C) (j₀ : Fin r) {U : C.Opens} (c : Γ(C, U))
    (s : Γ(Λ.toSheaf, U)) :
    elemModResidueApp Λ x₀ j₀ U (c • s) = c • elemModResidueApp Λ x₀ j₀ U s := by
  by_cases hx : (x₀ : C) ∈ U
  · have : Nonempty U := ⟨⟨x₀, hx⟩⟩
    obtain ⟨a, ha⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg
      (Λ.sectionVec_ord_nonneg s hx j₀)
    refine (Scheme.skyscraperResidueFieldEquiv (x₀ : C) hx).injective ?_
    rw [Scheme.skyscraperResidueFieldEquiv_smul,
      skyscraperResidueFieldEquiv_elemModResidueApp Λ x₀ j₀ hx s ha,
      skyscraperResidueFieldEquiv_elemModResidueApp Λ x₀ j₀ hx (c • s)
        (a := C.presheaf.germ U (x₀ : C) hx c * a), map_mul]
    · exact congrArg (· * C.residue (x₀ : C) a)
        (ConcreteCategory.congr_hom (C.germ_residue (x₀ : C) hx) c)
    · rw [map_mul, C.algebraMap_germ_eq_germToFunctionField hx, ha, sectionVec_smul,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  · have hsub := Scheme.subsingleton_skyscraperResidueField (x₀ : C) hx
    exact hsub.elim _ _

/-- The residue morphism `Λ.toSheaf ⟶ κ(x₀)_{x₀}` onto the skyscraper residue sheaf at `x₀`,
reading the `j₀`-th coordinate in the local frame `Λ.frame x₀`. -/
private def elemModToSkyscraper {r : ℕ} (Λ : BundleLattice C r) (x₀ : CodimensionOnePoint C)
    (j₀ : Fin r) : Λ.toSheaf ⟶ Scheme.skyscraperResidueField (x₀ : C) :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (elemModResidueApp Λ x₀ j₀ U.unop)
      naturality {U V} i := by
        ext s
        exact elemModResidueApp_naturality Λ x₀ j₀ i.unop s }
    (fun U c s ↦ elemModResidueApp_smul Λ x₀ j₀ c s)⟩

private lemma elemModToSkyscraper_app_eq_zero_iff {r : ℕ} (Λ : BundleLattice C r)
    (x₀ : CodimensionOnePoint C) (j₀ : Fin r) {ϖ : C.functionFieldˣ}
    (hϖ : C.ord (ϖ : C.functionField) (x₀ : C) = 1) (U : C.Opens) (s : Γ(Λ.toSheaf, U)) :
    Scheme.Modules.Hom.app (elemModToSkyscraper Λ x₀ j₀) U s = 0 ↔
      Scheme.Modules.Hom.app Λ.ι U s ∈ (Λ.elemModPoint x₀ j₀ ϖ).sections U := by
  by_cases hx : (x₀ : C) ∈ U
  · have : Nonempty U := ⟨⟨x₀, hx⟩⟩
    obtain ⟨a, ha⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg
      (Λ.sectionVec_ord_nonneg s hx j₀)
    have hres : Scheme.Modules.Hom.app (elemModToSkyscraper Λ x₀ j₀) U s = 0 ↔
        a ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk (x₀ : C)) := by
      rw [← IsLocalRing.residue_eq_zero_iff,
        ← (Scheme.skyscraperResidueFieldEquiv (x₀ : C) hx).map_eq_zero_iff]
      change Scheme.skyscraperResidueFieldEquiv (x₀ : C) hx (elemModResidueApp Λ x₀ j₀ U s) = 0 ↔ _
      rw [skyscraperResidueFieldEquiv_elemModResidueApp Λ x₀ j₀ hx s ha]
      rfl
    rw [hres, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hcoord : ∀ i : Fin r,
        (((Λ.elemModPoint x₀ j₀ ϖ).frame x₀)⁻¹.1 *ᵥ Λ.sectionVec U s) i =
          (if i = j₀ then ((ϖ⁻¹ : C.functionFieldˣ) : C.functionField) else 1) *
            ((Λ.frame x₀)⁻¹.1 *ᵥ Λ.sectionVec U s) i := by
      intro i
      rw [elemModPoint_frame_self, mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]
      change ((diagGL (fun j ↦ if j = j₀ then ϖ else 1))⁻¹.1 *ᵥ
        ((Λ.frame x₀)⁻¹.1 *ᵥ Λ.sectionVec U s)) i = _
      rw [diagGL_inv_val, Matrix.mulVec_diagonal]
      split_ifs <;> simp
    have hmem_iff : Scheme.Modules.Hom.app Λ.ι U s ∈ (Λ.elemModPoint x₀ j₀ ϖ).sections U ↔
        0 ≤ C.ord (((ϖ⁻¹ : C.functionFieldˣ) : C.functionField) *
          algebraMap (C.presheaf.stalk (x₀ : C)) C.functionField a) (x₀ : C) := by
      rw [mem_sections_iff]
      constructor
      · intro h
        have hj := h x₀ hx j₀
        change 0 ≤ C.ord ((((Λ.elemModPoint x₀ j₀ ϖ).frame x₀)⁻¹.1 *ᵥ Λ.sectionVec U s) j₀) _ at hj
        rw [hcoord j₀, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), ← ha] at hj
        exact hj
      · intro hj x hxU i
        by_cases hxx₀ : x = x₀
        · subst hxx₀
          change 0 ≤ C.ord ((((Λ.elemModPoint x j₀ ϖ).frame x)⁻¹.1 *ᵥ Λ.sectionVec U s) i) _
          rw [hcoord i]
          by_cases hij : i = j₀
          · subst hij; simpa [ha] using hj
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), one_mul]
            exact Λ.sectionVec_ord_nonneg s hxU i
        · rw [elemModPoint_frame_ne Λ hxx₀]
          exact Λ.sectionVec_ord_nonneg s hxU i
    rw [hmem_iff]
    rcases eq_or_ne (algebraMap (C.presheaf.stalk (x₀ : C)) C.functionField a) 0 with ha0 | ha0
    · have ha_eq0 : a = 0 := IsFractionRing.injective _ C.functionField (by simpa using ha0)
      simp [ha_eq0]
    · have hunit : IsUnit a ↔
          C.ord (algebraMap (C.presheaf.stalk (x₀ : C)) C.functionField a) (x₀ : C) = 0 := by
        rw [Scheme.ord_eq_iff x₀.property ha0, ofAdd_zero]
        exact Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing
      rw [hunit, C.ord_mul (Units.ne_zero _) ha0, Units.val_inv_eq_inv_val, Scheme.ord_inv, hϖ]
      have hge0 :
          0 ≤ C.ord (algebraMap (C.presheaf.stalk (x₀ : C)) C.functionField a) (x₀ : C) := by
        rw [Scheme.ord_algebraMap_stalk x₀.property a]; exact Int.natCast_nonneg _
      omega
  · have hsub := Scheme.subsingleton_skyscraperResidueField (x₀ : C) hx
    simp only [hsub.elim _ (0 : Γ(Scheme.skyscraperResidueField (x₀ : C), U)), true_iff]
    intro x hxU _ i
    have hne : x ≠ x₀ := fun h ↦ hx (h ▸ hxU)
    rw [elemModPoint_frame_ne Λ hne]
    exact Λ.sectionVec_ord_nonneg s hxU i

/-- Replace the frame of `Λ` at a single codimension-one point `x₀` by `M`. -/
private def replaceFrameAt {r : ℕ} (Λ : BundleLattice C r) (x₀ : CodimensionOnePoint C)
    (M : GL (Fin r) C.functionField) : BundleLattice C r where
  frame x := by classical exact if x = x₀ then M else Λ.frame x
  finite_nonunimodular := by
    classical
    refine (Λ.finite_nonunimodular.union (Set.finite_singleton x₀)).subset fun x hx ↦ ?_
    by_cases h : x = x₀
    · exact Or.inr h
    · left; simpa [h] using hx

end ElemModDef

section CurveDegree

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
  [IsNoetherian C]
  [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]

/-- **Elementary modification degree step**: modifying one coordinate of `Λ.frame x₀` by a
uniformizer `ϖ` at `x₀` lowers `vectorBundleDegree` by the residue degree `[κ(x₀) : k]`. -/
theorem vectorBundleDegree_elemModPoint {r : ℕ} (Λ : BundleLattice C r)
    (x₀ : CodimensionOnePoint C) (j₀ : Fin r) {ϖ : C.functionFieldˣ}
    (hϖ : C.ord (ϖ : C.functionField) (x₀ : C) = 1) :
    vectorBundleDegree k (Λ.toFixedRank (Scheme.IsCurveOver.coheight_le_one (k := k))) =
      vectorBundleDegree k
        ((Λ.elemModPoint x₀ j₀ ϖ).toFixedRank (Scheme.IsCurveOver.coheight_le_one (k := k))) +
        (C ↘ Spec (.of k)).residueDegree (x₀ : C) := by
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  let f : (Λ.elemModPoint x₀ j₀ ϖ).toSheaf ⟶ Λ.toSheaf :=
    Λ.submodule.lift (Λ.elemModPoint x₀ j₀ ϖ).ι fun U s ↦ by
      rw [submodule_obj_unop]
      exact Λ.elemModPoint_sections_le x₀ j₀ hϖ U.unop ((Λ.elemModPoint x₀ j₀ ϖ).ι_app_mem U.unop s)
  let g : Λ.toSheaf ⟶ Scheme.skyscraperResidueField (x₀ : C) := elemModToSkyscraper Λ x₀ j₀
  have hfi : f ≫ Λ.ι = (Λ.elemModPoint x₀ j₀ ϖ).ι := SheafOfModules.Submodule.lift_ι _ _ _
  have hw : f ≫ g = 0 := by
    refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
    ext s
    change Scheme.Modules.Hom.app g U (Scheme.Modules.Hom.app f U s) = 0
    refine (elemModToSkyscraper_app_eq_zero_iff Λ x₀ j₀ hϖ U _).mpr ?_
    have happ : Scheme.Modules.Hom.app Λ.ι U (Scheme.Modules.Hom.app f U s) =
        Scheme.Modules.Hom.app (Λ.elemModPoint x₀ j₀ ϖ).ι U s := by
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom (congrArg (fun η ↦ Scheme.Modules.Hom.app η U) hfi) s
    rw [happ]
    exact (Λ.elemModPoint x₀ j₀ ϖ).ι_app_mem U s
  have : Mono f := by
    have : Mono (f ≫ Λ.ι) := by rw [hfi]; infer_instance
    exact mono_of_mono f Λ.ι
  let liftKer {W : C.Modules} (φ : W ⟶ Λ.toSheaf) (hφ : φ ≫ g = 0) :
      W ⟶ (Λ.elemModPoint x₀ j₀ ϖ).toSheaf :=
    (Λ.elemModPoint x₀ j₀ ϖ).submodule.lift (φ ≫ Λ.ι) fun U s ↦ by
      rw [submodule_obj_unop]
      change Scheme.Modules.Hom.app Λ.ι U.unop (Scheme.Modules.Hom.app φ U.unop s) ∈ _
      refine (elemModToSkyscraper_app_eq_zero_iff Λ x₀ j₀ hϖ U.unop _).mp ?_
      have h0 := ConcreteCategory.congr_hom
        (congrArg (fun η ↦ Scheme.Modules.Hom.app η U.unop) hφ) s
      simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app] at h0
      exact h0
  have hker : IsLimit (KernelFork.ofι f hw) :=
    KernelFork.IsLimit.ofι _ _ (fun φ hφ ↦ liftKer φ hφ)
      (fun φ hφ ↦ by
        rw [← cancel_mono Λ.ι, Category.assoc, hfi]
        exact SheafOfModules.Submodule.lift_ι (Λ.elemModPoint x₀ j₀ ϖ).submodule (φ ≫ Λ.ι) _)
      (fun φ hφ m hm ↦ by
        rw [← cancel_mono (Λ.elemModPoint x₀ j₀ ϖ).ι]
        calc m ≫ (Λ.elemModPoint x₀ j₀ ϖ).ι
            = (m ≫ f) ≫ Λ.ι := by rw [Category.assoc, hfi]
          _ = φ ≫ Λ.ι := by rw [hm]
          _ = liftKer φ hφ ≫ (Λ.elemModPoint x₀ j₀ ϖ).ι :=
              (SheafOfModules.Submodule.lift_ι (Λ.elemModPoint x₀ j₀ ϖ).submodule (φ ≫ Λ.ι) _).symm)
  have : Epi g := by
    have hclosed : IsClosed ({(x₀ : C)} : Set C) :=
      isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hdim x₀.property
    have hepi_sh : Epi ((Scheme.Modules.toSheaf C).map g) := by
      refine (TopCat.Sheaf.isLocallySurjective_iff_epi ((Scheme.Modules.toSheaf C).map g)).mp ?_
      refine (TopCat.Presheaf.isLocallySurjective_iff _).mpr fun U t z hz ↦ ?_
      by_cases hzx : z = (x₀ : C)
      · subst hzx
        have : Nonempty U := ⟨⟨x₀, hz⟩⟩
        let t' : Γ(Scheme.skyscraperResidueField (x₀ : C), U) := t
        obtain ⟨a, ha⟩ := C.residue_surjective (x₀ : C)
          (Scheme.skyscraperResidueFieldEquiv (x₀ : C) hz t')
        obtain ⟨W, hxW, b, rfl⟩ := C.presheaf.exists_germ_eq a
        obtain ⟨U₀, hxU₀, hU₀⟩ := Λ.exists_frame_open_at hdim x₀
        let V : C.Opens := U ⊓ W ⊓ U₀
        have hxV : (x₀ : C) ∈ V := ⟨⟨hz, hxW⟩, hxU₀⟩
        have : Nonempty V := ⟨⟨x₀, hxV⟩⟩
        have hV : ∀ x : CodimensionOnePoint C, (x : C) ∈ V →
            IsUnimodularAt ((Λ.frame x₀)⁻¹ * Λ.frame x) x := fun x hx ↦ hU₀ x hx.2
        have hVW : V ≤ W := inf_le_left.trans inf_le_right
        have hVU : V ≤ U := inf_le_left.trans inf_le_left
        let bV : Γ(C, V) := C.presheaf.map (homOfLE hVW).op b
        let s : Γ(Λ.toSheaf, V) := bV • Λ.frameColSection (Λ.frame x₀) hV j₀
        refine ⟨V, hVU, ⟨s, (Scheme.skyscraperResidueFieldEquiv (x₀ : C) hxV).injective ?_⟩, hxV⟩
        change Scheme.skyscraperResidueFieldEquiv (x₀ : C) hxV (elemModResidueApp Λ x₀ j₀ V s) =
          Scheme.skyscraperResidueFieldEquiv (x₀ : C) hxV
            ((Scheme.skyscraperResidueField (x₀ : C)).presheaf.map (homOfLE hVU).op t')
        rw [Scheme.skyscraperResidueFieldEquiv_map, ← ha]
        refine skyscraperResidueFieldEquiv_elemModResidueApp Λ x₀ j₀ hxV s ?_
        rw [sectionVec_smul, sectionVec_frameColSection, Matrix.mulVec_smul, Pi.smul_apply,
          smul_eq_mul]
        have hcol : ((Λ.frame x₀)⁻¹.1 *ᵥ fun i ↦ (Λ.frame x₀).1 i j₀) j₀ = 1 := by
          have h1 := congrFun (congrFun (Λ.frame x₀).inv_mul j₀) j₀
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h1
        rw [hcol, mul_one]
        have hgerm : C.presheaf.germ W (x₀ : C) hxW b = C.presheaf.germ V (x₀ : C) hxV bV :=
          (ConcreteCategory.congr_hom (C.presheaf.germ_res (homOfLE hVW) (x₀ : C) hxV) b).symm
        rw [hgerm, C.algebraMap_germ_eq_germToFunctionField hxV]
      · let V : C.Opens := U ⊓ ⟨({(x₀ : C)} : Set C)ᶜ, hclosed.isOpen_compl⟩
        have hxV : (x₀ : C) ∉ V := fun h ↦ (Opens.mem_inf.mp h).2 rfl
        exact ⟨V, inf_le_left, ⟨0, (Scheme.subsingleton_skyscraperResidueField (x₀ : C) hxV).elim
          _ _⟩, ⟨hz, hzx⟩⟩
    exact (Scheme.Modules.toSheaf C).epi_of_epi_map hepi_sh
  have hS : (ShortComplex.mk f g hw).ShortExact :=
    ⟨ShortComplex.exact_of_f_is_kernel _ hker⟩
  exact vectorBundleDegree_elementaryModification_of_isCurveOver k hS

/-- Replacing `Λ.frame x₀` by `Λ.frame x₀ * diag(ϖ^(e j))` at a single point `x₀` changes
`vectorBundleDegree` by `-(∑ j, e j) * [κ(x₀) : k]`. -/
private lemma vectorBundleDegree_mul_diag_at_point {r : ℕ} (Λ : BundleLattice C r)
    (x₀ : CodimensionOnePoint C) {ϖ : C.functionFieldˣ}
    (hϖ : C.ord (ϖ : C.functionField) (x₀ : C) = 1) (e : Fin r → ℤ) :
    vectorBundleDegree k ((Λ.replaceFrameAt x₀ (Λ.frame x₀ * diagGL fun j ↦ ϖ ^ e j)).toFixedRank
      (Scheme.IsCurveOver.coheight_le_one (k := k))) =
      vectorBundleDegree k (Λ.toFixedRank (Scheme.IsCurveOver.coheight_le_one (k := k))) -
        (∑ j : Fin r, e j) * ((C ↘ Spec (.of k)).residueDegree (x₀ : C) : ℤ) := by
  classical
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  let mkLat (f : Fin r → ℤ) : BundleLattice C r :=
    Λ.replaceFrameAt x₀ (Λ.frame x₀ * diagGL fun j ↦ ϖ ^ f j)
  have hstep : ∀ (f : Fin r → ℤ) (j₀ : Fin r),
      vectorBundleDegree k ((mkLat (Function.update f j₀ (f j₀ + 1))).toFixedRank hdim) =
        vectorBundleDegree k ((mkLat f).toFixedRank hdim) -
          ((C ↘ Spec (.of k)).residueDegree (x₀ : C) : ℤ) := fun f j₀ ↦ by
    have heq : (mkLat (Function.update f j₀ (f j₀ + 1))).toSheaf ≅
        ((mkLat f).elemModPoint x₀ j₀ ϖ).toSheaf := isoOfUnimodular fun x ↦ by
      by_cases hxx₀ : x = x₀
      · subst hxx₀
        have hfr : (mkLat (Function.update f j₀ (f j₀ + 1))).frame x =
            ((mkLat f).elemModPoint x j₀ ϖ).frame x := by
          simp only [mkLat, replaceFrameAt, elemModPoint_frame_self, ↓reduceIte, mul_assoc]
          congr 1; ext i j; simp only [diagGL_val]
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq]
            by_cases hj : i = j₀
            · subst hj; simp [Function.update_self, zpow_add_one]
            · simp [hj]
          · simp [Matrix.diagonal_apply_ne _ hij]
        rw [hfr, inv_mul_cancel]; exact isUnimodularAt_one x
      · simp [mkLat, replaceFrameAt, elemModPoint_frame_ne _ hxx₀, hxx₀]
    rw [vectorBundleDegree_congr k
      (E := (mkLat (Function.update f j₀ (f j₀ + 1))).toFixedRank hdim)
      (F := ((mkLat f).elemModPoint x₀ j₀ ϖ).toFixedRank hdim) heq]
    have hmod := vectorBundleDegree_elemModPoint k (mkLat f) x₀ j₀ hϖ; omega
  have hcoord : ∀ (f : Fin r → ℤ) (j₀ : Fin r) (m : ℤ),
      vectorBundleDegree k ((mkLat (Function.update f j₀ (f j₀ + m))).toFixedRank hdim) =
        vectorBundleDegree k ((mkLat f).toFixedRank hdim) -
          m * ((C ↘ Spec (.of k)).residueDegree (x₀ : C) : ℤ) := fun f j₀ m ↦ by
    induction m using Int.induction_on with
    | zero =>
      rw [show Function.update f j₀ (f j₀ + 0) = f from by
        ext j; by_cases hj : j = j₀ <;> simp [hj]]
      simp
    | succ n ih =>
      rw [show Function.update f j₀ (f j₀ + (↑n + 1)) =
        Function.update (Function.update f j₀ (f j₀ + ↑n)) j₀
          ((Function.update f j₀ (f j₀ + ↑n)) j₀ + 1) from by
        ext j; by_cases hj : j = j₀
        · subst hj; simp [add_assoc]
        · simp [hj], hstep, ih]; ring
    | pred n ih =>
      let g := Function.update f j₀ (f j₀ + (-↑n - 1))
      have hg : Function.update g j₀ (g j₀ + 1) = Function.update f j₀ (f j₀ + -↑n) := by
        ext j; by_cases hj : j = j₀
        · subst hj; simp [g]; ring
        · simp [g, hj]
      have h := hstep g j₀
      rw [hg, ih] at h; dsimp only [g] at h; linarith
  have hfinset : ∀ S : Finset (Fin r),
      vectorBundleDegree k ((mkLat fun j ↦ if j ∈ S then e j else 0).toFixedRank hdim) =
        vectorBundleDegree k ((mkLat 0).toFixedRank hdim) -
          (∑ j ∈ S, e j) * ((C ↘ Spec (.of k)).residueDegree (x₀ : C) : ℤ) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      rw [show (fun j : Fin r ↦ if j ∈ (∅ : Finset (Fin r)) then e j else 0) = 0 from by
        ext j; simp]; simp
    | @insert a S ha ih =>
      rw [show (fun j : Fin r ↦ if j ∈ insert a S then e j else 0) =
        Function.update (fun j ↦ if j ∈ S then e j else 0) a
          ((fun j ↦ if j ∈ S then e j else 0) a + e a) from by
        ext j; by_cases hja : j = a
        · subst hja; simp [ha]
        · simp [hja], hcoord, ih, Finset.sum_insert ha]; ring
  have hall := hfinset Finset.univ
  have hmk0 : (mkLat 0).toSheaf ≅ Λ.toSheaf := isoOfUnimodular fun x ↦ by
    by_cases hxx₀ : x = x₀
    · subst hxx₀
      have h1 : diagGL (fun _ : Fin r ↦ (1 : C.functionFieldˣ)) = 1 := by
        ext i j; by_cases h : i = j <;> simp [h]
      simp [mkLat, replaceFrameAt, h1]
    · simp [mkLat, replaceFrameAt, hxx₀]
  rw [show (fun j : Fin r ↦ if j ∈ (Finset.univ : Finset (Fin r)) then e j else 0) = e from by
      ext j; simp,
    vectorBundleDegree_congr k (E := (mkLat 0).toFixedRank hdim)
      (F := Λ.toFixedRank hdim) hmk0] at hall
  exact hall

/-- **Exact adelic degree formula for bundle lattices**: on a proper integral curve `C` over `k`
with DVR stalks at codimension-one points, the Euler-characteristic degree of `Λ.toFixedRank`
equals `Λ.latticeDegree k = -∑_x [κ(x) : k] · ord_x(det (Λ.frame x))`. -/
theorem vectorBundleDegree_toFixedRank {r : ℕ} (Λ : BundleLattice C r) :
    vectorBundleDegree k (Λ.toFixedRank (Scheme.IsCurveOver.coheight_le_one (k := k))) =
      Λ.latticeDegree k := by
  classical
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  suffices h : ∀ n : ℕ, ∀ (L : BundleLattice C r),
      L.finite_nonunimodular.toFinset.card ≤ n →
      vectorBundleDegree k (L.toFixedRank hdim) = L.latticeDegree k from
    h Λ.finite_nonunimodular.toFinset.card Λ le_rfl
  intro n
  induction n with
  | zero =>
    intro L hcard
    have huni : ∀ x : CodimensionOnePoint C, IsUnimodularAt (L.frame x) x := fun x ↦ by
      by_contra hx
      have hpos := Finset.card_pos.mpr ⟨x, L.finite_nonunimodular.mem_toFinset.mpr hx⟩
      omega
    have hiso : L.toSheaf ≅ (FixedRank.free C r).obj.obj :=
      (isoOfUnimodular (Λ₂ := trivial C r) fun x ↦ by simpa using isUnimodularAt_inv (huni x)) ≪≫
        (trivialIsoFree hdim r).symm
    have hdet : L.detDivisor = (trivial C r).detDivisor :=
      detDivisor_eq_of_unimodular (Λ₂ := trivial C r) fun x ↦ by
        simpa using isUnimodularAt_inv (huni x)
    rw [vectorBundleDegree_congr k (E := L.toFixedRank hdim) (F := FixedRank.free C r) hiso,
      vectorBundleDegree_free, latticeDegree_def, hdet, ← latticeDegree_def, latticeDegree_trivial]
  | succ n ih =>
    intro L hcard
    by_cases hempty : L.finite_nonunimodular.toFinset = ∅
    · exact ih L (by rw [hempty]; simp)
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let Lbase := L.replaceFrameAt x₀ 1
      have hbase_card : Lbase.finite_nonunimodular.toFinset.card ≤ n := by
        have hsub : Lbase.finite_nonunimodular.toFinset ⊆
            L.finite_nonunimodular.toFinset.erase x₀ := fun x hx ↦ by
          rw [Set.Finite.mem_toFinset] at hx
          by_cases h : x = x₀
          · subst h; simp [Lbase, replaceFrameAt] at hx
          · exact Finset.mem_erase.mpr ⟨h, L.finite_nonunimodular.mem_toFinset.mpr
              (by simpa [Lbase, replaceFrameAt, h] using hx)⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hx₀] at h1; omega
      have hih := ih Lbase hbase_card
      obtain ⟨ϖa, hϖa⟩ := SchemeWeilDivisor.exists_orderAt_eq (X := C) x₀ 1
      let ϖ : C.functionFieldˣ := Additive.toMul ϖa
      have hϖ : C.ord (ϖ : C.functionField) (x₀ : C) = 1 := by
        simpa [ϖ, SchemeWeilDivisor.orderAt_apply] using hϖa
      obtain ⟨U, V, e, hU, hV, hcartan⟩ := exists_cartan_decomp hϖ (L.frame x₀)
      let LU := L.replaceFrameAt x₀ U
      let Ldiag := LU.replaceFrameAt x₀ (LU.frame x₀ * diagGL fun j ↦ ϖ ^ e j)
      have hLU_base : LU.toSheaf ≅ Lbase.toSheaf := isoOfUnimodular fun x ↦ by
        by_cases h : x = x₀
        · subst h; simpa [LU, Lbase, replaceFrameAt] using isUnimodularAt_inv hU
        · simp [LU, Lbase, replaceFrameAt, h]
      have hL_diag : L.toSheaf ≅ Ldiag.toSheaf := isoOfUnimodular fun x ↦ by
        by_cases h : x = x₀
        · subst h
          have htr : (L.frame x)⁻¹ * Ldiag.frame x = V⁻¹ := by
            simp only [Ldiag, LU, replaceFrameAt, ↓reduceIte, hcartan, mul_inv_rev, mul_assoc,
              inv_mul_cancel, mul_one, inv_mul_cancel_left]
          rw [htr]; exact isUnimodularAt_inv hV
        · simp [Ldiag, LU, replaceFrameAt, h]
      have hdeg_L : vectorBundleDegree k (L.toFixedRank hdim) =
          vectorBundleDegree k (Lbase.toFixedRank hdim) -
            (∑ j : Fin r, e j) * ((C ↘ Spec (.of k)).residueDegree (x₀ : C) : ℤ) := by
        rw [vectorBundleDegree_congr k (E := L.toFixedRank hdim) (F := Ldiag.toFixedRank hdim)
            hL_diag, vectorBundleDegree_mul_diag_at_point k LU x₀ hϖ e,
          vectorBundleDegree_congr k (E := LU.toFixedRank hdim) (F := Lbase.toFixedRank hdim)
            hLU_base]
      have hdet_eq : L.detDivisor =
          Lbase.detDivisor - (∑ j : Fin r, e j) • WeilDivisor.ofPoint x₀ := by
        ext x
        simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, detDivisor_apply]
        by_cases h : x = x₀
        · subst h
          simp only [Lbase, replaceFrameAt, ↓reduceIte, WeilDivisor.coeff_ofPoint_self, mul_one,
            Units.val_one, Matrix.det_one, Scheme.ord_one, Pi.zero_apply, neg_zero, zero_sub]
          have hord_det : C.ord (L.frame x).1.det (x : C) = ∑ j : Fin r, e j := by
            have hmul : (L.frame x).1 = U.1 * (diagGL fun j ↦ ϖ ^ e j).1 * V.1 := by
              rw [hcartan]; rfl
            rw [hmul, Matrix.det_mul, Matrix.det_mul,
              C.ord_mul (mul_ne_zero (det_gl_ne_zero U) (det_gl_ne_zero _)) (det_gl_ne_zero V),
              C.ord_mul (det_gl_ne_zero U) (det_gl_ne_zero _),
              ord_det_eq_zero_of_isUnimodularAt hU, ord_det_eq_zero_of_isUnimodularAt hV,
              zero_add, add_zero, diagGL_val, Matrix.det_diagonal]
            have hprod : ∀ S : Finset (Fin r),
                C.ord (∏ j ∈ S, ((ϖ ^ e j : C.functionFieldˣ) : C.functionField)) (x : C) =
                  ∑ j ∈ S, e j := fun S ↦ by
              induction S using Finset.induction_on with
              | empty => simp
              | @insert a S ha ihS =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha,
                  C.ord_mul (Units.ne_zero _) (Finset.prod_ne_zero_iff.mpr fun j _ ↦
                    Units.ne_zero _), ihS]
                rw [show C.ord ((ϖ ^ e a : C.functionFieldˣ) : C.functionField) (x : C) = e a by
                  simp [hϖ]]
            exact hprod Finset.univ
          rw [hord_det]
        · simp [Lbase, replaceFrameAt, h, WeilDivisor.coeff_ofPoint_of_ne h]
      rw [hdeg_L, hih, latticeDegree_def, latticeDegree_def, hdet_eq, map_sub, map_zsmul,
        SchemeWeilDivisor.relativeDegree_ofPoint]
      simp

/-- Left multiplication by `P ∈ GL_r(K)` preserves `latticeDegree`. -/
lemma latticeDegree_leftMul {r : ℕ} (Λ : BundleLattice C r) (P : GL (Fin r) C.functionField) :
    (Λ.leftMul P).latticeDegree k = Λ.latticeDegree k := by
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  rw [← vectorBundleDegree_toFixedRank k (Λ.leftMul P), ← vectorBundleDegree_toFixedRank k Λ]
  exact vectorBundleDegree_congr k (E := (Λ.leftMul P).toFixedRank hdim)
    (F := Λ.toFixedRank hdim) (Λ.leftMulIso P).symm

end CurveDegree

end BundleLattice

end

end TauCeti.AlgebraicGeometry.CurveBundleLattice
