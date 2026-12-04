module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.BundleLatticeSheaf
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal

/-!
# Adelic Realization and Tensor Products of Curve Vector Bundles

Let `C` be a proper integral curve over a field `k` whose codimension-one local rings are discrete
valuation rings. Building on `BundleLatticeSheaf` (which attaches a constant-rank vector bundle
`Λ.toFixedRank` to every `BundleLattice C r` and proves the exact adelic degree formula
`vectorBundleDegree k Λ.toFixedRank = Λ.latticeDegree k`), this file establishes bundle realization
by adelic lattices, the Kronecker-product sheaf tensor isomorphism, and the tensor product degree
and Mumford-slope formulas.

## Main declarations

* `TauCeti.AlgebraicGeometry.CurveBundleLattice.exists_mem_freeIso`, `exists_bundleLattice_iso`:
  local trivializations and adelic lattice realization of arbitrary `E : FixedRank C r`.
* `BundleLattice.tensor`, `BundleLattice.detDivisor_tensor`, `BundleLattice.latticeDegree_tensor`,
  `BundleLattice.tensorIso`: Kronecker product of lattices, determinant divisor and degree
  formulas, and sheaf isomorphism `Λ₁.toSheaf ⊗ Λ₂.toSheaf ≅ (Λ₁.tensor Λ₂).toSheaf`.
* `vectorBundleDegree_tensor_of_isCurveOver`, `mumfordSlope_tensor_of_isCurveOver`:
  `deg_k(E₁ ⊗ E₂) = r₂ · deg_k(E₁) + r₁ · deg_k(E₂)` and `μ_k(E₁ ⊗ E₂) = μ_k(E₁) + μ_k(E₂)`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Order TopologicalSpace Opposite
open Matrix
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

namespace TauCeti.AlgebraicGeometry.CurveBundleLattice

universe u

noncomputable section

/-! ### Section 4: Realizing Arbitrary Constant-Rank Vector Bundles as Bundle Lattices -/

section BundleRealization

variable {C : Scheme.{u}}

/-- Reindex a free sheaf of modules along an equivalence of index types. -/
private def freeCongr {D : Type u} [Category.{u} D] {J : GrothendieckTopology D}
    {R : Sheaf J RingCat.{u}} {I I' : Type u} (e : I ≃ I') :
    _root_.SheafOfModules.free (R := R) I ≅ _root_.SheafOfModules.free (R := R) I' := by
  let fwd : _root_.SheafOfModules.free (R := R) I ⟶ _root_.SheafOfModules.free (R := R) I' :=
    (_root_.SheafOfModules.freeHomEquiv _).symm (fun i ↦ _root_.SheafOfModules.freeSection (e i))
  let bwd : _root_.SheafOfModules.free (R := R) I' ⟶ _root_.SheafOfModules.free (R := R) I :=
    (_root_.SheafOfModules.freeHomEquiv _).symm
      (fun i' ↦ _root_.SheafOfModules.freeSection (e.symm i'))
  refine ⟨fwd, bwd, ?_, ?_⟩
  · apply (_root_.SheafOfModules.freeHomEquiv _).injective
    funext i
    change _root_.SheafOfModules.sectionsMap bwd
        (_root_.SheafOfModules.sectionsMap fwd (_root_.SheafOfModules.freeSection i)) =
      _root_.SheafOfModules.freeSection i
    rw [_root_.SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection,
      _root_.SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection, e.symm_apply_apply]
  · apply (_root_.SheafOfModules.freeHomEquiv _).injective
    funext i'
    change _root_.SheafOfModules.sectionsMap fwd
        (_root_.SheafOfModules.sectionsMap bwd (_root_.SheafOfModules.freeSection i')) =
      _root_.SheafOfModules.freeSection i'
    rw [_root_.SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection,
      _root_.SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection, e.apply_symm_apply]

/-- Every constant-rank finite locally free sheaf `E : FixedRank C r` admits a local trivialization
`free (ULift (Fin r)) ≅ E.obj.obj.over U` over an open neighborhood `U` of any point `y : C`. -/
lemma exists_mem_freeIso {r : ℕ} (E : FixedRank C r) (y : C) :
    ∃ (U : C.Opens) (_ : y ∈ U),
      Nonempty (_root_.SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
        (E.obj.obj : SheafOfModules C.ringCatSheaf).over U) := by
  obtain ⟨U, hyU, σ, hσ_iso, hσ_fin⟩ := E.obj.exists_generatingSections y
  have hcard : Nat.card σ.I = r := by
    rw [← E.obj.rank_apply_eq_natCard hyU σ, (isConstantRank_iff E.obj r).mp E.property y]
  have hcard' : Nat.card (ULift.{u} (Fin r)) = Nat.card σ.I := by
    rw [hcard]; simp
  obtain ⟨eI⟩ := Finite.card_eq.mp hcard'
  exact ⟨U, hyU, ⟨freeCongr eI ≪≫ asIso σ.π⟩⟩

/-- The basis sections `t(e_j)` of a local trivialization `t` over `V ≤ U`. -/
private def trivBasisSection {M : C.Modules} {r : ℕ} {U V : C.Opens} (hVU : V ≤ U)
    (t : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U) (j : Fin r) : Γ(M, V) :=
  t.hom.val.app (op (Over.mk (homOfLE hVU)))
    ((_root_.SheafOfModules.freeSection (ULift.up j)).eval (op (Over.mk (homOfLE hVU))))

/-- Given a local trivialization `t : free (ULift (Fin r)) ≅ M.over U` and an open `V ≤ U`,
the induced `Γ(C, V)`-linear equivalence `(Fin r → Γ(C, V)) ≃ₗ[Γ(C, V)] Γ(M, V)`. -/
private def trivSectionsEquiv {M : C.Modules} {r : ℕ} {U V : C.Opens} (hVU : V ≤ U)
    (t : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U) :
    (Fin r → Γ(C, V)) ≃ₗ[Γ(C, V)] Γ(M, V) := by
  let Y : Over U := Over.mk (homOfLE hVU)
  let b := TauCeti.SheafOfModules.freeBasis (R := C.sheaf.over U) (ULift.{u} (Fin r)) (op Y)
  have hhb : ∀ j : Fin r,
      b (ULift.up j) = (_root_.SheafOfModules.freeSection (ULift.up j)).eval (op Y) := fun j ↦
    TauCeti.SheafOfModules.freeBasis_apply (R := C.sheaf.over U) (ULift.{u} (Fin r)) (op Y)
      (ULift.up j)
  refine LinearEquiv.ofBijective
    { toFun := fun a ↦ ∑ j : Fin r, a j • trivBasisSection hVU t j
      map_add' := fun a₁ a₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by simp [Finset.smul_sum, mul_smul] } ?_
  have hcomp : ∀ a : Fin r → Γ(C, V),
      (∑ j : Fin r, a j • trivBasisSection hVU t j) =
        t.hom.val.app (op Y) (b.equivFun.symm (fun k ↦ a k.down)) := fun a ↦ by
    let aR : ULift.{u} (Fin r) → (C.sheaf.over U).obj.obj (op Y) := fun k ↦ a k.down
    let gAdd : _ →+ Γ(M, V) :=
      { toFun := t.hom.val.app (op Y)
        map_zero' := (t.hom.val.app (op Y)).hom.map_zero
        map_add' := (t.hom.val.app (op Y)).hom.map_add }
    calc ∑ j : Fin r, a j • trivBasisSection hVU t j
        = ∑ j : Fin r, gAdd (aR (ULift.up j) • b (ULift.up j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hhb j]
            exact ((t.hom.val.app (op Y)).hom.map_smul (a j)
              ((_root_.SheafOfModules.freeSection (ULift.up j)).eval (op Y))).symm
      _ = ∑ k : ULift.{u} (Fin r), gAdd (aR k • b k) := by
            rw [← Equiv.sum_comp Equiv.ulift.symm]; rfl
      _ = gAdd (∑ k : ULift.{u} (Fin r), aR k • b k) :=
            (map_sum gAdd (fun k ↦ aR k • b k) Finset.univ).symm
      _ = gAdd (b.equivFun.symm aR) := by rw [Module.Basis.equivFun_symm_apply]; rfl
  have hfun : (fun a : Fin r → Γ(C, V) ↦ ∑ j : Fin r, a j • trivBasisSection hVU t j) =
      (t.hom.val.app (op Y) : _ → _) ∘ (b.equivFun.symm : _ → _) ∘
        (fun a (k : ULift.{u} (Fin r)) ↦ a k.down) := funext hcomp
  change Function.Bijective (fun a : Fin r → Γ(C, V) ↦ ∑ j : Fin r, a j • trivBasisSection hVU t j)
  rw [hfun]
  have hiso : IsIso (t.hom.val.app (op Y)) :=
    ⟨t.inv.val.app (op Y),
      congrArg (fun η ↦ η.val.app (op Y)) t.hom_inv_id,
      congrArg (fun η ↦ η.val.app (op Y)) t.inv_hom_id⟩
  exact ((ConcreteCategory.isIso_iff_bijective (t.hom.val.app (op Y))).mp hiso).comp
    (b.equivFun.symm.bijective.comp (Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl _)).bijective)

private lemma trivSectionsEquiv_apply {M : C.Modules} {r : ℕ} {U V : C.Opens} (hVU : V ≤ U)
    (t : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U) (a : Fin r → Γ(C, V)) :
    trivSectionsEquiv hVU t a = ∑ j : Fin r, a j • trivBasisSection hVU t j := rfl

private lemma trivBasisSection_map {M : C.Modules} {r : ℕ} {U V W : C.Opens}
    (hWV : W ≤ V) (hVU : V ≤ U)
    (t : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U) (j : Fin r) :
    M.presheaf.map (homOfLE hWV).op (trivBasisSection hVU t j) =
      trivBasisSection (hWV.trans hVU) t j := by
  let f : Over.mk (homOfLE (hWV.trans hVU)) ⟶ Over.mk (homOfLE hVU) :=
    Over.homMk (homOfLE hWV) (Subsingleton.elim _ _)
  have hnat := ConcreteCategory.congr_hom (t.hom.val.naturality f.op)
    ((_root_.SheafOfModules.freeSection (ULift.up j)).eval (op (Over.mk (homOfLE hVU))))
  have hsec := (_root_.SheafOfModules.freeSection (R := C.ringCatSheaf.over U)
    (ULift.up j)).property f.op
  change ((_root_.SheafOfModules.free (R := C.ringCatSheaf.over U)
      (ULift.{u} (Fin r))).val.map f.op)
      ((_root_.SheafOfModules.freeSection (ULift.up j)).eval (op (Over.mk (homOfLE hVU)))) =
    (_root_.SheafOfModules.freeSection (ULift.up j)).eval
      (op (Over.mk (homOfLE (hWV.trans hVU)))) at hsec
  change t.hom.val.app (op (Over.mk (homOfLE (hWV.trans hVU))))
      (((_root_.SheafOfModules.free (R := C.ringCatSheaf.over U)
        (ULift.{u} (Fin r))).val.map f.op)
        ((_root_.SheafOfModules.freeSection (ULift.up j)).eval (op (Over.mk (homOfLE hVU))))) =
    M.presheaf.map (homOfLE hWV).op (trivBasisSection hVU t j) at hnat
  rw [hsec] at hnat
  exact hnat.symm

private lemma trivSectionsEquiv_map {M : C.Modules} {r : ℕ} {U V W : C.Opens}
    (hWV : W ≤ V) (hVU : V ≤ U)
    (t : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U) (a : Fin r → Γ(C, V)) :
    M.presheaf.map (homOfLE hWV).op (trivSectionsEquiv hVU t a) =
      trivSectionsEquiv (hWV.trans hVU) t (fun j ↦ C.presheaf.map (homOfLE hWV).op (a j)) := by
  rw [trivSectionsEquiv_apply, trivSectionsEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← trivBasisSection_map hWV hVU t j]
  exact (M.val.map (homOfLE hWV).op).hom.map_smul (a j) (trivBasisSection hVU t j)

private lemma trivSectionsEquiv_symm_map {M : C.Modules} {r : ℕ} {U V W : C.Opens}
    (hWV : W ≤ V) (hVU : V ≤ U)
    (t : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U) (s : Γ(M, V)) (j : Fin r) :
    (trivSectionsEquiv (hWV.trans hVU) t).symm (M.presheaf.map (homOfLE hWV).op s) j =
      C.presheaf.map (homOfLE hWV).op ((trivSectionsEquiv hVU t).symm s j) := by
  have h := congrArg (trivSectionsEquiv (hWV.trans hVU) t).symm
    (trivSectionsEquiv_map hWV hVU t ((trivSectionsEquiv hVU t).symm s))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h
  exact congrFun h j

section IntegralRealization

variable [IsIntegral C]

private lemma genericPoint_mem_of_nonempty (U : C.Opens) [Nonempty U] : genericPoint C ∈ U :=
  ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr
    ⟨‹Nonempty U›.some.1, trivial, ‹Nonempty U›.some.2⟩

private lemma nonempty_inf_opens (U V : C.Opens) [Nonempty U] [Nonempty V] :
    Nonempty (U ⊓ V : C.Opens) :=
  ⟨⟨genericPoint C, genericPoint_mem_of_nonempty U, genericPoint_mem_of_nonempty V⟩⟩

private lemma germToFunctionField_map {U V : C.Opens} [Nonempty U] [Nonempty V]
    (i : V ⟶ U) (a : Γ(C, U)) :
    C.germToFunctionField V (C.presheaf.map i.op a) = C.germToFunctionField U a :=
  ConcreteCategory.congr_hom (C.presheaf.germ_res i (genericPoint C) _) a

/-- On an integral scheme, the transition matrix between two local trivializations `t₁` on `U₁`
and `t₂` on `U₂`, over a nonempty open `V ≤ U₁ ⊓ U₂`. -/
private def transitionMatrixOn {M : C.Modules} {r : ℕ} {U₁ U₂ V : C.Opens}
    (hV₁ : V ≤ U₁) (hV₂ : V ≤ U₂)
    (t₁ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₁) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₁)
    (t₂ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₂) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₂) :
    Matrix (Fin r) (Fin r) Γ(C, V) :=
  fun i j ↦ (trivSectionsEquiv hV₁ t₁).symm (trivBasisSection hV₂ t₂ j) i

omit [IsIntegral C] in
private lemma transitionMatrixOn_mulVec {M : C.Modules} {r : ℕ} {U₁ U₂ V : C.Opens}
    (hV₁ : V ≤ U₁) (hV₂ : V ≤ U₂)
    (t₁ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₁) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₁)
    (t₂ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₂) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₂) (s : Γ(M, V)) :
    (transitionMatrixOn hV₁ hV₂ t₁ t₂).mulVec ((trivSectionsEquiv hV₂ t₂).symm s) =
      (trivSectionsEquiv hV₁ t₁).symm s := by
  have hs : s = ∑ j : Fin r, (trivSectionsEquiv hV₂ t₂).symm s j • trivBasisSection hV₂ t₂ j := by
    rw [← trivSectionsEquiv_apply hV₂ t₂, LinearEquiv.apply_symm_apply]
  conv_rhs => rw [hs, map_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    transitionMatrixOn]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

omit [IsIntegral C] in
private lemma transitionMatrixOn_mul_symm {M : C.Modules} {r : ℕ} {U₁ U₂ V : C.Opens}
    (hV₁ : V ≤ U₁) (hV₂ : V ≤ U₂)
    (t₁ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₁) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₁)
    (t₂ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₂) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₂) :
    transitionMatrixOn hV₁ hV₂ t₁ t₂ * transitionMatrixOn hV₂ hV₁ t₂ t₁ = 1 := by
  ext i j
  have h := congrFun (transitionMatrixOn_mulVec hV₁ hV₂ t₁ t₂ (trivBasisSection hV₁ t₁ j)) i
  have hbasis : (trivSectionsEquiv hV₁ t₁).symm (trivBasisSection hV₁ t₁ j) = Pi.single j 1 := by
    apply (trivSectionsEquiv hV₁ t₁).injective
    rw [LinearEquiv.apply_symm_apply, trivSectionsEquiv_apply]
    classical
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hbasis] at h
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, transitionMatrixOn, Pi.single_apply,
    Matrix.one_apply] using h

/-- Transition matrix in `GL_r(K)` between two trivializations `t₁` on `U₁` and `t₂` on `U₂`,
computed over `U₁ ⊓ U₂`. -/
private def transitionGL {M : C.Modules} {r : ℕ} {U₁ U₂ : C.Opens} [Nonempty U₁] [Nonempty U₂]
    (t₁ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₁) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₁)
    (t₂ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₂) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₂) :
    GL (Fin r) C.functionField := by
  have : Nonempty (U₁ ⊓ U₂ : C.Opens) := nonempty_inf_opens U₁ U₂
  let A := transitionMatrixOn (V := U₁ ⊓ U₂) inf_le_left inf_le_right t₁ t₂
  let B := transitionMatrixOn (V := U₁ ⊓ U₂) inf_le_right inf_le_left t₂ t₁
  let f : Γ(C, U₁ ⊓ U₂) →+* C.functionField := (C.germToFunctionField (U₁ ⊓ U₂)).hom
  refine ⟨A.map f, B.map f, ?_, ?_⟩
  · rw [← Matrix.map_mul, transitionMatrixOn_mul_symm]
    exact Matrix.map_one f (map_zero f) (map_one f)
  · rw [← Matrix.map_mul, transitionMatrixOn_mul_symm]
    exact Matrix.map_one f (map_zero f) (map_one f)

private lemma transitionGL_mulVec_of_le {M : C.Modules} {r : ℕ} {U₁ U₂ V : C.Opens}
    [Nonempty U₁] [Nonempty U₂] [Nonempty V] (hV₁ : V ≤ U₁) (hV₂ : V ≤ U₂)
    (t₁ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₁) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₁)
    (t₂ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₂) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₂) (s : Γ(M, V)) :
    (transitionGL t₁ t₂).1.mulVec
        (fun j ↦ C.germToFunctionField V ((trivSectionsEquiv hV₂ t₂).symm s j)) =
      fun i ↦ C.germToFunctionField V ((trivSectionsEquiv hV₁ t₁).symm s i) := by
  have : Nonempty (U₁ ⊓ U₂ : C.Opens) := nonempty_inf_opens U₁ U₂
  have hV12 : V ≤ U₁ ⊓ U₂ := le_inf hV₁ hV₂
  have hmat : (transitionGL t₁ t₂).1 =
      (transitionMatrixOn hV₁ hV₂ t₁ t₂).map (C.germToFunctionField V) := by
    ext i j
    change C.germToFunctionField (U₁ ⊓ U₂)
      ((trivSectionsEquiv inf_le_left t₁).symm (trivBasisSection inf_le_right t₂ j) i) =
      C.germToFunctionField V
        ((trivSectionsEquiv hV₁ t₁).symm (trivBasisSection hV₂ t₂ j) i)
    rw [← germToFunctionField_map (homOfLE hV12), ← trivSectionsEquiv_symm_map hV12 inf_le_left t₁,
      trivBasisSection_map hV12 inf_le_right t₂]
  rw [hmat]
  ext i
  have h := congrArg (C.germToFunctionField V)
    (congrFun (transitionMatrixOn_mulVec hV₁ hV₂ t₁ t₂ s) i)
  simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using h

private lemma isUnimodularAt_transitionGL [IsLocallyNoetherian C]
    {M : C.Modules} {r : ℕ} {U₁ U₂ : C.Opens} [Nonempty U₁] [Nonempty U₂]
    (t₁ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₁) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₁)
    (t₂ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₂) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₂)
    {x : CodimensionOnePoint C} (hx₁ : (x : C) ∈ U₁) (hx₂ : (x : C) ∈ U₂) :
    IsUnimodularAt (transitionGL t₁ t₂) x := by
  have : Nonempty (U₁ ⊓ U₂ : C.Opens) := nonempty_inf_opens U₁ U₂
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact Scheme.ord_germToFunctionField_nonneg _ ⟨hx₁, hx₂⟩
  · exact Scheme.ord_germToFunctionField_nonneg _ ⟨hx₁, hx₂⟩

/-- For a nonempty open `U₀` with a trivialization `t₀ : free (ULift (Fin r)) ≅ M.over U₀`,
the generic-fiber coordinate vector of any section `s ∈ Γ(M, V)` on a nonempty open `V`. -/
private def sectionGenericVec {M : C.Modules} {r : ℕ} {U₀ : C.Opens} [Nonempty U₀]
    (t₀ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₀) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₀)
    (V : C.Opens) [Nonempty V] (s : Γ(M, V)) : Fin r → C.functionField :=
  have : Nonempty (V ⊓ U₀ : C.Opens) := nonempty_inf_opens V U₀
  fun j ↦ C.germToFunctionField (V ⊓ U₀)
    ((trivSectionsEquiv inf_le_right t₀).symm (M.presheaf.map (homOfLE inf_le_left).op s) j)

private lemma sectionGenericVec_map {M : C.Modules} {r : ℕ} {U₀ V W : C.Opens}
    [Nonempty U₀] [Nonempty V] [Nonempty W]
    (t₀ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₀) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₀)
    (i : W ⟶ V) (s : Γ(M, V)) :
    sectionGenericVec t₀ W (M.presheaf.map i.op s) = sectionGenericVec t₀ V s := by
  have : Nonempty (W ⊓ U₀ : C.Opens) := nonempty_inf_opens W U₀
  have : Nonempty (V ⊓ U₀ : C.Opens) := nonempty_inf_opens V U₀
  have hinf : W ⊓ U₀ ≤ V ⊓ U₀ := inf_le_inf_right U₀ i.le
  ext j
  change C.germToFunctionField (W ⊓ U₀) ((trivSectionsEquiv inf_le_right t₀).symm
      (M.presheaf.map (homOfLE inf_le_left).op (M.presheaf.map i.op s)) j) =
    C.germToFunctionField (V ⊓ U₀) ((trivSectionsEquiv inf_le_right t₀).symm
      (M.presheaf.map (homOfLE inf_le_left).op s) j)
  rw [← germToFunctionField_map (homOfLE hinf),
    ← trivSectionsEquiv_symm_map hinf inf_le_right t₀]
  congr 2
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  rfl

private lemma sectionGenericVec_eq_of_le_U₀ {M : C.Modules} {r : ℕ} {U₀ V : C.Opens}
    [Nonempty U₀] [Nonempty V] (hV : V ≤ U₀)
    (t₀ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₀) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₀) (s : Γ(M, V)) :
    sectionGenericVec t₀ V s =
      fun j ↦ C.germToFunctionField V ((trivSectionsEquiv hV t₀).symm s j) := by
  have : Nonempty (V ⊓ U₀ : C.Opens) := nonempty_inf_opens V U₀
  ext j
  change C.germToFunctionField (V ⊓ U₀) ((trivSectionsEquiv inf_le_right t₀).symm
    (M.presheaf.map (homOfLE inf_le_left).op s) j) = _
  rw [← germToFunctionField_map (homOfLE (inf_le_left : V ⊓ U₀ ≤ V)),
    ← trivSectionsEquiv_symm_map (inf_le_left : V ⊓ U₀ ≤ V) hV t₀]

private lemma sectionGenericVec_eq_transitionGL {M : C.Modules} {r : ℕ} {U₀ U₁ V : C.Opens}
    [Nonempty U₀] [Nonempty U₁] [Nonempty V] (hV₁ : V ≤ U₁)
    (t₀ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₀) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₀)
    (t₁ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₁) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₁) (s : Γ(M, V)) :
    sectionGenericVec t₀ V s = (transitionGL t₀ t₁).1.mulVec
      (fun j ↦ C.germToFunctionField V ((trivSectionsEquiv hV₁ t₁).symm s j)) := by
  have : Nonempty (V ⊓ U₀ : C.Opens) := nonempty_inf_opens V U₀
  have hV0 : V ⊓ U₀ ≤ U₀ := inf_le_right
  have hV1' : V ⊓ U₀ ≤ U₁ := inf_le_left.trans hV₁
  have htr := transitionGL_mulVec_of_le hV0 hV1' t₀ t₁ (M.presheaf.map (homOfLE inf_le_left).op s)
  change (fun i ↦ C.germToFunctionField (V ⊓ U₀)
    ((trivSectionsEquiv hV0 t₀).symm (M.presheaf.map (homOfLE inf_le_left).op s) i)) = _
  rw [← htr]
  congr 1
  ext j
  rw [trivSectionsEquiv_symm_map inf_le_left hV₁ t₁, germToFunctionField_map]

/-- Rational-vector embedding `M ⟶ rationalVec C r` induced by a trivialization `t₀` on a
nonempty open `U₀`. -/
private def rationalEmbed {M : C.Modules} {r : ℕ} {U₀ : C.Opens} [Nonempty U₀]
    (t₀ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₀) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₀) :
    M ⟶ rationalVec C r :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun := fun s ↦ by
            classical
            exact if hU : Nonempty U.unop then
              have : Nonempty U.unop := hU
              (rationalVecEquiv U.unop).symm (sectionGenericVec t₀ U.unop s)
            else 0
          map_zero' := by
            classical
            by_cases hU : Nonempty U.unop
            · have : Nonempty U.unop := hU
              have hz : sectionGenericVec t₀ U.unop (0 : Γ(M, U.unop)) = 0 := by
                ext j; simp [sectionGenericVec]
              change (if h : Nonempty U.unop then
                (rationalVecEquiv U.unop).symm (sectionGenericVec t₀ U.unop (0 : Γ(M, U.unop)))
              else 0) = 0
              simp [hU, hz]
            · simp [hU]
          map_add' := fun s₁ s₂ ↦ by
            classical
            by_cases hU : Nonempty U.unop
            · have : Nonempty U.unop := hU
              let u₁ : Γ(M, U.unop) := s₁
              let u₂ : Γ(M, U.unop) := s₂
              have hadd : sectionGenericVec t₀ U.unop (u₁ + u₂) =
                  sectionGenericVec t₀ U.unop u₁ + sectionGenericVec t₀ U.unop u₂ := by
                ext j; simp [sectionGenericVec]
              change (if h : Nonempty U.unop then
                (rationalVecEquiv U.unop).symm (sectionGenericVec t₀ U.unop (u₁ + u₂)) else 0) =
                (if h : Nonempty U.unop then
                  (rationalVecEquiv U.unop).symm (sectionGenericVec t₀ U.unop u₁) else 0) +
                (if h : Nonempty U.unop then
                  (rationalVecEquiv U.unop).symm (sectionGenericVec t₀ U.unop u₂) else 0)
              simp [hU, hadd]
            · simp [hU] }
      naturality {U V} f := by
        classical
        ext s
        by_cases hV : Nonempty V.unop
        · have : Nonempty V.unop := hV
          have hU : Nonempty U.unop := ⟨⟨hV.some.1, f.unop.le hV.some.2⟩⟩
          have : Nonempty U.unop := hU
          let s' : Γ(M, U.unop) := s
          apply (rationalVecEquiv V.unop).injective
          change rationalVecEquiv V.unop (if h : Nonempty V.unop then
            (rationalVecEquiv V.unop).symm (sectionGenericVec t₀ V.unop
              (M.presheaf.map f.unop.op s')) else 0) =
            rationalVecEquiv V.unop ((rationalVec C r).presheaf.map f.unop.op
              (if h : Nonempty U.unop then
                (rationalVecEquiv U.unop).symm (sectionGenericVec t₀ U.unop s') else 0))
          simp only [hV, hU, ↓reduceDIte, LinearEquiv.apply_symm_apply]
          rw [rationalVecEquiv_map f.unop, LinearEquiv.apply_symm_apply,
            sectionGenericVec_map t₀ f.unop s']
        · have hbot : V.unop = ⊥ := by ext y; simpa using fun hy ↦ hV ⟨⟨y, hy⟩⟩
          exact (subsingleton_rationalVec (C := C) (r := r) V.unop hbot).elim _ _ }
    (fun U a s ↦ by
      classical
      by_cases hU : Nonempty U.unop
      · have : Nonempty U.unop := hU
        let a' : Γ(C, U.unop) := a
        let s' : Γ(M, U.unop) := s
        have hsm : sectionGenericVec t₀ U.unop (a' • s') =
            a' • sectionGenericVec t₀ U.unop s' := by
          have : Nonempty (U.unop ⊓ U₀ : C.Opens) := nonempty_inf_opens U.unop U₀
          ext j
          change C.germToFunctionField (U.unop ⊓ U₀) ((trivSectionsEquiv inf_le_right t₀).symm
              (M.presheaf.map (homOfLE inf_le_left).op (a' • s')) j) =
            C.germToFunctionField U.unop a' * sectionGenericVec t₀ U.unop s' j
          let iL : U.unop ⊓ U₀ ⟶ U.unop := homOfLE inf_le_left
          have hm : M.presheaf.map iL.op (a' • s') =
              C.presheaf.map iL.op a' • M.presheaf.map iL.op s' :=
            (M.val.map iL.op).hom.map_smul a' s'
          rw [hm, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, germToFunctionField_map]
          rfl
        apply (rationalVecEquiv U.unop).injective
        change rationalVecEquiv U.unop (if h : Nonempty U.unop then
          (rationalVecEquiv U.unop).symm (sectionGenericVec t₀ U.unop (a' • s')) else 0) =
          rationalVecEquiv U.unop (a' • if h : Nonempty U.unop then
            (rationalVecEquiv U.unop).symm (sectionGenericVec t₀ U.unop s') else 0)
        simp only [hU, ↓reduceDIte, map_smul, LinearEquiv.apply_symm_apply, hsm]
      · have hbot : U.unop = ⊥ := by ext y; simpa using fun hy ↦ hU ⟨⟨y, hy⟩⟩
        exact (subsingleton_rationalVec (C := C) (r := r) U.unop hbot).elim _ _)⟩

private lemma rationalVecEquiv_rationalEmbed {M : C.Modules} {r : ℕ} {U₀ V : C.Opens}
    [Nonempty U₀] [Nonempty V]
    (t₀ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₀) (ULift.{u} (Fin r)) ≅
      (M : SheafOfModules C.ringCatSheaf).over U₀) (s : Γ(M, V)) :
    rationalVecEquiv V (Scheme.Modules.Hom.app (rationalEmbed t₀) V s) =
      sectionGenericVec t₀ V s := by
  classical
  have hV : Nonempty V := inferInstance
  have hval : Scheme.Modules.Hom.app (rationalEmbed t₀) V s =
      (rationalVecEquiv V).symm (sectionGenericVec t₀ V s) := by
    change (if h : Nonempty V then (rationalVecEquiv V).symm (sectionGenericVec t₀ V s) else 0) = _
    simp [hV]
  rw [hval, LinearEquiv.apply_symm_apply]

private lemma rationalEmbed_app_injective {r : ℕ} (E : FixedRank C r) {U₀ : C.Opens} [Nonempty U₀]
    (t₀ : _root_.SheafOfModules.free (R := C.ringCatSheaf.over U₀) (ULift.{u} (Fin r)) ≅
      (E.obj.obj : SheafOfModules C.ringCatSheaf).over U₀) (V : C.Opens) :
    Function.Injective (Scheme.Modules.Hom.app (rationalEmbed t₀) V) := by
  intro s₁ s₂ h
  choose W hyW tW using fun y : V ↦ exists_mem_freeIso E (y : C)
  let V' : V → C.Opens := fun y ↦ V ⊓ W y
  have hcover : V ≤ iSup V' := fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hy, hyW ⟨y, hy⟩⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨E.obj.obj.presheaf, E.obj.obj.isSheaf⟩ V' V
    (fun y ↦ homOfLE inf_le_left) hcover s₁ s₂ fun y ↦ ?_
  have : Nonempty (V' y) := ⟨⟨y, y.2, hyW y⟩⟩
  have : Nonempty V := ⟨⟨y, y.2⟩⟩
  have : Nonempty (W y) := ⟨⟨y, hyW y⟩⟩
  have hvec : sectionGenericVec t₀ (V' y) (E.obj.obj.presheaf.map (homOfLE inf_le_left).op s₁) =
      sectionGenericVec t₀ (V' y) (E.obj.obj.presheaf.map (homOfLE inf_le_left).op s₂) := by
    rw [sectionGenericVec_map t₀ (homOfLE inf_le_left),
      sectionGenericVec_map t₀ (homOfLE inf_le_left),
      ← rationalVecEquiv_rationalEmbed t₀, ← rationalVecEquiv_rationalEmbed t₀, h]
  let ty := (tW y).some
  rw [sectionGenericVec_eq_transitionGL inf_le_right t₀ ty,
    sectionGenericVec_eq_transitionGL inf_le_right t₀ ty] at hvec
  have hmul := congrArg ((transitionGL t₀ ty)⁻¹.1.mulVec) hvec
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at hmul
  apply (trivSectionsEquiv (inf_le_right : V' y ≤ W y) ty).symm.injective
  funext j
  exact C.germToFunctionField_injective (V' y) (congrFun hmul j)

/-- **Adelic realization theorem**: on an integral Noetherian scheme `C` of dimension `≤ 1` whose
codimension-one local rings are DVRs, every constant-rank vector bundle `E : FixedRank C r` is
isomorphic to the lattice sheaf `Λ.toSheaf` of some `Λ : BundleLattice C r`. -/
theorem exists_bundleLattice_iso [IsNoetherian C]
    [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    (hdim : ∀ y : C, coheight y ≤ 1) {r : ℕ} (E : FixedRank C r) :
    ∃ Λ : BundleLattice C r, Nonempty (E.obj.obj ≅ Λ.toSheaf) := by
  classical
  have : Nonempty C := ⟨genericPoint C⟩
  obtain ⟨U₀, hηU₀, ⟨t₀⟩⟩ := exists_mem_freeIso E (genericPoint C)
  have : Nonempty U₀ := ⟨⟨genericPoint C, hηU₀⟩⟩
  choose Ux hxU tx using fun x : CodimensionOnePoint C ↦ exists_mem_freeIso E (x : C)
  have hUx_ne : ∀ x : CodimensionOnePoint C, Nonempty (Ux x) := fun x ↦ ⟨⟨x, hxU x⟩⟩
  let Λ : BundleLattice C r :=
    { frame := fun x ↦
        if (x : C) ∈ U₀ then 1 else
          have := hUx_ne x
          transitionGL t₀ (tx x).some
      finite_nonunimodular := by
        refine (CodimensionOnePoint.finite_setOfPred_notMem U₀).subset fun x hx ↦ ?_
        intro hxU₀
        exact hx (by simp [hxU₀]) }
  have hmem : ∀ (U : C.Opensᵒᵖ) (s : E.obj.obj.val.obj U),
      (rationalEmbed t₀).val.app U s ∈ Λ.submodule.toSubmodule.obj U := by
    intro U s
    induction U using Opposite.rec with | op U =>
    rw [BundleLattice.submodule_obj_unop]
    intro x hx _
    have : Nonempty U := inferInstance
    let s' : Γ(E.obj.obj, U) := s
    change ∀ i : Fin r, 0 ≤ C.ord
      (((Λ.frame x)⁻¹.1.mulVec (rationalVecEquiv U
        (Scheme.Modules.Hom.app (rationalEmbed t₀) U s'))) i) (x : C)
    rw [rationalVecEquiv_rationalEmbed t₀]
    by_cases hxU₀ : (x : C) ∈ U₀
    · have : Nonempty (U ⊓ U₀ : C.Opens) := ⟨⟨x, hx, hxU₀⟩⟩
      rw [← sectionGenericVec_map t₀ (homOfLE (inf_le_left : U ⊓ U₀ ≤ U)),
        sectionGenericVec_eq_of_le_U₀ inf_le_right t₀]
      intro i
      simp only [Λ, hxU₀, ↓reduceIte, inv_one, Units.val_one, Matrix.one_mulVec]
      exact Scheme.ord_germToFunctionField_nonneg _ ⟨hx, hxU₀⟩
    · have := hUx_ne x
      have : Nonempty (U ⊓ Ux x : C.Opens) := ⟨⟨x, hx, hxU x⟩⟩
      rw [← sectionGenericVec_map t₀ (homOfLE (inf_le_left : U ⊓ Ux x ≤ U)),
        sectionGenericVec_eq_transitionGL inf_le_right t₀ (tx x).some]
      have hfr : Λ.frame x = transitionGL t₀ (tx x).some := by simp [Λ, hxU₀]
      rw [hfr, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      intro i
      exact Scheme.ord_germToFunctionField_nonneg _ ⟨hx, hxU x⟩
  let Φ : E.obj.obj ⟶ Λ.toSheaf := Λ.submodule.lift (rationalEmbed t₀) hmem
  have hΦ_iso : IsIso Φ := by
    refine SheafOfModules.Submodule.isIso_lift _ _ hmem
      (fun U ↦ rationalEmbed_app_injective E t₀ U.unop) fun U v hv ↦ ?_
    induction U using Opposite.rec with | op U =>
    rw [BundleLattice.submodule_obj_unop] at hv
    let v' : Γ(rationalVec C r, U) := v
    rcases isEmpty_or_nonempty U with hempty | hneU
    · have hbot : U = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
      exact ⟨0, (subsingleton_rationalVec (C := C) (r := r) U hbot).elim _ _⟩
    · let S : Finset (CodimensionOnePoint C) :=
        (CodimensionOnePoint.finite_setOfPred_notMem U₀).toFinset
      let V : U → C.Opens := fun y ↦
        if (y : C) ∈ U₀ then U ⊓ U₀ else
          if hco : coheight (y : C) = 1 then
            U ⊓ Ux ⟨y, hco⟩ ⊓ BundleLattice.openComplFinset hdim (S.erase ⟨y, hco⟩)
          else U ⊓ U₀
      have hco_of_not_mem : ∀ y : C, y ∉ U₀ → coheight y = 1 := fun y hyU₀ ↦ by
        have hle : coheight y ≤ 1 := hdim y
        have hne0 : coheight y ≠ 0 := by
          intro h0
          have hyη : y = genericPoint C :=
            TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp h0)
          exact hyU₀ (hyη ▸ hηU₀)
        exact le_antisymm hle (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0))
      have hyV : ∀ y : U, (y : C) ∈ V y := fun y ↦ by
        by_cases hyU₀ : (y : C) ∈ U₀
        · simp [V, hyU₀, y.2]
        · have hco := hco_of_not_mem y hyU₀
          simp only [V, hyU₀, hco, ↓reduceIte, ↓reduceDIte]
          refine ⟨⟨y.2, hxU ⟨y, hco⟩⟩, (BundleLattice.mem_openComplFinset_iff hdim _ _).mpr ?_⟩
          intro x hx hxy
          exact (Finset.mem_erase.mp hx).1 (Subtype.ext hxy)
      have hVU : ∀ y : U, V y ≤ U := fun y ↦ by
        dsimp only [V]
        split_ifs <;> [exact inf_le_left; exact inf_le_left.trans inf_le_left; exact inf_le_left]
      have hloc : ∀ y : U, ∃ s : Γ(E.obj.obj, V y),
          Scheme.Modules.Hom.app (rationalEmbed t₀) (V y) s =
            (rationalVec C r).presheaf.map (homOfLE (hVU y)).op v' := by
        intro y
        have : Nonempty (V y) := ⟨⟨y, hyV y⟩⟩
        by_cases hyU₀ : (y : C) ∈ U₀
        · have hVy_eq : V y = U ⊓ U₀ := by simp [V, hyU₀]
          have hVU₀ : V y ≤ U₀ := hVy_eq ▸ inf_le_right
          have hord : ∀ j : Fin r, ∀ x : CodimensionOnePoint C, (x : C) ∈ V y →
              0 ≤ C.ord (rationalVecEquiv U v' j) (x : C) := fun j x hx ↦ by
            have hxU₀ : (x : C) ∈ U₀ := hVU₀ hx
            have h := (BundleLattice.mem_sections_iff.mp hv) x (hVU y hx) j
            simp only [Λ, hxU₀, ↓reduceIte, inv_one, Units.val_one, Matrix.one_mulVec] at h
            exact h
          choose a ha using fun j : Fin r ↦ Scheme.exists_germToFunctionField_eq_of_ord_nonneg
            (fun _ _ ↦ inferInstance) (fun z _ ↦ hdim z) (hord j)
          refine ⟨trivSectionsEquiv hVU₀ t₀ a, (rationalVecEquiv (V y)).injective ?_⟩
          rw [rationalVecEquiv_rationalEmbed t₀, sectionGenericVec_eq_of_le_U₀ hVU₀ t₀,
            LinearEquiv.symm_apply_apply, rationalVecEquiv_map (homOfLE (hVU y))]
          funext j; exact ha j
        · have hco := hco_of_not_mem y hyU₀
          let x₀ : CodimensionOnePoint C := ⟨y, hco⟩
          have := hUx_ne x₀
          have hVy_eq : V y = U ⊓ Ux x₀ ⊓ BundleLattice.openComplFinset hdim (S.erase x₀) := by
            simp [V, hyU₀, hco, x₀]
          have hVUx : V y ≤ Ux x₀ := hVy_eq ▸ (inf_le_left.trans inf_le_right)
          let G := transitionGL t₀ (tx x₀).some
          let w : Fin r → C.functionField := G⁻¹.1 *ᵥ rationalVecEquiv U v'
          have hw_ord : ∀ j : Fin r, ∀ x : CodimensionOnePoint C, (x : C) ∈ V y →
              0 ≤ C.ord (w j) (x : C) := fun j x hx ↦ by
            by_cases hxx₀ : x = x₀
            · subst hxx₀
              have hfr : Λ.frame x₀ = G := by simp [Λ, G, x₀, hyU₀]
              have h := (BundleLattice.mem_sections_iff.mp hv) x₀ (hVU y hx) j
              rwa [hfr] at h
            · have hxCompl : (x : C) ∈ BundleLattice.openComplFinset hdim (S.erase x₀) :=
                (hVy_eq ▸ hx).2
              have hxU₀ : (x : C) ∈ U₀ := by
                by_contra hnot
                exact (BundleLattice.mem_openComplFinset_iff hdim _ _).mp hxCompl x
                  (Finset.mem_erase.mpr ⟨hxx₀, (Set.Finite.mem_toFinset _).mpr hnot⟩) rfl
              have hGuni : IsUnimodularAt G x :=
                isUnimodularAt_transitionGL t₀ (tx x₀).some hxU₀ (hVUx hx)
              have hvx : ∀ i : Fin r, 0 ≤ C.ord (rationalVecEquiv U v' i) (x : C) := fun i ↦ by
                have h := (BundleLattice.mem_sections_iff.mp hv) x (hVU y hx) i
                simp only [Λ, hxU₀, ↓reduceIte, inv_one, Units.val_one, Matrix.one_mulVec] at h
                exact h
              exact ord_mulVec_nonneg hGuni.2 hvx j
          choose c hc using fun j : Fin r ↦ Scheme.exists_germToFunctionField_eq_of_ord_nonneg
            (fun _ _ ↦ inferInstance) (fun z _ ↦ hdim z) (hw_ord j)
          refine ⟨trivSectionsEquiv hVUx (tx x₀).some c, (rationalVecEquiv (V y)).injective ?_⟩
          rw [rationalVecEquiv_rationalEmbed t₀,
            sectionGenericVec_eq_transitionGL hVUx t₀ (tx x₀).some,
            LinearEquiv.symm_apply_apply, rationalVecEquiv_map (homOfLE (hVU y))]
          have hcw : (fun j ↦ C.germToFunctionField (V y) (c j)) = w := funext hc
          rw [hcw]
          simp [w, G, Matrix.mulVec_mulVec]
      choose s hs using hloc
      have hcompat : TopCat.Presheaf.IsCompatible E.obj.obj.presheaf V s := by
        intro y z
        apply rationalEmbed_app_injective E t₀ (V y ⊓ V z)
        have hnat {A B : C.Opens} (i : B ⟶ A) (a : Γ(E.obj.obj, A)) :
            Scheme.Modules.Hom.app (rationalEmbed t₀) B (E.obj.obj.presheaf.map i.op a) =
              (rationalVec C r).presheaf.map i.op (Scheme.Modules.Hom.app (rationalEmbed t₀) A a) :=
          (rationalEmbed t₀).mapPresheaf.naturality_apply i.op a
        rw [hnat, hnat, hs y, hs z]
        have hcomp1 : (rationalVec C r).presheaf.map (Opens.infLELeft (V y) (V z)).op
            ((rationalVec C r).presheaf.map (homOfLE (hVU y)).op v') =
            (rationalVec C r).presheaf.map (homOfLE ((inf_le_left.trans (hVU y)) :
              V y ⊓ V z ≤ U)).op v' := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        have hcomp2 : (rationalVec C r).presheaf.map (Opens.infLERight (V y) (V z)).op
            ((rationalVec C r).presheaf.map (homOfLE (hVU z)).op v') =
            (rationalVec C r).presheaf.map (homOfLE ((inf_le_left.trans (hVU y)) :
              V y ⊓ V z ≤ U)).op v' := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        rw [hcomp1, hcomp2]
      have hcover : U ≤ iSup V := fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
      obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing'
        ⟨E.obj.obj.presheaf, E.obj.obj.isSheaf⟩ V U (fun y ↦ homOfLE (hVU y)) hcover s hcompat
      refine ⟨g, TopCat.Sheaf.eq_of_locally_eq'
        ⟨(rationalVec C r).presheaf, (rationalVec C r).isSheaf⟩ V U
        (fun y ↦ homOfLE (hVU y)) hcover _ _ fun y ↦ ?_⟩
      have hnat := ((rationalEmbed t₀).mapPresheaf.naturality_apply (homOfLE (hVU y)).op g).symm
      change (rationalVec C r).presheaf.map (homOfLE (hVU y)).op
        (Scheme.Modules.Hom.app (rationalEmbed t₀) U g) =
        (rationalVec C r).presheaf.map (homOfLE (hVU y)).op v'
      simpa [hg y, hs y] using hnat
  exact ⟨Λ, ⟨asIso Φ⟩⟩

end IntegralRealization

end BundleRealization

/-! ### Section 5: Kronecker Product of Lattices and Tensor Product Degree Formula -/

namespace BundleLattice

section TensorLattice

variable {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
  [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]

/-- The Kronecker product `Λ₁.tensor Λ₂ : BundleLattice C (r₁ * r₂)` of two bundle lattices,
whose local frame at `x` is the Kronecker product `kronGL (Λ₁.frame x) (Λ₂.frame x)`. -/
def tensor {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁) (Λ₂ : BundleLattice C r₂) :
    BundleLattice C (r₁ * r₂) where
  frame x := kronGL (Λ₁.frame x) (Λ₂.frame x)
  finite_nonunimodular := by
    have hsub : {x : CodimensionOnePoint C |
        ¬ IsUnimodularAt (kronGL (Λ₁.frame x) (Λ₂.frame x)) x} ⊆
        {x | ¬ IsUnimodularAt (Λ₁.frame x) x} ∪ {x | ¬ IsUnimodularAt (Λ₂.frame x) x} := by
      intro x hx
      by_contra h
      rw [Set.mem_union, not_or] at h
      exact hx (isUnimodularAt_kronGL (not_not.mp h.1) (not_not.mp h.2))
    exact (Λ₁.finite_nonunimodular.union Λ₂.finite_nonunimodular).subset hsub

@[simp]
lemma tensor_frame {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁) (Λ₂ : BundleLattice C r₂)
    (x : CodimensionOnePoint C) :
    (Λ₁.tensor Λ₂).frame x = kronGL (Λ₁.frame x) (Λ₂.frame x) := rfl

omit [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))] in
/-- Order of a natural-number power of a nonzero rational function. -/
private lemma ord_pow_ne_zero {f : C.functionField} (hf : f ≠ 0) (n : ℕ)
    (x : CodimensionOnePoint C) :
    C.ord (f ^ n) (x : C) = (n : ℤ) * C.ord f (x : C) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, C.ord_mul (pow_ne_zero n hf) hf, ih]
    push_cast; ring

/-- Entry evaluation of `KempfFlag.kronMatrix` at a product column index. -/
private lemma kronMatrix_entry {R : Type*} [CommRing R] {r₁ r₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin r₁) R) (B : Matrix (Fin r₂) (Fin r₂) R)
    (p : Fin (r₁ * r₂)) (j₁ : Fin r₁) (j₂ : Fin r₂) :
    KempfFlag.kronMatrix A B p (finProdFinEquiv (j₁, j₂)) =
      A (finProdFinEquiv.symm p).1 j₁ * B (finProdFinEquiv.symm p).2 j₂ := by
  change A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm (finProdFinEquiv (j₁, j₂))).1 *
      B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm (finProdFinEquiv (j₁, j₂))).2 = _
  rw [Equiv.symm_apply_apply]

/-- Determinant of `kronGL g₁ g₂` equals `(det g₁)^r₂ * (det g₂)^r₁`. -/
private lemma det_kronGL {K : Type*} [Field K] {r₁ r₂ : ℕ}
    (g₁ : GL (Fin r₁) K) (g₂ : GL (Fin r₂) K) :
    (kronGL g₁ g₂).1.det = g₁.1.det ^ r₂ * g₂.1.det ^ r₁ := by
  have hsub : (kronGL g₁ g₂).1 =
      (Matrix.kroneckerMap (· * ·) g₁.1 g₂.1).reindex finProdFinEquiv finProdFinEquiv := by
    ext p q
    rfl
  rw [hsub, Matrix.det_reindex_self, Matrix.det_kronecker]
  simp

/-- The determinant Weil divisor of `Λ₁.tensor Λ₂` is `r₂ • Λ₁.detDivisor + r₁ • Λ₂.detDivisor`. -/
lemma detDivisor_tensor {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁) (Λ₂ : BundleLattice C r₂) :
    (Λ₁.tensor Λ₂).detDivisor = (r₂ : ℤ) • Λ₁.detDivisor + (r₁ : ℤ) • Λ₂.detDivisor := by
  ext x
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, detDivisor_apply, tensor_frame,
    det_kronGL]
  have h1 : (Λ₁.frame x).1.det ^ r₂ ≠ 0 := pow_ne_zero r₂ (det_gl_ne_zero _)
  have h2 : (Λ₂.frame x).1.det ^ r₁ ≠ 0 := pow_ne_zero r₁ (det_gl_ne_zero _)
  rw [C.ord_mul h1 h2, ord_pow_ne_zero (det_gl_ne_zero _), ord_pow_ne_zero (det_gl_ne_zero _)]
  ring

/-- The adelic degree of `Λ₁.tensor Λ₂` satisfies
`deg_k(Λ₁.tensor Λ₂) = r₂ · deg_k(Λ₁) + r₁ · deg_k(Λ₂)`. -/
lemma latticeDegree_tensor (k : Type u) [Field k] [C.Over (Spec (.of k))] {r₁ r₂ : ℕ}
    (Λ₁ : BundleLattice C r₁) (Λ₂ : BundleLattice C r₂) :
    (Λ₁.tensor Λ₂).latticeDegree k =
      (r₂ : ℤ) * Λ₁.latticeDegree k + (r₁ : ℤ) * Λ₂.latticeDegree k := by
  rw [latticeDegree_def, detDivisor_tensor, map_add, map_zsmul, map_zsmul,
    ← latticeDegree_def, ← latticeDegree_def, zsmul_eq_mul, zsmul_eq_mul,
    Int.cast_id, Int.cast_id]

/-- Kronecker product of two sections `s₁ ∈ Γ(Λ₁.toSheaf, U)` and `s₂ ∈ Γ(Λ₂.toSheaf, U)`. -/
private def sectionsKron {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁) (Λ₂ : BundleLattice C r₂)
    (U : C.Opens) (s₁ : Γ(Λ₁.toSheaf, U)) (s₂ : Γ(Λ₂.toSheaf, U)) :
    Γ((Λ₁.tensor Λ₂).toSheaf, U) := by
  classical
  by_cases hU : Nonempty U
  · have : Nonempty U := hU
    let v : Γ(rationalVec C (r₁ * r₂), U) :=
      (rationalVecEquiv U).symm fun p ↦
        Λ₁.sectionVec U s₁ (finProdFinEquiv.symm p).1 *
          Λ₂.sectionVec U s₂ (finProdFinEquiv.symm p).2
    have hv : v ∈ (Λ₁.tensor Λ₂).sections U := mem_sections_iff.mpr fun x hx p ↦ by
      rw [LinearEquiv.apply_symm_apply]
      set i₁ := (finProdFinEquiv.symm p).1
      set i₂ := (finProdFinEquiv.symm p).2
      have hvec : (((Λ₁.tensor Λ₂).frame x)⁻¹.1.mulVec
          fun q ↦ Λ₁.sectionVec U s₁ (finProdFinEquiv.symm q).1 *
            Λ₂.sectionVec U s₂ (finProdFinEquiv.symm q).2) p =
          ((Λ₁.frame x)⁻¹.1.mulVec (Λ₁.sectionVec U s₁)) i₁ *
            ((Λ₂.frame x)⁻¹.1.mulVec (Λ₂.sectionVec U s₂)) i₂ := by
        simp only [Matrix.mulVec, dotProduct, tensor_frame, kronGL_inv_val]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [kronMatrix_entry, Equiv.symm_apply_apply]
        ring
      rw [hvec]
      have h1 := Λ₁.sectionVec_ord_nonneg s₁ hx i₁
      have h2 := Λ₂.sectionVec_ord_nonneg s₂ hx i₂
      rcases eq_or_ne (((Λ₁.frame x)⁻¹.1.mulVec (Λ₁.sectionVec U s₁)) i₁) 0 with ha | ha
      · rw [ha, zero_mul, Scheme.ord_zero]; exact le_refl 0
      · rcases eq_or_ne (((Λ₂.frame x)⁻¹.1.mulVec (Λ₂.sectionVec U s₂)) i₂) 0 with hb | hb
        · rw [hb, mul_zero, Scheme.ord_zero]; exact le_refl 0
        · rw [C.ord_mul ha hb]; omega
    exact (Λ₁.tensor Λ₂).sectionMk v hv
  · exact 0

private lemma sectionVec_sectionsKron {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁)
    (Λ₂ : BundleLattice C r₂) (U : C.Opens) [Nonempty U]
    (s₁ : Γ(Λ₁.toSheaf, U)) (s₂ : Γ(Λ₂.toSheaf, U)) (p : Fin (r₁ * r₂)) :
    (Λ₁.tensor Λ₂).sectionVec U (sectionsKron Λ₁ Λ₂ U s₁ s₂) p =
      Λ₁.sectionVec U s₁ (finProdFinEquiv.symm p).1 *
        Λ₂.sectionVec U s₂ (finProdFinEquiv.symm p).2 := by
  classical
  have hU : Nonempty U := inferInstance
  change rationalVecEquiv U (Scheme.Modules.Hom.app (Λ₁.tensor Λ₂).ι U
    (sectionsKron Λ₁ Λ₂ U s₁ s₂)) p = _
  simp only [sectionsKron, hU, ↓reduceDIte, ι_app_sectionMk, LinearEquiv.apply_symm_apply]

private lemma sectionsKron_add_left {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁)
    (Λ₂ : BundleLattice C r₂) (U : C.Opens)
    (s₁ s₁' : Γ(Λ₁.toSheaf, U)) (s₂ : Γ(Λ₂.toSheaf, U)) :
    sectionsKron Λ₁ Λ₂ U (s₁ + s₁') s₂ =
      sectionsKron Λ₁ Λ₂ U s₁ s₂ + sectionsKron Λ₁ Λ₂ U s₁' s₂ := by
  rcases isEmpty_or_nonempty U with hempty | hne
  · have hbot : U = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
    have hsubV := subsingleton_rationalVec (C := C) (r := r₁ * r₂) U hbot
    exact ((Λ₁.tensor Λ₂).ι_app_injective U).subsingleton.elim _ _
  · apply (Λ₁.tensor Λ₂).sectionVec_injective U
    ext p
    simp only [sectionVec_add, Pi.add_apply, sectionVec_sectionsKron, add_mul]

private lemma sectionsKron_add_right {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁)
    (Λ₂ : BundleLattice C r₂) (U : C.Opens)
    (s₁ : Γ(Λ₁.toSheaf, U)) (s₂ s₂' : Γ(Λ₂.toSheaf, U)) :
    sectionsKron Λ₁ Λ₂ U s₁ (s₂ + s₂') =
      sectionsKron Λ₁ Λ₂ U s₁ s₂ + sectionsKron Λ₁ Λ₂ U s₁ s₂' := by
  rcases isEmpty_or_nonempty U with hempty | hne
  · have hbot : U = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
    have hsubV := subsingleton_rationalVec (C := C) (r := r₁ * r₂) U hbot
    exact ((Λ₁.tensor Λ₂).ι_app_injective U).subsingleton.elim _ _
  · apply (Λ₁.tensor Λ₂).sectionVec_injective U
    ext p
    simp only [sectionVec_add, Pi.add_apply, sectionVec_sectionsKron, mul_add]

private lemma sectionsKron_smul_left {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁)
    (Λ₂ : BundleLattice C r₂) (U : C.Opens) (a : Γ(C, U))
    (s₁ : Γ(Λ₁.toSheaf, U)) (s₂ : Γ(Λ₂.toSheaf, U)) :
    sectionsKron Λ₁ Λ₂ U (a • s₁) s₂ = a • sectionsKron Λ₁ Λ₂ U s₁ s₂ := by
  rcases isEmpty_or_nonempty U with hempty | hne
  · have hbot : U = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
    have hsubV := subsingleton_rationalVec (C := C) (r := r₁ * r₂) U hbot
    exact ((Λ₁.tensor Λ₂).ι_app_injective U).subsingleton.elim _ _
  · apply (Λ₁.tensor Λ₂).sectionVec_injective U
    ext p
    simp only [sectionVec_smul, Pi.smul_apply, smul_eq_mul, sectionVec_sectionsKron, mul_assoc]

private lemma sectionsKron_smul_right {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁)
    (Λ₂ : BundleLattice C r₂) (U : C.Opens) (a : Γ(C, U))
    (s₁ : Γ(Λ₁.toSheaf, U)) (s₂ : Γ(Λ₂.toSheaf, U)) :
    sectionsKron Λ₁ Λ₂ U s₁ (a • s₂) = a • sectionsKron Λ₁ Λ₂ U s₁ s₂ := by
  rcases isEmpty_or_nonempty U with hempty | hne
  · have hbot : U = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
    have hsubV := subsingleton_rationalVec (C := C) (r := r₁ * r₂) U hbot
    exact ((Λ₁.tensor Λ₂).ι_app_injective U).subsingleton.elim _ _
  · apply (Λ₁.tensor Λ₂).sectionVec_injective U
    ext p
    simp only [sectionVec_smul, Pi.smul_apply, smul_eq_mul, sectionVec_sectionsKron]
    ring

private lemma sectionsKron_map {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁)
    (Λ₂ : BundleLattice C r₂) {U V : C.Opens} (i : V ⟶ U)
    (s₁ : Γ(Λ₁.toSheaf, U)) (s₂ : Γ(Λ₂.toSheaf, U)) :
    sectionsKron Λ₁ Λ₂ V (Λ₁.toSheaf.presheaf.map i.op s₁)
        (Λ₂.toSheaf.presheaf.map i.op s₂) =
      (Λ₁.tensor Λ₂).toSheaf.presheaf.map i.op (sectionsKron Λ₁ Λ₂ U s₁ s₂) := by
  rcases isEmpty_or_nonempty V with hempty | hneV
  · have hbot : V = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
    have hsubV := subsingleton_rationalVec (C := C) (r := r₁ * r₂) V hbot
    exact ((Λ₁.tensor Λ₂).ι_app_injective V).subsingleton.elim _ _
  · have : Nonempty U := ⟨⟨hneV.some.1, i.le hneV.some.2⟩⟩
    apply (Λ₁.tensor Λ₂).sectionVec_injective V
    ext p
    rw [sectionVec_sectionsKron, sectionVec_map, sectionVec_map, sectionVec_map,
      sectionVec_sectionsKron]

/-- Sectionwise tensor-product multiplication map on `U`. -/
private def sectionsKronLift {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁)
    (Λ₂ : BundleLattice C r₂) (U : C.Opens) :
    TensorProduct Γ(C, U) Γ(Λ₁.toSheaf, U) Γ(Λ₂.toSheaf, U) →ₗ[Γ(C, U)]
      Γ((Λ₁.tensor Λ₂).toSheaf, U) :=
  TensorProduct.lift <| LinearMap.mk₂ Γ(C, U) (sectionsKron Λ₁ Λ₂ U)
    (sectionsKron_add_left Λ₁ Λ₂ U) (sectionsKron_smul_left Λ₁ Λ₂ U)
    (sectionsKron_add_right Λ₁ Λ₂ U) (sectionsKron_smul_right Λ₁ Λ₂ U)

/-- Presheaf-of-modules morphism `Λ₁.toSheaf.val ⊗ Λ₂.toSheaf.val ⟶ (Λ₁.tensor Λ₂).toSheaf.val`. -/
private def tensorPresheafHom {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁)
    (Λ₂ : BundleLattice C r₂) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := C.sheaf.obj)
        Λ₁.toSheaf.val Λ₂.toSheaf.val ⟶
      (Λ₁.tensor Λ₂).toSheaf.val where
  app U := ModuleCat.MonoidalCategory.tensorLift
    (sectionsKron Λ₁ Λ₂ U.unop)
    (sectionsKron_add_left Λ₁ Λ₂ U.unop) (sectionsKron_smul_left Λ₁ Λ₂ U.unop)
    (sectionsKron_add_right Λ₁ Λ₂ U.unop) (sectionsKron_smul_right Λ₁ Λ₂ U.unop)
  naturality f :=
    ModuleCat.MonoidalCategory.tensor_ext fun s₁ s₂ ↦
      sectionsKron_map Λ₁ Λ₂ f.unop s₁ s₂

/-- Over any open `V` where both `Λ₁` and `Λ₂` are unimodularly trivialized by `g₁, g₂`,
the sectionwise tensor multiplication map `sectionsKronLift` is bijective. -/
private lemma bijective_sectionsKronLift {r₁ r₂ : ℕ} (Λ₁ : BundleLattice C r₁)
    (Λ₂ : BundleLattice C r₂) {V : C.Opens} (hdim : ∀ y ∈ V, coheight y ≤ 1)
    (g₁ : GL (Fin r₁) C.functionField) (g₂ : GL (Fin r₂) C.functionField)
    (hV₁ : ∀ x : CodimensionOnePoint C, (x : C) ∈ V →
      IsUnimodularAt (g₁⁻¹ * Λ₁.frame x) x)
    (hV₂ : ∀ x : CodimensionOnePoint C, (x : C) ∈ V →
      IsUnimodularAt (g₂⁻¹ * Λ₂.frame x) x) :
    Function.Bijective (sectionsKronLift Λ₁ Λ₂ V) := by
  have hV₁₂ : ∀ x : CodimensionOnePoint C, (x : C) ∈ V →
      IsUnimodularAt ((kronGL g₁ g₂)⁻¹ * (Λ₁.tensor Λ₂).frame x) x := fun x hx ↦ by
    have heq : (kronGL g₁ g₂)⁻¹ * (Λ₁.tensor Λ₂).frame x =
        kronGL (g₁⁻¹ * Λ₁.frame x) (g₂⁻¹ * Λ₂.frame x) := by
      apply Units.ext
      simp only [Units.val_mul, tensor_frame, kronGL_val, kronGL_inv_val, KempfFlag.kronMatrix_mul]
    rw [heq]
    exact isUnimodularAt_kronGL (hV₁ x hx) (hV₂ x hx)
  let e₁ := Λ₁.sectionsEquivOfFrame hdim g₁ hV₁
  let e₂ := Λ₂.sectionsEquivOfFrame hdim g₂ hV₂
  let e₁₂ := (Λ₁.tensor Λ₂).sectionsEquivOfFrame hdim (kronGL g₁ g₂) hV₁₂
  let R := Γ(C, V)
  let b₁ := Pi.basisFun R (Fin r₁)
  let b₂ := Pi.basisFun R (Fin r₂)
  let eCan : TensorProduct R (Fin r₁ → R) (Fin r₂ → R) ≃ₗ[R]
      (Fin (r₁ * r₂) → R) :=
    (b₁.tensorProduct b₂).equivFun.trans (LinearEquiv.funCongrLeft R R finProdFinEquiv.symm)
  let eTot : TensorProduct R Γ(Λ₁.toSheaf, V) Γ(Λ₂.toSheaf, V) ≃ₗ[R]
      Γ((Λ₁.tensor Λ₂).toSheaf, V) :=
    (TensorProduct.congr e₁.symm e₂.symm).trans (eCan.trans e₁₂)
  have heq : sectionsKronLift Λ₁ Λ₂ V = eTot.toLinearMap := by
    apply TensorProduct.ext'
    intro s₁ s₂
    obtain ⟨a₁, rfl⟩ := e₁.surjective s₁
    obtain ⟨a₂, rfl⟩ := e₂.surjective s₂
    rw [sectionsKronLift, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    have het : eTot (e₁ a₁ ⊗ₜ[R] e₂ a₂) = e₁₂ (eCan (a₁ ⊗ₜ[R] a₂)) := by
      change e₁₂ (eCan ((TensorProduct.congr e₁.symm e₂.symm) (e₁ a₁ ⊗ₜ[Γ(C, V)] e₂ a₂))) = _
      rw [TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    change sectionsKron Λ₁ Λ₂ V (e₁ a₁) (e₂ a₂) = eTot (e₁ a₁ ⊗ₜ[R] e₂ a₂)
    rw [het]
    have hcan : ∀ p : Fin (r₁ * r₂), eCan (a₁ ⊗ₜ[R] a₂) p =
        a₁ (finProdFinEquiv.symm p).1 * a₂ (finProdFinEquiv.symm p).2 := by
      intro p
      change ((b₁.tensorProduct b₂).repr (a₁ ⊗ₜ[R] a₂)) (finProdFinEquiv.symm p) = _
      rw [Module.Basis.tensorProduct_repr_tmul_apply]
      simp [b₁, b₂, smul_eq_mul, mul_comm]
    rcases isEmpty_or_nonempty V with hempty | hneV
    · have hbot : V = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
      have hsubV := subsingleton_rationalVec (C := C) (r := r₁ * r₂) V hbot
      exact ((Λ₁.tensor Λ₂).ι_app_injective V).subsingleton.elim _ _
    · apply (Λ₁.tensor Λ₂).sectionVec_injective V
      ext p
      rw [sectionVec_sectionsKron]
      change Λ₁.sectionVec V
          (∑ j₁ : Fin r₁, a₁ j₁ • Λ₁.frameColSection g₁ hV₁ j₁)
          (finProdFinEquiv.symm p).1 *
        Λ₂.sectionVec V
          (∑ j₂ : Fin r₂, a₂ j₂ • Λ₂.frameColSection g₂ hV₂ j₂)
          (finProdFinEquiv.symm p).2 =
        (Λ₁.tensor Λ₂).sectionVec V (∑ q : Fin (r₁ * r₂),
          eCan (a₁ ⊗ₜ[R] a₂) q •
            (Λ₁.tensor Λ₂).frameColSection (kronGL g₁ g₂) hV₁₂ q) p
      rw [sectionVec_sum, sectionVec_sum, sectionVec_sum]
      simp only [Finset.sum_apply, sectionVec_smul, Pi.smul_apply, smul_eq_mul,
        sectionVec_frameColSection, hcan]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      simp only [Equiv.symm_apply_apply]
      rw [sectionVec_smul, Pi.smul_apply, smul_eq_mul, sectionVec_frameColSection, map_mul,
        kronGL_val]
      dsimp only
      rw [kronMatrix_entry]
      ring
  rw [heq]
  exact eTot.bijective

end TensorLattice

section TensorSheafIso

variable {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
  [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]

/-- **Kronecker product = sheaf tensor product**: on an integral Noetherian scheme `C` of dimension
`≤ 1` with DVR stalks at codimension-one points,
`Λ₁.toSheaf ⊗ Λ₂.toSheaf ≅ (Λ₁.tensor Λ₂).toSheaf`. -/
@[no_expose]
def tensorIso (hdim : ∀ y : C, coheight y ≤ 1) {r₁ r₂ : ℕ}
    (Λ₁ : BundleLattice C r₁) (Λ₂ : BundleLattice C r₂) :
    Λ₁.toSheaf ⊗ Λ₂.toSheaf ≅ (Λ₁.tensor Λ₂).toSheaf := by
  have hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology C)
      ((PresheafOfModules.toPresheaf C.ringCatSheaf.obj).map (tensorPresheafHom Λ₁ Λ₂)) :=
    ⟨fun {U} s y hy ↦ by
      obtain ⟨U₁, hyU₁, g₁, hU₁⟩ := Λ₁.exists_mem_trivializing_open hdim y
      obtain ⟨U₂, hyU₂, g₂, hU₂⟩ := Λ₂.exists_mem_trivializing_open hdim y
      let V : C.Opens := U ⊓ U₁ ⊓ U₂
      have hyV : y ∈ V := ⟨⟨hy, hyU₁⟩, hyU₂⟩
      have hVU : V ≤ U := inf_le_left.trans inf_le_left
      have hV₁ : ∀ x : CodimensionOnePoint C, (x : C) ∈ V →
          IsUnimodularAt (g₁⁻¹ * Λ₁.frame x) x := fun x hx ↦ hU₁ x hx.1.2
      have hV₂ : ∀ x : CodimensionOnePoint C, (x : C) ∈ V →
          IsUnimodularAt (g₂⁻¹ * Λ₂.frame x) x := fun x hx ↦ hU₂ x hx.2
      obtain ⟨z, hz⟩ :=
        (bijective_sectionsKronLift Λ₁ Λ₂ (fun w _ ↦ hdim w) g₁ g₂ hV₁ hV₂).2
          ((Λ₁.tensor Λ₂).toSheaf.presheaf.map (homOfLE hVU).op s)
      exact ⟨V, homOfLE hVU, ⟨z, hz⟩, hyV⟩⟩
  have hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology C)
      ((PresheafOfModules.toPresheaf C.ringCatSheaf.obj).map (tensorPresheafHom Λ₁ Λ₂)) :=
    ⟨fun {U} z z' h y hy ↦ by
      obtain ⟨U₁, hyU₁, g₁, hU₁⟩ := Λ₁.exists_mem_trivializing_open hdim y
      obtain ⟨U₂, hyU₂, g₂, hU₂⟩ := Λ₂.exists_mem_trivializing_open hdim y
      let V : C.Opens := U.unop ⊓ U₁ ⊓ U₂
      have hyV : y ∈ V := ⟨⟨hy, hyU₁⟩, hyU₂⟩
      have hVU : V ≤ U.unop := inf_le_left.trans inf_le_left
      have hV₁ : ∀ x : CodimensionOnePoint C, (x : C) ∈ V →
          IsUnimodularAt (g₁⁻¹ * Λ₁.frame x) x := fun x hx ↦ hU₁ x hx.1.2
      have hV₂ : ∀ x : CodimensionOnePoint C, (x : C) ∈ V →
          IsUnimodularAt (g₂⁻¹ * Λ₂.frame x) x := fun x hx ↦ hU₂ x hx.2
      have hbi :=
        (bijective_sectionsKronLift Λ₁ Λ₂ (fun w _ ↦ hdim w) g₁ g₂ hV₁ hV₂).1
      refine ⟨V, homOfLE hVU, hbi ?_, hyV⟩
      exact (PresheafOfModules.naturality_apply
          (tensorPresheafHom Λ₁ Λ₂) (homOfLE hVU).op z).trans
        ((congrArg ((Λ₁.tensor Λ₂).toSheaf.val.map (homOfLE hVU).op) h).trans
          (PresheafOfModules.naturality_apply
            (tensorPresheafHom Λ₁ Λ₂) (homOfLE hVU).op z').symm)⟩
  have hiso : IsIso ((PresheafOfModules.sheafification (R := C.ringCatSheaf)
      (𝟙 C.ringCatSheaf.obj)).map (tensorPresheafHom Λ₁ Λ₂)) := by
    change ((MorphismProperty.isomorphisms _).inverseImage
      (PresheafOfModules.sheafification (R := C.ringCatSheaf) (𝟙 C.ringCatSheaf.obj)))
        (tensorPresheafHom Λ₁ Λ₂)
    rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
    exact (Opens.grothendieckTopology C).W_of_isLocallyBijective _
  exact _root_.SheafOfModules.tensorUnderlyingIso (R := C.sheaf) Λ₁.toSheaf Λ₂.toSheaf ≪≫
    @asIso _ _ _ _ _ hiso ≪≫
    TauCeti.SheafOfModules.sheafificationIso C.ringCatSheaf (Λ₁.tensor Λ₂).toSheaf

end TensorSheafIso

end BundleLattice

/-- **Tensor product degree formula on curves**: for any two constant-rank vector bundles
`E₁ : FixedRank C r₁` and `E₂ : FixedRank C r₂` on a proper integral curve `C` over `k` with DVR
stalks at codimension-one points, `deg_k(E₁ ⊗ E₂) = r₂ · deg_k(E₁) + r₁ · deg_k(E₂)`. -/
theorem vectorBundleDegree_tensor_of_isCurveOver (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsNoetherian C]
    [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {r₁ r₂ : ℕ} (E₁ : FixedRank C r₁) (E₂ : FixedRank C r₂) :
    vectorBundleDegree k (E₁.tensor E₂) =
      (r₂ : ℤ) * vectorBundleDegree k E₁ + (r₁ : ℤ) * vectorBundleDegree k E₂ := by
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  obtain ⟨Λ₁, ⟨e₁⟩⟩ := exists_bundleLattice_iso hdim E₁
  obtain ⟨Λ₂, ⟨e₂⟩⟩ := exists_bundleLattice_iso hdim E₂
  have e₁₂ : (E₁.tensor E₂).obj.obj ≅ ((Λ₁.tensor Λ₂).toFixedRank hdim).obj.obj :=
    eqToIso (FixedRank.tensor_obj_obj E₁ E₂) ≪≫ (e₁ ⊗ᵢ e₂) ≪≫ Λ₁.tensorIso hdim Λ₂
  rw [vectorBundleDegree_congr k e₁₂,
    vectorBundleDegree_congr k (F := Λ₁.toFixedRank hdim) e₁,
    vectorBundleDegree_congr k (F := Λ₂.toFixedRank hdim) e₂,
    BundleLattice.vectorBundleDegree_toFixedRank k,
    BundleLattice.vectorBundleDegree_toFixedRank k,
    BundleLattice.vectorBundleDegree_toFixedRank k,
    BundleLattice.latticeDegree_tensor]

/-- **Slope additivity for tensor products on curves**: for positive-rank vector bundles
`E₁, E₂` on a proper integral curve `C` over `k` with DVR stalks at codimension-one points,
`μ_k(E₁ ⊗ E₂) = μ_k(E₁) + μ_k(E₂)`. -/
theorem mumfordSlope_tensor_of_isCurveOver (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsNoetherian C]
    [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (E₁ : FixedRank C r₁) (E₂ : FixedRank C r₂) :
    mumfordSlope k (E₁.tensor E₂) = mumfordSlope k E₁ + mumfordSlope k E₂ := by
  rw [mumfordSlope_def, mumfordSlope_def, mumfordSlope_def,
    vectorBundleDegree_tensor_of_isCurveOver k E₁ E₂]
  have h1 : (r₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr₁.ne'
  have h2 : (r₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr₂.ne'
  push_cast
  field_simp [h1, h2]

end

end TauCeti.AlgebraicGeometry.CurveBundleLattice
