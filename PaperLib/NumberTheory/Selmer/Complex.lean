module

public import PaperLib.NumberTheory.Selmer.Duality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Nekovář Selmer Complexes and Specialization Exact Sequences

This module develops Nekovář's mapping-cone Selmer complexes over arbitrary rings `R` using
`CochainComplex (ModuleCat.{v} R) ℤ`, cohomology exact sequences, comparison with `selmerModule`
and `tateShafarevichModule`, and base-change specialization `C / tC` over commutative rings:

1. **Product and shifted complexes (`ProductAndShift`)**:
   * `NumberTheory.piComplex`, `NumberTheory.piComplexHomologyEquiv`: indexed product complex and
     cohomology product equivalence.
   * `NumberTheory.shiftNegOne`, `NumberTheory.shiftNegOneHomologyEquiv`: degree-`(-1)` shift and
     cohomology shift equivalence.
2. **Selmer complexes and exact sequences (`SelmerComplex`)**:
   * `NumberTheory.selmerComplex`, `NumberTheory.selmerH`, `NumberTheory.selmerToGlob`,
     `NumberTheory.selmerToLocalCond`, `NumberTheory.selmerRes`: explicit shifted mapping-cone
     Selmer complex, cohomology `R^iΓ`, projections, and localization maps.
   * `NumberTheory.selmerConeShortComplex_shortExact`, `NumberTheory.selmer_cone_exact_left`,
     `NumberTheory.selmer_cone_exact_right`, `NumberTheory.selmer_cone_exact_next`: cone short
     exact sequence and cohomology exact sequence.
   * `NumberTheory.range_selmerToGlob_one_eq_selmerModule`,
     `NumberTheory.selmer_one_injective_of_surjective`: degree-`1` comparison with `selmerModule`
     and `tateShafarevichModule`.
3. **Specialization, base-change exactness, and Bockstein homomorphisms (`Specialization`)**:
   * `NumberTheory.quotComplex`, `NumberTheory.quotComplexShortExact`,
     `NumberTheory.homology_quotComplex_exact`: specialization `C / tC` and connecting sequence.
   * `NumberTheory.quotSelmerComplexIso`, `NumberTheory.selmer_smul_injective`,
     `NumberTheory.selmer_quotComplex_exact`: isomorphism `(S•) / t(S•) ≅ S•(C / tC)` and
     base-change exact sequence `R^iΓ(C) →[t] R^iΓ(C) → R^iΓ(C / tC)`.
   * `NumberTheory.bocksteinHom`, `NumberTheory.bocksteinHom_eq_quotSq_δ`,
     `NumberTheory.bocksteinHom_naturality`, `NumberTheory.descHomology`,
     `NumberTheory.quotBilin`, `NumberTheory.quotInv`, `NumberTheory.selmerBockstein`:
     Bockstein homomorphisms, `C / t²C` equivalence, naturality, descended specialization maps,
     and Selmer Bockstein endomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace NumberTheory

universe u v

section Helpers

private lemma castX_d {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{v} R) ℤ) {a b c : ℤ}
    (h : a = b) (x : K.X a) : (K.d b c).hom ((K.XIsoOfEq h).hom.hom x) = (K.d a c).hom x := by
  subst h; rfl

private lemma d_castX {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{v} R) ℤ) {a b c : ℤ}
    (h : b = c) (x : K.X a) : (K.XIsoOfEq h).hom.hom ((K.d a b).hom x) = (K.d a c).hom x := by
  subst h; rfl

/-- Characterization of when the image of a cycle under `homologyMap f i` vanishes in `L`. -/
theorem homologyMap_homologyπ_eq_zero_iff {R : Type u} [Ring R]
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L) (i : ℤ) (z : K.cycles i) :
    (HomologicalComplex.homologyMap f i).hom ((K.homologyπ i).hom z) = 0 ↔
      ∃ y : L.X (i - 1), (L.d (i - 1) i).hom y = (f.f i).hom (K.iCycles i z) := by
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ,
    L.moduleCat_homologyπ_eq_zero_iff (m := i - 1) (by simp)]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simpa [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] using congrArg (L.iCycles i) hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, L.moduleCat_iCycles_injective i (by
      simpa [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
        HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] using hy)⟩⟩

/-- Descend a coboundary-annihilating `R`-linear map on `K.cycles i` to `K.homology i`. -/
noncomputable def descHomology {R : Type u} [Ring R]
    {K : CochainComplex (ModuleCat.{v} R) ℤ} {i : ℤ} {M : Type v} [AddCommGroup M] [Module R M]
    (φ : K.cycles i →ₗ[R] M) (hφ : ∀ b : K.X (i - 1), φ ((K.toCycles (i - 1) i).hom b) = 0) :
    K.homology i →ₗ[R] M :=
  ((K.homologyIsCokernel (i - 1) i (by simp)).desc
    (CokernelCofork.ofπ (ModuleCat.ofHom φ : K.cycles i ⟶ ModuleCat.of R M)
      (ModuleCat.hom_ext (LinearMap.ext hφ)))).hom

@[simp] theorem descHomology_homologyπ {R : Type u} [Ring R]
    {K : CochainComplex (ModuleCat.{v} R) ℤ} {i : ℤ} {M : Type v} [AddCommGroup M] [Module R M]
    (φ : K.cycles i →ₗ[R] M) (hφ : ∀ b : K.X (i - 1), φ ((K.toCycles (i - 1) i).hom b) = 0)
    (z : K.cycles i) : descHomology φ hφ ((K.homologyπ i).hom z) = φ z := by
  dsimp [descHomology]; rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
  change ((CokernelCofork.ofπ (K.homologyπ i) _).π ≫
    (K.homologyIsCokernel (i - 1) i (by simp)).desc _).hom z = _; rw [Cofork.IsColimit.π_desc]; rfl

end Helpers

section ProductAndShift

variable {R : Type u} [Ring R] {ι : Type}

/-- The product cochain complex `∏ v, K v` of an indexed family of cochain complexes. -/
def piComplex (K : ι → CochainComplex (ModuleCat.{v} R) ℤ) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X i := ModuleCat.of R (∀ v : ι, (K v).X i)
  d i j := ModuleCat.ofHom (LinearMap.pi fun v ↦ ((K v).d i j).hom.comp (LinearMap.proj v))
  shape i j hij := ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun v ↦ by
    change ((K v).d i j).hom (x v) = 0; simp [(K v).shape i j hij])
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun v ↦ by
    change ((K v).d j k).hom (((K v).d i j).hom (x v)) = 0
    simp [HomologicalComplex.d_comp_d_apply])

/-- Evaluation of the differential of `piComplex K` at a place `v`. -/
@[simp] theorem piComplex_d_apply (K : ι → CochainComplex (ModuleCat.{v} R) ℤ) (i j : ℤ)
    (x : (piComplex K).X i) (v : ι) : ((piComplex K).d i j).hom x v = ((K v).d i j).hom (x v) :=
  rfl

/-- The canonical projection chain map `piComplex K ⟶ K v` onto the `v`-th factor. -/
def piComplexProj (K : ι → CochainComplex (ModuleCat.{v} R) ℤ) (v : ι) : piComplex K ⟶ K v where
  f _ := ModuleCat.ofHom (LinearMap.proj v)
  comm' _ _ _ := rfl

/-- Componentwise chain map `piComplex K ⟶ piComplex L` induced by `f : ∀ v, K v ⟶ L v`. -/
def piComplexMap {K L : ι → CochainComplex (ModuleCat.{v} R) ℤ} (f : ∀ v : ι, K v ⟶ L v) :
    piComplex K ⟶ piComplex L where
  f i := ModuleCat.ofHom (LinearMap.pi fun v ↦ ((f v).f i).hom.comp (LinearMap.proj v))
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun v ↦ by
    change ((L v).d i j).hom (((f v).f i).hom (x v)) = ((f v).f j).hom (((K v).d i j).hom (x v))
    exact HomologicalComplex.Hom.comm_apply (f v) i j (x v))

/-- Canonical `R`-linear equivalence `(piComplex K).homology i ≃ₗ[R] ∀ v, (K v).homology i`. -/
noncomputable def piComplexHomologyEquiv (K : ι → CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    (piComplex K).homology i ≃ₗ[R] ∀ v : ι, (K v).homology i :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun v ↦ (HomologicalComplex.homologyMap (piComplexProj K v) i).hom)
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      obtain ⟨z, rfl⟩ := (piComplex K).moduleCat_homologyπ_surjective i x
      rw [LinearMap.mem_ker, funext_iff] at hx
      choose y hy using fun v ↦ (homologyMap_homologyπ_eq_zero_iff (piComplexProj K v) i z).1 (hx v)
      rw [(piComplex K).moduleCat_homologyπ_eq_zero_iff (m := i - 1) (by simp)]
      let y' : (piComplex K).X (i - 1) := y
      exact ⟨y', (piComplex K).moduleCat_iCycles_injective i
        (by rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]; exact funext hy)⟩,
     by
      intro f
      choose z hzd hzf using
        fun v ↦ (K v).exists_homologyπ_moduleCatCyclesMk_eq (i + 1) (by simp) (f v)
      let z' : (piComplex K).X i := z
      have hdz : ((piComplex K).d i (i + 1)).hom z' = 0 := funext hzd
      refine ⟨((piComplex K).homologyπ i).hom
        ((piComplex K).moduleCatCyclesMk z' (i + 1) (by simp) hdz), funext fun v ↦ ?_⟩
      rw [LinearMap.pi_apply, HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
      exact hzf v⟩

/-- Evaluating `piComplexHomologyEquiv` on a cohomology class. -/
@[simp] theorem piComplexHomologyEquiv_apply (K : ι → CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ)
    (x : (piComplex K).homology i) (v : ι) :
    piComplexHomologyEquiv K i x v =
      (HomologicalComplex.homologyMap (piComplexProj K v) i).hom x := rfl

/-- The degree-`(-1)` shift of a cochain complex `K` with negated differentials. -/
def shiftNegOne (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X i := K.X (i - 1)
  d i j := -(K.d (i - 1) (j - 1))
  shape i j hij := by
    have hrel : ¬ (ComplexShape.up ℤ).Rel (i - 1) (j - 1) := by
      simp only [ComplexShape.up_Rel] at hij ⊢; omega
    simp [K.shape _ _ hrel]
  d_comp_d' i j k _ _ := by simp [K.d_comp_d (i - 1) (j - 1) (k - 1)]

/-- The differential of `shiftNegOne K` from degree `i` to `j` is `-(K.d (i - 1) (j - 1))`. -/
@[simp] theorem shiftNegOne_d_apply (K : CochainComplex (ModuleCat.{v} R) ℤ) (i j : ℤ)
    (x : (shiftNegOne K).X i) :
    ((shiftNegOne K).d i j).hom x = -((K.d (i - 1) (j - 1)).hom x) := rfl

/-- Degree-`i` cycles of `shiftNegOne K` map to zero under `K.d (i - 1) i`. -/
theorem shiftNegOne_iCycles_d (K : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    ((shiftNegOne K).iCycles i : (shiftNegOne K).cycles i ⟶ K.X (i - 1)) ≫ K.d (i - 1) i = 0 := by
  ext z; have h := (shiftNegOne K).moduleCat_d_iCycles_apply i (i + 1) z
  change -((K.d (i - 1) (i + 1 - 1)).hom (((shiftNegOne K).iCycles i).hom z)) = 0 at h
  rwa [add_sub_cancel_right, neg_eq_zero] at h

/-- Canonical `R`-linear morphism `(shiftNegOne K).homology i ⟶ K.homology (i - 1)`. -/
noncomputable def shiftNegOneHomologyHom (K : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    (shiftNegOne K).homology i ⟶ K.homology (i - 1) :=
  ((shiftNegOne K).homologyIsCokernel (i - 1) i (by simp)).desc
    (CokernelCofork.ofπ
      (K.liftCycles ((shiftNegOne K).iCycles i : (shiftNegOne K).cycles i ⟶ K.X (i - 1)) i
        (by simp) (shiftNegOne_iCycles_d K i) ≫ K.homologyπ (i - 1))
      (by
        ext z
        change (K.homologyπ (i - 1)).hom ((K.liftCycles ((shiftNegOne K).iCycles i :
          (shiftNegOne K).cycles i ⟶ K.X (i - 1)) i (by simp) (shiftNegOne_iCycles_d K i)).hom
          (((shiftNegOne K).toCycles (i - 1) i).hom z)) = 0
        refine (K.moduleCat_homologyπ_eq_zero_iff (n := i - 1) (m := i - 1 - 1) (by simp) _).2
          ⟨(-z : K.X (i - 1 - 1)), K.moduleCat_iCycles_injective (i - 1) ?_⟩
        have h1 := HomologicalComplex.moduleCat_iCycles_toCycles_apply K (i - 1) (i - 1 - 1)
          (-z : K.X (i - 1 - 1))
        have h2 := congrArg (fun φ ↦ φ.hom (((shiftNegOne K).toCycles (i - 1) i).hom z))
          (HomologicalComplex.liftCycles_i (K := K) ((shiftNegOne K).iCycles i :
            (shiftNegOne K).cycles i ⟶ K.X (i - 1)) i (by simp) (shiftNegOne_iCycles_d K i))
        exact h1.trans ((map_neg (K.d (i - 1 - 1) (i - 1)).hom (z : K.X (i - 1 - 1))).trans
          (h2.trans (HomologicalComplex.moduleCat_iCycles_toCycles_apply
            (shiftNegOne K) i (i - 1) z)).symm)))

@[simp] theorem shiftNegOneHomologyHom_homologyπ (K : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ)
    (z : (shiftNegOne K).cycles i) :
    (shiftNegOneHomologyHom K i).hom (((shiftNegOne K).homologyπ i).hom z) =
      (K.homologyπ (i - 1)).hom (K.liftCycles ((shiftNegOne K).iCycles i :
        (shiftNegOne K).cycles i ⟶ K.X (i - 1)) i (by simp) (shiftNegOne_iCycles_d K i) z) := by
  dsimp [shiftNegOneHomologyHom]; rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
  change ((CokernelCofork.ofπ ((shiftNegOne K).homologyπ i) _).π ≫
    ((shiftNegOne K).homologyIsCokernel (i - 1) i (by simp)).desc _).hom z = _
  rw [Cofork.IsColimit.π_desc]; rfl

/-- Lifting a cycle of `shiftNegOne K` to `K.cycles (i - 1)` preserves the underlying cochain. -/
theorem shiftNegOne_liftCycles_i
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) (w : (shiftNegOne K).cycles i) :
    (K.iCycles (i - 1)).hom (K.liftCycles ((shiftNegOne K).iCycles i :
      (shiftNegOne K).cycles i ⟶ K.X (i - 1)) i (by simp) (shiftNegOne_iCycles_d K i) w) =
      ((shiftNegOne K).iCycles i).hom w :=
  congrArg (fun φ ↦ φ.hom w) (HomologicalComplex.liftCycles_i (K := K) ((shiftNegOne K).iCycles i :
    (shiftNegOne K).cycles i ⟶ K.X (i - 1)) i (by simp) (shiftNegOne_iCycles_d K i))

/-- Canonical `R`-linear equivalence `(shiftNegOne K).homology i ≃ₗ[R] K.homology (i - 1)`. -/
noncomputable def shiftNegOneHomologyEquiv (K : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    (shiftNegOne K).homology i ≃ₗ[R] K.homology (i - 1) :=
  LinearEquiv.ofBijective (shiftNegOneHomologyHom K i).hom
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      obtain ⟨z, rfl⟩ := (shiftNegOne K).moduleCat_homologyπ_surjective i x
      rw [LinearMap.mem_ker, shiftNegOneHomologyHom_homologyπ,
        K.moduleCat_homologyπ_eq_zero_iff (m := i - 1 - 1) (by simp)] at hx
      obtain ⟨y, hy⟩ := hx
      rw [(shiftNegOne K).moduleCat_homologyπ_eq_zero_iff (m := i - 1) (by simp)]
      refine ⟨(-y : K.X (i - 1 - 1)), (shiftNegOne K).moduleCat_iCycles_injective i ?_⟩
      have hy' := (congrArg (K.iCycles (i - 1)) hy).trans (shiftNegOne_liftCycles_i K i z)
      have hA := HomologicalComplex.moduleCat_iCycles_toCycles_apply
        (shiftNegOne K) i (i - 1) (-y : (shiftNegOne K).X (i - 1))
      have hB : ((shiftNegOne K).d (i - 1) i).hom (-y : (shiftNegOne K).X (i - 1)) =
          (K.d (i - 1 - 1) (i - 1)).hom y := by
        change -((K.d (i - 1 - 1) (i - 1)).hom (-y)) = _; rw [map_neg, neg_neg]
      exact hA.trans (hB.trans
        ((HomologicalComplex.moduleCat_iCycles_toCycles_apply K (i - 1) (i - 1 - 1) y).symm.trans
          hy')),
     by
      intro x; obtain ⟨z, hzd, rfl⟩ := K.exists_homologyπ_moduleCatCyclesMk_eq i (by simp) x
      have hzd' : ((shiftNegOne K).d i (i + 1)).hom (z : (shiftNegOne K).X i) = 0 := by
        change -((K.d (i - 1) (i + 1 - 1)).hom z) = 0; rw [add_sub_cancel_right, hzd, neg_zero]
      refine ⟨((shiftNegOne K).homologyπ i).hom
        ((shiftNegOne K).moduleCatCyclesMk (z : (shiftNegOne K).X i) (i + 1) (by simp) hzd'), ?_⟩
      rw [shiftNegOneHomologyHom_homologyπ]; congr 1; apply K.moduleCat_iCycles_injective
      exact (shiftNegOne_liftCycles_i K i _).trans
        ((HomologicalComplex.iCycles_moduleCatCyclesMk (shiftNegOne K) i _ _ _ _).trans
          (HomologicalComplex.iCycles_moduleCatCyclesMk K (i - 1) z i (by simp) hzd).symm)⟩

/-- Evaluation of `shiftNegOneHomologyEquiv` on the homology class of a cycle. -/
theorem shiftNegOneHomologyEquiv_homologyπ_moduleCatCyclesMk
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) (x : K.X (i - 1))
    (hx : (K.d (i - 1) i).hom x = 0)
    (hx' : ((shiftNegOne K).d i (i + 1)).hom (x : (shiftNegOne K).X i) = 0 := by
      change -((K.d (i - 1) (i + 1 - 1)).hom x) = 0; rw [add_sub_cancel_right, hx, neg_zero]) :
    shiftNegOneHomologyEquiv K i (((shiftNegOne K).homologyπ i).hom
        ((shiftNegOne K).moduleCatCyclesMk (x : (shiftNegOne K).X i) (i + 1) (by simp) hx')) =
      (K.homologyπ (i - 1)).hom (K.moduleCatCyclesMk x i (by simp) hx) := by
  change (shiftNegOneHomologyHom K i).hom _ = _; rw [shiftNegOneHomologyHom_homologyπ]
  congr 1; apply K.moduleCat_iCycles_injective
  exact (shiftNegOne_liftCycles_i K i _).trans
    ((HomologicalComplex.iCycles_moduleCatCyclesMk (shiftNegOne K) i _ _ _ _).trans
      (HomologicalComplex.iCycles_moduleCatCyclesMk K (i - 1) x i (by simp) hx).symm)

end ProductAndShift

section SelmerComplex

variable {R : Type u} [Ring R] {ι : Type}
  {Cglob : CochainComplex (ModuleCat.{v} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}

/-- Underlying cochain module of `globPlusLocalCond` at degree `i`. -/
abbrev globPlusLocalCondCochain (Cglob : CochainComplex (ModuleCat.{v} R) ℤ)
    (U : ι → CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) : Type v :=
  Cglob.X i × ∀ v : ι, (U v).X i

/-- Auxiliary direct-sum complex `Cglob ⊕ ∏ v, U v` for the Selmer mapping-cone triangle. -/
def globPlusLocalCond (Cglob : CochainComplex (ModuleCat.{v} R) ℤ)
    (U : ι → CochainComplex (ModuleCat.{v} R) ℤ) : CochainComplex (ModuleCat.{v} R) ℤ where
  X i := ModuleCat.of R (globPlusLocalCondCochain Cglob U i)
  d i j := ModuleCat.ofHom
    { toFun := fun (x : globPlusLocalCondCochain Cglob U i) ↦
        ((Cglob.d i j).hom x.1, fun v ↦ ((U v).d i j).hom (x.2 v))
      map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (funext fun _ ↦ map_add _ _ _)
      map_smul' := fun _ _ ↦ Prod.ext (map_smul _ _ _) (funext fun _ ↦ map_smul _ _ _) }
  shape i j hij := ModuleCat.hom_ext (LinearMap.ext fun (x : globPlusLocalCondCochain Cglob U i) ↦
    Prod.ext (by change (Cglob.d i j).hom x.1 = 0; simp [Cglob.shape i j hij])
      (funext fun v ↦ by change ((U v).d i j).hom (x.2 v) = 0; simp [(U v).shape i j hij]))
  d_comp_d' i j k _ _ := ModuleCat.hom_ext
    (LinearMap.ext fun (x : globPlusLocalCondCochain Cglob U i) ↦
      Prod.ext (HomologicalComplex.d_comp_d_apply Cglob i j k x.1)
        (funext fun v ↦ HomologicalComplex.d_comp_d_apply (U v) i j k (x.2 v)))

/-- Underlying cochain module of `selmerComplex` at degree `i`. -/
abbrev selmerCochain (Cglob : CochainComplex (ModuleCat.{v} R) ℤ)
    (U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) : Type v :=
  Cglob.X i × (∀ v : ι, (U v).X i) × (∀ v : ι, (Cloc v).X (i - 1))

/-- Nekovář's shifted mapping-cone Selmer complex
`cone(Cglob ⊕ ∏ v, U v → ∏ v, Cloc v)[-1]`. -/
def selmerComplex (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X i := ModuleCat.of R (selmerCochain Cglob U Cloc i)
  d i j := if _ : j = i + 1 then ModuleCat.ofHom
    { toFun := fun (x : selmerCochain Cglob U Cloc i) ↦
        ((Cglob.d i j).hom x.1, fun v ↦ ((U v).d i j).hom (x.2.1 v), fun v ↦
          ((Cloc v).XIsoOfEq (by omega)).hom.hom
            (((g v).f i).hom (x.2.1 v) - ((res v).f i).hom x.1 -
              ((Cloc v).d (i - 1) i).hom (x.2.2 v)))
      map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (Prod.ext (funext fun _ ↦ map_add _ _ _)
        (funext fun _ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, map_sub]; abel))
      map_smul' := fun _ _ ↦ Prod.ext (map_smul _ _ _) (Prod.ext (funext fun _ ↦ map_smul _ _ _)
        (funext fun _ ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, ← smul_sub]; rfl)) }
    else 0
  shape i j hij := by have h : ¬ j = i + 1 := fun hji ↦ hij (by simp [hji]); simp [h]
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk
    rw [dite_eq_left_of_eq_true (eq_true hij.symm), dite_eq_left_of_eq_true (eq_true hjk.symm)]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : selmerCochain Cglob U Cloc i) ↦
      Prod.ext (HomologicalComplex.d_comp_d_apply Cglob i j k x.1)
        (Prod.ext (funext fun v ↦ HomologicalComplex.d_comp_d_apply (U v) i j k (x.2.1 v))
          (funext fun v ↦ ?_)))
    dsimp; rw [castX_d]
    simp only [map_sub, HomologicalComplex.d_comp_d_apply (Cloc v) (i - 1) i j, sub_zero,
      HomologicalComplex.Hom.comm_apply (g v) i j, HomologicalComplex.Hom.comm_apply (res v) i j,
      sub_self, map_zero]

/-- Construct a degree-`i` cochain of `selmerComplex res g`. -/
def selmerMk (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) {i : ℤ}
    (z : Cglob.X i) (zPlus : ∀ v : ι, (U v).X i) (lam : ∀ v : ι, (Cloc v).X (i - 1)) :
    (selmerComplex res g).X i := show selmerCochain Cglob U Cloc i from (z, zPlus, lam)

/-- First (global) component of a degree-`i` cochain in `selmerComplex res g`. -/
def selmerFst {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v} {i : ℤ}
    (x : (selmerComplex res g).X i) : Cglob.X i := (show selmerCochain Cglob U Cloc i from x).1

/-- Second (local-condition) component of a degree-`i` cochain in `selmerComplex res g`. -/
def selmerSnd {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v} {i : ℤ}
    (x : (selmerComplex res g).X i) : ∀ v : ι, (U v).X i :=
  (show selmerCochain Cglob U Cloc i from x).2.1

/-- Third (local transgression) component of a degree-`i` cochain in `selmerComplex res g`. -/
def selmerLam {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v} {i : ℤ}
    (x : (selmerComplex res g).X i) : ∀ v : ι, (Cloc v).X (i - 1) :=
  (show selmerCochain Cglob U Cloc i from x).2.2

@[simp] theorem selmerFst_selmerMk (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    {i : ℤ} (z : Cglob.X i) (zPlus : ∀ v : ι, (U v).X i) (lam : ∀ v : ι, (Cloc v).X (i - 1)) :
    selmerFst (selmerMk res g z zPlus lam) = z := rfl

@[simp] theorem selmerSnd_selmerMk (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    {i : ℤ} (z : Cglob.X i) (zPlus : ∀ v : ι, (U v).X i) (lam : ∀ v : ι, (Cloc v).X (i - 1)) :
    selmerSnd (selmerMk res g z zPlus lam) = zPlus := rfl

@[simp] theorem selmerLam_selmerMk (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    {i : ℤ} (z : Cglob.X i) (zPlus : ∀ v : ι, (U v).X i) (lam : ∀ v : ι, (Cloc v).X (i - 1)) :
    selmerLam (selmerMk res g z zPlus lam) = lam := rfl

/-- Extensionality for `selmerComplex` cochains. -/
theorem selmerComplex_X_ext {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v} {i : ℤ}
    {x y : (selmerComplex res g).X i} (h1 : selmerFst x = selmerFst y)
    (h2 : selmerSnd x = selmerSnd y) (h3 : selmerLam x = selmerLam y) : x = y :=
  (Prod.ext h1 (Prod.ext h2 h3) :
    (show selmerCochain Cglob U Cloc i from x) = (show selmerCochain Cglob U Cloc i from y))

/-- Explicit evaluation of the degree `i → i + 1` differential on `selmerComplex res g`. -/
@[simp] theorem selmerComplex_d_apply (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (i : ℤ) (x : (selmerComplex res g).X i) :
    ((selmerComplex res g).d i (i + 1)).hom x =
      selmerMk res g ((Cglob.d i (i + 1)).hom (selmerFst x))
        (fun v ↦ ((U v).d i (i + 1)).hom (selmerSnd x v))
        (fun v ↦ ((Cloc v).XIsoOfEq (by omega)).hom.hom
          (((g v).f i).hom (selmerSnd x v) - ((res v).f i).hom (selmerFst x) -
            ((Cloc v).d (i - 1) i).hom (selmerLam x v))) := by
  dsimp [selmerComplex]; rw [dite_eq_left_of_eq_true (eq_true rfl)]; rfl

/-- The first component of the Selmer differential at `j = i + 1` is `Cglob.d i j`. -/
theorem selmerFst_d {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v}
    {i j : ℤ} (hij : j = i + 1) (x : (selmerComplex res g).X i) :
    selmerFst (((selmerComplex res g).d i j).hom x) = (Cglob.d i j).hom (selmerFst x) := by
  subst hij; rw [selmerComplex_d_apply, selmerFst_selmerMk]

/-- The second component at `v` of the Selmer differential at `j = i + 1` is `(U v).d i j`. -/
theorem selmerSnd_d {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v}
    {i j : ℤ} (hij : j = i + 1) (x : (selmerComplex res g).X i) (v : ι) :
    selmerSnd (((selmerComplex res g).d i j).hom x) v = ((U v).d i j).hom (selmerSnd x v) := by
  subst hij; rw [selmerComplex_d_apply, selmerSnd_selmerMk]

/-- The transgression component at `v` of the Selmer differential when `j = i + 1`. -/
theorem selmerLam_d {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v}
    {i j : ℤ} (hij : j = i + 1) (x : (selmerComplex res g).X i) (v : ι) :
    selmerLam (((selmerComplex res g).d i j).hom x) v =
      ((Cloc v).XIsoOfEq (by omega : i = j - 1)).hom.hom
        (((g v).f i).hom (selmerSnd x v) - ((res v).f i).hom (selmerFst x) -
          ((Cloc v).d (i - 1) i).hom (selmerLam x v)) := by
  subst hij; rw [selmerComplex_d_apply, selmerLam_selmerMk]

/-- Cocycle characterization in `selmerComplex res g` at degree `i`. -/
theorem selmerComplex_d_eq_zero_iff (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (i : ℤ) (x : (selmerComplex res g).X i) :
    ((selmerComplex res g).d i (i + 1)).hom x = 0 ↔
      (Cglob.d i (i + 1)).hom (selmerFst x) = 0 ∧
        (∀ v : ι, ((U v).d i (i + 1)).hom (selmerSnd x v) = 0) ∧
        (∀ v : ι, ((res v).f i).hom (selmerFst x) =
          ((g v).f i).hom (selmerSnd x v) - ((Cloc v).d (i - 1) i).hom (selmerLam x v)) := by
  rw [selmerComplex_d_apply]
  change (Prod.mk _ _ : selmerCochain Cglob U Cloc (i + 1)) = (0, 0, 0) ↔ _
  rw [Prod.ext_iff, Prod.ext_iff, funext_iff, funext_iff]; simp only [Pi.zero_apply]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun v ↦ ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun v ↦ ?_⟩⟩
  · have h3' := (map_eq_zero_iff ((Cloc v).XIsoOfEq (by omega : i = i + 1 - 1)).hom.hom
      ((ModuleCat.mono_iff_injective
        ((Cloc v).XIsoOfEq (by omega : i = i + 1 - 1)).hom).1 inferInstance)).1 (h3 v)
    rw [sub_eq_zero] at h3'; rw [← h3']; abel
  · rw [show ((g v).f i).hom (selmerSnd x v) - ((res v).f i).hom (selmerFst x) -
      ((Cloc v).d (i - 1) i).hom (selmerLam x v) = 0 by rw [h3 v]; abel, map_zero]

/-- The `i`-th Selmer cohomology module `R^iΓ` of `selmerComplex res g`. -/
noncomputable abbrev selmerH (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ) :
    ModuleCat.{v} R := (selmerComplex res g).homology i

/-- Chain-level projection `selmerComplex res g ⟶ Cglob`. -/
def selmerToGlobChain (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) :
    selmerComplex res g ⟶ Cglob where
  f i := ModuleCat.ofHom
    { toFun := fun (x : (selmerComplex res g).X i) ↦ selmerFst x
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; obtain rfl : j = i + 1 := hij.symm
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change (Cglob.d i (i + 1)).hom (selmerFst x) =
      selmerFst (((selmerComplex res g).d i (i + 1)).hom x)
    rw [selmerComplex_d_apply, selmerFst_selmerMk]

@[simp] theorem selmerToGlobChain_f_apply (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ) (x : (selmerComplex res g).X i) :
    ((selmerToGlobChain res g).f i).hom x = selmerFst x := rfl

/-- Canonical projection `R^iΓ ⟶ H^i(Cglob)` induced by `selmerToGlobChain`. -/
noncomputable def selmerToGlob (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (i : ℤ) : selmerH res g i ⟶ Cglob.homology i :=
  HomologicalComplex.homologyMap (selmerToGlobChain res g) i

/-- Evaluation of `selmerToGlob` on a cocycle class. -/
theorem selmerToGlob_homologyπ (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (i : ℤ) (z : (selmerComplex res g).X i)
    (hz : ((selmerComplex res g).d i (i + 1)).hom z = 0)
    (hf : (Cglob.d i (i + 1)).hom (selmerFst z) = 0 :=
      ((selmerComplex_d_eq_zero_iff res g i z).1 hz).1) :
    (selmerToGlob res g i).hom (((selmerComplex res g).homologyπ i).hom
        ((selmerComplex res g).moduleCatCyclesMk z (i + 1) (by simp) hz)) =
      (Cglob.homologyπ i).hom (Cglob.moduleCatCyclesMk (selmerFst z) (i + 1) (by simp) hf) := by
  dsimp only [selmerToGlob]; rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]; rfl

/-- Chain-level projection `selmerComplex res g ⟶ U v` onto the local condition at `v`. -/
def selmerToLocalCondChain (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) (v : ι) :
    selmerComplex res g ⟶ U v where
  f i := ModuleCat.ofHom
    { toFun := fun (x : (selmerComplex res g).X i) ↦ selmerSnd x v
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; obtain rfl : j = i + 1 := hij.symm
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change ((U v).d i (i + 1)).hom (selmerSnd x v) =
      selmerSnd (((selmerComplex res g).d i (i + 1)).hom x) v
    rw [selmerComplex_d_apply, selmerSnd_selmerMk]

@[simp] theorem selmerToLocalCondChain_f_apply (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (v : ι) (i : ℤ) (x : (selmerComplex res g).X i) :
    ((selmerToLocalCondChain res g v).f i).hom x = selmerSnd x v := rfl

/-- Canonical projection `R^iΓ ⟶ H^i(U v)` onto the `v`-th local condition cohomology. -/
noncomputable def selmerToLocalCond (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (v : ι) (i : ℤ) : selmerH res g i ⟶ (U v).homology i :=
  HomologicalComplex.homologyMap (selmerToLocalCondChain res g v) i

/-- Evaluation of `selmerToLocalCond` on a cocycle class. -/
theorem selmerToLocalCond_homologyπ (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (v : ι) (i : ℤ) (z : (selmerComplex res g).X i)
    (hz : ((selmerComplex res g).d i (i + 1)).hom z = 0)
    (hs : ((U v).d i (i + 1)).hom (selmerSnd z v) = 0 :=
      ((selmerComplex_d_eq_zero_iff res g i z).1 hz).2.1 v) :
    (selmerToLocalCond res g v i).hom (((selmerComplex res g).homologyπ i).hom
        ((selmerComplex res g).moduleCatCyclesMk z (i + 1) (by simp) hz)) =
      ((U v).homologyπ i).hom ((U v).moduleCatCyclesMk (selmerSnd z v) (i + 1) (by simp) hs) := by
  dsimp only [selmerToLocalCond]
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]; rfl

/-- Localization map `R^iΓ ⟶ H^i(Cloc v)` obtained by composing `selmerToGlob` with `res v`. -/
noncomputable def selmerRes (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (v : ι) (i : ℤ) : selmerH res g i ⟶ (Cloc v).homology i :=
  selmerToGlob res g i ≫ HomologicalComplex.homologyMap (res v) i

/-- In cohomology, `selmerRes` agrees with `g v ∘ selmerToLocalCond`. -/
theorem selmerRes_eq_g_comp_selmerToLocalCond (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (v : ι) (i : ℤ) (x : selmerH res g i) :
    (selmerRes res g v i).hom x =
      (HomologicalComplex.homologyMap (g v) i).hom ((selmerToLocalCond res g v i).hom x) := by
  obtain ⟨z, rfl⟩ := (selmerComplex res g).moduleCat_homologyπ_surjective i x
  have hlam := ((selmerComplex_d_eq_zero_iff res g i _).1
    ((selmerComplex res g).moduleCat_d_iCycles_apply i (i + 1) z)).2.2 v
  rw [selmerRes, selmerToGlob, selmerToLocalCond, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.moduleCat_homologyMap_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ,
    (Cloc v).moduleCat_homologyπ_eq_iff (m := i - 1) (by simp)]
  refine ⟨-(selmerLam ((selmerComplex res g).iCycles i z) v), ?_⟩
  simp only [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, selmerToGlobChain_f_apply,
    selmerToLocalCondChain_f_apply, map_neg, hlam]; abel

/-- Degreewise component of `selmerConeIn` in degree `i`. -/
def selmerConeInHom (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ) :
    (shiftNegOne (piComplex Cloc)).X i ⟶ (selmerComplex res g).X i :=
  ModuleCat.ofHom
    { toFun := fun (lam : ∀ v : ι, (Cloc v).X (i - 1)) ↦
        ((0, 0, lam) : selmerCochain Cglob U Cloc i)
      map_add' := fun _ _ ↦ Prod.ext (add_zero _).symm
        (Prod.ext (funext fun _ ↦ (add_zero _).symm) rfl)
      map_smul' := fun r _ ↦ Prod.ext (smul_zero r).symm
        (Prod.ext (funext fun _ ↦ (smul_zero r).symm) rfl) }

@[simp] theorem selmerConeInHom_apply (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (i : ℤ) (lam : (shiftNegOne (piComplex Cloc)).X i) :
    (selmerConeInHom res g i).hom lam = selmerMk res g 0 0 lam := rfl

/-- Canonical inclusion `shiftNegOne (piComplex Cloc) ⟶ selmerComplex res g`. -/
def selmerConeIn (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) :
    shiftNegOne (piComplex Cloc) ⟶ selmerComplex res g where
  f i := selmerConeInHom res g i
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; obtain rfl : j = i + 1 := hij.symm
    refine ModuleCat.hom_ext (LinearMap.ext fun (lam : (shiftNegOne (piComplex Cloc)).X i) ↦ ?_)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      selmerConeInHom_apply, selmerConeInHom_apply, selmerComplex_d_apply]
    refine selmerComplex_X_ext (map_zero _) (funext fun _ ↦ map_zero _) (funext fun v ↦ ?_)
    dsimp only [selmerLam, selmerSnd, selmerFst, selmerMk, shiftNegOne_d_apply, piComplex_d_apply]
    simp only [Pi.zero_apply, map_zero, zero_sub, sub_zero, map_neg]
    exact congrArg Neg.neg (d_castX (Cloc v) (by omega : i = i + 1 - 1) (lam v))

/-- Canonical projection `selmerComplex res g ⟶ globPlusLocalCond Cglob U`. -/
def selmerConeOut (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) :
    selmerComplex res g ⟶ globPlusLocalCond Cglob U where
  f i := ModuleCat.ofHom
    { toFun := fun (x : (selmerComplex res g).X i) ↦
        show globPlusLocalCondCochain Cglob U i from (selmerFst x, selmerSnd x)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; obtain rfl : j = i + 1 := hij.symm
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change ((globPlusLocalCond Cglob U).d i (i + 1)).hom (selmerFst x, selmerSnd x) =
      (selmerFst (((selmerComplex res g).d i (i + 1)).hom x),
        selmerSnd (((selmerComplex res g).d i (i + 1)).hom x))
    rw [selmerComplex_d_apply]; rfl

/-- Mapping-cone short complex
`0 → shiftNegOne (piComplex Cloc) → selmerComplex res g → globPlusLocalCond Cglob U → 0`. -/
abbrev selmerConeShortComplex (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) :
    ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ) where
  X₁ := shiftNegOne (piComplex Cloc); X₂ := selmerComplex res g; X₃ := globPlusLocalCond Cglob U
  f := selmerConeIn res g; g := selmerConeOut res g
  zero := HomologicalComplex.hom_ext _ _ fun i ↦ ModuleCat.hom_ext
    (LinearMap.ext fun (lam : (shiftNegOne (piComplex Cloc)).X i) ↦ by
      dsimp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        selmerConeIn, selmerConeOut, HomologicalComplex.zero_f, ModuleCat.hom_zero,
        LinearMap.zero_apply]
      exact Prod.ext rfl (funext fun _ ↦ rfl))

/-- The mapping-cone short complex `selmerConeShortComplex res g` is short exact. -/
theorem selmerConeShortComplex_shortExact (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) : (selmerConeShortComplex res g).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]; intro i
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro x
    dsimp only [ShortComplex.map, HomologicalComplex.eval, globPlusLocalCond, selmerConeIn] at x ⊢
    exact ⟨fun h ↦ ⟨selmerLam x, selmerComplex_X_ext (congrArg Prod.fst h).symm
        (congrArg Prod.snd h).symm rfl⟩,
      fun ⟨_, h⟩ ↦ Prod.ext (congrArg selmerFst h).symm (congrArg selmerSnd h).symm⟩
  · intro x y hxy; exact congrArg (fun z : (selmerComplex res g).X i ↦ selmerLam z) hxy
  · intro p
    dsimp only [ShortComplex.map, HomologicalComplex.eval, globPlusLocalCond] at p ⊢
    exact ⟨selmerMk res g p.1 p.2 0, rfl⟩

/-- Exactness of the Selmer cone cohomology sequence at `R^iΓ`. -/
theorem selmer_cone_exact_left (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (i : ℤ) :
    ((selmerConeShortComplex res g).map (HomologicalComplex.homologyFunctor _ _ i)).Exact :=
  (selmerConeShortComplex_shortExact res g).homology_exact₂ i

/-- Exactness of the Selmer cone cohomology sequence at `H^i(Cglob ⊕ ∏ U v)`. -/
theorem selmer_cone_exact_right (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (i : ℤ) :
    Function.Exact (HomologicalComplex.homologyMap (selmerConeShortComplex res g).g i).hom
      ((selmerConeShortComplex_shortExact res g).δ i (i + 1) (by simp)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((selmerConeShortComplex_shortExact res g).homology_exact₃ i (i + 1) (by simp))

/-- Exactness of the Selmer cone cohomology sequence at `∏ H^i(Cloc v)`. -/
theorem selmer_cone_exact_next (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (i : ℤ) :
    Function.Exact ((selmerConeShortComplex_shortExact res g).δ i (i + 1) (by simp)).hom
      (HomologicalComplex.homologyMap (selmerConeShortComplex res g).f (i + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((selmerConeShortComplex_shortExact res g).homology_exact₁ i (i + 1) (by simp))

/-- Exactness at `R^iΓ` characterizing the kernel of `(selmerToGlob, selmerToLocalCond)` as the
image of `∏ v, H^{i-1}(Cloc v)`. -/
theorem mem_ker_selmerToGlob_and_selmerToLocalCond_iff (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ) (x : selmerH res g i) :
    ((selmerToGlob res g i).hom x = 0 ∧ ∀ v : ι, (selmerToLocalCond res g v i).hom x = 0) ↔
      ∃ y : (shiftNegOne (piComplex Cloc)).homology i,
        (HomologicalComplex.homologyMap (selmerConeIn res g) i).hom y = x := by
  have hx : (HomologicalComplex.homologyMap (selmerConeOut res g) i).hom x = 0 ↔
      ∃ y, (HomologicalComplex.homologyMap (selmerConeIn res g) i).hom y = x := by
    have hrg := (ShortComplex.Exact.moduleCat_range_eq_ker (selmer_cone_exact_left res g i)).symm
    change (HomologicalComplex.homologyMap (selmerConeShortComplex res g).g i).hom x = 0 ↔ _
    rw [← LinearMap.mem_ker, ← LinearMap.mem_range]; exact SetLike.ext_iff.mp hrg x
  rw [← hx]; obtain ⟨z, rfl⟩ := (selmerComplex res g).moduleCat_homologyπ_surjective i x
  rw [homologyMap_homologyπ_eq_zero_iff]
  refine ⟨fun ⟨hg, hl⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := (homologyMap_homologyπ_eq_zero_iff (selmerToGlobChain res g) i z).1 hg
    choose u hu using fun v ↦
      (homologyMap_homologyπ_eq_zero_iff (selmerToLocalCondChain res g v) i z).1 (hl v)
    exact ⟨(show globPlusLocalCondCochain Cglob U (i - 1) from (b, u)), Prod.ext hb (funext hu)⟩
  · let b' : globPlusLocalCondCochain Cglob U (i - 1) := b
    exact ⟨(homologyMap_homologyπ_eq_zero_iff (selmerToGlobChain res g) i z).2
        ⟨b'.1, congrArg Prod.fst hb⟩,
      fun v ↦ (homologyMap_homologyπ_eq_zero_iff (selmerToLocalCondChain res g v) i z).2
        ⟨b'.2 v, congrFun (congrArg Prod.snd hb) v⟩⟩

/-- Nekovář's degree-one presentation: the image of `selmerToGlob res g 1` in `H^1(Cglob)` equals
the Mazur–Rubin Selmer submodule cut out by the images of `H^1(U v) → H^1(Cloc v)`. -/
theorem range_selmerToGlob_one_eq_selmerModule (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) :
    LinearMap.range (selmerToGlob res g 1).hom =
      selmerModule (fun v ↦ (HomologicalComplex.homologyMap (res v) 1).hom)
        ⟨fun v ↦ LinearMap.range (HomologicalComplex.homologyMap (g v) 1).hom⟩ := by
  ext c; rw [LinearMap.mem_range, mem_selmerModule_iff]
  refine ⟨fun ⟨x, hx⟩ v ↦ ⟨(selmerToLocalCond res g v 1).hom x,
      hx ▸ (selmerRes_eq_g_comp_selmerToLocalCond res g v 1 x).symm⟩, fun hc ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Cglob.moduleCat_homologyπ_surjective 1 c
  have hloc : ∀ v : ι, ∃ (u : (U v).X 1) (hud : ((U v).d 1 (1 + 1)).hom u = 0)
      (lam : (Cloc v).X 0), ((res v).f 1).hom (Cglob.iCycles 1 z) =
        ((g v).f 1).hom u - ((Cloc v).d 0 1).hom lam := fun v ↦ by
    obtain ⟨y, hy⟩ := hc v; obtain ⟨u_cyc, rfl⟩ := (U v).moduleCat_homologyπ_surjective 1 y
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ,
      HomologicalComplex.moduleCat_homologyMap_homologyπ,
      (Cloc v).moduleCat_homologyπ_eq_iff (m := 0) (by simp)] at hy
    obtain ⟨lam, hlam⟩ := hy
    refine ⟨(U v).iCycles 1 u_cyc, (U v).moduleCat_d_iCycles_apply 1 (1 + 1) u_cyc, lam, ?_⟩
    simp only [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at hlam; rw [hlam]; abel
  choose u hdu lam hlam using hloc
  let s := selmerMk res g (Cglob.iCycles 1 z) u
    (fun v ↦ ((Cloc v).XIsoOfEq (by omega)).hom.hom (lam v))
  have hds : ((selmerComplex res g).d 1 (1 + 1)).hom s = 0 :=
    (selmerComplex_d_eq_zero_iff res g 1 s).2
      ⟨Cglob.moduleCat_d_iCycles_apply 1 (1 + 1) z, hdu, fun v ↦ by
        simp only [s, selmerFst_selmerMk, selmerSnd_selmerMk, selmerLam_selmerMk]
        rw [castX_d]; exact hlam v⟩
  refine ⟨((selmerComplex res g).homologyπ 1).hom
    ((selmerComplex res g).moduleCatCyclesMk s (1 + 1) (by simp) hds), ?_⟩
  rw [selmerToGlob, HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1; apply Cglob.moduleCat_iCycles_injective; simp [s]

/-- Every element of `tateShafarevichModule` in degree `1` lifts to `selmerH res g 1`. -/
theorem tateShafarevichModule_le_range_selmerToGlob (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) :
    tateShafarevichModule (fun v ↦ (HomologicalComplex.homologyMap (res v) 1).hom) ≤
      LinearMap.range (selmerToGlob res g 1).hom := by
  rw [range_selmerToGlob_one_eq_selmerModule]; exact tateShafarevichModule_le_selmerModule _ _

/-- Injectivity of `selmerToGlob res g 1` when `H⁰(Cglob) × ∏ H⁰(U v) → ∏ H⁰(Cloc v)` via
`(x, u) ↦ (g_v(u_v) - res_v(x))` is surjective and `g v` is injective on `H¹(U v)`. -/
theorem selmer_one_injective_of_surjective (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v)
    (hsurj : ∀ y : ∀ v : ι, (Cloc v).homology 0,
      ∃ (x : Cglob.homology 0) (u : ∀ v : ι, (U v).homology 0), ∀ v : ι,
        (HomologicalComplex.homologyMap (g v) 0).hom (u v) -
          (HomologicalComplex.homologyMap (res v) 0).hom x = y v)
    (hg1 : ∀ v : ι, Function.Injective (HomologicalComplex.homologyMap (g v) 1).hom) :
    Function.Injective (selmerToGlob res g 1).hom := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
  have hloc : ∀ v : ι, (selmerToLocalCond res g v 1).hom x = 0 := fun v ↦ hg1 v (by
    rw [map_zero, ← selmerRes_eq_g_comp_selmerToLocalCond, selmerRes, ModuleCat.hom_comp,
      LinearMap.comp_apply, hx, map_zero])
  obtain ⟨y, rfl⟩ := (mem_ker_selmerToGlob_and_selmerToLocalCond_iff res g 1 x).1 ⟨hx, hloc⟩
  let y0 := piComplexHomologyEquiv Cloc 0 (shiftNegOneHomologyEquiv (piComplex Cloc) 1 y)
  obtain ⟨x0, u0, hxu⟩ := hsurj y0
  obtain ⟨z0, rfl⟩ := Cglob.moduleCat_homologyπ_surjective 0 x0
  choose u_cyc hu_cyc using fun v ↦ (U v).moduleCat_homologyπ_surjective 0 (u0 v)
  let s0 := selmerMk res g (Cglob.iCycles 0 z0) (fun v ↦ (U v).iCycles 0 (u_cyc v)) 0
  let c3_el : (globPlusLocalCond Cglob U).X 0 := show globPlusLocalCondCochain Cglob U 0 from
    (Cglob.iCycles 0 z0, fun v ↦ (U v).iCycles 0 (u_cyc v))
  have hc3d : ((globPlusLocalCond Cglob U).d 0 (0 + 1)).hom c3_el = 0 :=
    Prod.ext (Cglob.moduleCat_d_iCycles_apply 0 1 z0)
      (funext fun v ↦ (U v).moduleCat_d_iCycles_apply 0 1 (u_cyc v))
  let c3 := (globPlusLocalCond Cglob U).moduleCatCyclesMk c3_el (0 + 1) (by simp) hc3d
  let d_el0 : (piComplex Cloc).X 0 := fun v ↦
    ((g v).f 0).hom ((U v).iCycles 0 (u_cyc v)) - ((res v).f 0).hom (Cglob.iCycles 0 z0)
  have hd_el0 : ((piComplex Cloc).d 0 (0 + 1)).hom d_el0 = 0 := funext fun v ↦ by
    change ((Cloc v).d 0 1).hom (d_el0 v) = 0
    rw [map_sub, HomologicalComplex.Hom.comm_apply, HomologicalComplex.Hom.comm_apply,
      (U v).moduleCat_d_iCycles_apply, Cglob.moduleCat_d_iCycles_apply, map_zero, map_zero,
      sub_zero]
  let d_el1 : (shiftNegOne (piComplex Cloc)).X 1 := d_el0
  have hd_el1 : ((shiftNegOne (piComplex Cloc)).d 1 (1 + 1)).hom d_el1 = 0 := funext fun v ↦ by
    change -(((Cloc v).d (1 - 1) (1 + 1 - 1)).hom (d_el0 v)) = 0
    rw [neg_eq_zero]; exact congrFun hd_el0 v
  let c1 := (shiftNegOne (piComplex Cloc)).moduleCatCyclesMk d_el1 (1 + 1) (by simp) hd_el1
  have hδ : ((selmerConeShortComplex_shortExact res g).δ 0 1 (by simp)).hom
      (((globPlusLocalCond Cglob U).homologyπ 0).hom c3) =
      ((shiftNegOne (piComplex Cloc)).homologyπ 1).hom c1 :=
    (selmerConeShortComplex_shortExact res g).moduleCat_δ_homologyπ 0 1 (by simp) c3 s0
      (by change (selmerFst s0, selmerSnd s0) = (globPlusLocalCond Cglob U).iCycles 0 c3
          rw [HomologicalComplex.iCycles_moduleCatCyclesMk]; rfl)
      c1
      (by change (selmerConeInHom res g 1).hom ((shiftNegOne (piComplex Cloc)).iCycles 1 c1) =
            ((selmerComplex res g).d 0 (0 + 1)).hom s0
          rw [HomologicalComplex.iCycles_moduleCatCyclesMk, selmerConeInHom_apply,
            selmerComplex_d_apply]
          exact selmerComplex_X_ext (Cglob.moduleCat_d_iCycles_apply 0 1 z0).symm
            (funext fun v ↦ ((U v).moduleCat_d_iCycles_apply 0 1 (u_cyc v)).symm)
            (funext fun v ↦ by simp [d_el1, d_el0, s0]))
  have hy_eq : ((shiftNegOne (piComplex Cloc)).homologyπ 1).hom c1 = y := by
    apply (shiftNegOneHomologyEquiv (piComplex Cloc) 1).injective
    apply (piComplexHomologyEquiv Cloc 0).injective
    rw [show shiftNegOneHomologyEquiv (piComplex Cloc) 1
        (((shiftNegOne (piComplex Cloc)).homologyπ 1).hom c1) =
        ((piComplex Cloc).homologyπ 0).hom ((piComplex Cloc).moduleCatCyclesMk d_el0 1 (by simp)
          hd_el0) from shiftNegOneHomologyEquiv_homologyπ_moduleCatCyclesMk
        (piComplex Cloc) 1 (d_el0 : (piComplex Cloc).X (1 - 1)) hd_el0 hd_el1]
    funext v; change _ = y0 v
    rw [piComplexHomologyEquiv_apply, HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
      ← hxu v, ← hu_cyc v, HomologicalComplex.moduleCat_homologyMap_homologyπ,
      HomologicalComplex.moduleCat_homologyMap_homologyπ, ← map_sub]
    congr 1; apply (Cloc v).moduleCat_iCycles_injective
    simp only [map_sub, HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]; rfl
  exact ((selmer_cone_exact_next res g 0) y).mpr ⟨_, by simpa using hδ.trans hy_eq⟩

end SelmerComplex

section Specialization

variable {R : Type u} [CommRing R]

/-- The submodule `t • M` of an `R`-module `M`, realized as the range of scalar multiplication by
`t : R`. -/
def quotSubmodule (M : Type v) [AddCommGroup M] [Module R M] (t : R) : Submodule R M :=
  LinearMap.range (LinearMap.lsmul R M t)

@[simp]
theorem mem_quotSubmodule_iff {M : Type v} [AddCommGroup M] [Module R M] (t : R) (x : M) :
    x ∈ quotSubmodule M t ↔ ∃ y : M, t • y = x :=
  LinearMap.mem_range

/-- Specialization complex `C / tC` of a cochain complex `C` at a scalar `t : R`. -/
def quotComplex (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X i := ModuleCat.of R (C.X i ⧸ quotSubmodule (C.X i) t)
  d i j := ModuleCat.ofHom (Submodule.mapQ _ _ (C.d i j).hom
    (fun _ ⟨y, hy⟩ ↦ ⟨(C.d i j).hom y, by
      change t • (C.d i j).hom y = _; rw [← map_smul]; exact congrArg _ hy⟩))
  shape i j hij := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ by
    change Submodule.Quotient.mk ((C.d i j).hom x) = 0; simp [C.shape i j hij]))
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ by
    change Submodule.Quotient.mk ((C.d j k).hom ((C.d i j).hom x)) = 0
    rw [HomologicalComplex.d_comp_d_apply, Submodule.Quotient.mk_zero]))

@[simp]
theorem quotComplex_d_apply (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) (i j : ℤ)
    (x : C.X i) :
    ((quotComplex C t).d i j).hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((C.d i j).hom x) := rfl

/-- Canonical quotient chain map `C ⟶ quotComplex C t`. -/
def quotComplexProj (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) : C ⟶ quotComplex C t where
  f i := ModuleCat.ofHom (quotSubmodule (C.X i) t).mkQ
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

@[simp]
theorem quotComplexProj_f_apply (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) (i : ℤ)
    (x : C.X i) :
    ((quotComplexProj C t).f i).hom x = Submodule.Quotient.mk x := rfl

/-- Scalar-multiplication chain endomorphism `t • - : C ⟶ C`. -/
def quotComplexIn (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) : C ⟶ C where
  f i := ModuleCat.ofHom (LinearMap.lsmul R (C.X i) t)
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    change (C.d i j).hom (t • x) = t • (C.d i j).hom x; exact map_smul _ _ _)

@[simp]
theorem quotComplexIn_f_apply (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) (i : ℤ)
    (x : C.X i) : ((quotComplexIn C t).f i).hom x = t • x := rfl

/-- Induced chain map `quotComplex C₁ t ⟶ quotComplex C₂ t` from `φ : C₁ ⟶ C₂`. -/
def quotComplexMap {C₁ C₂ : CochainComplex (ModuleCat.{v} R) ℤ} (φ : C₁ ⟶ C₂) (t : R) :
    quotComplex C₁ t ⟶ quotComplex C₂ t where
  f i := ModuleCat.ofHom (Submodule.mapQ _ _ (φ.f i).hom
    (fun _ ⟨y, hy⟩ ↦ ⟨(φ.f i).hom y, by
      change t • (φ.f i).hom y = _; rw [← map_smul]; exact congrArg _ hy⟩))
  comm' i j hij := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ by
    change Submodule.Quotient.mk ((C₂.d i j).hom ((φ.f i).hom x)) =
      Submodule.Quotient.mk ((φ.f j).hom ((C₁.d i j).hom x))
    rw [HomologicalComplex.Hom.comm_apply]))

@[simp]
theorem quotComplexMap_f_apply {C₁ C₂ : CochainComplex (ModuleCat.{v} R) ℤ} (φ : C₁ ⟶ C₂) (t : R)
    (i : ℤ) (x : C₁.X i) :
    ((quotComplexMap φ t).f i).hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((φ.f i).hom x) := rfl

@[simp]
theorem quotComplexMap_id (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) :
    quotComplexMap (𝟙 C) t = 𝟙 (quotComplex C t) :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

@[simp]
theorem quotComplexMap_comp {C₁ C₂ C₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : C₁ ⟶ C₂) (ψ : C₂ ⟶ C₃) (t : R) :
    quotComplexMap (φ ≫ ψ) t = quotComplexMap φ t ≫ quotComplexMap ψ t :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

/-- Short complex `0 → C →[t] C → C / tC → 0`. -/
abbrev quotComplexShortComplex (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) :
    ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ) where
  X₁ := C
  X₂ := C
  X₃ := quotComplex C t
  f := quotComplexIn C t
  g := quotComplexProj C t
  zero := HomologicalComplex.hom_ext _ _ fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    change Submodule.Quotient.mk (t • x) = 0
    rw [Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩)

/-- Exactness of `0 → C →[t] C → C / tC → 0` when multiplication by `t` is injective on each
degree `C.X i`. -/
theorem quotComplexShortExact (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R)
    (ht : ∀ i : ℤ, Function.Injective (fun x : C.X i ↦ t • x)) :
    (quotComplexShortComplex C t).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]; intro i
  refine ModuleCat.shortComplex_shortExact _ ?_ (ht i) (Submodule.mkQ_surjective _)
  intro x
  change (quotSubmodule (C.X i) t).mkQ x = 0 ↔ ∃ y : C.X i, t • y = x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_quotSubmodule_iff]

/-- Exactness of the specialization cohomology sequence at `H^i(C)` and `H^i(C/tC)`. -/
theorem homology_quotComplex_exact (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R)
    (ht : ∀ i : ℤ, Function.Injective (fun x : C.X i ↦ t • x)) (i : ℤ) :
    Function.Exact (HomologicalComplex.homologyMap (quotComplexIn C t) i).hom
        (HomologicalComplex.homologyMap (quotComplexProj C t) i).hom ∧
      Function.Exact (HomologicalComplex.homologyMap (quotComplexProj C t) i).hom
        ((quotComplexShortExact C t ht).δ i (i + 1) (by simp)).hom ∧
      Function.Exact ((quotComplexShortExact C t ht).δ i (i + 1) (by simp)).hom
        (HomologicalComplex.homologyMap (quotComplexIn C t) (i + 1)).hom :=
  ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((quotComplexShortExact C t ht).homology_exact₂ i),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((quotComplexShortExact C t ht).homology_exact₃ i (i + 1) (by simp)),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((quotComplexShortExact C t ht).homology_exact₁ i (i + 1) (by simp))⟩

section SelmerSpecialization

variable {ι : Type} {Cglob : CochainComplex (ModuleCat.{v} R) ℤ}
  {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}

/-- Degreewise forward map for `quotSelmerComplexIso`. -/
def quotSelmerFwd (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (t : R) (i : ℤ) :
    (quotComplex (selmerComplex res g) t).X i →ₗ[R]
      (selmerComplex (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t)).X i :=
  Submodule.liftQ _
    { toFun := fun (x : (selmerComplex res g).X i) ↦
        ((Submodule.Quotient.mk (selmerFst x),
          fun v ↦ Submodule.Quotient.mk (selmerSnd x v),
          fun v ↦ Submodule.Quotient.mk (selmerLam x v)) :
          selmerCochain (quotComplex Cglob t) (fun v ↦ quotComplex (U v) t)
            (fun v ↦ quotComplex (Cloc v) t) i)
      map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))
      map_smul' := fun _ _ ↦ Prod.ext rfl (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)) }
    (fun _ ⟨y, hy⟩ ↦ Prod.ext
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨selmerFst y, congrArg selmerFst hy⟩)
      (Prod.ext
        (funext fun v ↦
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨selmerSnd y v, congrFun (congrArg selmerSnd hy) v⟩)
        (funext fun v ↦
          (Submodule.Quotient.mk_eq_zero _).mpr
            ⟨selmerLam y v, congrFun (congrArg selmerLam hy) v⟩)))

/-- Canonical isomorphism between `quotComplex (selmerComplex res g) t` and the Selmer complex
of the specialized complexes `Cglob/t`, `U/t`, `Cloc/t`. -/
noncomputable def quotSelmerComplexIso (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (t : R) :
    quotComplex (selmerComplex res g) t ≅
      selmerComplex (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦
      have hbij : Function.Bijective (quotSelmerFwd res g t i) := by
        refine ⟨?_, ?_⟩
        · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          change (quotSelmerFwd res g t i) (Submodule.Quotient.mk x) = 0 at hq
          have h1 : selmerFst x ∈ quotSubmodule (Cglob.X i) t :=
            (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hq)
          have h2 : ∀ v, selmerSnd x v ∈ quotSubmodule ((U v).X i) t := fun v ↦
            (Submodule.Quotient.mk_eq_zero _).mp (congrFun (congrArg (fun p ↦ p.2.1) hq) v)
          have h3 : ∀ v, selmerLam x v ∈ quotSubmodule ((Cloc v).X (i - 1)) t := fun v ↦
            (Submodule.Quotient.mk_eq_zero _).mp (congrFun (congrArg (fun p ↦ p.2.2) hq) v)
          choose y1 hy1 using h1; choose y2 hy2 using h2; choose y3 hy3 using h3
          change Submodule.Quotient.mk x = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨selmerMk res g y1 y2 y3, selmerComplex_X_ext hy1 (funext hy2) (funext hy3)⟩
        · rintro ⟨q1, q2, q3⟩
          obtain ⟨x1, rfl⟩ := Submodule.Quotient.mk_surjective _ q1
          choose x2 hx2 using fun v ↦ Submodule.Quotient.mk_surjective _ (q2 v)
          choose x3 hx3 using fun v ↦ Submodule.Quotient.mk_surjective _ (q3 v)
          refine ⟨Submodule.Quotient.mk (selmerMk res g x1 x2 x3), ?_⟩
          exact Prod.ext rfl (Prod.ext (funext hx2) (funext hx3))
      (LinearEquiv.ofBijective (quotSelmerFwd res g t i) hbij).toModuleIso)
    (fun i j hij ↦ by
      simp only [ComplexShape.up_Rel] at hij; obtain rfl : j = i + 1 := hij.symm
      refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_))
      change (selmerComplex _ _).d i (i + 1)
          (quotSelmerFwd res g t i ((quotComplexProj (selmerComplex res g) t).f i |>.hom x)) =
        quotSelmerFwd res g t (i + 1)
          (((quotComplexProj (selmerComplex res g) t).f (i + 1)).hom
            (((selmerComplex res g).d i (i + 1)).hom x))
      rw [selmerComplex_d_apply, selmerComplex_d_apply]
      refine Prod.ext rfl (Prod.ext (funext fun _ ↦ rfl) (funext fun v ↦ ?_))
      have hcast : ∀ {a b : ℤ} (h : a = b) (y : (Cloc v).X a),
          ((quotComplex (Cloc v) t).XIsoOfEq h).hom.hom
              (((quotComplexProj (Cloc v) t).f a).hom y) =
            ((quotComplexProj (Cloc v) t).f b).hom (((Cloc v).XIsoOfEq h).hom.hom y) := by
        intro a b h y; subst h; rfl
      exact hcast (by omega) _)

/-- Scalar multiplication by `t` is injective on `selmerComplex res g` when it is injective on
`Cglob`, `U`, and `Cloc`. -/
theorem selmer_smul_injective (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (t : R)
    (htG : ∀ i : ℤ, Function.Injective (fun x : Cglob.X i ↦ t • x))
    (htU : ∀ v i, Function.Injective (fun x : (U v).X i ↦ t • x))
    (htL : ∀ v i, Function.Injective (fun x : (Cloc v).X i ↦ t • x)) (k : ℤ) :
    Function.Injective (fun x : (selmerComplex res g).X k ↦ t • x) :=
  fun _ _ hxy ↦ selmerComplex_X_ext (htG k (congrArg selmerFst hxy))
    (funext fun v ↦ htU v k (congrFun (congrArg selmerSnd hxy) v))
    (funext fun v ↦ htL v (k - 1) (congrFun (congrArg selmerLam hxy) v))

/-- Base-change exactness for Selmer complexes `R^iΓ(C) →[t] R^iΓ(C) → R^iΓ(C/tC)` when `t`
acts injectively on every term of `Cglob`, `U v`, and `Cloc v`. -/
theorem selmer_quotComplex_exact (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (t : R) (htG : ∀ i : ℤ, Function.Injective (fun x : Cglob.X i ↦ t • x))
    (htU : ∀ v i, Function.Injective (fun x : (U v).X i ↦ t • x))
    (htL : ∀ v i, Function.Injective (fun x : (Cloc v).X i ↦ t • x)) (i : ℤ) :
    Function.Exact (HomologicalComplex.homologyMap (quotComplexIn (selmerComplex res g) t) i).hom
        ((HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).hom i).hom.comp
          (HomologicalComplex.homologyMap (quotComplexProj (selmerComplex res g) t) i).hom) ∧
      Function.Exact
        ((HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).hom i).hom.comp
          (HomologicalComplex.homologyMap (quotComplexProj (selmerComplex res g) t) i).hom)
        (((quotComplexShortExact (selmerComplex res g) t
            (selmer_smul_injective res g t htG htU htL)).δ i (i + 1) (by simp)).hom.comp
          (HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).inv i).hom) := by
  obtain ⟨h1, h2, _⟩ := homology_quotComplex_exact (selmerComplex res g) t
    (selmer_smul_injective res g t htG htU htL) i
  let iso : (quotComplex (selmerComplex res g) t).homology i ≅
      (selmerComplex (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t)).homology i :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) i).mapIso
      (quotSelmerComplexIso res g t)
  have he_hom : iso.hom = HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).hom i := rfl
  have he_inv : iso.inv = HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).inv i := rfl
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · change ((HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).hom i).hom
        ((HomologicalComplex.homologyMap (quotComplexProj (selmerComplex res g) t) i).hom x) = 0 ↔
      x ∈ Set.range _)
    rw [← he_hom,
      LinearMap.map_eq_zero_iff _ ((ModuleCat.mono_iff_injective iso.hom).1 inferInstance)]
    exact h1 x
  · obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective iso.hom).1 inferInstance x
    have hid : (HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).inv i).hom
        ((HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).hom i).hom y) = y := by
      rw [← he_hom, ← he_inv, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
    change ((((quotComplexShortExact (selmerComplex res g) t
        (selmer_smul_injective res g t htG htU htL)).δ i (i + 1) (by simp)).hom
        ((HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).inv i).hom
          ((HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).hom i).hom y))) = 0 ↔
      _ ∈ Set.range _)
    rw [hid, h2 y, LinearMap.coe_comp, Set.range_comp, ← he_hom]
    exact (((ModuleCat.mono_iff_injective iso.hom).1 inferInstance).mem_set_image).symm

end SelmerSpecialization

section Bockstein

/-- The Bockstein homomorphism `H^i(C/tC) ⟶ H^{i+1}(C/tC)` associated to `0 → C →[t] C → C/tC → 0`,
defined as the connecting map `δ` followed by reduction mod `t`. -/
noncomputable def bocksteinHom (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R)
    (ht : ∀ i : ℤ, Function.Injective (fun x : C.X i ↦ t • x)) (i : ℤ) :
    (quotComplex C t).homology i ⟶ (quotComplex C t).homology (i + 1) :=
  (quotComplexShortExact C t ht).δ i (i + 1) (by simp) ≫
    HomologicalComplex.homologyMap (quotComplexProj C t) (i + 1)

/-- Explicit evaluation of `bocksteinHom`: if `z ∈ C.X i` satisfies `d z = t • a`, then
`bocksteinHom` sends the class of `z mod tC` to the class of `a mod tC`. -/
theorem bocksteinHom_homologyπ (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R)
    (ht : ∀ i : ℤ, Function.Injective (fun x : C.X i ↦ t • x)) (i : ℤ)
    (z : C.X i) (a : C.X (i + 1)) (hza : (C.d i (i + 1)).hom z = t • a)
    (hzq : ((quotComplex C t).d i (i + 1)).hom (Submodule.Quotient.mk z) = 0 := by
      rw [quotComplex_d_apply, hza, Submodule.Quotient.mk_eq_zero]; exact ⟨a, rfl⟩)
    (ha : (C.d (i + 1) (i + 1 + 1)).hom a = 0 := ht (i + 1 + 1) (by
      dsimp; rw [smul_zero, ← map_smul, ← hza, HomologicalComplex.d_comp_d_apply]))
    (haq : ((quotComplex C t).d (i + 1) (i + 1 + 1)).hom (Submodule.Quotient.mk a) = 0 := by
      rw [quotComplex_d_apply, ha, Submodule.Quotient.mk_zero]) :
    (bocksteinHom C t ht i).hom (((quotComplex C t).homologyπ i).hom
        ((quotComplex C t).moduleCatCyclesMk (Submodule.Quotient.mk z) (i + 1) (by simp) hzq)) =
      ((quotComplex C t).homologyπ (i + 1)).hom
        ((quotComplex C t).moduleCatCyclesMk
          (Submodule.Quotient.mk a) (i + 1 + 1) (by simp) haq) := by
  rw [bocksteinHom, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hδ := (quotComplexShortExact C t ht).moduleCat_δ_homologyπ i (i + 1) (by simp)
    ((quotComplex C t).moduleCatCyclesMk (Submodule.Quotient.mk z) (i + 1) (by simp) hzq) z
    (by
      have h := HomologicalComplex.iCycles_moduleCatCyclesMk (quotComplex C t) i
        (Submodule.Quotient.mk z : (quotComplex C t).X i) (i + 1) (by simp) hzq
      exact h.symm)
    (C.moduleCatCyclesMk a (i + 1 + 1) (by simp) ha)
    (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk]; exact hza.symm)
  rw [hδ, HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]; rfl

/-- Inclusion `C / tC ⟶ C / t²C` induced by scalar multiplication by `t`. -/
def quotToQuotSqIn (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) :
    quotComplex C t ⟶ quotComplex C (t ^ 2) where
  f i := ModuleCat.ofHom (Submodule.mapQ _ _ (LinearMap.lsmul R (C.X i) t)
    (fun _ ⟨y, hy⟩ ↦ ⟨y, by
      change t ^ 2 • y = t • _; rw [sq, mul_smul]; exact congrArg (t • ·) hy⟩))
  comm' i j _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ by
    change Submodule.Quotient.mk ((C.d i j).hom (t • x)) =
      Submodule.Quotient.mk (t • (C.d i j).hom x)
    rw [map_smul]))

@[simp]
theorem quotToQuotSqIn_f_apply (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) (i : ℤ)
    (x : C.X i) :
    ((quotToQuotSqIn C t).f i).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk (t • x) := rfl

/-- Canonical projection `C / t²C ⟶ C / tC`. -/
def quotSqToQuotProj (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) :
    quotComplex C (t ^ 2) ⟶ quotComplex C t where
  f i := ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id
    (fun _ ⟨y, hy⟩ ↦ ⟨t • y, by
      change t • (t • y) = _; rw [← mul_smul, ← sq]; exact hy⟩))
  comm' _ _ _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

@[simp]
theorem quotSqToQuotProj_f_apply (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) (i : ℤ)
    (x : C.X i) :
    ((quotSqToQuotProj C t).f i).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

/-- Short complex `0 → C / tC →[t] C / t²C → C / tC → 0`. -/
abbrev quotSqComplexShortComplex (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) :
    ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ) where
  X₁ := quotComplex C t
  X₂ := quotComplex C (t ^ 2)
  X₃ := quotComplex C t
  f := quotToQuotSqIn C t
  g := quotSqToQuotProj C t
  zero := HomologicalComplex.hom_ext _ _ fun i ↦ ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ by
      change Submodule.Quotient.mk (t • x) = 0
      rw [Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩))

/-- Exactness of `0 → C / tC →[t] C / t²C → C / tC → 0` when `t` acts injectively on `C`. -/
theorem quotSqComplexShortExact (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R)
    (ht : ∀ i : ℤ, Function.Injective (fun x : C.X i ↦ t • x)) :
    (quotSqComplexShortComplex C t).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]; intro i
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨fun h ↦ ?_, fun ⟨q₁, hq₁⟩ ↦ ?_⟩
    · change Submodule.Quotient.mk x = 0 at h
      rw [Submodule.Quotient.mk_eq_zero] at h
      obtain ⟨y, rfl⟩ := h
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    · rw [← hq₁]
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      change Submodule.Quotient.mk (t • y) = 0
      rw [Submodule.Quotient.mk_eq_zero]; exact ⟨y, rfl⟩
  · intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    change Submodule.Quotient.mk (t • x₁) = Submodule.Quotient.mk (t • x₂) at hq
    rw [Submodule.Quotient.eq, mem_quotSubmodule_iff] at hq
    obtain ⟨y, hy⟩ := hq
    rw [sq, mul_smul, ← smul_sub] at hy
    change Submodule.Quotient.mk x₁ = Submodule.Quotient.mk x₂
    rw [Submodule.Quotient.eq, mem_quotSubmodule_iff]
    exact ⟨y, ht i hy⟩
  · intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk x, rfl⟩

@[simp]
theorem quotSqComplexShortComplex_f (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) :
    (quotSqComplexShortComplex C t).f = quotToQuotSqIn C t := rfl

@[simp]
theorem quotSqComplexShortComplex_g (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R) :
    (quotSqComplexShortComplex C t).g = quotSqToQuotProj C t := rfl

/-- Exactness of `H^0(C/tC) → H^1(C/tC) → H^1(C/t²C)` at `H^1(C/tC)`. -/
theorem quotSqComplex_homology_exact (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R)
    (ht : ∀ i : ℤ, Function.Injective (fun x : C.X i ↦ t • x)) (i : ℤ) :
    Function.Exact ((quotSqComplexShortExact C t ht).δ i (i + 1) (by simp)).hom
      (HomologicalComplex.homologyMap (quotToQuotSqIn C t) (i + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((quotSqComplexShortExact C t ht).homology_exact₁ i (i + 1) (by simp))

/-- Equivalence of `bocksteinHom` with the connecting homomorphism of
`0 → C / tC →[t] C / t²C → C / tC → 0`. -/
theorem bocksteinHom_eq_quotSq_δ (C : CochainComplex (ModuleCat.{v} R) ℤ) (t : R)
    (ht : ∀ i : ℤ, Function.Injective (fun x : C.X i ↦ t • x)) (i : ℤ) :
    bocksteinHom C t ht i = (quotSqComplexShortExact C t ht).δ i (i + 1) (by simp) := by
  let φ : quotComplexShortComplex C t ⟶ quotSqComplexShortComplex C t :=
    { τ₁ := quotComplexProj C t
      τ₂ := quotComplexProj C (t ^ 2)
      τ₃ := 𝟙 (quotComplex C t)
      comm₁₂ :=
        HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
      comm₂₃ :=
        HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }
  have hnat := HomologicalComplex.HomologySequence.δ_naturality φ
    (quotComplexShortExact C t ht) (quotSqComplexShortExact C t ht) i (i + 1) (by simp)
  simpa [φ, bocksteinHom] using hnat

/-- Naturality of `bocksteinHom` with respect to any chain map `φ : C₁ ⟶ C₂`. -/
theorem bocksteinHom_naturality {C₁ C₂ : CochainComplex (ModuleCat.{v} R) ℤ} (φ : C₁ ⟶ C₂)
    (t : R) (ht₁ : ∀ i : ℤ, Function.Injective (fun x : C₁.X i ↦ t • x))
    (ht₂ : ∀ i : ℤ, Function.Injective (fun x : C₂.X i ↦ t • x)) (i : ℤ) :
    bocksteinHom C₁ t ht₁ i ≫ HomologicalComplex.homologyMap (quotComplexMap φ t) (i + 1) =
      HomologicalComplex.homologyMap (quotComplexMap φ t) i ≫ bocksteinHom C₂ t ht₂ i := by
  let ψ : quotComplexShortComplex C₁ t ⟶ quotComplexShortComplex C₂ t :=
    { τ₁ := φ
      τ₂ := φ
      τ₃ := quotComplexMap φ t
      comm₁₂ := HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        change t • (φ.f k).hom x = (φ.f k).hom (t • x); exact (map_smul _ _ _).symm)
      comm₂₃ :=
        HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }
  have hnat := HomologicalComplex.HomologySequence.δ_naturality ψ
    (quotComplexShortExact C₁ t ht₁) (quotComplexShortExact C₂ t ht₂) i (i + 1) (by simp)
  dsimp only [ψ] at hnat
  have hcomm : φ ≫ quotComplexProj C₂ t = quotComplexProj C₁ t ≫ quotComplexMap φ t :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  rw [bocksteinHom, Category.assoc, ← HomologicalComplex.homologyMap_comp, ← hcomm,
    HomologicalComplex.homologyMap_comp, ← Category.assoc, hnat, Category.assoc]; rfl

/-- Canonical quotient map `K.X i → (quotComplex K t).X i`. -/
abbrev quotMk {K : CochainComplex (ModuleCat.{v} R) ℤ} {t : R} {i : ℤ} (x : K.X i) :
    (quotComplex K t).X i :=
  Submodule.Quotient.mk x

/-- Descend an `R`-bilinear pairing `A →ₗ B →ₗ C` modulo `t`. -/
def quotBilin {A B C : Type v}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B →ₗ[R] C) (t : R) :
    (A ⧸ quotSubmodule A t) →ₗ[R] (B ⧸ quotSubmodule B t) →ₗ[R] (C ⧸ quotSubmodule C t) :=
  Submodule.liftQ (quotSubmodule A t)
    ({ toFun := fun a ↦ (Submodule.liftQ (quotSubmodule B t) ((quotSubmodule C t).mkQ.comp (f a))
        fun _ hb ↦ by
          rcases (mem_quotSubmodule_iff t _).1 hb with ⟨b, rfl⟩
          change (quotSubmodule C t).mkQ (f a (t • b)) = 0
          rw [map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨f a b, rfl⟩)
       map_add' := fun a₁ a₂ ↦ Submodule.linearMap_qext _ (LinearMap.ext fun b ↦ by
        change (quotSubmodule C t).mkQ (f (a₁ + a₂) b) =
          (quotSubmodule C t).mkQ (f a₁ b) + (quotSubmodule C t).mkQ (f a₂ b)
        rw [map_add, LinearMap.add_apply, map_add])
       map_smul' := fun r a ↦ Submodule.linearMap_qext _ (LinearMap.ext fun b ↦ by
        change (quotSubmodule C t).mkQ (f (r • a) b) = r • (quotSubmodule C t).mkQ (f a b)
        rw [map_smul, LinearMap.smul_apply, map_smul]) } :
      A →ₗ[R] (B ⧸ quotSubmodule B t) →ₗ[R] (C ⧸ quotSubmodule C t))
    fun _ ha ↦ Submodule.linearMap_qext _ (LinearMap.ext fun b ↦ by
      rcases (mem_quotSubmodule_iff t _).1 ha with ⟨a, rfl⟩
      change (quotSubmodule C t).mkQ (f (t • a) b) = 0
      rw [map_smul, LinearMap.smul_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨f a b, rfl⟩)

/-- Cochain-level bilinear pairing descended to `quotComplex`. -/
def quotCup {A B C : CochainComplex (ModuleCat.{v} R) ℤ} {p q : ℤ}
    (f : A.X p →ₗ[R] B.X q →ₗ[R] C.X (p + q)) (t : R) :
    (quotComplex A t).X p →ₗ[R] (quotComplex B t).X q →ₗ[R] (quotComplex C t).X (p + q) :=
  quotBilin f t

@[simp]
theorem quotCup_quotMk {A B C : CochainComplex (ModuleCat.{v} R) ℤ} {p q : ℤ}
    (f : A.X p →ₗ[R] B.X q →ₗ[R] C.X (p + q)) (t : R) (a : A.X p) (b : B.X q) :
    quotCup f t (quotMk a) (quotMk b) = quotMk (f a b) := rfl

@[simp]
theorem selmerFst_quotSelmerFwd_quotMk {ι : Type} {Cglob : CochainComplex (ModuleCat.{v} R) ℤ}
    {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) (t : R) (i : ℤ)
    (x : (selmerComplex res g).X i) :
    selmerFst (quotSelmerFwd res g t i (quotMk x)) = quotMk (selmerFst x) := rfl

@[simp]
theorem selmerSnd_quotSelmerFwd_quotMk {ι : Type} {Cglob : CochainComplex (ModuleCat.{v} R) ℤ}
    {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) (t : R) (i : ℤ)
    (x : (selmerComplex res g).X i) (v : ι) :
    selmerSnd (quotSelmerFwd res g t i (quotMk x)) v = quotMk (selmerSnd x v) := rfl

@[simp]
theorem selmerLam_quotSelmerFwd_quotMk {ι : Type} {Cglob : CochainComplex (ModuleCat.{v} R) ℤ}
    {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) (t : R) (i : ℤ)
    (x : (selmerComplex res g).X i) (v : ι) :
    selmerLam (quotSelmerFwd res g t i (quotMk x)) v = quotMk (selmerLam x v) := rfl

/-- Descend local invariant maps `inv v : (Eloc v).X 2 →ₗ[R] D` modulo `t`. -/
def quotInv {ι : Type} {Eloc : ι → CochainComplex (ModuleCat.{v} R) ℤ} {D : Type v}
    [AddCommGroup D] [Module R D] (inv : ∀ v : ι, (Eloc v).X 2 →ₗ[R] D) (t : R) (v : ι) :
    (quotComplex (Eloc v) t).X 2 →ₗ[R] (D ⧸ quotSubmodule D t) :=
  Submodule.mapQ _ _ (inv v) fun _ hb ↦ by
    rcases (mem_quotSubmodule_iff t _).1 hb with ⟨b, rfl⟩
    exact (mem_quotSubmodule_iff t _).2 ⟨inv v b, (map_smul _ _ _).symm⟩

@[simp]
theorem quotInv_quotMk {ι : Type} {Eloc : ι → CochainComplex (ModuleCat.{v} R) ℤ} {D : Type v}
    [AddCommGroup D] [Module R D] (inv : ∀ v : ι, (Eloc v).X 2 →ₗ[R] D) (t : R) (v : ι)
    (x : (Eloc v).X 2) :
    quotInv inv t v (quotMk x) = Submodule.Quotient.mk (inv v x) := rfl

/-- Bockstein homomorphism `R^iΓ(C/tC) ⟶ R^{i+1}Γ(C/tC)` on specialized Selmer cohomology,
defined by transporting `bocksteinHom (selmerComplex res g) t` across `quotSelmerComplexIso`. -/
noncomputable def selmerBockstein {ι : Type} {Cglob : CochainComplex (ModuleCat.{v} R) ℤ}
    {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ} (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (t : R)
    (htG : ∀ k : ℤ, Function.Injective (fun x : Cglob.X k ↦ t • x))
    (htU : ∀ v k, Function.Injective (fun x : (U v).X k ↦ t • x))
    (htL : ∀ v k, Function.Injective (fun x : (Cloc v).X k ↦ t • x)) (i : ℤ) :
    selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) i ⟶
      selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) (i + 1) :=
  HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).inv i ≫
    bocksteinHom (selmerComplex res g) t (selmer_smul_injective res g t htG htU htL) i ≫
    HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).hom (i + 1)

/-- Explicit evaluation of `selmerBockstein` on cycles lifted to `selmerComplex`. -/
theorem selmerBockstein_homologyπ {ι : Type} {Cglob : CochainComplex (ModuleCat.{v} R) ℤ}
    {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ} (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (t : R)
    (htG : ∀ k : ℤ, Function.Injective (fun x : Cglob.X k ↦ t • x))
    (htU : ∀ v k, Function.Injective (fun x : (U v).X k ↦ t • x))
    (htL : ∀ v k, Function.Injective (fun x : (Cloc v).X k ↦ t • x)) (i : ℤ)
    (z : (selmerComplex res g).X i) (a : (selmerComplex res g).X (i + 1))
    (hza : ((selmerComplex res g).d i (i + 1)).hom z = t • a)
    (hzq : ((selmerComplex (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t)).d i (i + 1)).hom (quotSelmerFwd res g t i (quotMk z)) =
      0 := by
      have hz' : ((quotComplex (selmerComplex res g) t).d i (i + 1)).hom (quotMk z) = 0 := by
        rw [quotComplex_d_apply, hza]
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩
      change ((selmerComplex _ _).d i (i + 1)).hom
        (((quotSelmerComplexIso res g t).hom.f i).hom (quotMk z)) = 0
      rw [HomologicalComplex.Hom.comm_apply, hz', map_zero])
    (ha : ((selmerComplex res g).d (i + 1) (i + 1 + 1)).hom a = 0 :=
      selmer_smul_injective res g t htG htU htL (i + 1 + 1) (by
        dsimp; rw [smul_zero, ← map_smul, ← hza, HomologicalComplex.d_comp_d_apply]))
    (haq : ((selmerComplex (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t)).d (i + 1) (i + 1 + 1)).hom
        (quotSelmerFwd res g t (i + 1) (quotMk a)) = 0 := by
      have ha' : ((quotComplex (selmerComplex res g) t).d (i + 1) (i + 1 + 1)).hom
          (quotMk a) = 0 := by
        rw [quotComplex_d_apply, ha]; exact Submodule.Quotient.mk_zero _
      change ((selmerComplex _ _).d (i + 1) (i + 1 + 1)).hom
        (((quotSelmerComplexIso res g t).hom.f (i + 1)).hom (quotMk a)) = 0
      rw [HomologicalComplex.Hom.comm_apply, ha', map_zero]) :
    (selmerBockstein res g t htG htU htL i).hom
        (((selmerComplex (fun v ↦ quotComplexMap (res v) t)
            (fun v ↦ quotComplexMap (g v) t)).homologyπ i).hom
          ((selmerComplex (fun v ↦ quotComplexMap (res v) t)
              (fun v ↦ quotComplexMap (g v) t)).moduleCatCyclesMk
            (quotSelmerFwd res g t i (quotMk z)) (i + 1) (by simp) hzq)) =
      ((selmerComplex (fun v ↦ quotComplexMap (res v) t)
          (fun v ↦ quotComplexMap (g v) t)).homologyπ (i + 1)).hom
        ((selmerComplex (fun v ↦ quotComplexMap (res v) t)
            (fun v ↦ quotComplexMap (g v) t)).moduleCatCyclesMk
          (quotSelmerFwd res g t (i + 1) (quotMk a)) (i + 1 + 1) (by simp) haq) := by
  have hz' : ((quotComplex (selmerComplex res g) t).d i (i + 1)).hom (quotMk z) = 0 := by
    rw [quotComplex_d_apply, hza]; exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩
  have ha' : ((quotComplex (selmerComplex res g) t).d (i + 1) (i + 1 + 1)).hom
      (quotMk a) = 0 := by rw [quotComplex_d_apply, ha]; exact Submodule.Quotient.mk_zero _
  change (selmerBockstein res g t htG htU htL i).hom (((selmerComplex _ _).homologyπ i).hom
    ((selmerComplex _ _).moduleCatCyclesMk
      (((quotSelmerComplexIso res g t).hom.f i).hom (quotMk z)) (i + 1) (by simp) hzq)) = _
  rw [← HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (quotSelmerComplexIso res g t).hom (quotMk z) (i + 1) (by simp) hz',
    selmerBockstein, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply]
  have hid : (HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).inv i).hom
      ((HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).hom i).hom
        (((quotComplex (selmerComplex res g) t).homologyπ i).hom
          ((quotComplex (selmerComplex res g) t).moduleCatCyclesMk
            (quotMk z) (i + 1) (by simp) hz'))) =
      ((quotComplex (selmerComplex res g) t).homologyπ i).hom
        ((quotComplex (selmerComplex res g) t).moduleCatCyclesMk
          (quotMk z) (i + 1) (by simp) hz') := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
      (quotSelmerComplexIso res g t).hom_inv_id, HomologicalComplex.homologyMap_id,
      ModuleCat.id_apply]
  rw [hid]
  have hb := bocksteinHom_homologyπ (selmerComplex res g) t
    (selmer_smul_injective res g t htG htU htL) i z a hza hz' ha ha'
  change (HomologicalComplex.homologyMap (quotSelmerComplexIso res g t).hom (i + 1)).hom
    ((bocksteinHom (selmerComplex res g) t _ i).hom _) = _
  rw [hb]
  exact HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (quotSelmerComplexIso res g t).hom (quotMk a) (i + 1 + 1) (by simp) ha'

/-- Lift a specialized Selmer cocycle mod `t` to a cochain `x` satisfying `d x = t • a` with
`a` a cocycle. -/
theorem quotSelmer_lift_cycle {ι : Type} {Cglob : CochainComplex (ModuleCat.{v} R) ℤ}
    {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ} (t : R) (res' : ∀ v : ι, Cglob ⟶ Cloc v)
    (g' : ∀ v : ι, U v ⟶ Cloc v) (htG' : ∀ k : ℤ, Function.Injective (fun x : Cglob.X k ↦ t • x))
    (htU' : ∀ v k, Function.Injective (fun x : (U v).X k ↦ t • x))
    (htL' : ∀ v k, Function.Injective (fun x : (Cloc v).X k ↦ t • x)) (k : ℤ)
    (c : (selmerComplex (fun v ↦ quotComplexMap (res' v) t)
      (fun v ↦ quotComplexMap (g' v) t)).cycles k) :
    ∃ (x : (selmerComplex res' g').X k) (a : (selmerComplex res' g').X (k + 1)),
      ((selmerComplex res' g').d k (k + 1)).hom x = t • a ∧
      ((selmerComplex res' g').d (k + 1) (k + 1 + 1)).hom a = 0 ∧
      quotSelmerFwd res' g' t k (quotMk x) = (selmerComplex _ _).iCycles k c := by
  obtain ⟨q, hq⟩ := ((ModuleCat.epi_iff_surjective
    ((quotSelmerComplexIso res' g' t).hom.f k)).1 inferInstance) ((selmerComplex _ _).iCycles k c)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hx_eq : quotSelmerFwd res' g' t k (quotMk x) = (selmerComplex _ _).iCycles k c := hq
  have hdx_q : ((quotComplex (selmerComplex res' g') t).d k (k + 1)).hom (quotMk x) = 0 :=
    ((ModuleCat.mono_iff_injective ((quotSelmerComplexIso res' g' t).hom.f (k + 1))).1
      inferInstance) (by
        rw [map_zero, ← HomologicalComplex.Hom.comm_apply]
        change ((selmerComplex _ _).d k (k + 1)).hom (quotSelmerFwd res' g' t k (quotMk x)) = 0
        rw [hx_eq, (selmerComplex _ _).moduleCat_d_iCycles_apply])
  obtain ⟨a, ha_eq⟩ := (mem_quotSubmodule_iff t _).1 ((Submodule.Quotient.mk_eq_zero _).1 hdx_q)
  refine ⟨x, a, ha_eq.symm, selmer_smul_injective res' g' t htG' htU' htL' (k + 1 + 1) (by
    dsimp; rw [smul_zero, ← map_smul, ha_eq, HomologicalComplex.d_comp_d_apply]), hx_eq⟩

end Bockstein

end Specialization

end NumberTheory
