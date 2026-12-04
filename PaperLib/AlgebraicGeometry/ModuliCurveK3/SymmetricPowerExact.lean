/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SymmetricPowerSplit
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.FiniteCohomology

/-!
# Filtrations and Euler Characteristics for Symmetric Powers of Vector Bundles

This module establishes the characteristic-free filtration on `Sym^n E` for a short exact sequence
`0 → K → E → L → 0` of finite locally free sheaves with `L` of rank `1`, together with the
resulting finite-cohomology descent and Euler-characteristic recurrences.

## Main Results

* `AlgebraicGeometry.hasFiniteCohom_and_eulerChar_symmetricPower_of_invertible_quot`: for
  `0 → K → E → L → 0` with `L` of rank `1`, finite cohomology and the additive
  Euler-characteristic decomposition `χ(Sym^n E ⊗ T) = ∑_{j=0}^n χ((Sym^j K ⊗ Sym^{n-j} L) ⊗ T)`.
* `AlgebraicGeometry.hasFiniteCohom_and_eulerChar_symmetricPower_sub_of_invertible_quot`: finite
  cohomology descent to `Sym^n K` and the subtraction formula
  `χ(Sym^{b+1} K ⊗ T) = χ(Sym^{b+1} E ⊗ T) - χ((Sym^b E ⊗ L) ⊗ T)`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

universe u

noncomputable section

namespace AlgebraicGeometry

section SymmetricPowerFiltration

variable {X : Scheme.{u}}

private abbrev symObj (M : X.Modules) (n : ℕ) : X.Modules :=
  (_root_.SheafOfModules.symmetricPower X.sheaf n).obj M

private abbrev symMap {M N : X.Modules} (φ : M ⟶ N) (n : ℕ) : symObj M n ⟶ symObj N n :=
  (_root_.SheafOfModules.symmetricPower X.sheaf n).map φ

private abbrev symMul (M : X.Modules) (i j : ℕ) : symObj M i ⊗ symObj M j ⟶ symObj M (i + j) :=
  _root_.SheafOfModules.symmetricPowerMul (R := X.sheaf) M i j

private lemma symMul_naturality {M N : X.Modules} (φ : M ⟶ N) (i j : ℕ) :
    (symMap φ i ⊗ₘ symMap φ j) ≫ symMul N i j = symMul M i j ≫ symMap φ (i + j) :=
  _root_.SheafOfModules.symmetricPowerMul_naturality (R := X.sheaf) φ i j

private lemma symMul_assoc (M : X.Modules) (i j k : ℕ) :
    (symMul M i j ▷ symObj M k) ≫ symMul M (i + j) k =
      (α_ (symObj M i) (symObj M j) (symObj M k)).hom ≫
        (symObj M i ◁ symMul M j k) ≫ symMul M i (j + k) ≫
        eqToHom (congrArg (symObj M) (Nat.add_assoc i j k).symm) :=
  _root_.SheafOfModules.symmetricPowerMul_assoc (R := X.sheaf) M i j k

private lemma epi_symMul (M : X.Modules) (i j : ℕ) : Epi (symMul M i j) :=
  _root_.SheafOfModules.epi_symmetricPowerMul (R := X.sheaf) M i j

private lemma sectionsIso_naturality {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (φ : M ⟶ N) {U : X.Opens} (hU : IsAffineOpen U) (n : ℕ) :
    ModuleCat.symmetricPower.map ((sectionsFunctor U).map φ) n ≫
        (N.symmetricPowerSectionsIso hU n).hom =
      (M.symmetricPowerSectionsIso hU n).hom ≫ (sectionsFunctor U).map (symMap φ n) :=
  M.symmetricPowerSectionsIso_hom_naturality φ hU n

private lemma sectionsIso_mul (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (i j : ℕ) :
    ((M.symmetricPowerSectionsIso hU i).hom ⊗ₘ (M.symmetricPowerSectionsIso hU j).hom) ≫
        Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj M i) (symObj M j) ≫
        (sectionsFunctor U).map (symMul M i j) =
      ModuleCat.symmetricPower.mul ((sectionsFunctor U).obj M) i j ≫
        (M.symmetricPowerSectionsIso hU (i + j)).hom :=
  symmetricPowerSectionsIso_mul M hU i j

/-- The multiplication map `m j : Sym^j K ⊗ Sym^{n-j} E ⟶ Sym^n E` defining the `j`-th filtration
step on `Sym^n E`. -/
private def symFilMap {K E : FiniteLocallyFreeSheaf X} (i : K.obj ⟶ E.obj)
    (n j : ℕ) (hj : j ≤ n) :
    symObj K.obj j ⊗ symObj E.obj (n - j) ⟶ symObj E.obj n :=
  (symMap i j ▷ symObj E.obj (n - j)) ≫ symMul E.obj j (n - j) ≫
    eqToHom (congrArg (symObj E.obj) (Nat.add_sub_of_le hj))

private lemma symFilMap_step_factor {K E : FiniteLocallyFreeSheaf X} (i : K.obj ⟶ E.obj)
    (n j : ℕ) (hj : j + 1 ≤ n) :
    (symMul K.obj j 1 ▷ symObj E.obj (n - (j + 1))) ≫ symFilMap i n (j + 1) hj =
      (α_ (symObj K.obj j) (symObj K.obj 1) (symObj E.obj (n - (j + 1)))).hom ≫
        (symObj K.obj j ◁ ((symMap i 1 ▷ symObj E.obj (n - (j + 1))) ≫
          symMul E.obj 1 (n - (j + 1)) ≫
          eqToHom (congrArg (symObj E.obj) (by omega : 1 + (n - (j + 1)) = n - j)))) ≫
        symFilMap i n j (Nat.le_of_succ_le hj) := by
  dsimp only [symFilMap]
  have hnat := symMul_naturality i j 1
  have hassoc := symMul_assoc E.obj j 1 (n - (j + 1))
  have hstep : ∀ (a : ℕ) (ha : 1 + (n - (j + 1)) = a) (ha' : j + a = n),
      (symMap i j ⊗ₘ (symMap i 1 ⊗ₘ 𝟙 (symObj E.obj (n - (j + 1))))) ≫
        (symObj E.obj j ◁ symMul E.obj 1 (n - (j + 1))) ≫
        symMul E.obj j (1 + (n - (j + 1))) ≫
        eqToHom (congrArg (symObj E.obj) (by omega : j + (1 + (n - (j + 1))) = n)) =
      (symObj K.obj j ◁ ((symMap i 1 ▷ symObj E.obj (n - (j + 1))) ≫
        symMul E.obj 1 (n - (j + 1)) ≫ eqToHom (congrArg (symObj E.obj) ha))) ≫
      (symMap i j ▷ symObj E.obj a) ≫
      symMul E.obj j a ≫ eqToHom (congrArg (symObj E.obj) ha') := by
    rintro _ rfl ha'
    simp only [eqToHom_refl, Category.comp_id,
      ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  calc
    (symMul K.obj j 1 ▷ symObj E.obj (n - (j + 1))) ≫
        (symMap i (j + 1) ▷ symObj E.obj (n - (j + 1))) ≫
        symMul E.obj (j + 1) (n - (j + 1)) ≫
        eqToHom (congrArg (symObj E.obj) (Nat.add_sub_of_le hj))
      = ((symMul K.obj j 1 ≫ symMap i (j + 1)) ▷ symObj E.obj (n - (j + 1))) ≫
          symMul E.obj (j + 1) (n - (j + 1)) ≫
          eqToHom (congrArg (symObj E.obj) (Nat.add_sub_of_le hj)) := by
            rw [← MonoidalCategory.comp_whiskerRight_assoc]
    _ = (((symMap i j ⊗ₘ symMap i 1) ≫ symMul E.obj j 1) ▷ symObj E.obj (n - (j + 1))) ≫
          symMul E.obj (j + 1) (n - (j + 1)) ≫
          eqToHom (congrArg (symObj E.obj) (Nat.add_sub_of_le hj)) := by rw [← hnat]
    _ = ((symMap i j ⊗ₘ symMap i 1) ▷ symObj E.obj (n - (j + 1))) ≫
          ((symMul E.obj j 1 ▷ symObj E.obj (n - (j + 1))) ≫
            symMul E.obj (j + 1) (n - (j + 1))) ≫
          eqToHom (congrArg (symObj E.obj) (Nat.add_sub_of_le hj)) := by
            rw [MonoidalCategory.comp_whiskerRight_assoc, Category.assoc]
    _ = ((symMap i j ⊗ₘ symMap i 1) ▷ symObj E.obj (n - (j + 1))) ≫
          (α_ _ _ _).hom ≫
          (symObj E.obj j ◁ symMul E.obj 1 (n - (j + 1))) ≫
          symMul E.obj j (1 + (n - (j + 1))) ≫
          eqToHom (congrArg (symObj E.obj) (by omega : j + (1 + (n - (j + 1))) = n)) := by
            rw [hassoc]
            simp only [Category.assoc, eqToHom_trans]
    _ = (α_ _ _ _).hom ≫
          (symMap i j ⊗ₘ (symMap i 1 ⊗ₘ 𝟙 (symObj E.obj (n - (j + 1))))) ≫
          (symObj E.obj j ◁ symMul E.obj 1 (n - (j + 1))) ≫
          symMul E.obj j (1 + (n - (j + 1))) ≫
          eqToHom (congrArg (symObj E.obj) (by omega : j + (1 + (n - (j + 1))) = n)) := by
            rw [← MonoidalCategory.tensorHom_id,
              ← MonoidalCategory.associator_naturality_assoc]
    _ = (α_ _ _ _).hom ≫
          (symObj K.obj j ◁ ((symMap i 1 ▷ symObj E.obj (n - (j + 1))) ≫
            symMul E.obj 1 (n - (j + 1)) ≫
            eqToHom (congrArg (symObj E.obj) (by omega : 1 + (n - (j + 1)) = n - j)))) ≫
          (symMap i j ▷ symObj E.obj (n - j)) ≫
          symMul E.obj j (n - j) ≫
          eqToHom (congrArg (symObj E.obj) (Nat.add_sub_of_le (Nat.le_of_succ_le hj))) := by
            rw [hstep (n - j) (by omega) (Nat.add_sub_of_le (Nat.le_of_succ_le hj))]

private lemma symFil_step_exists_incl {K E : FiniteLocallyFreeSheaf X} (i : K.obj ⟶ E.obj)
    (n j : ℕ) (hj : j + 1 ≤ n) :
    ∃ ι : Limits.image (symFilMap i n (j + 1) hj) ⟶
        Limits.image (symFilMap i n j (Nat.le_of_succ_le hj)),
      ι ≫ Limits.image.ι (symFilMap i n j (Nat.le_of_succ_le hj)) =
        Limits.image.ι (symFilMap i n (j + 1) hj) := by
  let mj := symFilMap i n j (Nat.le_of_succ_le hj)
  let mj1 := symFilMap i n (j + 1) hj
  have hzero : Limits.image.ι mj1 ≫ cokernel.π (Limits.image.ι mj) = 0 := by
    have : Epi (symMul K.obj j 1) := epi_symMul K.obj j 1
    have : Epi (symMul K.obj j 1 ▷ symObj E.obj (n - (j + 1))) :=
      epi_whiskerRight_modules (symMul K.obj j 1)
    apply (cancel_epi (Limits.factorThruImage mj1)).mp
    apply (cancel_epi (symMul K.obj j 1 ▷ symObj E.obj (n - (j + 1)))).mp
    rw [comp_zero, comp_zero, Limits.image.fac_assoc]
    dsimp only [mj1]
    rw [← Category.assoc, symFilMap_step_factor i n j hj, Category.assoc, Category.assoc]
    have hmj0 : symFilMap i n j (Nat.le_of_succ_le hj) ≫ cokernel.π (Limits.image.ι mj) = 0 :=
      calc
        mj ≫ cokernel.π (Limits.image.ι mj)
            = (Limits.factorThruImage mj ≫ Limits.image.ι mj) ≫
                cokernel.π (Limits.image.ι mj) := by rw [Limits.image.fac]
        _ = Limits.factorThruImage mj ≫ (Limits.image.ι mj ≫ cokernel.π (Limits.image.ι mj)) :=
              Category.assoc _ _ _
        _ = 0 := by rw [cokernel.condition, comp_zero]
    rw [hmj0, comp_zero, comp_zero]
  have hSI := shortExact_image_cokernel mj
  refine ⟨hSI.fIsKernel.lift (KernelFork.ofι (Limits.image.ι mj1) hzero), ?_⟩
  exact hSI.fIsKernel.fac (KernelFork.ofι (Limits.image.ι mj1) hzero) WalkingParallelPair.zero

private lemma symFilMap_sections_formula
    {K E : FiniteLocallyFreeSheaf X} (i : K.obj ⟶ E.obj) (n j : ℕ) (hj : j ≤ n)
    {U : X.Opens} (hU : IsAffineOpen U)
    (a : ((sectionsFunctor U).obj K.obj).symmetricPower j)
    (b : ((sectionsFunctor U).obj E.obj).symmetricPower (n - j)) :
    (sectionsFunctor U).map (symFilMap i n j hj)
        (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj K.obj j) (symObj E.obj (n - j))
          ((K.obj.symmetricPowerSectionsIso hU j).hom a ⊗ₜ[Γ(X, U)]
            (E.obj.symmetricPowerSectionsIso hU (n - j)).hom b)) =
      (E.obj.symmetricPowerSectionsIso hU n).hom
        (eqToHom (congrArg (((sectionsFunctor U).obj E.obj).symmetricPower)
          (Nat.add_sub_of_le hj))
          (ModuleCat.symmetricPower.mul ((sectionsFunctor U).obj E.obj) j (n - j)
            (ModuleCat.symmetricPower.map ((sectionsFunctor U).map i) j a ⊗ₜ[Γ(X, U)] b))) := by
  have : (symObj K.obj j).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K j
  have : (symObj E.obj j).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E j
  have : (symObj E.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (n - j)
  have : (symObj E.obj n).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E n
  have h1 : (sectionsFunctor U).map (symMap i j ▷ symObj E.obj (n - j))
      (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj K.obj j) (symObj E.obj (n - j))
        ((K.obj.symmetricPowerSectionsIso hU j).hom a ⊗ₜ[Γ(X, U)]
          (E.obj.symmetricPowerSectionsIso hU (n - j)).hom b)) =
      Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj E.obj j) (symObj E.obj (n - j))
        ((E.obj.symmetricPowerSectionsIso hU j).hom
            (ModuleCat.symmetricPower.map ((sectionsFunctor U).map i) j a) ⊗ₜ[Γ(X, U)]
          (E.obj.symmetricPowerSectionsIso hU (n - j)).hom b) := by
    have hμ := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural_left (sectionsFunctor U) (symMap i j) (symObj E.obj (n - j)))
      ((K.obj.symmetricPowerSectionsIso hU j).hom a ⊗ₜ[Γ(X, U)]
        (E.obj.symmetricPowerSectionsIso hU (n - j)).hom b)
    have hμ' : (sectionsFunctor U).map (symMap i j ▷ symObj E.obj (n - j))
        (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj K.obj j) (symObj E.obj (n - j))
          ((K.obj.symmetricPowerSectionsIso hU j).hom a ⊗ₜ[Γ(X, U)]
            (E.obj.symmetricPowerSectionsIso hU (n - j)).hom b)) =
        Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj E.obj j) (symObj E.obj (n - j))
          ((sectionsFunctor U).map (symMap i j)
              ((K.obj.symmetricPowerSectionsIso hU j).hom a) ⊗ₜ[Γ(X, U)]
            (E.obj.symmetricPowerSectionsIso hU (n - j)).hom b) := hμ.symm
    have hnat := ConcreteCategory.congr_hom (sectionsIso_naturality i hU j) a
    have hnat' : (sectionsFunctor U).map (symMap i j)
        ((K.obj.symmetricPowerSectionsIso hU j).hom a) =
        (E.obj.symmetricPowerSectionsIso hU j).hom
          (ModuleCat.symmetricPower.map ((sectionsFunctor U).map i) j a) := hnat.symm
    rw [hμ', hnat']
  have hmul := ConcreteCategory.congr_hom (sectionsIso_mul E.obj hU j (n - j))
    (ModuleCat.symmetricPower.map ((sectionsFunctor U).map i) j a ⊗ₜ[Γ(X, U)] b)
  have hmul' : (sectionsFunctor U).map (symMul E.obj j (n - j))
      (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj E.obj j) (symObj E.obj (n - j))
        ((E.obj.symmetricPowerSectionsIso hU j).hom
            (ModuleCat.symmetricPower.map ((sectionsFunctor U).map i) j a) ⊗ₜ[Γ(X, U)]
          (E.obj.symmetricPowerSectionsIso hU (n - j)).hom b)) =
      (E.obj.symmetricPowerSectionsIso hU (j + (n - j))).hom
        (ModuleCat.symmetricPower.mul ((sectionsFunctor U).obj E.obj) j (n - j)
          (ModuleCat.symmetricPower.map ((sectionsFunctor U).map i) j a ⊗ₜ[Γ(X, U)] b)) := hmul
  have hcomp : (sectionsFunctor U).map (symFilMap i n j hj) =
      (sectionsFunctor U).map (symMap i j ▷ symObj E.obj (n - j)) ≫
        (sectionsFunctor U).map (symMul E.obj j (n - j)) ≫
        (sectionsFunctor U).map (eqToHom (congrArg (symObj E.obj) (Nat.add_sub_of_le hj))) := by
    dsimp only [symFilMap]
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rw [hcomp, ModuleCat.comp_apply, ModuleCat.comp_apply, h1, hmul']
  have heq_nat : ∀ (m : ℕ) (hm : m = n) (z : ((sectionsFunctor U).obj E.obj).symmetricPower m),
      (sectionsFunctor U).map (eqToHom (congrArg (symObj E.obj) hm))
          ((E.obj.symmetricPowerSectionsIso hU m).hom z) =
        (E.obj.symmetricPowerSectionsIso hU n).hom
          (eqToHom (congrArg (((sectionsFunctor U).obj E.obj).symmetricPower) hm) z) := by
    rintro _ rfl z
    rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id]
    rfl
  exact heq_nat (j + (n - j)) (Nat.add_sub_of_le hj) _

/-! ### Affine Splitting Helpers for the Filtration -/

private lemma symFil_affine_split_exists
    {K E L : FiniteLocallyFreeSheaf X}
    {i : K.obj ⟶ E.obj} {p : E.obj ⟶ L.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact)
    {U : X.Opens} (hU : IsAffineOpen U)
    (eL : (sectionsFunctor U).obj L.obj ≃ₗ[Γ(X, U)] Γ(X, U)) :
    ∃ (sLin : (sectionsFunctor U).obj L.obj →ₗ[Γ(X, U)] (sectionsFunctor U).obj E.obj)
      (eSplit : (sectionsFunctor U).obj E.obj ≃ₗ[Γ(X, U)]
        ((sectionsFunctor U).obj K.obj × Γ(X, U))),
      (∀ l, ((sectionsFunctor U).map p).hom (sLin l) = l) ∧
      (eSplit.toLinearMap.comp ((sectionsFunctor U).map i).hom =
        LinearMap.inl Γ(X, U) ((sectionsFunctor U).obj K.obj) Γ(X, U)) ∧
      (eL.toLinearMap.comp ((sectionsFunctor U).map p).hom =
        (LinearMap.snd Γ(X, U) ((sectionsFunctor U).obj K.obj) Γ(X, U)).comp
          eSplit.toLinearMap) := by
  let R : Type u := Γ(X, U)
  let MK : ModuleCat.{u} R := (sectionsFunctor U).obj K.obj
  let ME : ModuleCat.{u} R := (sectionsFunctor U).obj E.obj
  let ML : ModuleCat.{u} R := (sectionsFunctor U).obj L.obj
  let iU : MK ⟶ ME := (sectionsFunctor U).map i
  let pU : ME ⟶ ML := (sectionsFunctor U).map p
  have hSU := shortExact_sectionsFunctor_of_shortExact hU hS
  have hsurj : Function.Surjective pU.hom := (ModuleCat.epi_iff_surjective _).mp hSU.epi_g
  obtain ⟨u, hu⟩ := hsurj (eL.symm 1)
  let sLin : ML →ₗ[R] ME := (LinearMap.toSpanSingleton R ME u).comp eL.toLinearMap
  have hsLin : ∀ l : ML, pU.hom (sLin l) = l := fun l ↦ by
    apply eL.injective
    change eL (pU.hom (eL l • u)) = eL l
    rw [_root_.map_smul, hu, _root_.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  let eSplit0 : ME ≃ₗ[R] MK × ML := splitLinearEquivOfSection hSU sLin hsLin
  let eSplit : ME ≃ₗ[R] MK × R := eSplit0 ≪≫ₗ (LinearEquiv.refl R MK).prodCongr eL
  refine ⟨sLin, eSplit, hsLin, ?_, ?_⟩
  · ext k
    · have h0 := LinearMap.congr_fun (splitLinearEquivOfSection_comp_inl hSU sLin hsLin) k
      change eSplit0 (iU k) = (k, 0) at h0
      change (eSplit0 (iU k)).1 = k
      rw [h0]
    · have h0 := LinearMap.congr_fun (splitLinearEquivOfSection_comp_inl hSU sLin hsLin) k
      change eSplit0 (iU k) = (k, 0) at h0
      change eL (eSplit0 (iU k)).2 = 0
      rw [h0]
      exact map_zero eL
  · ext v
    have h0 : pU.hom v = (eSplit0 v).2 := (splitLinearEquivOfSection_snd hSU sLin hsLin v).symm
    change eL (pU.hom v) = eL (eSplit0 v).2
    rw [h0]

private def symFilEDom (K E : FiniteLocallyFreeSheaf X) (n j : ℕ)
    {U : X.Opens} (hU : IsAffineOpen U) :
    ((sectionsFunctor U).obj K.obj).symmetricPower j ⊗
      ((sectionsFunctor U).obj E.obj).symmetricPower (n - j) ≅
      (sectionsFunctor U).obj (symObj K.obj j ⊗ symObj E.obj (n - j)) :=
  have : (symObj K.obj j).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K j
  have : (symObj E.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (n - j)
  have : IsIso
      (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj K.obj j) (symObj E.obj (n - j))) :=
    isIso_sectionsFunctor_μ hU (symObj K.obj j) (symObj E.obj (n - j))
  ((K.obj.symmetricPowerSectionsIso hU j) ⊗ᵢ (E.obj.symmetricPowerSectionsIso hU (n - j))) ≪≫
    asIso (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj K.obj j) (symObj E.obj (n - j)))

private def symFilECodR {K L : FiniteLocallyFreeSheaf X} (n j : ℕ)
    {U : X.Opens} (eL : (sectionsFunctor U).obj L.obj ≃ₗ[Γ(X, U)] Γ(X, U)) :
    ((sectionsFunctor U).obj K.obj).symmetricPower j ⊗
      ((sectionsFunctor U).obj L.obj).symmetricPower (n - j) ≅
      ((sectionsFunctor U).obj K.obj).symmetricPower j :=
  (Iso.refl _ ⊗ᵢ
    (((ModuleCat.symmetricPower.functor Γ(X, U) (n - j)).mapIso eL.toModuleIso) ≪≫
      (symSelfLinearEquiv Γ(X, U) (n - j)).toModuleIso)) ≪≫
    ρ_ (((sectionsFunctor U).obj K.obj).symmetricPower j)

private def symFilEMid {K E : FiniteLocallyFreeSheaf X} (n : ℕ)
    {U : X.Opens} (hU : IsAffineOpen U)
    (eSplit : (sectionsFunctor U).obj E.obj ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj K.obj × Γ(X, U))) :
    (sectionsFunctor U).obj (symObj E.obj n) ≅
      (ModuleCat.of Γ(X, U) (((sectionsFunctor U).obj K.obj) × Γ(X, U))).symmetricPower n :=
  have : (symObj E.obj n).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E n
  (E.obj.symmetricPowerSectionsIso hU n).symm ≪≫
    (ModuleCat.symmetricPower.functor Γ(X, U) n).mapIso eSplit.toModuleIso

private lemma symmetricAlgebra_map_equiv_symm {R M₁ M₂ : Type u} [CommRing R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (x : SymmetricAlgebra R M₂) :
    SymmetricAlgebra.map R e.toLinearMap (SymmetricAlgebra.map R e.symm.toLinearMap x) = x := by
  rw [← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, LinearEquiv.comp_symm,
    SymmetricAlgebra.map_id, AlgHom.id_apply]

private def symFilProjCoeff (K : FiniteLocallyFreeSheaf X) (n j : ℕ) (hj : j ≤ n)
    (U : X.Opens) :
    (ModuleCat.of Γ(X, U) (((sectionsFunctor U).obj K.obj) × Γ(X, U))).symmetricPower n ⟶
      ((sectionsFunctor U).obj K.obj).symmetricPower j :=
  ModuleCat.ofHom
    { toFun := fun z ↦
        ⟨(symProdSelfEquiv Γ(X, U) ((sectionsFunctor U).obj K.obj) z.1).coeff (n - j), by
        have h := polyHomogSubmodule_coeff_mem Γ(X, U) ((sectionsFunctor U).obj K.obj)
          ((symProdSelf_mem_homogeneousSubmodule_iff Γ(X, U) ((sectionsFunctor U).obj K.obj) n
            z.1).mp z.2) (Nat.sub_le n j)
        simpa [Nat.sub_sub_self hj] using h⟩
      map_add' := fun _ _ ↦ Subtype.ext (by
        simp only [Submodule.coe_add, map_add, Polynomial.coeff_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by
        simp only [SetLike.val_smul, _root_.map_smul, AddMonoidAlgebra.coeff_smul_apply,
          RingHom.id_apply]) }

private lemma symFil_eMid_apply_tmul
    {K E : FiniteLocallyFreeSheaf X} (i : K.obj ⟶ E.obj) (n j : ℕ) (hj : j ≤ n)
    {U : X.Opens} (hU : IsAffineOpen U)
    (eSplit : (sectionsFunctor U).obj E.obj ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj K.obj × Γ(X, U)))
    (heSplit_iU : eSplit.toLinearMap.comp ((sectionsFunctor U).map i).hom =
      LinearMap.inl Γ(X, U) ((sectionsFunctor U).obj K.obj) Γ(X, U))
    (a : ((sectionsFunctor U).obj K.obj).symmetricPower j)
    (b : ((sectionsFunctor U).obj E.obj).symmetricPower (n - j)) :
    ((symFilEMid n hU eSplit).hom ((sectionsFunctor U).map (symFilMap i n j hj)
        ((symFilEDom K E n j hU).hom (a ⊗ₜ[Γ(X, U)] b)))).1 =
      SymmetricAlgebra.map Γ(X, U)
          (LinearMap.inl Γ(X, U) ((sectionsFunctor U).obj K.obj) Γ(X, U)) a.1 *
        SymmetricAlgebra.map Γ(X, U) eSplit.toLinearMap b.1 := by
  have : (symObj K.obj j).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K j
  have : (symObj E.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (n - j)
  have : (symObj E.obj n).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E n
  let R : Type u := Γ(X, U)
  let MK : ModuleCat.{u} R := (sectionsFunctor U).obj K.obj
  let ME : ModuleCat.{u} R := (sectionsFunctor U).obj E.obj
  let iU : MK ⟶ ME := (sectionsFunctor U).map i
  have hdom : (symFilEDom K E n j hU).hom (a ⊗ₜ[R] b) =
      Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj K.obj j) (symObj E.obj (n - j))
        ((K.obj.symmetricPowerSectionsIso hU j).hom a ⊗ₜ[R]
          (E.obj.symmetricPowerSectionsIso hU (n - j)).hom b) := rfl
  rw [hdom]
  change (ModuleCat.symmetricPower.map eSplit.toModuleIso.hom n
      ((E.obj.symmetricPowerSectionsIso hU n).inv
        ((sectionsFunctor U).map (symFilMap i n j hj)
          (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj K.obj j) (symObj E.obj (n - j))
            ((K.obj.symmetricPowerSectionsIso hU j).hom a ⊗ₜ[R]
              (E.obj.symmetricPowerSectionsIso hU (n - j)).hom b))))).1 =
    SymmetricAlgebra.map R (LinearMap.inl R MK R) a.1 *
      SymmetricAlgebra.map R eSplit.toLinearMap b.1
  rw [symFilMap_sections_formula i n j hj hU a b]
  have hinv : (E.obj.symmetricPowerSectionsIso hU n).inv
      ((E.obj.symmetricPowerSectionsIso hU n).hom
        (eqToHom (congrArg ME.symmetricPower (Nat.add_sub_of_le hj))
          (ModuleCat.symmetricPower.mul ME j (n - j)
            (ModuleCat.symmetricPower.map iU j a ⊗ₜ[R] b)))) =
      eqToHom (congrArg ME.symmetricPower (Nat.add_sub_of_le hj))
        (ModuleCat.symmetricPower.mul ME j (n - j)
          (ModuleCat.symmetricPower.map iU j a ⊗ₜ[R] b)) :=
    ConcreteCategory.congr_hom (E.obj.symmetricPowerSectionsIso hU n).hom_inv_id _
  rw [hinv, ModuleCat.symmetricPower.coe_map_apply,
    ModuleCat.symmetricPower.coe_eqToHom_apply ME (Nat.add_sub_of_le hj),
    ModuleCat.symmetricPower.coe_mul_tmul, ModuleCat.symmetricPower.coe_map_apply, map_mul,
    ← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map]
  change SymmetricAlgebra.map R (eSplit.toLinearMap.comp iU.hom) a.1 *
      SymmetricAlgebra.map R eSplit.toLinearMap b.1 = _
  rw [heSplit_iU]

private lemma symFil_projCoeff_agree
    {K E L : FiniteLocallyFreeSheaf X} (i : K.obj ⟶ E.obj) (p : E.obj ⟶ L.obj)
    (n j : ℕ) (hj : j ≤ n) {U : X.Opens} (hU : IsAffineOpen U)
    (eL : (sectionsFunctor U).obj L.obj ≃ₗ[Γ(X, U)] Γ(X, U))
    (eSplit : (sectionsFunctor U).obj E.obj ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj K.obj × Γ(X, U)))
    (heSplit_iU : eSplit.toLinearMap.comp ((sectionsFunctor U).map i).hom =
      LinearMap.inl Γ(X, U) ((sectionsFunctor U).obj K.obj) Γ(X, U))
    (heSplit_pU : eL.toLinearMap.comp ((sectionsFunctor U).map p).hom =
      (LinearMap.snd Γ(X, U) ((sectionsFunctor U).obj K.obj) Γ(X, U)).comp
        eSplit.toLinearMap) :
    (symFilEDom K E n j hU).hom ≫ (sectionsFunctor U).map (symObj K.obj j ◁ symMap p (n - j)) ≫
        (symFilEDom K L n j hU).inv ≫ (symFilECodR n j eL).hom =
      (symFilEDom K E n j hU).hom ≫ (sectionsFunctor U).map (symFilMap i n j hj) ≫
        (symFilEMid n hU eSplit).hom ≫ symFilProjCoeff K n j hj U := by
  have : (symObj K.obj j).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K j
  have : (symObj E.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (n - j)
  have : (symObj L.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree L (n - j)
  have : (symObj E.obj n).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E n
  let R : Type u := Γ(X, U)
  let MK : ModuleCat.{u} R := (sectionsFunctor U).obj K.obj
  let ME : ModuleCat.{u} R := (sectionsFunctor U).obj E.obj
  let ML : ModuleCat.{u} R := (sectionsFunctor U).obj L.obj
  let pU : ME ⟶ ML := (sectionsFunctor U).map p
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ Subtype.ext ?_
  have hL1 : (sectionsFunctor U).map (symObj K.obj j ◁ symMap p (n - j))
        ((symFilEDom K E n j hU).hom (a ⊗ₜ[R] b)) =
      (symFilEDom K L n j hU).hom (a ⊗ₜ[R] ModuleCat.symmetricPower.map pU (n - j) b) := by
    have hμ := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural_right (sectionsFunctor U) (symObj K.obj j)
        (symMap p (n - j)))
      ((K.obj.symmetricPowerSectionsIso hU j).hom a ⊗ₜ[R]
        (E.obj.symmetricPowerSectionsIso hU (n - j)).hom b)
    have hμ' : (sectionsFunctor U).map (symObj K.obj j ◁ symMap p (n - j))
        ((symFilEDom K E n j hU).hom (a ⊗ₜ[R] b)) =
        Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj K.obj j) (symObj L.obj (n - j))
          ((K.obj.symmetricPowerSectionsIso hU j).hom a ⊗ₜ[R]
            (sectionsFunctor U).map (symMap p (n - j))
              ((E.obj.symmetricPowerSectionsIso hU (n - j)).hom b)) := hμ.symm
    have hnat := ConcreteCategory.congr_hom (sectionsIso_naturality p hU (n - j)) b
    have hnat' : (sectionsFunctor U).map (symMap p (n - j))
        ((E.obj.symmetricPowerSectionsIso hU (n - j)).hom b) =
        (L.obj.symmetricPowerSectionsIso hU (n - j)).hom
          (ModuleCat.symmetricPower.map pU (n - j) b) := hnat.symm
    rw [hμ', hnat']
    rfl
  have hR1 : ((symFilEMid n hU eSplit).hom ((sectionsFunctor U).map (symFilMap i n j hj)
      ((symFilEDom K E n j hU).hom (a ⊗ₜ[R] b)))).1 =
      SymmetricAlgebra.map R (LinearMap.inl R MK R) a.1 *
        SymmetricAlgebra.map R eSplit.toLinearMap b.1 :=
    symFil_eMid_apply_tmul i n j hj hU eSplit heSplit_iU a b
  have hLHS0 : ((symFilEDom K E n j hU).hom ≫
      (sectionsFunctor U).map (symObj K.obj j ◁ symMap p (n - j)) ≫
      (symFilEDom K L n j hU).inv ≫ (symFilECodR n j eL).hom) (a ⊗ₜ[R] b) =
      (symFilECodR n j eL).hom (a ⊗ₜ[R] ModuleCat.symmetricPower.map pU (n - j) b) := by
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, hL1]
    have hcod_inv : (symFilEDom K L n j hU).inv
        ((symFilEDom K L n j hU).hom (a ⊗ₜ[R] ModuleCat.symmetricPower.map pU (n - j) b)) =
        a ⊗ₜ[R] ModuleCat.symmetricPower.map pU (n - j) b :=
      ConcreteCategory.congr_hom (symFilEDom K L n j hU).hom_inv_id _
    rw [hcod_inv]
  have hRHS0 : (((symFilEDom K E n j hU).hom ≫ (sectionsFunctor U).map (symFilMap i n j hj) ≫
      (symFilEMid n hU eSplit).hom ≫ symFilProjCoeff K n j hj U) (a ⊗ₜ[R] b)).1 =
      a.1 *
        (symProdSelfEquiv R MK (SymmetricAlgebra.map R eSplit.toLinearMap b.1)).coeff (n - j) := by
    change (symProdSelfEquiv R MK
      ((symFilEMid n hU eSplit).hom ((sectionsFunctor U).map (symFilMap i n j hj)
        ((symFilEDom K E n j hU).hom (a ⊗ₜ[R] b)))).1).coeff (n - j) = _
    rw [hR1, map_mul, symProdSelfEquiv_map_inl, Polynomial.coeff_C_mul]
  rw [hLHS0, hRHS0]
  let bKR : SymmetricAlgebra R (MK × R) := SymmetricAlgebra.map R eSplit.toLinearMap b.1
  have hbKR : bKR ∈ homogeneousSubmodule R (MK × R) (n - j) :=
    map_mem_homogeneousSubmodule eSplit.toLinearMap b.2
  have h0 : (symProdSelfEquiv R MK bKR).coeff (n - j) ∈ homogeneousSubmodule R MK 0 := by
    have h := polyHomogSubmodule_coeff_mem R MK
      ((symProdSelf_mem_homogeneousSubmodule_iff R MK (n - j) bKR).mp hbKR) le_rfl
    simpa using h
  let c : R := homogeneousSubmoduleZeroEquiv R MK ⟨(symProdSelfEquiv R MK bKR).coeff (n - j), h0⟩
  have hLHS_c : symSelfLinearEquiv R (n - j)
      (ModuleCat.symmetricPower.map eL.toModuleIso.hom (n - j)
        (ModuleCat.symmetricPower.map pU (n - j) b)) = c := by
    rw [symSelfLinearEquiv_apply, ModuleCat.symmetricPower.coe_map_apply,
      ModuleCat.symmetricPower.coe_map_apply]
    change (symSelfAlgEquiv R
      (SymmetricAlgebra.map R eL.toLinearMap (SymmetricAlgebra.map R pU.hom b.1))).coeff (n - j) = c
    rw [← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, heSplit_pU,
      ← SymmetricAlgebra.map_comp_map, AlgHom.comp_apply]
    have hsnd := symProdSelf_map_snd_of_mem R MK hbKR
    change (symSelfAlgEquiv R (SymmetricAlgebra.map R (LinearMap.snd R MK R) bKR)).coeff (n - j) = c
    rw [hsnd, _root_.map_smul, map_pow, symSelfAlgEquiv_ι, one_smul,
      AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
  have hLHS_val : ((symFilECodR n j eL).hom
      (a ⊗ₜ[R] ModuleCat.symmetricPower.map pU (n - j) b)).1 = c • a.1 := by
    change ((ρ_ (MK.symmetricPower j)).hom (a ⊗ₜ[R]
      symSelfLinearEquiv R (n - j)
        (ModuleCat.symmetricPower.map eL.toModuleIso.hom (n - j)
          (ModuleCat.symmetricPower.map pU (n - j) b)))).1 = c • a.1
    rw [hLHS_c, ModuleCat.MonoidalCategory.rightUnitor_hom_apply, Submodule.coe_smul]
  rw [hLHS_val, Algebra.smul_def, mul_comm]
  congr 1
  exact algebraMap_homogeneousSubmoduleZeroEquiv_apply R MK ⟨_, h0⟩

private lemma symFil_coeff_high_eq_zero
    {K E : FiniteLocallyFreeSheaf X} (i : K.obj ⟶ E.obj) (n j : ℕ) (hj : j ≤ n)
    {U : X.Opens} (hU : IsAffineOpen U)
    (eSplit : (sectionsFunctor U).obj E.obj ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj K.obj × Γ(X, U)))
    (heSplit_iU : eSplit.toLinearMap.comp ((sectionsFunctor U).map i).hom =
      LinearMap.inl Γ(X, U) ((sectionsFunctor U).obj K.obj) Γ(X, U))
    (v : (((sectionsFunctor U).obj K.obj).symmetricPower j ⊗
      ((sectionsFunctor U).obj E.obj).symmetricPower (n - j) : ModuleCat Γ(X, U)))
    (t : ℕ) (ht : n - j < t) :
    (symProdSelfEquiv Γ(X, U) ((sectionsFunctor U).obj K.obj)
      ((symFilEMid n hU eSplit).hom ((sectionsFunctor U).map (symFilMap i n j hj)
        ((symFilEDom K E n j hU).hom v))).1).coeff t = 0 := by
  let R : Type u := Γ(X, U)
  let MK : ModuleCat.{u} R := (sectionsFunctor U).obj K.obj
  let ME : ModuleCat.{u} R := (sectionsFunctor U).obj E.obj
  let v' : TensorProduct R (MK.symmetricPower j) (ME.symmetricPower (n - j)) := v
  change (symProdSelfEquiv R MK ((symFilEMid n hU eSplit).hom
      ((sectionsFunctor U).map (symFilMap i n j hj)
        ((symFilEDom K E n j hU).hom v'))).1).coeff t = 0
  induction v' using TensorProduct.inductionOn with
  | tmul a b =>
    have hval := symFil_eMid_apply_tmul i n j hj hU eSplit heSplit_iU a b
    rw [hval, map_mul, symProdSelfEquiv_map_inl, Polynomial.coeff_C_mul]
    have hbKR := map_mem_homogeneousSubmodule eSplit.toLinearMap b.2
    have h0 := polyHomogSubmodule_coeff_eq_zero R MK
      ((symProdSelf_mem_homogeneousSubmodule_iff R MK (n - j) _).mp hbKR) ht
    rw [h0, mul_zero]
  | add v₁ v₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, Submodule.coe_add, map_add, Polynomial.coeff_add,
      ih₁, ih₂, add_zero]

private lemma symFil_surj_monomial
    {K E : FiniteLocallyFreeSheaf X} (i : K.obj ⟶ E.obj) (n k : ℕ) (hk : k ≤ n)
    {U : X.Opens} (hU : IsAffineOpen U)
    (eSplit : (sectionsFunctor U).obj E.obj ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj K.obj × Γ(X, U)))
    (heSplit_iU : eSplit.toLinearMap.comp ((sectionsFunctor U).map i).hom =
      LinearMap.inl Γ(X, U) ((sectionsFunctor U).obj K.obj) Γ(X, U))
    (t : ℕ) (ht : t ≤ n - k)
    (c : SymmetricAlgebra Γ(X, U) ((sectionsFunctor U).obj K.obj))
    (hc : c ∈ homogeneousSubmodule Γ(X, U) ((sectionsFunctor U).obj K.obj) (n - t)) :
    ∃ w : (sectionsFunctor U).obj (symObj K.obj k ⊗ symObj E.obj (n - k)),
      ((symFilEMid n hU eSplit).hom ((sectionsFunctor U).map (symFilMap i n k hk) w)).1 =
        (symProdSelfEquiv Γ(X, U) ((sectionsFunctor U).obj K.obj)).symm
          (Polynomial.C c * Polynomial.X ^ t) := by
  let R : Type u := Γ(X, U)
  let MK : ModuleCat.{u} R := (sectionsFunctor U).obj K.obj
  let ME : ModuleCat.{u} R := (sectionsFunctor U).obj E.obj
  have hdeg : k + (n - k - t) = n - t := by omega
  have hcoeff_mem : c ∈ homogeneousSubmodule R MK (k + (n - k - t)) := hdeg ▸ hc
  obtain ⟨u_t, hu_t⟩ := ModuleCat.symmetricPower.mul_surjective MK k (n - k - t)
    ⟨c, hcoeff_mem⟩
  suffices ∀ (v : TensorProduct R (MK.symmetricPower k) (MK.symmetricPower (n - k - t))),
      ∃ w : (sectionsFunctor U).obj (symObj K.obj k ⊗ symObj E.obj (n - k)),
        ((symFilEMid n hU eSplit).hom ((sectionsFunctor U).map (symFilMap i n k hk) w)).1 =
          SymmetricAlgebra.map R (LinearMap.inl R MK R)
            (ModuleCat.symmetricPower.mul MK k (n - k - t) v).1 *
            (SymmetricAlgebra.ι R (MK × R) (0, 1)) ^ t by
    obtain ⟨w, hw⟩ := this u_t
    refine ⟨w, ?_⟩
    rw [hw, hu_t, map_mul, map_pow, symProdSelfEquiv_symm_C, symProdSelfEquiv_symm_X]
  intro v
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁
    obtain ⟨w₂, hw₂⟩ := ih₂
    refine ⟨w₁ + w₂, ?_⟩
    rw [map_add, map_add, Submodule.coe_add, hw₁, hw₂, map_add, Submodule.coe_add, map_add,
      add_mul]
  | tmul a₁ b₁ =>
    let bKR : SymmetricAlgebra R (MK × R) :=
      SymmetricAlgebra.map R (LinearMap.inl R MK R) b₁.1 *
        (SymmetricAlgebra.ι R (MK × R) (0, 1)) ^ t
    have hbKR_mem : bKR ∈ homogeneousSubmodule R (MK × R) (n - k) := by
      have hd' : (n - k - t) + t = n - k := Nat.sub_add_cancel ht
      rw [← hd']
      exact SetLike.mul_mem_graded
        (map_mem_homogeneousSubmodule (LinearMap.inl R MK R) b₁.2)
        (by simpa using SetLike.pow_mem_graded t (ι_mem_homogeneousSubmodule R (MK × R) (0, 1)))
    let bE : ME.symmetricPower (n - k) :=
      ModuleCat.symmetricPower.map eSplit.symm.toModuleIso.hom (n - k) ⟨bKR, hbKR_mem⟩
    let w := (symFilEDom K E n k hU).hom (a₁ ⊗ₜ[R] bE)
    refine ⟨w, ?_⟩
    rw [symFil_eMid_apply_tmul i n k hk hU eSplit heSplit_iU a₁ bE]
    have hcomp_b : SymmetricAlgebra.map R eSplit.toLinearMap bE.1 = bKR := by
      rw [ModuleCat.symmetricPower.coe_map_apply]
      exact symmetricAlgebra_map_equiv_symm eSplit bKR
    rw [hcomp_b]
    dsimp only [bKR]
    have hmul : (ModuleCat.symmetricPower.mul MK k (n - k - t) (a₁ ⊗ₜ[R] b₁)).1 = a₁.1 * b₁.1 :=
      ModuleCat.symmetricPower.coe_mul_tmul MK a₁ b₁
    let fInl : SymmetricAlgebra R MK →+* SymmetricAlgebra R (MK × R) :=
      (SymmetricAlgebra.map R (LinearMap.inl R MK R)).toRingHom
    have hmap : fInl (ModuleCat.symmetricPower.mul MK k (n - k - t) (a₁ ⊗ₜ[R] b₁)).1 =
        fInl a₁.1 * fInl b₁.1 :=
      (congrArg fInl hmul).trans (RingHom.map_mul fInl a₁.1 b₁.1)
    exact (_root_.mul_assoc (fInl a₁.1) (fInl b₁.1) _).symm.trans
      (congrArg (· * (SymmetricAlgebra.ι R (MK × R) (0, 1)) ^ t) hmap.symm)

private lemma symFil_surj_of_coeff_zero
    {K E : FiniteLocallyFreeSheaf X} (i : K.obj ⟶ E.obj) (n k : ℕ) (hk : k ≤ n)
    {U : X.Opens} (hU : IsAffineOpen U)
    (eSplit : (sectionsFunctor U).obj E.obj ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj K.obj × Γ(X, U)))
    (heSplit_iU : eSplit.toLinearMap.comp ((sectionsFunctor U).map i).hom =
      LinearMap.inl Γ(X, U) ((sectionsFunctor U).obj K.obj) Γ(X, U))
    (z : (ModuleCat.of Γ(X, U)
      (((sectionsFunctor U).obj K.obj) × Γ(X, U))).symmetricPower n)
    (hz : ∀ t, n - k < t →
      (symProdSelfEquiv Γ(X, U) ((sectionsFunctor U).obj K.obj) z.1).coeff t = 0) :
    ∃ w : (sectionsFunctor U).obj (Limits.image (symFilMap i n k hk)),
      (symFilEMid n hU eSplit).hom
        ((sectionsFunctor U).map (Limits.image.ι (symFilMap i n k hk)) w) = z := by
  let R : Type u := Γ(X, U)
  let MK : ModuleCat.{u} R := (sectionsFunctor U).obj K.obj
  let P := symProdSelfEquiv R MK z.1
  have hP := (symProdSelf_mem_homogeneousSubmodule_iff R MK n z.1).mp z.2
  have hPsum : P = ∑ t ∈ Finset.range (n - k + 1), Polynomial.C (P.coeff t) * Polynomial.X ^ t :=
    poly_eq_sum_range_of_coeff_zero (n - k) P hz
  choose w_t hw_t using fun t : {t // t ∈ Finset.range (n - k + 1)} ↦
    symFil_surj_monomial i n k hk hU eSplit heSplit_iU t.1
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp t.2)) (P.coeff t.1)
      (polyHomogSubmodule_coeff_mem R MK hP (by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp t.2)
        omega))
  let wSum := ∑ t : {t // t ∈ Finset.range (n - k + 1)},
    (sectionsFunctor U).map (Limits.factorThruImage (symFilMap i n k hk)) (w_t t)
  refine ⟨wSum, Subtype.ext ?_⟩
  let φ : (sectionsFunctor U).obj (Limits.image (symFilMap i n k hk)) →ₗ[R]
      SymmetricAlgebra R (MK × R) :=
    (Submodule.subtype _).comp ((symFilEMid n hU eSplit).hom.hom.comp
      ((sectionsFunctor U).map (Limits.image.ι (symFilMap i n k hk))).hom)
  change φ wSum = z.1
  rw [map_sum]
  have hterm : ∀ t : {t // t ∈ Finset.range (n - k + 1)},
      φ ((sectionsFunctor U).map (Limits.factorThruImage (symFilMap i n k hk)) (w_t t)) =
      (symProdSelfEquiv R MK).symm (Polynomial.C (P.coeff t.1) * Polynomial.X ^ t.1) := fun t ↦ by
    have hfac : (sectionsFunctor U).map (Limits.image.ι (symFilMap i n k hk))
        ((sectionsFunctor U).map (Limits.factorThruImage (symFilMap i n k hk)) (w_t t)) =
        (sectionsFunctor U).map (symFilMap i n k hk) (w_t t) := by
      rw [← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp, Limits.image.fac]
    change ((symFilEMid n hU eSplit).hom
      ((sectionsFunctor U).map (Limits.image.ι (symFilMap i n k hk))
        ((sectionsFunctor U).map (Limits.factorThruImage (symFilMap i n k hk)) (w_t t)))).1 = _
    rw [hfac, hw_t t]
  simp_rw [hterm]
  rw [Finset.sum_coe_sort (Finset.range (n - k + 1))
      (fun t ↦ (symProdSelfEquiv R MK).symm (Polynomial.C (P.coeff t) * Polynomial.X ^ t)),
    ← map_sum, ← hPsum]
  exact (symProdSelfEquiv R MK).symm_apply_apply z.1

private lemma symFil_quot_desc_exists
    {K E L : FiniteLocallyFreeSheaf X} (hL : ∀ x : X, L.rank x = 1)
    {i : K.obj ⟶ E.obj} {p : E.obj ⟶ L.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (n j : ℕ) (hj : j ≤ n) :
    ∃ q : Limits.image (symFilMap i n j hj) ⟶ symObj K.obj j ⊗ symObj L.obj (n - j),
      Limits.factorThruImage (symFilMap i n j hj) ≫ q =
        (symObj K.obj j ◁ symMap p (n - j)) := by
  let mj := symFilMap i n j hj
  have : (symObj K.obj j).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K j
  have : (symObj E.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (n - j)
  have : (symObj L.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree L (n - j)
  have : (symObj E.obj n).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E n
  have : (kernel mj).IsQuasicoherent := Scheme.Modules.isQuasicoherent_kernel mj
  have hker0 : kernel.ι mj ≫ (symObj K.obj j ◁ symMap p (n - j)) = 0 := by
    refine zero_of_forall_sectionsFunctor _ fun x ↦ ?_
    obtain ⟨U, hxU, hU, ⟨eL⟩⟩ := exists_affineOpen_trivial_of_rank_one L hL x
    refine ⟨U, hxU, hU, ?_⟩
    obtain ⟨_, eSplit, _, heSplit_iU, heSplit_pU⟩ := symFil_affine_split_exists hS hU eL
    have hfactor := symFil_projCoeff_agree i p n j hj hU eL eSplit heSplit_iU heSplit_pU
    have hfactor' : (sectionsFunctor U).map (symObj K.obj j ◁ symMap p (n - j)) =
        (sectionsFunctor U).map mj ≫ (symFilEMid n hU eSplit).hom ≫
          symFilProjCoeff K n j hj U ≫ (symFilECodR n j eL).inv ≫ (symFilEDom K L n j hU).hom := by
      have h1 := (cancel_epi (symFilEDom K E n j hU).hom).mp hfactor
      rw [← cancel_mono (symFilEDom K L n j hU).inv, ← cancel_mono (symFilECodR n j eL).hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
      exact h1
    rw [CategoryTheory.Functor.map_comp, hfactor', ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, kernel.condition, CategoryTheory.Functor.map_zero,
      zero_comp]
  have hSK := shortExact_kernel_factorThruImage mj
  refine ⟨hSK.gIsCokernel.desc (CokernelCofork.ofπ (symObj K.obj j ◁ symMap p (n - j)) hker0), ?_⟩
  exact hSK.gIsCokernel.fac (CokernelCofork.ofπ _ hker0) WalkingParallelPair.one

private lemma symFil_step_shortExact_on_affine
    {K E L : FiniteLocallyFreeSheaf X}
    {i : K.obj ⟶ E.obj} {p : E.obj ⟶ L.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (n j : ℕ) (hj : j + 1 ≤ n)
    (ι : Limits.image (symFilMap i n (j + 1) hj) ⟶
      Limits.image (symFilMap i n j (Nat.le_of_succ_le hj)))
    (hι : ι ≫ Limits.image.ι (symFilMap i n j (Nat.le_of_succ_le hj)) =
      Limits.image.ι (symFilMap i n (j + 1) hj))
    (q : Limits.image (symFilMap i n j (Nat.le_of_succ_le hj)) ⟶
      symObj K.obj j ⊗ symObj L.obj (n - j))
    (hq : Limits.factorThruImage (symFilMap i n j (Nat.le_of_succ_le hj)) ≫ q =
      (symObj K.obj j ◁ symMap p (n - j)))
    (hιq : ι ≫ q = 0)
    {U : X.Opens} (hU : IsAffineOpen U)
    (eL : (sectionsFunctor U).obj L.obj ≃ₗ[Γ(X, U)] Γ(X, U)) :
    ((ShortComplex.mk ι q hιq).map (sectionsFunctor U)).ShortExact := by
  let mj := symFilMap i n j (Nat.le_of_succ_le hj)
  let mj1 := symFilMap i n (j + 1) hj
  have : (symObj K.obj j).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K j
  have : (symObj K.obj (j + 1)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K (j + 1)
  have : (symObj E.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (n - j)
  have : (symObj E.obj (n - (j + 1))).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (n - (j + 1))
  have : (symObj L.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree L (n - j)
  have : (symObj E.obj n).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E n
  have : (Limits.image mj).IsQuasicoherent := Scheme.Modules.isQuasicoherent_image mj
  have : (Limits.image mj1).IsQuasicoherent := Scheme.Modules.isQuasicoherent_image mj1
  let R : Type u := Γ(X, U)
  let MK : ModuleCat.{u} R := (sectionsFunctor U).obj K.obj
  let ME : ModuleCat.{u} R := (sectionsFunctor U).obj E.obj
  let ML : ModuleCat.{u} R := (sectionsFunctor U).obj L.obj
  let pU : ME ⟶ ML := (sectionsFunctor U).map p
  obtain ⟨sLin, eSplit, hsLin, heSplit_iU, heSplit_pU⟩ := symFil_affine_split_exists hS hU eL
  have hSIj := shortExact_sectionsFunctor_of_shortExact hU (shortExact_image_cokernel mj)
  have hSIj1 := shortExact_sectionsFunctor_of_shortExact hU (shortExact_image_cokernel mj1)
  have hSKj := shortExact_sectionsFunctor_of_shortExact hU (shortExact_kernel_factorThruImage mj)
  have hmono_ι : Mono ((sectionsFunctor U).map ι) := by
    have h1 : (sectionsFunctor U).map ι ≫ (sectionsFunctor U).map (Limits.image.ι mj) =
        (sectionsFunctor U).map (Limits.image.ι mj1) := by
      rw [← CategoryTheory.Functor.map_comp, hι]
    have : Mono ((sectionsFunctor U).map (Limits.image.ι mj1)) := hSIj1.mono_f
    exact mono_of_mono_fac h1
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U)
      (symObj K.obj j) (symObj E.obj (n - j))) :=
    isIso_sectionsFunctor_μ hU (symObj K.obj j) (symObj E.obj (n - j))
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U)
      (symObj K.obj j) (symObj L.obj (n - j))) :=
    isIso_sectionsFunctor_μ hU (symObj K.obj j) (symObj L.obj (n - j))
  have hepi_q : Epi ((sectionsFunctor U).map q) := by
    have hfac : (sectionsFunctor U).map (Limits.factorThruImage mj) ≫
        (sectionsFunctor U).map q =
        (sectionsFunctor U).map (symObj K.obj j ◁ symMap p (n - j)) := by
      rw [← CategoryTheory.Functor.map_comp, hq]
    have hpU_surj : Function.Surjective (ModuleCat.symmetricPower.map pU (n - j)) := by
      intro l
      refine ⟨ModuleCat.symmetricPower.map (ModuleCat.ofHom sLin) (n - j) l, Subtype.ext ?_⟩
      rw [ModuleCat.symmetricPower.coe_map_apply, ModuleCat.symmetricPower.coe_map_apply,
        ← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map]
      have hps : pU.hom.comp sLin = LinearMap.id := LinearMap.ext hsLin
      change SymmetricAlgebra.map R (pU.hom.comp sLin) l.1 = l.1
      rw [hps, SymmetricAlgebra.map_id, AlgHom.id_apply]
    have hepi_pU : Epi (ModuleCat.symmetricPower.map pU (n - j)) :=
      (ModuleCat.epi_iff_surjective _).mpr hpU_surj
    have hepi_symP : Epi ((sectionsFunctor U).map (symMap p (n - j))) := by
      have hnat := sectionsIso_naturality p hU (n - j)
      have : Epi ((E.obj.symmetricPowerSectionsIso hU (n - j)).hom ≫
          (sectionsFunctor U).map (symMap p (n - j))) := by
        rw [← hnat]
        exact @epi_comp _ _ _ _ _ _ hepi_pU _
          (IsIso.epi_of_iso (L.obj.symmetricPowerSectionsIso hU (n - j)).hom)
      exact epi_of_epi (E.obj.symmetricPowerSectionsIso hU (n - j)).hom _
    have hepi_rhs : Epi ((sectionsFunctor U).map (symObj K.obj j ◁ symMap p (n - j))) := by
      have hμ := Functor.LaxMonoidal.μ_natural_right (sectionsFunctor U) (symObj K.obj j)
        (symMap p (n - j))
      have : Epi ((sectionsFunctor U).obj (symObj K.obj j) ◁
          (sectionsFunctor U).map (symMap p (n - j))) := by
        rw [ModuleCat.epi_iff_surjective]
        have hp_surj := (ModuleCat.epi_iff_surjective _).mp hepi_symP
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul x y =>
          obtain ⟨y', rfl⟩ := hp_surj y
          exact ⟨x ⊗ₜ[R] y', rfl⟩
        | add z₁ z₂ ih₁ ih₂ =>
          obtain ⟨w₁, rfl⟩ := ih₁
          obtain ⟨w₂, rfl⟩ := ih₂
          exact ⟨w₁ + w₂, map_add _ w₁ w₂⟩
      have : Epi (Functor.LaxMonoidal.μ (sectionsFunctor U)
            (symObj K.obj j) (symObj E.obj (n - j)) ≫
          (sectionsFunctor U).map (symObj K.obj j ◁ symMap p (n - j))) := by
        rw [← hμ]
        infer_instance
      exact epi_of_epi
        (Functor.LaxMonoidal.μ (sectionsFunctor U) (symObj K.obj j) (symObj E.obj (n - j))) _
    rw [← hfac] at hepi_rhs
    exact epi_of_epi ((sectionsFunctor U).map (Limits.factorThruImage mj)) _
  refine ShortComplex.ShortExact.mk' ?_ hmono_ι hepi_q
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  have hsurj_fac : Function.Surjective ((sectionsFunctor U).map (Limits.factorThruImage mj)) :=
    (ModuleCat.epi_iff_surjective _).mp hSKj.epi_g
  obtain ⟨w0, rfl⟩ := hsurj_fac y
  let z := (symFilEMid n hU eSplit).hom ((sectionsFunctor U).map mj w0)
  let v0 := (symFilEDom K E n j hU).inv w0
  have hw0 : w0 = (symFilEDom K E n j hU).hom v0 :=
    (ConcreteCategory.congr_hom (symFilEDom K E n j hU).inv_hom_id w0).symm
  have hz_coeff : ∀ t, n - (j + 1) < t → (symProdSelfEquiv R MK z.1).coeff t = 0 := by
    intro t ht
    by_cases ht' : t = n - j
    · subst ht'
      have hagree := symFil_projCoeff_agree i p n j (Nat.le_of_succ_le hj) hU eL eSplit
        heSplit_iU heSplit_pU
      have hap := ConcreteCategory.congr_hom hagree v0
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
        ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ← hw0] at hap
      have hq0 : (sectionsFunctor U).map (symObj K.obj j ◁ symMap p (n - j)) w0 = 0 := by
        rw [← hq, CategoryTheory.Functor.map_comp, ModuleCat.comp_apply]
        exact hy
      rw [hq0, map_zero, map_zero] at hap
      exact congrArg Subtype.val hap.symm
    · rw [show z = (symFilEMid n hU eSplit).hom
        ((sectionsFunctor U).map mj ((symFilEDom K E n j hU).hom v0)) by rw [← hw0]]
      exact symFil_coeff_high_eq_zero i n j (Nat.le_of_succ_le hj) hU eSplit heSplit_iU v0 t
        (by omega)
  obtain ⟨w1, hw1⟩ := symFil_surj_of_coeff_zero i n (j + 1) hj hU eSplit heSplit_iU z hz_coeff
  refine ⟨w1, ?_⟩
  have hmono_img : Function.Injective ((sectionsFunctor U).map (Limits.image.ι mj)) :=
    (ModuleCat.mono_iff_injective _).mp hSIj.mono_f
  apply hmono_img
  have h1 : (sectionsFunctor U).map (Limits.image.ι mj) ((sectionsFunctor U).map ι w1) =
      (sectionsFunctor U).map (Limits.image.ι mj1) w1 := by
    rw [← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp, hι]
  have h2 : (sectionsFunctor U).map (Limits.image.ι mj)
      ((sectionsFunctor U).map (Limits.factorThruImage mj) w0) =
      (sectionsFunctor U).map mj w0 := by
    rw [← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp, Limits.image.fac]
  dsimp only [ShortComplex.map_f]
  rw [h1, h2]
  apply (ModuleCat.mono_iff_injective (symFilEMid n hU eSplit).hom).mp inferInstance
  exact hw1

private lemma symFil_step_shortExact
    {K E L : FiniteLocallyFreeSheaf X} (hL : ∀ x : X, L.rank x = 1)
    {i : K.obj ⟶ E.obj} {p : E.obj ⟶ L.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (n j : ℕ) (hj : j + 1 ≤ n) :
    ∃ (ι : Limits.image (symFilMap i n (j + 1) hj) ⟶
          Limits.image (symFilMap i n j (Nat.le_of_succ_le hj)))
      (q : Limits.image (symFilMap i n j (Nat.le_of_succ_le hj)) ⟶
          symObj K.obj j ⊗ symObj L.obj (n - j))
      (hιq : ι ≫ q = 0),
      (ShortComplex.mk ι q hιq).ShortExact := by
  let mj := symFilMap i n j (Nat.le_of_succ_le hj)
  let mj1 := symFilMap i n (j + 1) hj
  obtain ⟨ι, hι⟩ := symFil_step_exists_incl i n j hj
  obtain ⟨q, hq⟩ := symFil_quot_desc_exists hL hS n j (Nat.le_of_succ_le hj)
  have hιq : ι ≫ q = 0 := by
    have : Epi (symMul K.obj j 1) := epi_symMul K.obj j 1
    have : Epi (symMul K.obj j 1 ▷ symObj E.obj (n - (j + 1))) :=
      epi_whiskerRight_modules (symMul K.obj j 1)
    apply (cancel_epi (Limits.factorThruImage mj1)).mp
    apply (cancel_epi (symMul K.obj j 1 ▷ symObj E.obj (n - (j + 1)))).mp
    rw [comp_zero, comp_zero]
    let ψ := (α_ (symObj K.obj j) (symObj K.obj 1) (symObj E.obj (n - (j + 1)))).hom ≫
      (symObj K.obj j ◁ ((symMap i 1 ▷ symObj E.obj (n - (j + 1))) ≫
        symMul E.obj 1 (n - (j + 1)) ≫
        eqToHom (congrArg (symObj E.obj) (by omega : 1 + (n - (j + 1)) = n - j))))
    have hfac_ι : (symMul K.obj j 1 ▷ symObj E.obj (n - (j + 1))) ≫
        Limits.factorThruImage mj1 ≫ ι = ψ ≫ Limits.factorThruImage mj := by
      apply (cancel_mono (Limits.image.ι mj)).mp
      rw [Category.assoc, Category.assoc, hι, Category.assoc, Limits.image.fac, Limits.image.fac]
      exact symFilMap_step_factor i n j hj
    rw [← Category.assoc (Limits.factorThruImage mj1), ← Category.assoc, hfac_ι, Category.assoc, hq]
    dsimp only [ψ]
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    have hkill : ((symMap i 1 ▷ symObj E.obj (n - (j + 1))) ≫
        symMul E.obj 1 (n - (j + 1)) ≫
        eqToHom (congrArg (symObj E.obj) (by omega : 1 + (n - (j + 1)) = n - j))) ≫
        symMap p (n - j) = 0 := by
      have heq : 1 + (n - (j + 1)) = n - j := by omega
      have hnat_eq : ∀ (a : ℕ) (ha : 1 + (n - (j + 1)) = a),
          eqToHom (congrArg (symObj E.obj) ha) ≫ symMap p a =
            symMap p (1 + (n - (j + 1))) ≫ eqToHom (congrArg (symObj L.obj) ha) := by
        rintro _ rfl
        simp
      have hnat_mul := symMul_naturality p 1 (n - (j + 1))
      rw [Category.assoc, Category.assoc, hnat_eq (n - j) heq, ← Category.assoc (symMul E.obj _ _),
        ← hnat_mul, Category.assoc, ← Category.assoc (symMap i 1 ▷ _),
        ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom]
      have hip1 : symMap i 1 ≫ symMap p 1 = 0 := by
        have hcomp : symMap i 1 ≫ symMap p 1 = symMap (i ≫ p) 1 :=
          ((_root_.SheafOfModules.symmetricPower X.sheaf 1).map_comp i p).symm
        rw [hcomp, hip]
        apply (cancel_mono
          (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).app L.obj).hom)).mp
        exact (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.naturality
          (0 : K.obj ⟶ L.obj)).trans Limits.comp_zero).trans
          (Limits.zero_comp (f :=
            ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).app L.obj).hom)).symm
      rw [hip1]
      have : MonoidalPreadditive X.Modules := TauCeti.monoidalPreadditive_of_isLeftAdjoint X.Modules
      rw [MonoidalCategory.tensorHom_def', MonoidalPreadditive.zero_whiskerRight, comp_zero,
        zero_comp]
    rw [hkill]
    have : MonoidalPreadditive X.Modules := TauCeti.monoidalPreadditive_of_isLeftAdjoint X.Modules
    rw [MonoidalPreadditive.whiskerLeft_zero, comp_zero]
  have : (symObj K.obj j).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K j
  have : (symObj K.obj (j + 1)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K (j + 1)
  have : (symObj E.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (n - j)
  have : (symObj E.obj (n - (j + 1))).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (n - (j + 1))
  have : (symObj L.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree L (n - j)
  have : (symObj E.obj n).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E n
  have : (Limits.image mj).IsQuasicoherent := Scheme.Modules.isQuasicoherent_image mj
  have : (Limits.image mj1).IsQuasicoherent := Scheme.Modules.isQuasicoherent_image mj1
  refine ⟨ι, q, hιq, shortExact_of_forall_sectionsFunctor fun x ↦ ?_⟩
  obtain ⟨U, hxU, hU, ⟨eL⟩⟩ := exists_affineOpen_trivial_of_rank_one L hL x
  exact ⟨U, hxU, hU, symFil_step_shortExact_on_affine hS n j hj ι hι q hq hιq hU eL⟩

private def symFil_zero_iso {K E : FiniteLocallyFreeSheaf X} (i : K.obj ⟶ E.obj) (n : ℕ) :
    Limits.image (symFilMap i n 0 (Nat.zero_le n)) ≅ symObj E.obj n := by
  have hepi : Epi (symFilMap i n 0 (Nat.zero_le n)) := by
    dsimp only [symFilMap]
    have h0 : IsIso (symMap i 0) := by
      let zeroK : symObj K.obj 0 ≅ 𝟙_ X.Modules :=
        (_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app K.obj
      let zeroE : symObj E.obj 0 ≅ 𝟙_ X.Modules :=
        (_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app E.obj
      have hnat : symMap i 0 ≫ zeroE.hom = zeroK.hom := by
        have h := ((_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).hom.naturality i)
        exact h.trans (Category.comp_id _)
      have : IsIso (symMap i 0 ≫ zeroE.hom) := by
        rw [hnat]
        infer_instance
      exact IsIso.of_isIso_comp_right (symMap i 0) zeroE.hom
    have : Epi (symMap i 0 ▷ symObj E.obj (n - 0)) := epi_whiskerRight_modules (symMap i 0)
    have : Epi (symMul E.obj 0 (n - 0)) := epi_symMul E.obj 0 (n - 0)
    exact epi_comp _ _
  have : Epi (Limits.image.ι (symFilMap i n 0 (Nat.zero_le n))) := by
    rw [← Limits.image.fac (symFilMap i n 0 (Nat.zero_le n))] at hepi
    exact epi_of_epi (Limits.factorThruImage _) _
  have : IsIso (Limits.image.ι (symFilMap i n 0 (Nat.zero_le n))) :=
    isIso_of_mono_of_epi _
  exact asIso (Limits.image.ι (symFilMap i n 0 (Nat.zero_le n)))

private def symFil_top_iso
    {K E L : FiniteLocallyFreeSheaf X} (hL : ∀ x : X, L.rank x = 1)
    {i : K.obj ⟶ E.obj} {p : E.obj ⟶ L.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (n : ℕ) :
    Limits.image (symFilMap i n n le_rfl) ≅ symObj K.obj n := by
  have : (symObj K.obj n).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K n
  have : (symObj E.obj n).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E n
  have hmono_in : Mono (symMap i n) := by
    refine mono_of_forall_sectionsFunctor _ fun x ↦ ?_
    obtain ⟨U, hxU, hU, ⟨eL⟩⟩ := exists_affineOpen_trivial_of_rank_one L hL x
    refine ⟨U, hxU, hU, ?_⟩
    obtain ⟨_, eSplit, _, heSplit_iU, _⟩ := symFil_affine_split_exists hS hU eL
    have hleft : ModuleCat.symmetricPower.map ((sectionsFunctor U).map i) n ≫
        ModuleCat.symmetricPower.map
          (ModuleCat.ofHom ((LinearMap.fst Γ(X, U) _ _).comp eSplit.toLinearMap)) n = 𝟙 _ := by
      ext a
      rw [ModuleCat.comp_apply, ModuleCat.id_apply, ModuleCat.symmetricPower.coe_map_apply,
        ModuleCat.symmetricPower.coe_map_apply, ← AlgHom.comp_apply,
        SymmetricAlgebra.map_comp_map]
      change SymmetricAlgebra.map Γ(X, U)
          (((LinearMap.fst Γ(X, U) _ _).comp eSplit.toLinearMap).comp
            ((sectionsFunctor U).map i).hom) a.1 = a.1
      rw [LinearMap.comp_assoc, heSplit_iU, LinearMap.fst_comp_inl,
        SymmetricAlgebra.map_id, AlgHom.id_apply]
    have hmono_iU : Mono (ModuleCat.symmetricPower.map ((sectionsFunctor U).map i) n) :=
      mono_of_mono_fac hleft
    have hnat := sectionsIso_naturality i hU n
    have : Mono ((K.obj.symmetricPowerSectionsIso hU n).hom ≫
        (sectionsFunctor U).map (symMap i n)) := by
      rw [← hnat]
      exact @mono_comp _ _ _ _ _ _ hmono_iU _
        (IsIso.mono_of_iso (E.obj.symmetricPowerSectionsIso hU n).hom)
    have hfac : (sectionsFunctor U).map (symMap i n) =
        (K.obj.symmetricPowerSectionsIso hU n).inv ≫
          ((K.obj.symmetricPowerSectionsIso hU n).hom ≫ (sectionsFunctor U).map (symMap i n)) := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hfac]
    exact mono_comp _ _
  let zeroE : symObj E.obj 0 ≅ 𝟙_ X.Modules :=
    (_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app E.obj
  let e0 : symObj K.obj n ≅ symObj K.obj n ⊗ symObj E.obj (n - n) :=
    (ρ_ (symObj K.obj n)).symm ≪≫
      (Iso.refl _ ⊗ᵢ
        (zeroE.symm ≪≫ eqToIso (congrArg (symObj E.obj) (Nat.sub_self n).symm)))
  have hcomp : e0.hom ≫ symFilMap i n n le_rfl = symMap i n := by
    have hmul_one : (symObj E.obj n ◁ zeroE.inv) ≫ symMul E.obj n 0 ≫
        eqToHom (congrArg (symObj E.obj) (Nat.add_zero n)) = (ρ_ (symObj E.obj n)).hom :=
      _root_.SheafOfModules.symmetricPowerMul_mul_one (R := X.sheaf) E.obj n
    have hstep : ∀ (a : ℕ) (ha : a = 0) (ha' : n + a = n),
        ((ρ_ (symObj K.obj n)).inv ≫
          (𝟙 (symObj K.obj n) ⊗ₘ (zeroE.inv ≫ eqToHom (congrArg (symObj E.obj) ha.symm)))) ≫
          (symMap i n ▷ symObj E.obj a) ≫ symMul E.obj n a ≫
          eqToHom (congrArg (symObj E.obj) ha') = symMap i n := by
      rintro _ rfl ha'
      simp only [eqToHom_refl, Category.comp_id, ← MonoidalCategory.tensorHom_id, Category.assoc]
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
      have hsplit : (symMap i n ⊗ₘ zeroE.inv) =
          (symMap i n ▷ 𝟙_ X.Modules) ≫ (symObj E.obj n ◁ zeroE.inv) := by
        rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
          tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
      rw [hsplit, Category.assoc]
      have hmul_one' : (symObj E.obj n ◁ zeroE.inv) ≫ symMul E.obj n 0 =
          (ρ_ (symObj E.obj n)).hom := by
        simpa using hmul_one
      rw [hmul_one', ← MonoidalCategory.rightUnitor_inv_naturality_assoc, Iso.inv_hom_id,
        Category.comp_id]
    exact hstep (n - n) (Nat.sub_self n) (Nat.add_sub_of_le le_rfl)
  have hmono_mn : Mono (symFilMap i n n le_rfl) := by
    have : Mono (e0.hom ≫ symFilMap i n n le_rfl) := by
      rw [hcomp]
      exact hmono_in
    have hfac : symFilMap i n n le_rfl = e0.inv ≫ (e0.hom ≫ symFilMap i n n le_rfl) := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hfac]
    exact mono_comp _ _
  have hmono_fac : Mono (Limits.factorThruImage (symFilMap i n n le_rfl)) := by
    rw [← Limits.image.fac (symFilMap i n n le_rfl)] at hmono_mn
    exact mono_of_mono (Limits.factorThruImage _) (Limits.image.ι _)
  have : IsIso (Limits.factorThruImage (symFilMap i n n le_rfl)) :=
    isIso_of_mono_of_epi _
  exact (asIso (Limits.factorThruImage (symFilMap i n n le_rfl))).symm ≪≫ e0.symm

private lemma symFil_step_shortExact_tensorRight
    {K E L : FiniteLocallyFreeSheaf X} {i : K.obj ⟶ E.obj}
    {n j : ℕ} {hj1 : j + 1 ≤ n}
    {ι : Limits.image (symFilMap i n (j + 1) hj1) ⟶
      Limits.image (symFilMap i n j (Nat.le_of_succ_le hj1))}
    {q : Limits.image (symFilMap i n j (Nat.le_of_succ_le hj1)) ⟶
      symObj K.obj j ⊗ symObj L.obj (n - j)}
    {hιq : ι ≫ q = 0}
    (hSE : (ShortComplex.mk ι q hιq).ShortExact) (T : X.Modules) [T.IsQuasicoherent] :
    ∃ (S : ShortComplex X.Modules), S.ShortExact ∧
      S.X₁ = Limits.image (symFilMap i n (j + 1) hj1) ⊗ T ∧
      S.X₂ = Limits.image (symFilMap i n j (Nat.le_of_succ_le hj1)) ⊗ T ∧
      S.X₃ = (symObj K.obj j ⊗ symObj L.obj (n - j)) ⊗ T := by
  have : (symObj K.obj j).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K j
  have : (symObj E.obj (n - j)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (n - j)
  have : (symObj K.obj (j + 1)).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree K (j + 1)
  have : (symObj E.obj (n - (j + 1))).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (n - (j + 1))
  have : (symObj E.obj n).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E n
  have : (Limits.image (symFilMap i n (j + 1) hj1)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_image _
  have : (Limits.image (symFilMap i n j (Nat.le_of_succ_le hj1))).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_image _
  let C : FiniteLocallyFreeSheaf X :=
    ((FiniteLocallyFreeSheaf.symmetricPower X j).obj K) ⊗
      ((FiniteLocallyFreeSheaf.symmetricPower X (n - j)).obj L)
  have hC_obj : C.obj = symObj K.obj j ⊗ symObj L.obj (n - j) := by
    change ((FiniteLocallyFreeSheaf.symmetricPower X j).obj K).obj ⊗
      ((FiniteLocallyFreeSheaf.symmetricPower X (n - j)).obj L).obj = _
    rw [FiniteLocallyFreeSheaf.symmetricPower_obj_obj,
      FiniteLocallyFreeSheaf.symmetricPower_obj_obj]
  let S₀ : ShortComplex X.Modules := ShortComplex.mk ι q hιq
  let S₁ : ShortComplex X.Modules :=
    ShortComplex.mk ι (q ≫ eqToHom hC_obj.symm) (by rw [← Category.assoc, hιq, zero_comp])
  let e₀₁ : S₀ ≅ S₁ :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso hC_obj.symm) (by simp [S₀, S₁])
      (by simp [S₀, S₁])
  have hSE' : S₁.ShortExact := ShortComplex.shortExact_of_iso e₀₁ hSE
  have hSET' : (S₁.map (MonoidalCategory.tensorRight T)).ShortExact :=
    shortExact_tensorRight_of_finiteLocallyFree (T := T) C hSE'
  have hSET₀ : (S₀.map (MonoidalCategory.tensorRight T)).ShortExact :=
    ShortComplex.shortExact_of_iso ((MonoidalCategory.tensorRight T).mapShortComplex.mapIso
      e₀₁.symm) hSET'
  exact ⟨S₀.map (MonoidalCategory.tensorRight T), hSET₀, rfl, rfl, rfl⟩

private def symFilImageCongr {K E : FiniteLocallyFreeSheaf X} (i : K.obj ⟶ E.obj)
    (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hab : a = b) :
    Limits.image (symFilMap i n a ha) ≅ Limits.image (symFilMap i n b hb) := by
  subst hab
  exact Iso.refl _

/-! ### Finite Cohomology and Euler Characteristic Recurrences -/

section EulerChar

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

private lemma symFil_desc_step
    {K E L : FiniteLocallyFreeSheaf X} (hL : ∀ x : X, L.rank x = 1)
    {i : K.obj ⟶ E.obj} {p : E.obj ⟶ L.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (T : X.Modules) [T.IsQuasicoherent] (n j : ℕ) (hj1 : j + 1 ≤ n)
    (hfin_left : HasFiniteCohom k X (Limits.image (symFilMap i n (j + 1) hj1) ⊗ T))
    (hfin_right : HasFiniteCohom k X ((symObj K.obj j ⊗ symObj L.obj (n - j)) ⊗ T)) :
    HasFiniteCohom k X (Limits.image (symFilMap i n j (Nat.le_of_succ_le hj1)) ⊗ T) ∧
      eulerChar k (Limits.image (symFilMap i n j (Nat.le_of_succ_le hj1)) ⊗ T) =
        eulerChar k (Limits.image (symFilMap i n (j + 1) hj1) ⊗ T) +
          eulerChar k ((symObj K.obj j ⊗ symObj L.obj (n - j)) ⊗ T) := by
  obtain ⟨ι, q, hιq, hSE⟩ := symFil_step_shortExact hL hS n j hj1
  obtain ⟨S, hSET, h1, h2, h3⟩ := symFil_step_shortExact_tensorRight hSE T
  have hfin_mid' : HasFiniteCohom k X S.X₂ :=
    HasFiniteCohom.of_shortExact_mid k hSET (h1.symm ▸ hfin_left) (h3.symm ▸ hfin_right)
  have hchi' : eulerChar k S.X₂ = eulerChar k S.X₁ + eulerChar k S.X₃ :=
    eulerChar_shortExact k hSET (h1.symm ▸ hfin_left) hfin_mid' (h3.symm ▸ hfin_right)
  rw [h1, h2, h3] at hchi'
  exact ⟨h2 ▸ hfin_mid', hchi'⟩

/-- **Additive Euler-characteristic formula for symmetric powers of a rank-one quotient extension.**
Given a short exact sequence `0 → K → E → L → 0` of finite locally free sheaves with `L` of rank
`1` and any quasi-coherent sheaf `T`, if every graded piece `(Sym^j K ⊗ Sym^{n-j} L) ⊗ T` has
finite cohomology, then so does `Sym^n E ⊗ T` and its Euler characteristic is the sum of those of
the graded pieces. -/
theorem hasFiniteCohom_and_eulerChar_symmetricPower_of_invertible_quot
    {K E L : FiniteLocallyFreeSheaf X} (hL : ∀ x : X, L.rank x = 1)
    {i : K.obj ⟶ E.obj} {p : E.obj ⟶ L.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (T : X.Modules) [T.IsQuasicoherent] (n : ℕ)
    (hfin : ∀ j ≤ n, HasFiniteCohom k X
      (((_root_.SheafOfModules.symmetricPower X.sheaf j).obj K.obj ⊗
        (_root_.SheafOfModules.symmetricPower X.sheaf (n - j)).obj L.obj) ⊗ T)) :
    HasFiniteCohom k X (((_root_.SheafOfModules.symmetricPower X.sheaf n).obj E.obj) ⊗ T) ∧
      eulerChar k (((_root_.SheafOfModules.symmetricPower X.sheaf n).obj E.obj) ⊗ T) =
        ∑ j ∈ Finset.range (n + 1),
          eulerChar k
            (((_root_.SheafOfModules.symmetricPower X.sheaf j).obj K.obj ⊗
              (_root_.SheafOfModules.symmetricPower X.sheaf (n - j)).obj L.obj) ⊗ T) := by
  have hdesc : ∀ m ≤ n,
      HasFiniteCohom k X (Limits.image (symFilMap i n (n - m) (Nat.sub_le n m)) ⊗ T) ∧
        eulerChar k (Limits.image (symFilMap i n (n - m) (Nat.sub_le n m)) ⊗ T) =
          ∑ r ∈ Finset.range (m + 1),
            eulerChar k ((symObj K.obj (n - r) ⊗ symObj L.obj (n - (n - r))) ⊗ T) := by
    intro m hm
    induction m with
    | zero =>
      have eTop : Limits.image (symFilMap i n (n - 0) (Nat.sub_le n 0)) ⊗ T ≅
          (symObj K.obj n ⊗ symObj L.obj 0) ⊗ T :=
        ((symFil_top_iso hL hS n ≪≫ (ρ_ (symObj K.obj n)).symm ≪≫
          (Iso.refl _ ⊗ᵢ ((_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app L.obj).symm)) ⊗ᵢ
          Iso.refl T)
      have h0 : HasFiniteCohom k X ((symObj K.obj n ⊗ symObj L.obj 0) ⊗ T) := by
        simpa using hfin n le_rfl
      refine ⟨HasFiniteCohom.of_iso k eTop.symm h0, ?_⟩
      simpa using eulerChar_congr k eTop
    | succ m ih =>
      obtain ⟨hfin_prev, hχ_prev⟩ := ih (Nat.le_of_succ_le hm)
      have hj1 : n - (m + 1) + 1 ≤ n := by omega
      let ePrev : Limits.image (symFilMap i n (n - (m + 1) + 1) hj1) ⊗ T ≅
          Limits.image (symFilMap i n (n - m) (Nat.sub_le n m)) ⊗ T :=
        symFilImageCongr i n _ _ hj1 (Nat.sub_le n m) (by omega) ⊗ᵢ Iso.refl T
      let eMid : Limits.image (symFilMap i n (n - (m + 1)) (Nat.le_of_succ_le hj1)) ⊗ T ≅
          Limits.image (symFilMap i n (n - (m + 1)) (Nat.sub_le n (m + 1))) ⊗ T :=
        symFilImageCongr i n _ _ (Nat.le_of_succ_le hj1) (Nat.sub_le n (m + 1)) rfl ⊗ᵢ Iso.refl T
      obtain ⟨hfin_mid, hχ_mid⟩ := symFil_desc_step k X hL hS T n (n - (m + 1)) hj1
        (HasFiniteCohom.of_iso k ePrev.symm hfin_prev)
        (hfin (n - (m + 1)) (Nat.sub_le n (m + 1)))
      refine ⟨HasFiniteCohom.of_iso k eMid hfin_mid, ?_⟩
      rw [← eulerChar_congr k eMid, hχ_mid, eulerChar_congr k ePrev, hχ_prev,
        ← Finset.sum_range_succ]
  obtain ⟨hfin0, hχ0⟩ := hdesc n le_rfl
  have e0 : Limits.image (symFilMap i n (n - n) (Nat.sub_le n n)) ⊗ T ≅ symObj E.obj n ⊗ T :=
    (symFilImageCongr i n (n - n) 0 (Nat.sub_le n n) (Nat.zero_le n) (Nat.sub_self n) ≪≫
      symFil_zero_iso i n) ⊗ᵢ Iso.refl T
  refine ⟨HasFiniteCohom.of_iso k e0 hfin0, ?_⟩
  rw [← eulerChar_congr k e0, hχ0]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : n + 1 - 1 - j = n - j := by omega
  have h2 : n - (n - j) = j := Nat.sub_sub_self hj'
  rw [h1, h2]

/-- **Finite cohomology descent and Euler-characteristic subtraction for symmetric powers of a
kernel of a rank-one quotient.**
Given `0 → K → E → L → 0` with `L` of rank `1`, if every `(Sym^m E ⊗ Sym^a L) ⊗ T` with
`a + m = b + 1` has finite cohomology, then every `(Sym^n K ⊗ Sym^a L) ⊗ T` with `a + n = b + 1`
also has finite cohomology, and
`χ(Sym^{b+1} K ⊗ T) = χ(Sym^{b+1} E ⊗ T) - χ((Sym^b E ⊗ L) ⊗ T)`. -/
theorem hasFiniteCohom_and_eulerChar_symmetricPower_sub_of_invertible_quot
    {K E L : FiniteLocallyFreeSheaf X} (hL : ∀ x : X, L.rank x = 1)
    {i : K.obj ⟶ E.obj} {p : E.obj ⟶ L.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (T : X.Modules) [T.IsQuasicoherent] (b : ℕ)
    (hfin : ∀ a m : ℕ, a + m = b + 1 → HasFiniteCohom k X
      (((_root_.SheafOfModules.symmetricPower X.sheaf m).obj E.obj ⊗
        (_root_.SheafOfModules.symmetricPower X.sheaf a).obj L.obj) ⊗ T)) :
    (∀ a n : ℕ, a + n = b + 1 → HasFiniteCohom k X
      (((_root_.SheafOfModules.symmetricPower X.sheaf n).obj K.obj ⊗
        (_root_.SheafOfModules.symmetricPower X.sheaf a).obj L.obj) ⊗ T)) ∧
    HasFiniteCohom k X (((_root_.SheafOfModules.symmetricPower X.sheaf (b + 1)).obj K.obj) ⊗ T) ∧
    HasFiniteCohom k X (((_root_.SheafOfModules.symmetricPower X.sheaf (b + 1)).obj E.obj) ⊗ T) ∧
    HasFiniteCohom k X
      (((_root_.SheafOfModules.symmetricPower X.sheaf b).obj E.obj ⊗ L.obj) ⊗ T) ∧
    eulerChar k (((_root_.SheafOfModules.symmetricPower X.sheaf (b + 1)).obj K.obj) ⊗ T) =
      eulerChar k (((_root_.SheafOfModules.symmetricPower X.sheaf (b + 1)).obj E.obj) ⊗ T) -
        eulerChar k
          (((_root_.SheafOfModules.symmetricPower X.sheaf b).obj E.obj ⊗ L.obj) ⊗ T) := by
  have hKfin : ∀ n a : ℕ, a + n = b + 1 →
      HasFiniteCohom k X ((symObj K.obj n ⊗ symObj L.obj a) ⊗ T) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a ha
      cases n with
      | zero =>
        let e0 : (symObj E.obj 0 ⊗ symObj L.obj a) ⊗ T ≅
            (symObj K.obj 0 ⊗ symObj L.obj a) ⊗ T :=
          (((((_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app E.obj) ≪≫
              ((_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app K.obj).symm) ⊗ᵢ
            Iso.refl _) ⊗ᵢ Iso.refl T)
        exact HasFiniteCohom.of_iso k e0 (hfin a 0 ha)
      | succ n' =>
        let n := n' + 1
        let T' : X.Modules := symObj L.obj a ⊗ T
        have : (symObj L.obj a).IsQuasicoherent :=
          isQuasicoherent_symmetricPower_of_finiteLocallyFree L a
        have : T'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj X _ _
        have hstep : ∀ (j : ℕ) (hj : j ≤ n),
            HasFiniteCohom k X (Limits.image (symFilMap i n j hj) ⊗ T') := by
          intro j hj
          induction j with
          | zero =>
            let e0 : (symObj E.obj n ⊗ symObj L.obj a) ⊗ T ≅
                Limits.image (symFilMap i n 0 (Nat.zero_le n)) ⊗ T' :=
              (α_ (symObj E.obj n) (symObj L.obj a) T) ≪≫
                ((symFil_zero_iso i n).symm ⊗ᵢ Iso.refl T')
            exact HasFiniteCohom.of_iso k e0 (hfin a n ha)
          | succ j ihj =>
            have hj_le : j ≤ n := Nat.le_of_succ_le hj
            have hmid := ihj hj_le
            obtain ⟨ι, q, hιq, hSE⟩ := symFil_step_shortExact hL hS n j hj
            obtain ⟨S, hSET, h1, h2, h3⟩ := symFil_step_shortExact_tensorRight hSE T'
            have hright_ih := ih j (Nat.lt_of_succ_le hj) ((n - j) + a) (by omega)
            let eRight : (symObj K.obj j ⊗ symObj L.obj ((n - j) + a)) ⊗ T ≅
                (symObj K.obj j ⊗ symObj L.obj (n - j)) ⊗ T' :=
              ((Iso.refl _ ⊗ᵢ (symmetricPowerMulIsoOfRankOne L hL (n - j) a).symm) ⊗ᵢ Iso.refl T) ≪≫
                ((α_ _ _ _).symm ⊗ᵢ Iso.refl T) ≪≫ (α_ _ _ _)
            have hright : HasFiniteCohom k X ((symObj K.obj j ⊗ symObj L.obj (n - j)) ⊗ T') :=
              HasFiniteCohom.of_iso k eRight hright_ih
            exact h1 ▸ HasFiniteCohom.of_shortExact_left k hSET (h2.symm ▸ hmid) (h3.symm ▸ hright)
        have htop := hstep n le_rfl
        let eTop : Limits.image (symFilMap i n n le_rfl) ⊗ T' ≅
            (symObj K.obj n ⊗ symObj L.obj a) ⊗ T :=
          (symFil_top_iso hL hS n ⊗ᵢ Iso.refl T') ≪≫ (α_ (symObj K.obj n) (symObj L.obj a) T).symm
        exact HasFiniteCohom.of_iso k eTop htop
  have hKfin' : ∀ a n : ℕ, a + n = b + 1 →
      HasFiniteCohom k X ((symObj K.obj n ⊗ symObj L.obj a) ⊗ T) :=
    fun a n han ↦ hKfin n a han
  have hfin_b1 : ∀ j ≤ b + 1, HasFiniteCohom k X
      ((symObj K.obj j ⊗ symObj L.obj (b + 1 - j)) ⊗ T) := fun j hj ↦
    hKfin' (b + 1 - j) j (by omega)
  obtain ⟨hfinE_b1, hχE_b1⟩ :=
    hasFiniteCohom_and_eulerChar_symmetricPower_of_invertible_quot k X hL hS T (b + 1) hfin_b1
  have : (L.obj ⊗ T).IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj X _ _
  have hfin_bL : ∀ j ≤ b, HasFiniteCohom k X
      ((symObj K.obj j ⊗ symObj L.obj (b - j)) ⊗ (L.obj ⊗ T)) := fun j hj ↦ by
    have h0 := hKfin' (b - j + 1) j (by omega)
    let e : (symObj K.obj j ⊗ symObj L.obj (b - j + 1)) ⊗ T ≅
        (symObj K.obj j ⊗ symObj L.obj (b - j)) ⊗ (L.obj ⊗ T) :=
      ((Iso.refl _ ⊗ᵢ (symmetricPowerSuccIsoOfRankOne L hL (b - j)).symm) ⊗ᵢ Iso.refl T) ≪≫
        ((α_ _ _ _).symm ⊗ᵢ Iso.refl T) ≪≫ (α_ _ _ _)
    exact HasFiniteCohom.of_iso k e h0
  obtain ⟨hfinE_bL', hχE_bL'⟩ :=
    hasFiniteCohom_and_eulerChar_symmetricPower_of_invertible_quot k X hL hS (L.obj ⊗ T) b hfin_bL
  let eE_bL : symObj E.obj b ⊗ (L.obj ⊗ T) ≅ (symObj E.obj b ⊗ L.obj) ⊗ T :=
    (α_ (symObj E.obj b) L.obj T).symm
  have hfinE_bL : HasFiniteCohom k X ((symObj E.obj b ⊗ L.obj) ⊗ T) :=
    HasFiniteCohom.of_iso k eE_bL hfinE_bL'
  let eK_b1 : (symObj K.obj (b + 1) ⊗ symObj L.obj 0) ⊗ T ≅ symObj K.obj (b + 1) ⊗ T :=
    (((Iso.refl _ ⊗ᵢ (_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app L.obj) ≪≫
      ρ_ (symObj K.obj (b + 1))) ⊗ᵢ Iso.refl T)
  have hfinK_b1 : HasFiniteCohom k X (symObj K.obj (b + 1) ⊗ T) :=
    HasFiniteCohom.of_iso k eK_b1 (hKfin' 0 (b + 1) (zero_add _))
  refine ⟨hKfin', hfinK_b1, hfinE_b1, hfinE_bL, ?_⟩
  have hsum_eq :
      ∑ j ∈ Finset.range (b + 1),
          eulerChar k ((symObj K.obj j ⊗ symObj L.obj (b + 1 - j)) ⊗ T) =
      ∑ j ∈ Finset.range (b + 1),
          eulerChar k ((symObj K.obj j ⊗ symObj L.obj (b - j)) ⊗ (L.obj ⊗ T)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdeg : b + 1 - j = (b - j) + 1 := by omega
    let e : (symObj K.obj j ⊗ symObj L.obj (b + 1 - j)) ⊗ T ≅
        (symObj K.obj j ⊗ symObj L.obj (b - j)) ⊗ (L.obj ⊗ T) :=
      ((Iso.refl _ ⊗ᵢ
          (eqToIso (congrArg (symObj L.obj) hdeg) ≪≫
            (symmetricPowerSuccIsoOfRankOne L hL (b - j)).symm)) ⊗ᵢ Iso.refl T) ≪≫
        ((α_ _ _ _).symm ⊗ᵢ Iso.refl T) ≪≫ (α_ _ _ _)
    exact eulerChar_congr k e
  have hχ_split : eulerChar k (symObj E.obj (b + 1) ⊗ T) =
      eulerChar k ((symObj E.obj b ⊗ L.obj) ⊗ T) +
        eulerChar k (symObj K.obj (b + 1) ⊗ T) := by
    rw [hχE_b1, Finset.sum_range_succ, hsum_eq, ← hχE_bL', eulerChar_congr k eE_bL,
      Nat.sub_self, eulerChar_congr k eK_b1]
  change eulerChar k (symObj K.obj (b + 1) ⊗ T) =
    eulerChar k (symObj E.obj (b + 1) ⊗ T) - eulerChar k ((symObj E.obj b ⊗ L.obj) ⊗ T)
  omega

end EulerChar

end SymmetricPowerFiltration

end AlgebraicGeometry
