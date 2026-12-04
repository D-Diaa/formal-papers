module

public import PaperLib.AlgebraicGeometry.Cohomology.ExtCohomologyEquiv
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-!
# Canonical Sheaf of Projective Space `ω_{ℙ^N_k} ≅ 𝒪(-N-1)`

Direct chart cocycle computation proving
`Proj.twistingSheaf 𝒜 (-(N : ℤ) - 1) ≅ (canonicalSheaf k (Proj 𝒜)).obj`
for `𝒜 = TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k)`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SerreDualityProof

/-! ### Canonical Sheaf of Projective Space `ω_{ℙ^N_k} ≅ 𝒪(-N-1)` -/

section CanonicalProj

variable (k : Type u) [Field k] (N : ℕ)

/-- Standard homogeneous grading on `Sym_k (Fin (N + 1) → k)`. -/
abbrev symGrading :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k)

private abbrev projCoord (α : Fin (N + 1)) :
    SymmetricAlgebra k (Fin (N + 1) → k) :=
  _root_.SymmetricAlgebra.ι k (Fin (N + 1) → k) (Pi.single α 1)

private lemma projCoord_mem (α : Fin (N + 1)) :
    projCoord k N α ∈ symGrading k N 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Fin (N + 1) → k) _

private abbrev projChartOpen (α : Fin (N + 1)) :
    (Proj (symGrading k N)).Opens :=
  Proj.basicOpen (symGrading k N) (projCoord k N α)

private lemma iSup_projChartOpen_eq_top :
    ⨆ α : Fin (N + 1), projChartOpen k N α = ⊤ := by
  simpa only [Pi.basisFun_apply] using
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k (Fin (N + 1) → k)
      (Pi.basisFun k (Fin (N + 1))) (Pi.basisFun k (Fin (N + 1))).span_eq

/-- Affine coordinate function `x_{α.succAbove m} / x_α` on the standard chart `D₊(x_α)`. -/
private def projChartCoord (α : Fin (N + 1)) (m : Fin N) :
    Γ(Proj (symGrading k N), projChartOpen k N α) :=
  Proj.awayToSection (symGrading k N) (projCoord k N α)
    (HomogeneousLocalization.Away.mk (symGrading k N) (projCoord_mem k N α) 1
      (projCoord k N (α.succAbove m)) (by rw [one_smul]; exact projCoord_mem k N _))

/-- Transition unit `x_α / x_β` on `D₊(x_α) ⊓ D₊(x_β)`. -/
private def projChartRatio (α β : Fin (N + 1)) :
    Γ(Proj (symGrading k N), projChartOpen k N α ⊓ projChartOpen k N β) :=
  (Proj (symGrading k N)).presheaf.map (homOfLE inf_le_right).op
    (Proj.awayToSection (symGrading k N) (projCoord k N β)
      (HomogeneousLocalization.Away.mk (symGrading k N) (projCoord_mem k N β) 1
        (projCoord k N α) (by rw [one_smul]; exact projCoord_mem k N α)))

private lemma projChartRatio_val (α β : Fin (N + 1))
    (x : (projChartOpen k N α ⊓ projChartOpen k N β : (Proj (symGrading k N)).Opens)) :
    ((projChartRatio k N α β).1 x).val =
      Localization.mk (projCoord k N α) ⟨projCoord k N β, x.2.2⟩ := by
  have h := Proj.val_awayToSection_mk_apply (𝒜 := symGrading k N)
    (projCoord_mem k N β) 1 (projCoord k N α) (by rw [one_smul]; exact projCoord_mem k N α)
    ⟨x.1, x.2.2⟩
  refine h.trans (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_))
  dsimp only
  rw [pow_one]

private lemma projChartRatio_mul_symm (α β : Fin (N + 1)) :
    projChartRatio k N α β *
      (Proj (symGrading k N)).presheaf.map
        (eqToHom (inf_comm (a := projChartOpen k N α) (b := projChartOpen k N β))).op
        (projChartRatio k N β α) = 1 := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  have h1 := projChartRatio_val k N α β x
  have h2 := projChartRatio_val k N β α ⟨x.1, x.2.2, x.2.1⟩
  have hL : ((projChartRatio k N α β *
      (Proj (symGrading k N)).presheaf.map
        (eqToHom (inf_comm (a := projChartOpen k N α) (b := projChartOpen k N β))).op
        (projChartRatio k N β α)).1 x).val =
      ((projChartRatio k N α β).1 x).val *
        ((projChartRatio k N β α).1 ⟨x.1, x.2.2, x.2.1⟩).val :=
    HomogeneousLocalization.val_mul _ _
  have hR : ((1 : Γ(Proj (symGrading k N),
      projChartOpen k N α ⊓ projChartOpen k N β)).1 x).val = 1 :=
    HomogeneousLocalization.val_one
  refine hL.trans ((congrArg₂ (· * ·) h1 h2).trans ?_)
  refine (Localization.mk_mul _ _ _ _).trans (Eq.trans ?_ hR.symm)
  let _ := x.1.isPrime
  rw [mul_comm (projCoord k N α) (projCoord k N β)]
  exact Localization.mk_self
    (⟨projCoord k N β * projCoord k N α,
      x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem x.2.2 x.2.1⟩ :
        x.1.asHomogeneousIdeal.toIdeal.primeCompl)

private lemma projChartCoord_res_eq_mul_ratio {α β : Fin (N + 1)} (hαβ : α ≠ β)
    {m : Fin N} (hm : m ≠ finRemove β α hαβ) :
    (Proj (symGrading k N)).presheaf.map (homOfLE inf_le_right).op (projChartCoord k N β m) =
      (Proj (symGrading k N)).presheaf.map (homOfLE inf_le_left).op
        (projChartCoord k N α (projTransitionPerm hαβ m)) *
      projChartRatio k N α β := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  let _ := x.1.isPrime
  have hL := Proj.val_awayToSection_mk_apply (𝒜 := symGrading k N)
    (projCoord_mem k N β) 1 (projCoord k N (β.succAbove m))
    (by rw [one_smul]; exact projCoord_mem k N _) ⟨x.1, x.2.2⟩
  have hR1 := Proj.val_awayToSection_mk_apply (𝒜 := symGrading k N)
    (projCoord_mem k N α) 1 (projCoord k N (α.succAbove (projTransitionPerm hαβ m)))
    (by rw [one_smul]; exact projCoord_mem k N _) ⟨x.1, x.2.1⟩
  have hR2 := projChartRatio_val k N α β x
  have hEqL : (((Proj (symGrading k N)).presheaf.map (homOfLE inf_le_right).op
      (projChartCoord k N β m)).1 x).val =
      ((projChartCoord k N β m).1 ⟨x.1, x.2.2⟩).val := rfl
  have hEqR : ((((Proj (symGrading k N)).presheaf.map (homOfLE inf_le_left).op
        (projChartCoord k N α (projTransitionPerm hαβ m)) *
      projChartRatio k N α β).1 x).val) =
      ((projChartCoord k N α (projTransitionPerm hαβ m)).1 ⟨x.1, x.2.1⟩).val *
        ((projChartRatio k N α β).1 x).val :=
    HomogeneousLocalization.val_mul _ _
  have hmul : Localization.mk (projCoord k N (α.succAbove (projTransitionPerm hαβ m)))
        (⟨projCoord k N α ^ 1, fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem _ h)⟩ :
          x.1.asHomogeneousIdeal.toIdeal.primeCompl) *
      Localization.mk (projCoord k N α)
        (⟨projCoord k N β, x.2.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl) =
      Localization.mk (projCoord k N (α.succAbove (projTransitionPerm hαβ m)) * projCoord k N α)
        ((⟨projCoord k N α ^ 1, fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem _ h)⟩ :
            x.1.asHomogeneousIdeal.toIdeal.primeCompl) *
          (⟨projCoord k N β, x.2.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl)) :=
    Localization.mk_mul _ _ _ _
  refine hEqL.trans (hL.trans (Eq.trans ?_
    (hEqR.trans ((congrArg₂ (· * ·) hR1 hR2).trans hmul)).symm))
  rw [succAbove_projTransitionPerm hαβ hm]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  simp only [Submonoid.coe_mul]
  ring

private lemma projChartCoord_res_finRemove {α β : Fin (N + 1)} (hαβ : α ≠ β) :
    (Proj (symGrading k N)).presheaf.map (homOfLE inf_le_right).op
        (projChartCoord k N β (finRemove β α hαβ)) =
      projChartRatio k N α β := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  have hL := Proj.val_awayToSection_mk_apply (𝒜 := symGrading k N)
    (projCoord_mem k N β) 1 (projCoord k N (β.succAbove (finRemove β α hαβ)))
    (by rw [one_smul]; exact projCoord_mem k N _) ⟨x.1, x.2.2⟩
  have hR := projChartRatio_val k N α β x
  have hEqL : (((Proj (symGrading k N)).presheaf.map (homOfLE inf_le_right).op
      (projChartCoord k N β (finRemove β α hαβ))).1 x).val =
      ((projChartCoord k N β (finRemove β α hαβ)).1 ⟨x.1, x.2.2⟩).val := rfl
  refine hEqL.trans (hL.trans (Eq.trans ?_ hR.symm))
  rw [succAbove_finRemove β α hαβ]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  dsimp only
  rw [pow_one]

private lemma projChartCoord_res_finRemove_symm {α β : Fin (N + 1)} (hαβ : α ≠ β) :
    (Proj (symGrading k N)).presheaf.map (homOfLE inf_le_left).op
        (projChartCoord k N α (finRemove α β hαβ.symm)) =
      (Proj (symGrading k N)).presheaf.map
        (eqToHom (inf_comm (a := projChartOpen k N α) (b := projChartOpen k N β))).op
        (projChartRatio k N β α) := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  have hL := Proj.val_awayToSection_mk_apply (𝒜 := symGrading k N)
    (projCoord_mem k N α) 1 (projCoord k N (α.succAbove (finRemove α β hαβ.symm)))
    (by rw [one_smul]; exact projCoord_mem k N _) ⟨x.1, x.2.1⟩
  have hR := projChartRatio_val k N β α ⟨x.1, x.2.2, x.2.1⟩
  have hEqL : (((Proj (symGrading k N)).presheaf.map (homOfLE inf_le_left).op
      (projChartCoord k N α (finRemove α β hαβ.symm))).1 x).val =
      ((projChartCoord k N α (finRemove α β hαβ.symm)).1 ⟨x.1, x.2.1⟩).val := rfl
  have hEqR : (((Proj (symGrading k N)).presheaf.map
        (eqToHom (inf_comm (a := projChartOpen k N α) (b := projChartOpen k N β))).op
        (projChartRatio k N β α)).1 x).val =
      ((projChartRatio k N β α).1 ⟨x.1, x.2.2, x.2.1⟩).val := rfl
  refine hEqL.trans (hL.trans (Eq.trans ?_ (hEqR.trans hR).symm))
  rw [succAbove_finRemove α β hαβ.symm]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  dsimp only
  rw [pow_one]

/-- Exterior power sheaf typed explicitly as an object of `X.Modules`. -/
private abbrev extPowObj {X : Scheme.{u}} (M : X.Modules) (n : ℕ) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf n).obj M

private lemma presheaf_map_comp_apply {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (h₁ : W ≤ V) (h₂ : V ≤ U) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE h₁).op (M.presheaf.map (homOfLE h₂).op s) =
      M.presheaf.map (homOfLE (h₁.trans h₂)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

private lemma presheaf_map_comp_hom {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (i : W ⟶ V) (j : V ⟶ U) (s : Γ(M, U)) :
    M.presheaf.map i.op (M.presheaf.map j.op s) =
      M.presheaf.map (i ≫ j).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]

private lemma presheaf_map_comp_eq {X : Scheme.{u}} (M : X.Modules) {U V₁ V₂ W : X.Opens}
    (i₁ : W ⟶ V₁) (j₁ : V₁ ⟶ U) (i₂ : W ⟶ V₂) (j₂ : V₂ ⟶ U) (s : Γ(M, U)) :
    M.presheaf.map i₁.op (M.presheaf.map j₁.op s) =
      M.presheaf.map i₂.op (M.presheaf.map j₂.op s) := by
  rw [presheaf_map_comp_hom, presheaf_map_comp_hom]
  rfl

/-- Sheafified wedge map sending an `n`-tuple of sections of `M` over `U` to a section of `⋀^n M`
over `U`. -/
private def sheafWedge {X : Scheme.{u}} (M : X.Modules) (n : ℕ) (U : X.Opens)
    (s : Fin n → Γ(M, U)) : Γ(extPowObj M n, U) :=
  (SheafOfModules.exteriorPowerIso (R := X.sheaf) n M).inv.val.app (op U)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val)).app (op U)
      (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)) s))

private lemma res_sheafWedge {X : Scheme.{u}} (M : X.Modules) (n : ℕ) {U V : X.Opens}
    (j : V ⟶ U) (s : Fin n → Γ(M, U)) :
    (extPowObj M n).presheaf.map j.op (sheafWedge M n U s) =
      sheafWedge M n V (fun m ↦ M.presheaf.map j.op (s m)) := by
  let ε := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val) ≫
    (SheafOfModules.forget _).map (SheafOfModules.exteriorPowerIso (R := X.sheaf) n M).inv
  have hnat := PresheafOfModules.naturality_apply ε j.op
    (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)) s)
  refine hnat.symm.trans ?_
  exact congrArg (ε.app (op V))
    (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk n M.val j.op s)

private lemma scheme_presheaf_map_eqToHom_cancel {X : Scheme.{u}} {U V : X.Opens} (h : U = V)
    (x : Γ(X, V)) :
    X.presheaf.map (eqToHom h.symm).op (X.presheaf.map (eqToHom h).op x) = x := by
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
    eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  rfl

private lemma res_zsmul_sheafWedge_d {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {U V : X.Opens} (j : V ⟶ U) (n : ℕ) (z : ℤ) (c : Fin n → Γ(X, U)) :
    (extPowObj (X.relativeDifferentials k) n).presheaf.map j.op
        (z • sheafWedge (X.relativeDifferentials k) n U
          (fun m ↦ (X.universalDerivation k).d (c m))) =
      z • sheafWedge (X.relativeDifferentials k) n V
        (fun m ↦ (X.universalDerivation k).d (X.presheaf.map j.op (c m))) := by
  rw [map_zsmul]
  congr 1
  refine (res_sheafWedge (X.relativeDifferentials k) n j _).trans ?_
  congr 1
  ext m
  exact ((X.universalDerivation k).d_map j.op (c m)).symm

private lemma sheafWedge_matrix_mul {X : Scheme.{u}} (M : X.Modules) (n : ℕ) (U : X.Opens)
    (A : Matrix (Fin n) (Fin n) Γ(X, U)) (s : Fin n → Γ(M, U)) :
    sheafWedge M n U (fun i ↦ ∑ j : Fin n, A i j • s j) =
      A.det • sheafWedge M n U s := by
  let f := (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val)).app (op U) ≫
    (SheafOfModules.exteriorPowerIso (R := X.sheaf) n M).inv.val.app (op U)).hom
  have hdet : ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U))
      (fun i ↦ ∑ j : Fin n, A i j • s j) =
      A.det • ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)) s :=
    exteriorPower_ιMulti_matrix_mul (R := Γ(X, U))
      (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)) A s
  let r : X.ringCatSheaf.obj.obj (op U) := A.det
  exact (congrArg f hdet).trans (f.map_smul r _)

/-- Standard top differential form `ω_α = (-1)^α • (dt_{α,0} ∧ ... ∧ dt_{α,N-1})`
on `D₊(x_α)`. -/
private def projChartOmega (α : Fin (N + 1)) :
    Γ(extPowObj ((Proj (symGrading k N)).relativeDifferentials k) N, projChartOpen k N α) :=
  ((-1 : ℤ) ^ (α : ℕ)) •
    sheafWedge ((Proj (symGrading k N)).relativeDifferentials k) N (projChartOpen k N α)
      (fun m ↦ ((Proj (symGrading k N)).universalDerivation k).d (projChartCoord k N α m))

private lemma deriv_inv_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (d : R → M) (hd1 : d 1 = 0) (hdmul : ∀ a b, d (a * b) = a • d b + b • d a)
    {v u : R} (hvu : v * u = 1) : d v = (-(v ^ 2)) • d u := by
  have hmul : v • d u + u • d v = 0 := by
    have h := hdmul v u
    rw [hvu, hd1] at h
    exact h.symm
  have hv_mul : v • (v • d u + u • d v) = 0 := by rw [hmul, smul_zero]
  rw [smul_add, smul_smul, smul_smul, hvu, one_smul, ← sq] at hv_mul
  exact (eq_neg_of_add_eq_zero_right hv_mul).trans (neg_smul (v ^ 2) (d u)).symm

private lemma projTransition_wedge_generic {R M E : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E] {n : ℕ}
    {α β : Fin (n + 1)} (hαβ : α ≠ β)
    (d : R → M) (hd1 : d 1 = 0) (hdmul : ∀ a b, d (a * b) = a • d b + b • d a)
    (w : (Fin n → M) → E)
    (hw : ∀ (A : Matrix (Fin n) (Fin n) R) (s : Fin n → M),
      w (fun i ↦ ∑ j : Fin n, A i j • s j) = A.det • w s)
    (v u : R) (hvu : v * u = 1) (tα tβ : Fin n → R)
    (htαℓ₀ : tα (finRemove α β hαβ.symm) = u)
    (htβm₀ : tβ (finRemove β α hαβ) = v)
    (htm : ∀ m : Fin n, m ≠ finRemove β α hαβ →
      tβ m = tα (projTransitionPerm hαβ m) * v) :
    ((-1 : ℤ) ^ (β : ℕ)) • w (fun m ↦ d (tβ m)) =
      v ^ (n + 1) • (((-1 : ℤ) ^ (α : ℕ)) • w (fun ℓ ↦ d (tα ℓ))) := by
  have hdv : d v = (-(v ^ 2)) • d u := deriv_inv_eq d hd1 hdmul hvu
  let m₀ : Fin n := finRemove β α hαβ
  let ℓ₀ : Fin n := finRemove α β hαβ.symm
  let σ := projTransitionPerm hαβ
  let c : Fin n → R := fun m ↦ -(tα (σ m) * v ^ 2)
  let A : Matrix (Fin n) (Fin n) R := fun m ℓ ↦
    if m = m₀ then (if ℓ = ℓ₀ then -(v ^ 2) else 0)
    else (if ℓ = σ m then v else if ℓ = ℓ₀ then c m else 0)
  have hdtβ : (fun m ↦ d (tβ m)) = fun m ↦ ∑ ℓ : Fin n, A m ℓ • d (tα ℓ) := by
    funext m
    by_cases hm : m = m₀
    · subst hm
      rw [Finset.sum_eq_single ℓ₀
        (fun ℓ _ hℓ ↦ by simp [A, hℓ])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [A, ↓reduceIte]
      dsimp only [m₀, ℓ₀]
      rw [htβm₀, htαℓ₀, hdv]
    · have hσne : σ m ≠ ℓ₀ := fun h ↦
        hm (σ.injective (h.trans (projTransitionPerm_apply_finRemove hαβ).symm))
      have hsum :
          ∑ ℓ : Fin n, A m ℓ • d (tα ℓ) =
            v • d (tα (σ m)) + c m • d (tα ℓ₀) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ m)),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨hσne.symm, Finset.mem_univ ℓ₀⟩)]
        have hrest :
            ∀ ℓ ∈ (Finset.univ.erase (σ m)).erase ℓ₀, A m ℓ • d (tα ℓ) = 0 := by
          intro ℓ hℓ
          have h1 : ℓ ≠ ℓ₀ := Finset.ne_of_mem_erase hℓ
          have h2 : ℓ ≠ σ m := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hℓ)
          simp [A, hm, h1, h2]
        rw [Finset.sum_eq_zero hrest, add_zero]
        simp [A, hm, hσne.symm]
      rw [hsum, htm m hm, hdmul (tα (σ m)) v, htαℓ₀, hdv, smul_smul, add_comm]
      simp [c]
  rw [hdtβ, hw A (fun ℓ ↦ d (tα ℓ)), det_projTransitionMatrix hαβ v c]
  have hsign : (((-1 : ℤ) ^ (β : ℕ) : ℤ) : R) *
      ((((-1 : ℤ) ^ (α : ℕ) * (-1 : ℤ) ^ (β : ℕ) : ℤ) : R)) =
      (((-1 : ℤ) ^ (α : ℕ) : ℤ) : R) := by
    push_cast
    have hsq : ((-1 : R) ^ (β : ℕ)) * ((-1 : R) ^ (β : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination ((-1 : R) ^ (α : ℕ)) * hsq
  rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul, smul_smul,
    ← mul_assoc, hsign, mul_comm (v ^ (n + 1))]

/-- Overlap cocycle for `projChartOmega`: on `D₊(x_α) ⊓ D₊(x_β)`,
`ω_β = (x_α/x_β)^{N+1} • ω_α`. -/
private lemma projChartOmega_overlap (α β : Fin (N + 1)) :
    (extPowObj ((Proj (symGrading k N)).relativeDifferentials k) N).presheaf.map
        (homOfLE (inf_le_right : projChartOpen k N α ⊓ projChartOpen k N β ≤
          projChartOpen k N β)).op (projChartOmega k N β) =
      (projChartRatio k N α β) ^ (N + 1) •
        (extPowObj ((Proj (symGrading k N)).relativeDifferentials k) N).presheaf.map
            (homOfLE (inf_le_left : projChartOpen k N α ⊓ projChartOpen k N β ≤
              projChartOpen k N α)).op (projChartOmega k N α) := by
  let W := projChartOpen k N α ⊓ projChartOpen k N β
  let jL : W ⟶ projChartOpen k N α := homOfLE inf_le_left
  let jR : W ⟶ projChartOpen k N β := homOfLE inf_le_right
  by_cases hαβ : α = β
  · subst hαβ
    have h1 : projChartRatio k N α α = 1 := by
      apply Subtype.ext
      funext x
      apply HomogeneousLocalization.val_injective
      let _ := x.1.isPrime
      have h1val : ((1 : Γ(Proj (symGrading k N), W)).1 x).val = 1 :=
        HomogeneousLocalization.val_one
      refine (projChartRatio_val k N α α x).trans (Eq.trans ?_ h1val.symm)
      exact Localization.mk_self
        (⟨projCoord k N α, x.2.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl)
    rw [h1, one_pow, one_smul]
  · let v : Γ(Proj (symGrading k N), W) := projChartRatio k N α β
    let u : Γ(Proj (symGrading k N), W) := (Proj (symGrading k N)).presheaf.map
      (eqToHom (inf_comm (a := projChartOpen k N α) (b := projChartOpen k N β))).op
      (projChartRatio k N β α)
    let d : Γ(Proj (symGrading k N), W) →
        Γ((Proj (symGrading k N)).relativeDifferentials k, W) :=
      fun a ↦ ((Proj (symGrading k N)).universalDerivation k).d (X := op W) a
    have hd1 : d 1 = 0 := by
      have h0 := ((Proj (symGrading k N)).universalDerivation k).d_app (X := op W) (1 : k)
      have hmap : ((Proj (symGrading k N)).baseRingToStructurePresheaf k).app (op W) 1 = 1 :=
        map_one (((Proj (symGrading k N)).baseRingToStructurePresheaf k).app (op W)).hom
      rwa [hmap] at h0
    let tα : Fin N → Γ(Proj (symGrading k N), W) :=
      fun ℓ ↦ (Proj (symGrading k N)).presheaf.map jL.op (projChartCoord k N α ℓ)
    let tβ : Fin N → Γ(Proj (symGrading k N), W) :=
      fun m ↦ (Proj (symGrading k N)).presheaf.map jR.op (projChartCoord k N β m)
    have hresR := res_zsmul_sheafWedge_d k jR N ((-1 : ℤ) ^ (β : ℕ)) (projChartCoord k N β)
    have hresL := res_zsmul_sheafWedge_d k jL N ((-1 : ℤ) ^ (α : ℕ)) (projChartCoord k N α)
    have hmid := projTransition_wedge_generic hαβ d hd1
      (fun a b ↦ ((Proj (symGrading k N)).universalDerivation k).d_mul (X := op W) a b)
      (sheafWedge ((Proj (symGrading k N)).relativeDifferentials k) N W)
      (sheafWedge_matrix_mul ((Proj (symGrading k N)).relativeDifferentials k) N W)
      v u (projChartRatio_mul_symm k N α β) tα tβ
      (projChartCoord_res_finRemove_symm k N hαβ)
      (projChartCoord_res_finRemove k N hαβ)
      (fun _ hm ↦ projChartCoord_res_eq_mul_ratio k N hαβ hm)
    exact hresR.trans (hmid.trans (congrArg (v ^ (N + 1) • ·) hresL.symm))

/-- Overlap transition formula for `chartGenerator (-(N : ℤ) - 1)` on
`D₊(x_α) ⊓ D₊(x_β)`. -/
private lemma chartGenerator_neg_succ_overlap (α β : Fin (N + 1)) :
    (Proj.twistingSheaf (symGrading k N) (-(N : ℤ) - 1)).presheaf.map
        (homOfLE (inf_le_right : projChartOpen k N α ⊓ projChartOpen k N β ≤
          projChartOpen k N β)).op
        (Proj.twistingSheaf.chartGenerator (-(N : ℤ) - 1) (projCoord k N β)
          (projCoord_mem k N β) (projChartOpen k N β) le_rfl) =
      (projChartRatio k N α β) ^ (N + 1) •
        (Proj.twistingSheaf (symGrading k N) (-(N : ℤ) - 1)).presheaf.map
          (homOfLE (inf_le_left : projChartOpen k N α ⊓ projChartOpen k N β ≤
            projChartOpen k N α)).op
          (Proj.twistingSheaf.chartGenerator (-(N : ℤ) - 1) (projCoord k N α)
            (projCoord_mem k N α) (projChartOpen k N α) le_rfl) := by
  let W : (Proj (symGrading k N)).Opens := projChartOpen k N α ⊓ projChartOpen k N β
  rw [Proj.twistingSheaf.res_chartGenerator, Proj.twistingSheaf.res_chartGenerator]
  apply Proj.twistingSheaf.ext
  intro (x : W)
  let _ := x.1.isPrime
  have hβ := Proj.twistingSheaf.chartGenerator_apply (-(N : ℤ) - 1) (projCoord k N β)
    (projCoord_mem k N β) W inf_le_right x
  have hα := Proj.twistingSheaf.chartGenerator_apply (-(N : ℤ) - 1) (projCoord k N α)
    (projCoord_mem k N α) W inf_le_left x
  have hpow : (((projChartRatio k N α β ^ (N + 1)).1 x).val) =
      Localization.mk (projCoord k N α ^ (N + 1))
        (⟨projCoord k N β ^ (N + 1), fun h ↦ x.2.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ :
          x.1.asHomogeneousIdeal.toIdeal.primeCompl) := by
    have hval_pow : ∀ (n : ℕ) (z : HomogeneousLocalization (symGrading k N)
        x.1.asHomogeneousIdeal.toIdeal.primeCompl), (z ^ n).val = z.val ^ n := by
      intro n z
      induction n with
      | zero =>
        rw [pow_zero, pow_zero]
        exact HomogeneousLocalization.val_one (𝒜 := symGrading k N)
      | succ n ih =>
        rw [pow_succ, pow_succ, HomogeneousLocalization.val_mul, ih]
    have hmk_pow : ∀ (n : ℕ) (r : SymmetricAlgebra k (Fin (N + 1) → k))
        (s : x.1.asHomogeneousIdeal.toIdeal.primeCompl),
        Localization.mk r s ^ n = Localization.mk (r ^ n) (s ^ n) := by
      intro n r s
      induction n with
      | zero =>
        rw [pow_zero, pow_zero, pow_zero]
        exact (Localization.mk_self
          (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl)).symm
      | succ n ih =>
        rw [pow_succ, ih, Localization.mk_mul, pow_succ, pow_succ]
    have h1 : (((projChartRatio k N α β ^ (N + 1)).1 x).val) =
        ((projChartRatio k N α β).1 x).val ^ (N + 1) :=
      hval_pow (N + 1) ((projChartRatio k N α β).1 x)
    rw [h1, projChartRatio_val k N α β x]
    exact (hmk_pow (N + 1) (projCoord k N α)
      (⟨projCoord k N β, x.2.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl)).trans
      (congrArg (Localization.mk _) (Subtype.ext (SubmonoidClass.coe_pow _ _)))
  have hmul : Localization.mk (projCoord k N α ^ (N + 1))
        (⟨projCoord k N β ^ (N + 1), fun h ↦ x.2.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ :
          x.1.asHomogeneousIdeal.toIdeal.primeCompl) *
      Localization.mk (projCoord k N α ^ (-(N : ℤ) - 1).toNat)
        (⟨projCoord k N α ^ (-(-(N : ℤ) - 1)).toNat,
          fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem _ h)⟩ :
            x.1.asHomogeneousIdeal.toIdeal.primeCompl) =
      Localization.mk (projCoord k N α ^ (N + 1) * projCoord k N α ^ (-(N : ℤ) - 1).toNat)
        ((⟨projCoord k N β ^ (N + 1), fun h ↦ x.2.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ :
            x.1.asHomogeneousIdeal.toIdeal.primeCompl) *
          (⟨projCoord k N α ^ (-(-(N : ℤ) - 1)).toNat,
            fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem _ h)⟩ :
              x.1.asHomogeneousIdeal.toIdeal.primeCompl)) :=
    Localization.mk_mul _ _ _ _
  change (Proj.twistingSheaf.chartGenerator (-(N : ℤ) - 1) (projCoord k N β)
      (projCoord_mem k N β) W inf_le_right).1 x =
    ((projChartRatio k N α β ^ (N + 1)).1 x).val *
      (Proj.twistingSheaf.chartGenerator (-(N : ℤ) - 1) (projCoord k N α)
        (projCoord_mem k N α) W inf_le_left).1 x
  refine hβ.trans (Eq.trans ?_ ((congrArg₂ (· * ·) hpow hα).trans hmul).symm)
  have hpos : (-(N : ℤ) - 1).toNat = 0 := by omega
  have hneg : (-(-(N : ℤ) - 1)).toNat = N + 1 := by omega
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  simp only [Submonoid.coe_mul, hpos, hneg]
  ring

/-- Dehomogenization `Sym_k (Fin (N + 1) → k) →ₐ[k] k[X_0, ..., X_{N-1}]` setting `x_α = 1`
and `x_{α.succAbove m} = X_m`. -/
private def projDehom (α : Fin (N + 1)) :
    SymmetricAlgebra k (Fin (N + 1) → k) →ₐ[k] MvPolynomial (Fin N) k :=
  _root_.SymmetricAlgebra.lift
    { toFun := fun v ↦ v α • (1 : MvPolynomial (Fin N) k) +
        ∑ m : Fin N, v (α.succAbove m) • MvPolynomial.X m
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_add,
          RingHom.id_apply] }

private lemma projDehom_coord_self (α : Fin (N + 1)) :
    projDehom k N α (projCoord k N α) = 1 := by
  dsimp only [projDehom, projCoord]
  rw [_root_.SymmetricAlgebra.lift_ι_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, one_smul]
  rw [Finset.sum_eq_zero (fun m _ ↦ by
    rw [Pi.single_eq_of_ne (α.succAbove_ne m), zero_smul]), add_zero]

private lemma projDehom_coord_succAbove (α : Fin (N + 1)) (m : Fin N) :
    projDehom k N α (projCoord k N (α.succAbove m)) = MvPolynomial.X m := by
  dsimp only [projDehom, projCoord]
  rw [_root_.SymmetricAlgebra.lift_ι_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne (α.succAbove_ne m).symm,
    zero_smul, zero_add]
  rw [Finset.sum_eq_single m
    (fun j _ hj ↦ by
      rw [Pi.single_eq_of_ne (fun h ↦ hj (α.succAbove_right_injective h)), zero_smul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Pi.single_eq_same, one_smul]

private lemma ι_eq_decomp (α : Fin (N + 1)) (v : Fin (N + 1) → k) :
    _root_.SymmetricAlgebra.ι k (Fin (N + 1) → k) v =
      v α • projCoord k N α +
        ∑ m : Fin N, v (α.succAbove m) • projCoord k N (α.succAbove m) := by
  have hv : v = v α • Pi.single α (1 : k) +
      ∑ m : Fin N, v (α.succAbove m) • Pi.single (α.succAbove m) (1 : k) := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    by_cases hj : j = α
    · have hj' : j = α := hj
      rw [hj', Pi.single_eq_same, mul_one,
        Finset.sum_eq_zero (fun m _ ↦ by
          rw [Pi.single_eq_of_ne (α.succAbove_ne m).symm, mul_zero]),
        add_zero]
    · rw [Pi.single_eq_of_ne hj, mul_zero, zero_add]
      let m₀ := finRemove α j hj
      rw [Finset.sum_eq_single m₀
        (fun m _ hm ↦ by
          rw [Pi.single_eq_of_ne (fun h ↦
            hm (α.succAbove_right_injective (h.symm.trans (succAbove_finRemove α j hj).symm))),
            mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [succAbove_finRemove α j hj, Pi.single_eq_same, mul_one]
  conv_lhs => rw [hv]
  simp only [map_add, map_sum, map_smul, projCoord]

/-- `k`-algebra isomorphism `Away 𝒜 (x_α) ≃ₐ[k] MvPolynomial (Fin N) k` sending
`x_{α.succAbove m} / x_α` to `X m`. -/
private def projAwayEquivMvPolynomial (α : Fin (N + 1)) :
    HomogeneousLocalization.Away (symGrading k N) (projCoord k N α) ≃ₐ[k]
      MvPolynomial (Fin N) k := by
  let A := HomogeneousLocalization.Away (symGrading k N) (projCoord k N α)
  let toMv : A →ₐ[k] MvPolynomial (Fin N) k :=
    { __ := HomogeneousLocalization.Away.lift (symGrading k N) (projDehom k N α).toRingHom
        (by
          change IsUnit (projDehom k N α (projCoord k N α))
          rw [projDehom_coord_self]
          exact isUnit_one)
      commutes' := fun c ↦ by
        rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
          ← HomogeneousLocalization.algebraMap_eq]
        exact (HomogeneousLocalization.Away.lift_algebraMap _ _ _).trans
          ((projDehom k N α).commutes c) }
  let fromMv : MvPolynomial (Fin N) k →ₐ[k] A :=
    MvPolynomial.aeval fun m ↦
      HomogeneousLocalization.Away.mk (symGrading k N) (projCoord_mem k N α) 1
        (projCoord k N (α.succAbove m)) (by rw [one_smul]; exact projCoord_mem k N _)
  have htoMk : ∀ (n : ℕ) (a : SymmetricAlgebra k (Fin (N + 1) → k))
      (ha : a ∈ symGrading k N (n • 1)),
      toMv (HomogeneousLocalization.Away.mk (symGrading k N) (projCoord_mem k N α) n a ha) =
        projDehom k N α a := by
    intro n a ha
    change HomogeneousLocalization.Away.lift (symGrading k N) (projDehom k N α).toRingHom _
      (HomogeneousLocalization.Away.mk (symGrading k N) (projCoord_mem k N α) n a ha) = _
    rw [HomogeneousLocalization.Away.lift_mk]
    simp [projDehom_coord_self]
  have hright : toMv.comp fromMv = AlgHom.id k (MvPolynomial (Fin N) k) := by
    apply MvPolynomial.algHom_ext
    intro m
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fromMv, MvPolynomial.aeval_X]
    exact (htoMk 1 _ _).trans (projDehom_coord_succAbove k N α m)
  have hleft : fromMv.comp toMv = AlgHom.id k A := by
    apply AlgHom.ext
    intro z
    obtain ⟨n, a, ha, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (symGrading k N) (projCoord_mem k N α) z
    apply HomogeneousLocalization.val_injective
    simp only [AlgHom.comp_apply, AlgHom.id_apply, htoMk, HomogeneousLocalization.Away.val_mk]
    let f := IsScalarTower.toAlgHom k (SymmetricAlgebra k (Fin (N + 1) → k))
      (Localization.Away (projCoord k N α))
    let g := (IsScalarTower.toAlgHom k A (Localization.Away (projCoord k N α))).comp
      (fromMv.comp (projDehom k N α))
    have hval (w : A) : algebraMap A (Localization.Away (projCoord k N α)) w = w.val := rfl
    have hpow : g a = IsLocalization.Away.invSelf (projCoord k N α) ^ n * f a := by
      refine AlgHom.apply_eq_pow_mul_of_forall_ι_eq f g
        (IsLocalization.Away.invSelf (projCoord k N α)) (fun v ↦ ?_) (by simpa using ha)
      simp only [g, f, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ι_eq_decomp k N α v,
        map_add, map_sum, map_smul, projDehom_coord_self, projDehom_coord_succAbove, map_one,
        fromMv, MvPolynomial.aeval_X]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_smul_comm, mul_comm _ (algebraMap _ _ (projCoord k N α)),
          IsLocalization.Away.mul_invSelf]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        have h1 := TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul
          (S := Localization.Away (projCoord k N α))
          (projCoord k N (α.succAbove m)) (projCoord k N α) 1
        rw [hval, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', h1, pow_one,
          mul_smul_comm]
    change g a = _
    rw [hpow, Localization.mk_eq_mk', TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul]
    rfl
  exact AlgEquiv.ofAlgHom toMv fromMv hright hleft

private lemma projAwayEquivMvPolynomial_symm_X (α : Fin (N + 1)) (m : Fin N) :
    (projAwayEquivMvPolynomial k N α).symm (MvPolynomial.X m) =
      HomogeneousLocalization.Away.mk (symGrading k N) (projCoord_mem k N α) 1
        (projCoord k N (α.succAbove m)) (by rw [one_smul]; exact projCoord_mem k N _) := by
  change MvPolynomial.aeval _ (MvPolynomial.X m) = _
  rw [MvPolynomial.aeval_X]

/-- Free basis `{D(x_{α.succAbove m} / x_α)}` of Kähler differentials on `Away 𝒜 (x_α)`. -/
private def projAwayKaehlerBasis (α : Fin (N + 1)) :
    Module.Basis (Fin N) (HomogeneousLocalization.Away (symGrading k N) (projCoord k N α))
      Ω[HomogeneousLocalization.Away (symGrading k N) (projCoord k N α)⁄k] := by
  let A := HomogeneousLocalization.Away (symGrading k N) (projCoord k N α)
  let B := MvPolynomial (Fin N) k
  let e : A ≃ₐ[k] B := projAwayEquivMvPolynomial k N α
  let bB : Module.Basis (Fin N) B Ω[B⁄k] := KaehlerDifferential.mvPolynomialBasis k (Fin N)
  let _ : Algebra A B := e.toRingHom.toAlgebra
  let _ : Algebra B A := e.symm.toRingHom.toAlgebra
  let _ : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  let _ : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq fun r ↦ (e.symm.commutes r).symm
  let φ : Ω[A⁄k] →ₗ[A] Ω[B⁄k] := KaehlerDifferential.map k k A B
  let ψ : Ω[B⁄k] →ₗ[B] Ω[A⁄k] := KaehlerDifferential.map k k B A
  have hsmulAB : ∀ (a : A) (y : Ω[B⁄k]), a • y = e a • y := fun a y ↦ rfl
  have hsmulBA : ∀ (b : B) (x : Ω[A⁄k]), b • x = e.symm b • x := fun b x ↦ rfl
  let eΩ : Ω[A⁄k] ≃ₗ[A] (Fin N → A) :=
    { toFun := fun ω m ↦ e.symm (bB.repr (φ ω) m)
      invFun := fun f ↦
        ∑ m : Fin N, f m • KaehlerDifferential.D k A (e.symm (MvPolynomial.X m))
      map_add' := fun x y ↦ by funext m; simp [map_add]
      map_smul' := fun a x ↦ by
        funext m
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [φ.map_smul a x, hsmulAB, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
          e.symm_apply_apply]
      left_inv := fun ω ↦ by
        have hspan : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        induction hspan using Submodule.span_induction with
        | mem _ hx =>
          obtain ⟨a, rfl⟩ := hx
          have h1 : ψ (φ (KaehlerDifferential.D k A a)) = KaehlerDifferential.D k A a := by
            have hφD : φ (KaehlerDifferential.D k A a) = KaehlerDifferential.D k B (e a) :=
              KaehlerDifferential.map_D k k A B a
            have hψD : ψ (KaehlerDifferential.D k B (e a)) =
                KaehlerDifferential.D k A (e.symm (e a)) :=
              KaehlerDifferential.map_D k k B A (e a)
            rw [hφD, hψD, e.symm_apply_apply]
          have h2 : φ (KaehlerDifferential.D k A a) =
              ∑ m : Fin N, bB.repr (φ (KaehlerDifferential.D k A a)) m • bB m :=
            (bB.sum_repr _).symm
          calc ∑ m : Fin N, e.symm (bB.repr (φ (KaehlerDifferential.D k A a)) m) •
                KaehlerDifferential.D k A (e.symm (MvPolynomial.X m))
              = ∑ m : Fin N, ψ (bB.repr (φ (KaehlerDifferential.D k A a)) m • bB m) := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [ψ.map_smul, hsmulBA]
                congr 1
                have hbBm : bB m = KaehlerDifferential.D k B (MvPolynomial.X m) :=
                  KaehlerDifferential.mvPolynomialBasis_apply k (Fin N) m
                rw [hbBm, KaehlerDifferential.map_D]
                rfl
            _ = ψ (∑ m : Fin N, bB.repr (φ (KaehlerDifferential.D k A a)) m • bB m) :=
                (map_sum ψ _ _).symm
            _ = ψ (φ (KaehlerDifferential.D k A a)) := congrArg ψ h2.symm
            _ = KaehlerDifferential.D k A a := h1
        | zero => simp
        | add x y _ _ hx hy =>
          simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
        | smul r x _ hx =>
          have hsm : ∀ m : Fin N,
              e.symm (bB.repr (φ (r • x)) m) = r * e.symm (bB.repr (φ x) m) := by
            intro m
            rw [φ.map_smul r x, hsmulAB, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
              e.symm_apply_apply]
          simp_rw [hsm, mul_smul, ← Finset.smul_sum, hx]
      right_inv := fun f ↦ by
        funext m
        have hφ :
            φ (∑ j : Fin N, f j • KaehlerDifferential.D k A (e.symm (MvPolynomial.X j))) =
            ∑ j : Fin N, e (f j) • bB j := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [φ.map_smul, hsmulAB, KaehlerDifferential.map_D]
          have happly : (algebraMap A B) (e.symm (MvPolynomial.X j)) = MvPolynomial.X j :=
            e.apply_symm_apply (MvPolynomial.X j)
          rw [happly, ← KaehlerDifferential.mvPolynomialBasis_apply k (Fin N) j]
        change e.symm (bB.repr (φ (∑ j : Fin N,
          f j • KaehlerDifferential.D k A (e.symm (MvPolynomial.X j)))) m) = f m
        rw [hφ, map_sum]
        simp only [map_smul, Module.Basis.repr_self]
        rw [show (∑ x, e (f x) • Finsupp.single x (1 : B)) m =
            (Finsupp.applyAddHom m) (∑ x, e (f x) • Finsupp.single x (1 : B)) from rfl,
          map_sum]
        simp only [Finsupp.applyAddHom_apply, Finsupp.smul_apply, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, e.symm_apply_apply] }
  exact Module.Basis.ofEquivFun eΩ

private lemma projAwayKaehlerBasis_apply (α : Fin (N + 1)) (m : Fin N) :
    projAwayKaehlerBasis k N α m =
      KaehlerDifferential.D k _
        (HomogeneousLocalization.Away.mk (symGrading k N) (projCoord_mem k N α) 1
          (projCoord k N (α.succAbove m)) (by rw [one_smul]; exact projCoord_mem k N _)) := by
  dsimp only [projAwayKaehlerBasis]
  rw [Module.Basis.coe_ofEquivFun]
  change ∑ j : Fin N, (Pi.single m (1 : _) j) •
    KaehlerDifferential.D k _ ((projAwayEquivMvPolynomial k N α).symm (MvPolynomial.X j)) = _
  rw [Finset.sum_eq_single m (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Pi.single_eq_same, one_smul, projAwayEquivMvPolynomial_symm_X]

private lemma neg_one_pow_smul_eq_zsmul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (m : ℕ) (v : M) : ((-1 : R) ^ m) • v = ((-1 : ℤ) ^ m) • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_smul, mul_zsmul, ih, neg_smul, one_smul, neg_zsmul, one_zsmul]

private def topExteriorBasisIso {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M]
    [Module A M] {n : ℕ} (b : Module.Basis (Fin n) A M) (m : ℕ) :
    ModuleCat.of A A ≅ (ModuleCat.of A M).exteriorPower n := by
  let sgn : A := (-1 : A) ^ m
  have hsq : sgn * sgn = 1 := by
    dsimp only [sgn]
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have htop : b.exteriorPowerTopEquiv (exteriorPower.ιMulti A n b) = 1 := by
    rw [Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Module.Basis.det_self]
  exact (LinearEquiv.ofLinearMap
    (LinearMap.toSpanSingleton A (⋀[A]^n M) (sgn • exteriorPower.ιMulti A n b))
    (sgn • b.exteriorPowerTopEquiv.toLinearMap)
    (LinearMap.ext fun ω ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.smul_apply, smul_eq_mul, LinearEquiv.coe_coe]
      have hω : ω = b.exteriorPowerTopEquiv ω • exteriorPower.ιMulti A n b :=
        (b.exteriorPowerTopEquiv.symm_apply_apply ω).symm.trans
          (b.exteriorPowerTopEquiv_symm_apply _)
      have hcoef : (sgn * b.exteriorPowerTopEquiv ω) * sgn = b.exteriorPowerTopEquiv ω := by
        rw [mul_assoc, mul_comm (b.exteriorPowerTopEquiv ω) sgn, ← mul_assoc, hsq, one_mul]
      rw [smul_smul, hcoef, ← hω])
    (LinearMap.ext fun r ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.smul_apply, map_smul, LinearEquiv.coe_coe, htop, smul_eq_mul, mul_one]
      rw [hsq, mul_one])).toModuleIso

private lemma topExteriorBasisIso_hom_one {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M]
    [Module A M] {n : ℕ} (b : Module.Basis (Fin n) A M) (m : ℕ) :
    (topExteriorBasisIso b m).hom (1 : A) =
      ((-1 : ℤ) ^ m) • ModuleCat.exteriorPower.mk (M := ModuleCat.of A M) b := by
  change (1 : A) • (((-1 : A) ^ m) • exteriorPower.ιMulti A n b) = _
  rw [one_smul]
  exact neg_one_pow_smul_eq_zsmul m (exteriorPower.ιMulti A n b)

private lemma smul_bijective_of_restrict_iso {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (L : X.Modules) (U : X.Opens) (hjRange : j.opensRange = U)
    (Φ : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ≅ L.restrict j) (ω : Γ(L, U))
    (hΦ_top : L.presheaf.map
        (eqToHom (show U = j ''ᵁ ⊤ by rw [Scheme.Hom.image_top_eq_opensRange, hjRange])).op
        (Scheme.Modules.Hom.app Φ.hom ⊤ (1 : Γ(Y, ⊤))) = ω)
    (V : X.Opens) (hV : V ≤ U) :
    Function.Bijective (fun a : Γ(X, V) ↦ a • L.presheaf.map (homOfLE hV).op ω) := by
  let W : Y.Opens := j ⁻¹ᵁ V
  have hJW : j ''ᵁ W = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hjRange, inf_eq_right.mpr hV]
  have hΦW_bij : Function.Bijective (Scheme.Modules.Hom.app Φ.hom W) :=
    ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation Y.ringCatSheaf (op W)).mapIso Φ).hom
  let eqV : L.presheaf.obj (op (j ''ᵁ W)) ≃ L.presheaf.obj (op V) :=
    (L.presheaf.mapIso (eqToIso hJW.symm).op).addCommGroupIsoToAddEquiv.toEquiv
  let eqR : Γ(X, V) ≃ Γ(Y, W) :=
    (X.presheaf.mapIso (eqToIso hJW).op ≪≫ j.appIso W).commRingCatIsoToRingEquiv.toEquiv
  have hfact : (fun a : Γ(X, V) ↦ a • L.presheaf.map (homOfLE hV).op ω) =
      fun a ↦ eqV (Scheme.Modules.Hom.app Φ.hom W (eqR a)) := by
    let UY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
    funext a
    have hsmul : Scheme.Modules.Hom.app Φ.hom W (eqR a) =
        eqR a • Scheme.Modules.Hom.app Φ.hom W (1 : Γ(Y, W)) := by
      have h := (Φ.hom.val.app (op W)).hom.map_smul (eqR a) (1 : Γ(Y, W))
      change Scheme.Modules.Hom.app Φ.hom W (eqR a * (1 : Γ(Y, W))) =
        eqR a • Scheme.Modules.Hom.app Φ.hom W (1 : Γ(Y, W)) at h
      rwa [mul_one] at h
    have hnat := PresheafOfModules.naturality_apply Φ.hom.val W.leTop.op (1 : Γ(Y, ⊤))
    have h1W : UY.presheaf.map W.leTop.op (1 : Γ(Y, ⊤)) = (1 : Γ(Y, W)) :=
      map_one (Y.presheaf.map W.leTop.op).hom
    change Scheme.Modules.Hom.app Φ.hom W (UY.presheaf.map W.leTop.op (1 : Γ(Y, ⊤))) =
      (L.restrict j).presheaf.map W.leTop.op
        (Scheme.Modules.Hom.app Φ.hom ⊤ (1 : Γ(Y, ⊤))) at hnat
    rw [h1W] at hnat
    rw [hsmul, hnat]
    change a • _ = L.presheaf.map (eqToHom hJW.symm).op ((j.appIso W).inv (eqR a) • _)
    refine Eq.trans ?_
      (Scheme.Modules.map_smul L (eqToHom hJW.symm) ((j.appIso W).inv (eqR a)) _).symm
    have haR : X.presheaf.map (eqToHom hJW.symm).op ((j.appIso W).inv (eqR a)) = a := by
      change X.presheaf.map (eqToHom hJW.symm).op
        ((j.appIso W).inv ((j.appIso W).hom (X.presheaf.map (eqToHom hJW).op a))) = a
      rw [Iso.hom_inv_id_apply]
      exact scheme_presheaf_map_eqToHom_cancel hJW a
    rw [haR]
    congr 1
    rw [← hΦ_top]
    exact presheaf_map_comp_eq L _ _ _ _ _
  rw [hfact]
  exact eqV.bijective.comp (hΦW_bij.comp eqR.bijective)

private lemma spec_chartOmega_smul_bijective {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {A : CommRingCat.{u}} [Algebra k A] {n : ℕ}
    (j : Spec A ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of k))]
    (U : X.Opens) (hjRange : j.opensRange = U)
    (b : Module.Basis (Fin n) A Ω[A⁄k]) (m : ℕ)
    (coords : Fin n → A) (hb : ∀ i, b i = KaehlerDifferential.D k A (coords i))
    (s : Fin n → Γ(X, U))
    (hcoord : ∀ i,
      X.presheaf.map
        (eqToHom (show U = j ''ᵁ ⊤ by rw [Scheme.Hom.image_top_eq_opensRange, hjRange])).op
        ((j.appIso ⊤).inv ((Scheme.ΓSpecIso A).inv (coords i))) = s i)
    (V : X.Opens) (hV : V ≤ U) :
    Function.Bijective (fun a : Γ(X, V) ↦
      a • (extPowObj (X.relativeDifferentials k) n).presheaf.map (homOfLE hV).op
        (((-1 : ℤ) ^ m) • sheafWedge (X.relativeDifferentials k) n U
          (fun i ↦ (X.universalDerivation k).d (s i)))) := by
  let eMod : ModuleCat.of A A ≅ (ModuleCat.of A Ω[A⁄k]).exteriorPower n :=
    topExteriorBasisIso b m
  let Φ : (SheafOfModules.unit (Spec A).ringCatSheaf : (Spec A).Modules) ≅
      (extPowObj (X.relativeDifferentials k) n).restrict j :=
    (tildeSelf (R := A)).symm ≪≫
      (tilde.functor A).mapIso eMod ≪≫
      tildeExteriorPowerIso n (ModuleCat.of A Ω[A⁄k]) ≪≫
      (SheafOfModules.exteriorPower (Spec A).sheaf n).mapIso
        (relativeDifferentialsSpecIso k A).symm ≪≫
      (SheafOfModules.exteriorPower (Spec A).sheaf n).mapIso
        (relativeDifferentialsRestrictIso k j).symm ≪≫
      (restrictExteriorPowerIso j n).app (X.relativeDifferentials k)
  have hΦ_top : ((extPowObj (X.relativeDifferentials k) n).presheaf.map
      (eqToHom (show U = j ''ᵁ ⊤ by rw [Scheme.Hom.image_top_eq_opensRange, hjRange])).op)
      (Scheme.Modules.Hom.app Φ.hom ⊤ (1 : Γ(Spec A, ⊤))) =
      ((-1 : ℤ) ^ m) • sheafWedge (X.relativeDifferentials k) n U
        (fun i ↦ (X.universalDerivation k).d (s i)) := by
    have h1 : Scheme.Modules.Hom.app (tildeSelf (R := A)).inv ⊤ (1 : Γ(Spec A, ⊤)) =
        tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A) :=
      (StructureSheaf.const_one (R := A) (A := A) ⊤).symm
    have h2 : Scheme.Modules.Hom.app (tilde.map eMod.hom) ⊤
        (tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A)) =
        tilde.toOpen ((ModuleCat.of A Ω[A⁄k]).exteriorPower n) ⊤
          (((-1 : ℤ) ^ m) • ModuleCat.exteriorPower.mk (M := ModuleCat.of A Ω[A⁄k]) b) := by
      have h := ConcreteCategory.congr_hom (tilde.toOpen_map_app eMod.hom ⊤) (1 : A)
      exact h.trans (congrArg (tilde.toOpen _ ⊤) (topExteriorBasisIso_hom_one b m))
    have h3 : Scheme.Modules.Hom.app (tildeExteriorPowerIso n (ModuleCat.of A Ω[A⁄k])).hom ⊤
        (tilde.toOpen ((ModuleCat.of A Ω[A⁄k]).exteriorPower n) ⊤
          (((-1 : ℤ) ^ m) • ModuleCat.exteriorPower.mk (M := ModuleCat.of A Ω[A⁄k]) b)) =
        ((-1 : ℤ) ^ m) • sheafWedge (tilde (ModuleCat.of A Ω[A⁄k])) n ⊤
          (fun i ↦ tilde.toOpen (ModuleCat.of A Ω[A⁄k]) ⊤ (b i)) := by
      have hto : tilde.toOpen ((ModuleCat.of A Ω[A⁄k]).exteriorPower n) ⊤
          (((-1 : ℤ) ^ m) • ModuleCat.exteriorPower.mk (M := ModuleCat.of A Ω[A⁄k]) b) =
          ((-1 : ℤ) ^ m) • tilde.toOpen ((ModuleCat.of A Ω[A⁄k]).exteriorPower n) ⊤
            (ModuleCat.exteriorPower.mk (M := ModuleCat.of A Ω[A⁄k]) b) :=
        map_zsmul (tilde.toOpen ((ModuleCat.of A Ω[A⁄k]).exteriorPower n) ⊤).hom _ _
      have happ := map_zsmul
        (Scheme.Modules.Hom.app (tildeExteriorPowerIso n (ModuleCat.of A Ω[A⁄k])).hom ⊤).hom
        ((-1 : ℤ) ^ m)
        (tilde.toOpen ((ModuleCat.of A Ω[A⁄k]).exteriorPower n) ⊤
          (ModuleCat.exteriorPower.mk (M := ModuleCat.of A Ω[A⁄k]) b))
      exact (congrArg
        (Scheme.Modules.Hom.app (tildeExteriorPowerIso n (ModuleCat.of A Ω[A⁄k])).hom ⊤)
        hto).trans (happ.trans (congrArg (((-1 : ℤ) ^ m) • ·)
          (tildeExteriorPowerIso_hom_toOpen_mk n (ModuleCat.of A Ω[A⁄k]) ⊤ b)))
    have h4 : Scheme.Modules.Hom.app
        ((SheafOfModules.exteriorPower (Spec A).sheaf n).map
          (relativeDifferentialsSpecIso k A).inv) ⊤
        (((-1 : ℤ) ^ m) • sheafWedge (tilde (ModuleCat.of A Ω[A⁄k])) n ⊤
          (fun i ↦ tilde.toOpen (ModuleCat.of A Ω[A⁄k]) ⊤ (b i))) =
        ((-1 : ℤ) ^ m) • sheafWedge ((Spec A).relativeDifferentials k) n ⊤
          (fun i ↦ ((Spec A).universalDerivation k).d
            (algebraMap A Γ(Spec A, ⊤) (coords i))) := by
      rw [map_zsmul]
      congr 1
      refine (SheafOfModules.exteriorPower_map_val_app_mk n
        (relativeDifferentialsSpecIso k A).inv (op ⊤) _).trans ?_
      have harg : (fun i : Fin n ↦
          ((relativeDifferentialsSpecIso k A).inv.val.app (op ⊤))
            (tilde.toOpen (ModuleCat.of A Ω[A⁄k]) ⊤ (b i))) =
          (fun i : Fin n ↦ ((Spec A).universalDerivation k).d
            (algebraMap A Γ(Spec A, ⊤) (coords i))) := by
        funext i
        rw [hb i]
        exact relativeDifferentialsSpecIso_inv_app_toOpen k A ⊤ _
      exact congrArg (sheafWedge ((Spec A).relativeDifferentials k) n ⊤) harg
    have h5 : Scheme.Modules.Hom.app
        ((SheafOfModules.exteriorPower (Spec A).sheaf n).map
          (relativeDifferentialsRestrictIso k j).inv) ⊤
        (((-1 : ℤ) ^ m) • sheafWedge ((Spec A).relativeDifferentials k) n ⊤
          (fun i ↦ ((Spec A).universalDerivation k).d
            (algebraMap A Γ(Spec A, ⊤) (coords i)))) =
        ((-1 : ℤ) ^ m) • sheafWedge ((X.relativeDifferentials k).restrict j) n ⊤
          (fun i ↦ (X.universalDerivation k).d
            ((j.appIso ⊤).inv (algebraMap A Γ(Spec A, ⊤) (coords i)))) := by
      rw [map_zsmul]
      congr 1
      refine (SheafOfModules.exteriorPower_map_val_app_mk n
        (relativeDifferentialsRestrictIso k j).inv (op ⊤) _).trans ?_
      have harg : (fun i : Fin n ↦
          ((relativeDifferentialsRestrictIso k j).inv.val.app (op ⊤))
            (((Spec A).universalDerivation k).d
              (algebraMap A Γ(Spec A, ⊤) (coords i)))) =
          (fun i : Fin n ↦ (X.universalDerivation k).d
            ((j.appIso ⊤).inv (algebraMap A Γ(Spec A, ⊤) (coords i)))) := by
        funext i
        exact relativeDifferentialsRestrictIso_inv_app_d k j ⊤ _
      exact congrArg (sheafWedge ((X.relativeDifferentials k).restrict j) n ⊤) harg
    have h6 : Scheme.Modules.Hom.app
        (((restrictExteriorPowerIso j n).hom.app (X.relativeDifferentials k))) ⊤
        (((-1 : ℤ) ^ m) • sheafWedge ((X.relativeDifferentials k).restrict j) n ⊤
          (fun i ↦ (X.universalDerivation k).d
            ((j.appIso ⊤).inv (algebraMap A Γ(Spec A, ⊤) (coords i))))) =
        ((-1 : ℤ) ^ m) • sheafWedge (X.relativeDifferentials k) n (j ''ᵁ ⊤)
          (fun i ↦ (X.universalDerivation k).d
            ((j.appIso ⊤).inv (algebraMap A Γ(Spec A, ⊤) (coords i)))) := by
      rw [map_zsmul]
      congr 1
      refine (congrArg (fun f ↦ Scheme.Modules.Hom.app f ⊤ _)
        (restrictExteriorPowerIso_hom_app j n (X.relativeDifferentials k))).trans ?_
      exact SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
        (S := (Spec A).sheaf) (R := X.sheaf) (Scheme.Modules.restrictRingCatSheafHom j) n
        (X.relativeDifferentials k) (op ⊤) _
    have hstep : Scheme.Modules.Hom.app Φ.hom ⊤ (1 : Γ(Spec A, ⊤)) =
        ((-1 : ℤ) ^ m) • sheafWedge (X.relativeDifferentials k) n (j ''ᵁ ⊤)
          (fun i ↦ (X.universalDerivation k).d
            ((j.appIso ⊤).inv (algebraMap A Γ(Spec A, ⊤) (coords i)))) := by
      let f6 := Scheme.Modules.Hom.app
        (((restrictExteriorPowerIso j n).hom.app (X.relativeDifferentials k))) ⊤
      let f5 := Scheme.Modules.Hom.app
        ((SheafOfModules.exteriorPower (Spec A).sheaf n).map
          (relativeDifferentialsRestrictIso k j).inv) ⊤
      let f4 := Scheme.Modules.Hom.app
        ((SheafOfModules.exteriorPower (Spec A).sheaf n).map
          (relativeDifferentialsSpecIso k A).inv) ⊤
      let f3 := Scheme.Modules.Hom.app (tildeExteriorPowerIso n (ModuleCat.of A Ω[A⁄k])).hom ⊤
      let f2 := Scheme.Modules.Hom.app (tilde.map eMod.hom) ⊤
      let f1 := Scheme.Modules.Hom.app (tildeSelf (R := A)).inv ⊤
      change f6 (f5 (f4 (f3 (f2 (f1 (1 : Γ(Spec A, ⊤))))))) = _
      exact (congrArg (fun x ↦ f6 (f5 (f4 (f3 (f2 x))))) h1).trans
        ((congrArg (fun x ↦ f6 (f5 (f4 (f3 x)))) h2).trans
        ((congrArg (fun x ↦ f6 (f5 (f4 x))) h3).trans
        ((congrArg (fun x ↦ f6 (f5 x)) h4).trans
        ((congrArg f6 h5).trans h6))))
    rw [hstep]
    refine (res_zsmul_sheafWedge_d k _ n _ _).trans ?_
    have halg (a : A) :
        algebraMap A Γ(Spec A, ⊤) a = (Scheme.ΓSpecIso A).inv a := by
      rw [IsAffineOpen.algebraMap_Spec_obj]
      change (Spec A).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso A).inv a) = _
      have htopId : homOfLE (le_top : (⊤ : (Spec A).Opens) ≤ ⊤) = 𝟙 _ :=
        Subsingleton.elim _ _
      rw [htopId, op_id, CategoryTheory.Functor.map_id]
      rfl
    congr 2
    ext i
    rw [halg, hcoord i]
  exact smul_bijective_of_restrict_iso j (extPowObj (X.relativeDifferentials k) n) U hjRange Φ
    _ hΦ_top V hV

/-- On every open `V ≤ D₊(x_α)`, scalar multiplication by `ω_α|_V` is a bijection
`Γ(P, V) → Γ(⋀^N Ω^1_{P/k}, V)`. -/
private lemma projChartOmega_smul_bijective (α : Fin (N + 1))
    (V : (Proj (symGrading k N)).Opens) (hV : V ≤ projChartOpen k N α) :
    Function.Bijective (fun a : Γ(Proj (symGrading k N), V) ↦
      a • (extPowObj ((Proj (symGrading k N)).relativeDifferentials k) N).presheaf.map
        (homOfLE hV).op (projChartOmega k N α)) := by
  let P := Proj (symGrading k N)
  let A : CommRingCat.{u} := .of (HomogeneousLocalization.Away (symGrading k N) (projCoord k N α))
  let j : Spec A ⟶ P :=
    Proj.awayι (symGrading k N) (projCoord k N α) (projCoord_mem k N α) Nat.one_pos
  have _ : IsOpenImmersion j := inferInstance
  have hjRange : j.opensRange = projChartOpen k N α :=
    Proj.opensRange_awayι (symGrading k N) (projCoord k N α) (projCoord_mem k N α) Nat.one_pos
  have _ : j.IsOver (Spec (.of k)) := by
    refine ⟨?_⟩
    change j ≫ TauCeti.SymmetricAlgebra.projToSpec k (Fin (N + 1) → k) =
      Spec.map (CommRingCat.ofHom (algebraMap k A))
    exact TauCeti.SymmetricAlgebra.awayι_projToSpec k (Fin (N + 1) → k)
      (projCoord_mem k N α) Nat.one_pos
  let coords : Fin N → A := fun m ↦
    HomogeneousLocalization.Away.mk (symGrading k N) (projCoord_mem k N α) 1
      (projCoord k N (α.succAbove m)) (by rw [one_smul]; exact projCoord_mem k N _)
  have hcoord (m : Fin N) :
      P.presheaf.map (eqToHom (show projChartOpen k N α = j ''ᵁ ⊤ by
        rw [Scheme.Hom.image_top_eq_opensRange, hjRange])).op
        ((j.appIso ⊤).inv ((Scheme.ΓSpecIso A).inv (coords m))) =
        projChartCoord k N α m := by
    have himg : j ''ᵁ ⊤ = projChartOpen k N α := by
      rw [Scheme.Hom.image_top_eq_opensRange, hjRange]
    have hawayComp : ∀ e, Proj.awayToSection (symGrading k N) (projCoord k N α) ≫
        j.appLE (projChartOpen k N α) ⊤ e = (Scheme.ΓSpecIso A).inv := by
      intro e
      have hIso := (Proj.basicOpenIsoAway (symGrading k N) (projCoord k N α)
        (projCoord_mem k N α) Nat.one_pos).isIso_hom
      rw [Proj.basicOpenIsoAway_hom] at hIso
      let _ := hIso
      rw [← IsIso.eq_inv_comp, Iso.eq_comp_inv]
      refine IsIso.eq_inv_of_inv_hom_id ?_
      rw [← cancel_mono (projChartOpen k N α).topIso.inv]
      simp only [Category.assoc, Category.id_comp]
      rw [← Proj.basicOpenToSpec_app_top,
        ← Proj.basicOpenIsoSpec_hom (symGrading k N) (projCoord k N α)
          (projCoord_mem k N α) Nat.one_pos, Scheme.Hom.app_eq_appLE]
      refine (Scheme.Hom.appLE_comp_appLE _ j _ ⊤ _ e le_rfl).trans ?_
      simp only [j, Proj.awayι, Iso.hom_inv_id_assoc]
      rfl
    have happ : (j.appIso ⊤).hom (P.presheaf.map (eqToHom himg).op (projChartCoord k N α m)) =
        (Scheme.ΓSpecIso A).inv (coords m) := by
      rw [Scheme.Hom.appIso_hom',
        ← CommRingCat.comp_apply (P.presheaf.map (eqToHom himg).op), Scheme.Hom.map_appLE',
        show projChartCoord k N α m =
          Proj.awayToSection (symGrading k N) (projCoord k N α) (coords m) from rfl,
        ← CommRingCat.comp_apply (Proj.awayToSection (symGrading k N) (projCoord k N α)),
        hawayComp]
      rw [← himg]
      exact (Scheme.Hom.preimage_image_eq j ⊤).ge
    have hinv : (j.appIso ⊤).inv ((Scheme.ΓSpecIso A).inv (coords m)) =
        P.presheaf.map (eqToHom himg).op (projChartCoord k N α m) := by
      rw [← happ, Iso.hom_inv_id_apply]
    rw [hinv]
    exact scheme_presheaf_map_eqToHom_cancel himg (projChartCoord k N α m)
  exact spec_chartOmega_smul_bijective k j (projChartOpen k N α) hjRange
    (projAwayKaehlerBasis k N α) (α : ℕ) coords (projAwayKaehlerBasis_apply k N α)
    (projChartCoord k N α) hcoord V hV

/-- Given two line bundles `L₁, L₂` on an arbitrary scheme `X` with matching local generators
`e₁, e₂` over an open cover `U` and identical overlap cocycles `g`, glue
`a • e₁ i ↦ a • e₂ i` into a morphism `L₁ ⟶ L₂` on every `V ⊓ U i`. -/
private def homOfMatchingTrivializations {X : Scheme.{u}} {ι : Type*}
    (L₁ L₂ : X.Modules) (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (e₁ : ∀ i, Γ(L₁, U i)) (e₂ : ∀ i, Γ(L₂, U i)) (g : ∀ i j, Γ(X, U i ⊓ U j))
    (he₁_bij : ∀ i (V : X.Opens) (hV : V ≤ U i),
      Function.Bijective (fun a : Γ(X, V) ↦ a • L₁.presheaf.map (homOfLE hV).op (e₁ i)))
    (he₁_ov : ∀ i j,
      L₁.presheaf.map (homOfLE inf_le_right).op (e₁ j) =
        g i j • L₁.presheaf.map (homOfLE inf_le_left).op (e₁ i))
    (he₂_ov : ∀ i j,
      L₂.presheaf.map (homOfLE inf_le_right).op (e₂ j) =
        g i j • L₂.presheaf.map (homOfLE inf_le_left).op (e₂ i)) :
    { f : L₁ ⟶ L₂ // ∀ (V : X.Opens) (i : ι) (s : Γ(L₁, V)) (a : Γ(X, V ⊓ U i)),
      a • L₁.presheaf.map (homOfLE inf_le_right).op (e₁ i) =
        L₁.presheaf.map (homOfLE inf_le_left).op s →
      L₂.presheaf.map (homOfLE inf_le_left).op (f.app V s) =
        a • L₂.presheaf.map (homOfLE inf_le_right).op (e₂ i) } := by
  let e₁Equiv (i : ι) (V : X.Opens) (hV : V ≤ U i) : Γ(X, V) ≃ₗ[Γ(X, V)] Γ(L₁, V) :=
    LinearEquiv.ofBijective
      { toFun := fun a ↦ a • L₁.presheaf.map (homOfLE hV).op (e₁ i)
        map_add' := fun a b ↦ add_smul a b _
        map_smul' := fun r a ↦ mul_smul r a _ }
      (he₁_bij i V hV)
  have hcov (V : X.Opens) : V ≤ ⨆ i, V ⊓ U i := by
    rw [← inf_iSup_eq, hU, inf_top_eq]
  have he₁_res (W : X.Opens) (i j : ι) (hW : W ≤ U i ⊓ U j) :
      L₁.presheaf.map (homOfLE (hW.trans inf_le_right)).op (e₁ j) =
        X.presheaf.map (homOfLE hW).op (g i j) •
          L₁.presheaf.map (homOfLE (hW.trans inf_le_left)).op (e₁ i) := by
    have h := congrArg (L₁.presheaf.map (homOfLE hW).op) (he₁_ov i j)
    rw [Scheme.Modules.map_smul, presheaf_map_comp_apply L₁, presheaf_map_comp_apply L₁] at h
    exact h
  have he₂_res (W : X.Opens) (i j : ι) (hW : W ≤ U i ⊓ U j) :
      L₂.presheaf.map (homOfLE (hW.trans inf_le_right)).op (e₂ j) =
        X.presheaf.map (homOfLE hW).op (g i j) •
          L₂.presheaf.map (homOfLE (hW.trans inf_le_left)).op (e₂ i) := by
    have h := congrArg (L₂.presheaf.map (homOfLE hW).op) (he₂_ov i j)
    rw [Scheme.Modules.map_smul, presheaf_map_comp_apply L₂, presheaf_map_comp_apply L₂] at h
    exact h
  let coord (V : X.Opens) (i : ι) (s : Γ(L₁, V)) : Γ(X, V ⊓ U i) :=
    (e₁Equiv i (V ⊓ U i) inf_le_right).symm (L₁.presheaf.map (homOfLE inf_le_left).op s)
  let piece (V : X.Opens) (s : Γ(L₁, V)) (i : ι) : Γ(L₂, V ⊓ U i) :=
    coord V i s • L₂.presheaf.map (homOfLE inf_le_right).op (e₂ i)
  have hpiece_compat (V : X.Opens) (s : Γ(L₁, V)) :
      TopCat.Presheaf.IsCompatible L₂.presheaf (fun i ↦ V ⊓ U i) (piece V s) := by
    intro i j
    let W := (V ⊓ U i) ⊓ (V ⊓ U j)
    have hWij : W ≤ U i ⊓ U j :=
      le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    have hcoord_ov :
        X.presheaf.map (homOfLE (inf_le_left : W ≤ V ⊓ U i)).op (coord V i s) =
          X.presheaf.map (homOfLE (inf_le_right : W ≤ V ⊓ U j)).op (coord V j s) *
            X.presheaf.map (homOfLE hWij).op (g i j) := by
      apply (e₁Equiv i W (hWij.trans inf_le_left)).injective
      change X.presheaf.map (homOfLE (inf_le_left : W ≤ V ⊓ U i)).op (coord V i s) •
          L₁.presheaf.map (homOfLE (hWij.trans inf_le_left)).op (e₁ i) =
        (X.presheaf.map (homOfLE (inf_le_right : W ≤ V ⊓ U j)).op (coord V j s) *
          X.presheaf.map (homOfLE hWij).op (g i j)) •
            L₁.presheaf.map (homOfLE (hWij.trans inf_le_left)).op (e₁ i)
      rw [mul_smul, ← he₁_res W i j hWij]
      have hA :
          X.presheaf.map (homOfLE (inf_le_left : W ≤ V ⊓ U i)).op (coord V i s) •
            L₁.presheaf.map (homOfLE (hWij.trans inf_le_left)).op (e₁ i) =
          L₁.presheaf.map (homOfLE (inf_le_left : W ≤ V ⊓ U i)).op
            (L₁.presheaf.map (homOfLE inf_le_left).op s) := by
        rw [← presheaf_map_comp_apply L₁ (inf_le_left : W ≤ V ⊓ U i) inf_le_right,
          ← Scheme.Modules.map_smul]
        exact congrArg (L₁.presheaf.map (homOfLE inf_le_left).op)
          ((e₁Equiv i (V ⊓ U i) inf_le_right).apply_symm_apply _)
      have hB :
          X.presheaf.map (homOfLE (inf_le_right : W ≤ V ⊓ U j)).op (coord V j s) •
            L₁.presheaf.map (homOfLE (hWij.trans inf_le_right)).op (e₁ j) =
          L₁.presheaf.map (homOfLE (inf_le_right : W ≤ V ⊓ U j)).op
            (L₁.presheaf.map (homOfLE inf_le_left).op s) := by
        rw [← presheaf_map_comp_apply L₁ (inf_le_right : W ≤ V ⊓ U j) inf_le_right,
          ← Scheme.Modules.map_smul]
        exact congrArg (L₁.presheaf.map (homOfLE inf_le_right).op)
          ((e₁Equiv j (V ⊓ U j) inf_le_right).apply_symm_apply _)
      exact hA.trans ((presheaf_map_comp_eq L₁ _ _ _ _ s).trans hB.symm)
    change L₂.presheaf.map (homOfLE inf_le_left).op (piece V s i) =
      L₂.presheaf.map (homOfLE inf_le_right).op (piece V s j)
    dsimp only [piece]
    rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul,
      presheaf_map_comp_apply L₂, presheaf_map_comp_apply L₂,
      hcoord_ov, mul_smul, ← he₂_res W i j hWij]
  let S₂ : TopCat.Sheaf Ab X := ⟨L₂.presheaf, L₂.isSheaf⟩
  let glue (V : X.Opens) (s : Γ(L₁, V)) : Γ(L₂, V) :=
    (S₂.existsUnique_gluing' (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left)
      (hcov V) (piece V s) (hpiece_compat V s)).choose
  have hglue_spec (V : X.Opens) (s : Γ(L₁, V)) (i : ι) :
      L₂.presheaf.map (homOfLE inf_le_left).op (glue V s) = piece V s i :=
    (S₂.existsUnique_gluing' (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left)
      (hcov V) (piece V s) (hpiece_compat V s)).choose_spec.1 i
  have hglue_add (V : X.Opens) (s₁ s₂ : Γ(L₁, V)) :
      glue V (s₁ + s₂) = glue V s₁ + glue V s₂ := by
    refine S₂.eq_of_locally_eq' (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left)
      (hcov V) _ _ fun i ↦ ?_
    change L₂.presheaf.map (homOfLE inf_le_left).op (glue V (s₁ + s₂)) =
      L₂.presheaf.map (homOfLE inf_le_left).op (glue V s₁ + glue V s₂)
    rw [map_add, hglue_spec, hglue_spec, hglue_spec]
    simp only [piece, coord, map_add, add_smul]
  have hglue_smul (V : X.Opens) (r : Γ(X, V)) (s : Γ(L₁, V)) :
      glue V (r • s) = r • glue V s := by
    refine S₂.eq_of_locally_eq' (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left)
      (hcov V) _ _ fun i ↦ ?_
    change L₂.presheaf.map (homOfLE inf_le_left).op (glue V (r • s)) =
      L₂.presheaf.map (homOfLE inf_le_left).op (r • glue V s)
    rw [Scheme.Modules.map_smul, hglue_spec, hglue_spec]
    dsimp only [piece, coord]
    rw [Scheme.Modules.map_smul, map_smul, smul_assoc]
  have hglue_nat {U' V' : X.Opens} (ι' : V' ⟶ U') (s : Γ(L₁, U')) :
      L₂.presheaf.map ι'.op (glue U' s) = glue V' (L₁.presheaf.map ι'.op s) := by
    refine S₂.eq_of_locally_eq' (fun i ↦ V' ⊓ U i) V' (fun _ ↦ homOfLE inf_le_left)
      (hcov V') _ _ fun i ↦ ?_
    change L₂.presheaf.map (homOfLE inf_le_left).op (L₂.presheaf.map ι'.op (glue U' s)) =
      L₂.presheaf.map (homOfLE inf_le_left).op (glue V' (L₁.presheaf.map ι'.op s))
    rw [hglue_spec]
    have hle : V' ⊓ U i ≤ U' ⊓ U i := inf_le_inf_right _ ι'.le
    have h1 : L₂.presheaf.map (homOfLE inf_le_left).op (L₂.presheaf.map ι'.op (glue U' s)) =
        L₂.presheaf.map (homOfLE hle).op
          (L₂.presheaf.map (homOfLE inf_le_left).op (glue U' s)) :=
      presheaf_map_comp_eq L₂ _ _ _ _ _
    rw [h1, hglue_spec]
    dsimp only [piece]
    rw [Scheme.Modules.map_smul, presheaf_map_comp_apply L₂]
    congr 1
    apply (e₁Equiv i (V' ⊓ U i) inf_le_right).injective
    change X.presheaf.map (homOfLE hle).op (coord U' i s) •
        L₁.presheaf.map (homOfLE inf_le_right).op (e₁ i) =
      (e₁Equiv i (V' ⊓ U i) inf_le_right) (coord V' i (L₁.presheaf.map ι'.op s))
    rw [LinearEquiv.apply_symm_apply,
      ← presheaf_map_comp_apply L₁ hle inf_le_right,
      ← Scheme.Modules.map_smul]
    have hU' : coord U' i s • L₁.presheaf.map (homOfLE inf_le_right).op (e₁ i) =
        L₁.presheaf.map (homOfLE inf_le_left).op s :=
      (e₁Equiv i (U' ⊓ U i) inf_le_right).apply_symm_apply _
    rw [hU']
    exact presheaf_map_comp_eq L₁ _ _ _ _ s
  refine ⟨⟨{
    app := fun V ↦ ModuleCat.ofHom
      { toFun := glue V.unop
        map_add' := hglue_add V.unop
        map_smul' := hglue_smul V.unop }
    naturality := fun {U' V'} ι' ↦ by
      ext s
      exact (hglue_nat ι'.unop s).symm }⟩, ?_⟩
  intro V i s a ha
  change L₂.presheaf.map (homOfLE inf_le_left).op (glue V s) =
    a • L₂.presheaf.map (homOfLE inf_le_right).op (e₂ i)
  rw [hglue_spec]
  dsimp only [piece]
  congr 1
  exact (e₁Equiv i (V ⊓ U i) inf_le_right).symm_apply_eq.mpr ha.symm

/-- Two line bundles on an arbitrary scheme `X` with matching local trivializations and identical
overlap cocycles are isomorphic. -/
private def isoOfMatchingTrivializations {X : Scheme.{u}} {ι : Type*}
    (L₁ L₂ : X.Modules) (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (e₁ : ∀ i, Γ(L₁, U i)) (e₂ : ∀ i, Γ(L₂, U i)) (g : ∀ i j, Γ(X, U i ⊓ U j))
    (he₁_bij : ∀ i (V : X.Opens) (hV : V ≤ U i),
      Function.Bijective (fun a : Γ(X, V) ↦ a • L₁.presheaf.map (homOfLE hV).op (e₁ i)))
    (he₂_bij : ∀ i (V : X.Opens) (hV : V ≤ U i),
      Function.Bijective (fun a : Γ(X, V) ↦ a • L₂.presheaf.map (homOfLE hV).op (e₂ i)))
    (he₁_ov : ∀ i j,
      L₁.presheaf.map (homOfLE inf_le_right).op (e₁ j) =
        g i j • L₁.presheaf.map (homOfLE inf_le_left).op (e₁ i))
    (he₂_ov : ∀ i j,
      L₂.presheaf.map (homOfLE inf_le_right).op (e₂ j) =
        g i j • L₂.presheaf.map (homOfLE inf_le_left).op (e₂ i)) :
    L₁ ≅ L₂ := by
  let f := homOfMatchingTrivializations L₁ L₂ U hU e₁ e₂ g he₁_bij he₁_ov he₂_ov
  let fInv := homOfMatchingTrivializations L₂ L₁ U hU e₂ e₁ g he₂_bij he₂_ov he₁_ov
  have hcov (V : X.Opens) : V ≤ ⨆ i, V ⊓ U i := by
    rw [← inf_iSup_eq, hU, inf_top_eq]
  refine ⟨f.1, fInv.1, ?_, ?_⟩
  · ext V s
    let S₁ : TopCat.Sheaf Ab X := ⟨L₁.presheaf, L₁.isSheaf⟩
    refine S₁.eq_of_locally_eq' (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left)
      (hcov V) _ _ fun i ↦ ?_
    obtain ⟨a, ha⟩ := (he₁_bij i (V ⊓ U i) inf_le_right).2
      (L₁.presheaf.map (homOfLE inf_le_left).op s)
    dsimp only at ha
    change L₁.presheaf.map (homOfLE inf_le_left).op (fInv.1.app V (f.1.app V s)) =
      L₁.presheaf.map (homOfLE inf_le_left).op s
    rw [fInv.2 V i (f.1.app V s) a (f.2 V i s a ha).symm, ha]
  · ext V t
    let S₂ : TopCat.Sheaf Ab X := ⟨L₂.presheaf, L₂.isSheaf⟩
    refine S₂.eq_of_locally_eq' (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left)
      (hcov V) _ _ fun i ↦ ?_
    obtain ⟨a, ha⟩ := (he₂_bij i (V ⊓ U i) inf_le_right).2
      (L₂.presheaf.map (homOfLE inf_le_left).op t)
    dsimp only at ha
    change L₂.presheaf.map (homOfLE inf_le_left).op (f.1.app V (fInv.1.app V t)) =
      L₂.presheaf.map (homOfLE inf_le_left).op t
    rw [f.2 V i (fInv.1.app V t) a (fInv.2 V i t a ha).symm, ha]

/-- **Canonical sheaf of projective `N`-space**: for `P = Proj (Sym_k (Fin (N + 1) → k))`,
`𝒪_P(-N - 1) ≅ ω_{P/k}` as `𝒪_P`-modules. -/
def omegaProjIso :
    let _ := SmoothOfRelativeDimension.smooth N (Proj (symGrading k N) ↘ Spec (.of k))
    Proj.twistingSheaf (symGrading k N) (-(N : ℤ) - 1) ≅
      (canonicalSheaf k (Proj (symGrading k N))).obj := by
  let P := Proj (symGrading k N)
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let L₁ := Proj.twistingSheaf (symGrading k N) (-(N : ℤ) - 1)
  let L₂ := extPowObj (P.relativeDifferentials k) N
  let eL₁L₂ : L₁ ≅ L₂ := isoOfMatchingTrivializations L₁ L₂
    (projChartOpen k N) (iSup_projChartOpen_eq_top k N)
    (fun α ↦ Proj.twistingSheaf.chartGenerator (-(N : ℤ) - 1) (projCoord k N α)
      (projCoord_mem k N α) (projChartOpen k N α) le_rfl)
    (projChartOmega k N)
    (fun α β ↦ (projChartRatio k N α β) ^ (N + 1))
    (fun α V hV ↦ by
      have hres := Proj.twistingSheaf.res_chartGenerator (-(N : ℤ) - 1) (projCoord k N α)
        (projCoord_mem k N α) (projChartOpen k N α) le_rfl (homOfLE hV)
      have hfn : (fun a : Γ(P, V) ↦ a • L₁.presheaf.map (homOfLE hV).op
            (Proj.twistingSheaf.chartGenerator (-(N : ℤ) - 1) (projCoord k N α)
              (projCoord_mem k N α) (projChartOpen k N α) le_rfl)) =
          Proj.twistingSheaf.chartSectionsLinearEquiv (-(N : ℤ) - 1) (projCoord k N α)
            (projCoord_mem k N α) V hV := by
        funext a
        rw [hres, Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
      rw [hfn]
      exact (Proj.twistingSheaf.chartSectionsLinearEquiv (-(N : ℤ) - 1) (projCoord k N α)
        (projCoord_mem k N α) V hV).bijective)
    (projChartOmega_smul_bijective k N)
    (chartGenerator_neg_succ_overlap k N)
    (projChartOmega_overlap k N)
  let eL₂Det : L₂ ≅
      ((FiniteLocallyFreeSheaf.determinant P N).obj
        (fixedRankRelativeDifferentials k P N)).obj :=
    eqToIso (by
      change extPowObj (P.relativeDifferentials k) N =
        ((FiniteLocallyFreeSheaf.determinant P N).obj
          (fixedRankRelativeDifferentials k P N)).obj
      rw [FiniteLocallyFreeSheaf.determinant_obj_obj, fixedRankRelativeDifferentials_obj,
        FiniteLocallyFreeSheaf.relativeDifferentials_obj])
  exact eL₁L₂ ≪≫ eL₂Det ≪≫
    ((SheafOfModules.isInvertible P).ι.mapIso (canonicalSheafIsoDeterminant k P N)).symm

end CanonicalProj

end AlgebraicGeometry.SerreDualityProof

end
