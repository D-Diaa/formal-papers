module

public import PaperLib.RingTheory.CyclicCohomology.PrismHomotopy
public import TauCeti.RingTheory.CyclicCohomology.ExactSequence

/-!
# Matrix Morita Invariance of Hochschild and Cyclic Cohomology

Building on Loday's matrix prism contracting homotopy (`PrismHomotopy`), this module establishes
matrix Morita invariance for Hochschild cohomology `HH^n`, total cyclic bicomplex cohomology
`H^n(Tot)`, and cyclic cohomology `HC^n` over a finite nonempty index type `ι`, together with
independence of the chosen diagonal corner `r : ι` and a concrete non-vacuity witness on
`Matrix (Fin 2) (Fin 2) ℤ`.

## Main declarations

* `TauCeti.hochschildCohomology.matrixExtension`,
  `TauCeti.hochschildCohomology.matrixCornerPullback`,
  `TauCeti.hochschildCohomology.matrixMoritaEquiv`.
* `TauCeti.matrixCochainExtension_barCoboundary`, `TauCeti.matrixCyclicTotalCochains`,
  `TauCeti.matrixCyclicTotalComplex`, `TauCeti.cyclicTotalHomologyMatrixEquiv`.
* `TauCeti.cyclicCohomology.matrixMoritaEquiv`, `TauCeti.cyclicCohomology.matrixMoritaEquivZero`,
  `TauCeti.cyclicCohomology.matrixMoritaEquivOne`,
  `TauCeti.cyclicCohomology.matrixMoritaEquivOfRat`,
  `TauCeti.cyclicCohomology.matrixMoritaEquivZero_fin_two_int_ne_zero`.
-/

public section

open CategoryTheory
open scoped BigOperators

namespace TauCeti

/-! ### Matrix Morita isomorphism on Hochschild cohomology -/

section HochschildMorita

section Cocycles
variable {R A M ι : Type*} [Semiring R] [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] [AddCommGroup M] [Module R M] [SMulCommClass R R M] [Fintype ι]

/-- Matrix extension maps Hochschild cocycles to Hochschild cocycles. -/
theorem matrixCochainExtension_mem_hochschildCocycles {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M}
    (hφ : φ ∈ hochschildCocycles R A M n) :
    matrixCochainExtension ι n φ ∈ hochschildCocycles R (Matrix ι ι A) M n := by
  rw [mem_hochschildCocycles_iff] at hφ ⊢
  rw [← matrixCochainExtension_hochschildCoboundary, hφ, map_zero]

/-- Corner pullback maps Hochschild cocycles to Hochschild cocycles. -/
theorem matrixCornerCochainPullback_mem_hochschildCocycles [DecidableEq ι] (r : ι) {n : ℕ}
    {Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ Matrix ι ι A) M}
    (hΨ : Ψ ∈ hochschildCocycles R (Matrix ι ι A) M n) :
    matrixCornerCochainPullback r n Ψ ∈ hochschildCocycles R A M n := by
  rw [mem_hochschildCocycles_iff] at hΨ ⊢
  rw [hochschildCoboundary_matrixCornerCochainPullback, hΨ, map_zero]
end Cocycles

namespace hochschildCohomology

section NonUnital
variable {R A M ι : Type*} [CommRing R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M] [Fintype ι]

variable (M ι) in
/-- The `R`-linear map `HH^n(A; M) →ₗ[R] HH^n(Matrix ι ι A; M)` induced by `φ ↦ φ # Tr`. -/
noncomputable def matrixExtension (n : ℕ) :
    hochschildCohomology R A M n →ₗ[R] hochschildCohomology R (Matrix ι ι A) M n :=
  desc n (mk R (Matrix ι ι A) M n ∘ₗ
      (matrixCochainExtension ι n).restrict fun _ ↦ matrixCochainExtension_mem_hochschildCocycles)
    fun φ hφ ↦ (mk_eq_zero_iff R (Matrix ι ι A) M n _).2 <| by
      change matrixCochainExtension ι n φ.1 ∈ _
      cases n with
      | zero => rw [hochschildCoboundaries_zero, Submodule.mem_bot] at hφ ⊢; rw [hφ, map_zero]
      | succ n =>
        obtain ⟨ψ, hψ⟩ := mem_hochschildCoboundaries_succ_iff.1 hφ
        exact mem_hochschildCoboundaries_succ_iff.2 ⟨matrixCochainExtension ι n ψ, by
          rw [← matrixCochainExtension_hochschildCoboundary, hψ]⟩

/-- Action of `hochschildCohomology.matrixExtension` on the class of a Hochschild cocycle. -/
@[simp] theorem matrixExtension_mk {n : ℕ} (φ : hochschildCocycles R A M n) :
    matrixExtension M ι n (mk R A M n φ) = mk R (Matrix ι ι A) M n
      ⟨matrixCochainExtension ι n φ.1, matrixCochainExtension_mem_hochschildCocycles φ.2⟩ :=
  desc_mk _ _ _ φ

variable (M) in
/-- The `R`-linear map `HH^n(Matrix ι ι A; M) →ₗ[R] HH^n(A; M)` induced by `ι_r^*`. -/
noncomputable def matrixCornerPullback [DecidableEq ι] (r : ι) (n : ℕ) :
    hochschildCohomology R (Matrix ι ι A) M n →ₗ[R] hochschildCohomology R A M n :=
  desc n (mk R A M n ∘ₗ (matrixCornerCochainPullback r n).restrict
      fun _ ↦ matrixCornerCochainPullback_mem_hochschildCocycles r)
    fun Ψ hΨ ↦ (mk_eq_zero_iff R A M n _).2 <| by
      change matrixCornerCochainPullback r n Ψ.1 ∈ _
      cases n with
      | zero => rw [hochschildCoboundaries_zero, Submodule.mem_bot] at hΨ ⊢; rw [hΨ, map_zero]
      | succ n =>
        obtain ⟨Φ, hΦ⟩ := mem_hochschildCoboundaries_succ_iff.1 hΨ
        exact mem_hochschildCoboundaries_succ_iff.2 ⟨matrixCornerCochainPullback r n Φ, by
          rw [hochschildCoboundary_matrixCornerCochainPullback, hΦ]⟩

/-- Action of `hochschildCohomology.matrixCornerPullback` on the class of a Hochschild cocycle. -/
@[simp] theorem matrixCornerPullback_mk [DecidableEq ι] (r : ι) {n : ℕ}
    (Ψ : hochschildCocycles R (Matrix ι ι A) M n) :
    matrixCornerPullback M r n (mk R (Matrix ι ι A) M n Ψ) = mk R A M n
      ⟨matrixCornerCochainPullback r n Ψ.1,
        matrixCornerCochainPullback_mem_hochschildCocycles r Ψ.2⟩ :=
  desc_mk _ _ _ Ψ

/-- Corner pullback is a left inverse to matrix extension on Hochschild cohomology. -/
@[simp] theorem matrixCornerPullback_comp_matrixExtension [DecidableEq ι] (r : ι) (n : ℕ) :
    matrixCornerPullback (R := R) (A := A) M r n ∘ₗ matrixExtension M ι n = LinearMap.id := by
  ext φ; simp only [LinearMap.comp_apply, matrixExtension_mk, matrixCornerPullback_mk,
    LinearMap.id_apply]
  exact congrArg (mk R A M n)
    (Subtype.ext (matrixCornerCochainPullback_matrixCochainExtension r n φ.1))
end NonUnital

section Unital
variable {R A M ι : Type*} [CommRing R] [Semiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M] [Fintype ι]

/-- For unital `A`, matrix extension composed with corner pullback is `id` on `HH^n`. -/
@[simp] theorem matrixExtension_comp_matrixCornerPullback [DecidableEq ι] (r : ι) (n : ℕ) :
    matrixExtension (R := R) (A := A) M ι n ∘ₗ matrixCornerPullback M r n = LinearMap.id := by
  ext Ψ; simp only [LinearMap.comp_apply, matrixCornerPullback_mk, matrixExtension_mk,
    LinearMap.id_apply]; rw [mk_eq_mk_iff]
  have hΨ : hochschildCoboundary R (Matrix ι ι A) M n Ψ.1 = 0 := mem_hochschildCocycles_iff.1 Ψ.2
  cases n with
  | zero =>
    have h0 := matrixPrismHomotopy_hochschildCoboundary_zero r Ψ.1
    rw [hΨ, map_zero, eq_comm, sub_eq_zero] at h0
    rw [hochschildCoboundaries_zero, Submodule.mem_bot]; exact sub_eq_zero.2 h0.symm
  | succ n =>
    have hn := hochschildCoboundary_matrixPrismHomotopy_add r n Ψ.1
    rw [hΨ, map_zero, add_zero] at hn
    exact mem_hochschildCoboundaries_succ_iff.2 ⟨-matrixPrismHomotopy r n Ψ.1, by
      change hochschildCoboundary R (Matrix ι ι A) M n (-matrixPrismHomotopy r n Ψ.1) = _
      rw [map_neg, hn, neg_sub]⟩

/-- On Hochschild cohomology of a unital algebra, `matrixCornerPullback` is independent of `r`. -/
theorem matrixCornerPullback_eq [DecidableEq ι] (r s : ι) (n : ℕ) :
    matrixCornerPullback (R := R) (A := A) M r n = matrixCornerPullback M s n := by
  refine LinearMap.ext fun c ↦ ?_
  have h1 := LinearMap.congr_fun
    (matrixCornerPullback_comp_matrixExtension (R := R) (A := A) (M := M) r n)
    (matrixCornerPullback M s n c)
  have h2 := LinearMap.congr_fun
    (matrixExtension_comp_matrixCornerPullback (R := R) (A := A) (M := M) s n) c
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2; rwa [h2] at h1

variable (R A M ι) in
/-- **Matrix Morita isomorphism on Hochschild cohomology** for unital `A` and nonempty `ι`. -/
noncomputable def matrixMoritaEquiv [Nonempty ι] (n : ℕ) :
    hochschildCohomology R A M n ≃ₗ[R] hochschildCohomology R (Matrix ι ι A) M n := by
  classical
  exact LinearEquiv.ofLinearMap (matrixExtension M ι n)
    (matrixCornerPullback M (Classical.arbitrary ι) n)
    (matrixExtension_comp_matrixCornerPullback (Classical.arbitrary ι) n)
    (matrixCornerPullback_comp_matrixExtension (Classical.arbitrary ι) n)

/-- Applying `hochschildCohomology.matrixMoritaEquiv` agrees with `matrixExtension`. -/
@[simp] theorem matrixMoritaEquiv_apply [Nonempty ι] (n : ℕ) (c : hochschildCohomology R A M n) :
    matrixMoritaEquiv R A M ι n c = matrixExtension M ι n c := (rfl)

/-- The inverse of `hochschildCohomology.matrixMoritaEquiv` equals diagonal corner pullback
along any `r : ι`. -/
theorem matrixMoritaEquiv_symm_apply [DecidableEq ι] [Nonempty ι] (r : ι) (n : ℕ)
    (c : hochschildCohomology R (Matrix ι ι A) M n) :
    (matrixMoritaEquiv R A M ι n).symm c = matrixCornerPullback M r n c := by
  apply (matrixMoritaEquiv R A M ι n).injective
  rw [LinearEquiv.apply_symm_apply, matrixMoritaEquiv_apply]
  exact (LinearMap.congr_fun (matrixExtension_comp_matrixCornerPullback r n) c).symm

variable (M ι) in
/-- Matrix extension is bijective on Hochschild cohomology for nonempty `ι`. -/
theorem bijective_matrixExtension [Nonempty ι] (n : ℕ) :
    Function.Bijective (matrixExtension (R := R) (A := A) M ι n) := by
  rw [show (matrixExtension (R := R) (A := A) M ι n : _ → _) = matrixMoritaEquiv R A M ι n from
    funext fun c ↦ (matrixMoritaEquiv_apply n c).symm]
  exact (matrixMoritaEquiv R A M ι n).bijective
end Unital

end hochschildCohomology
end HochschildMorita

/-! ### Matrix Morita isomorphism on the total cyclic bicomplex -/

section BarCoboundary
variable {R A M ι : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]
  [SMulCommClass R R M] [Fintype ι]

/-- Matrix extension commutes with the bar coboundary `b'`. -/
theorem matrixCochainExtension_barCoboundary (n : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    matrixCochainExtension ι (n + 1) (barCoboundary R A M n φ) =
      barCoboundary R (Matrix ι ι A) M n (matrixCochainExtension ι n φ) := by
  have h1 := matrixCochainExtension_hochschildCoboundary ι n φ
  rw [hochschildCoboundary_eq_barCoboundary_add (R := R) (A := A) (M := M) (n := n) φ, map_add,
    map_zsmul, matrixCochainExtension_hochschildCoface ι n (Fin.last (n + 1)) φ,
    hochschildCoboundary_eq_barCoboundary_add (R := R) (A := Matrix ι ι A) (M := M) (n := n)
      (matrixCochainExtension ι n φ)] at h1
  exact add_right_cancel h1
end BarCoboundary

section TotalBicomplex
universe u

section HorizontalCochains
variable (R : Type*) (A : Type u) (M : Type*) (ι : Type u) [CommRing R] [AddCommMonoid A]
  [Module R A] [AddCommGroup M] [Module R M] [Fintype ι]

/-- Row-by-row matrix extension `Tot^m(A; M) →ₗ[R] Tot^m(Matrix ι ι A; M)` on total cochains. -/
noncomputable def matrixCyclicTotalCochains (m : ℕ) :
    cyclicTotalCochains R A M m →ₗ[R] cyclicTotalCochains R (Matrix ι ι A) M m where
  toFun x := ⟨fun q ↦ matrixCochainExtension ι q (x.1 q),
    mem_cyclicTotalCochains_iff.2 fun q hq ↦ by
      rw [coe_cyclicTotalCochains_apply_of_lt x hq, map_zero]⟩
  map_add' x y := Subtype.ext <| funext fun q ↦ map_add (matrixCochainExtension ι q) (x.1 q) (y.1 q)
  map_smul' c x := Subtype.ext <| funext fun q ↦ map_smul (matrixCochainExtension ι q) c (x.1 q)

/-- Explicit row-wise formula for `matrixCyclicTotalCochains`. -/
theorem matrixCyclicTotalCochains_def (m : ℕ) (x : cyclicTotalCochains R A M m) :
    (matrixCyclicTotalCochains R A M ι m x).1 = fun q ↦ matrixCochainExtension ι q (x.1 q) := (rfl)

/-- Row-`q` component of `matrixCyclicTotalCochains R A M ι m x`. -/
@[simp, grind =] theorem coe_matrixCyclicTotalCochains_apply {m : ℕ}
    (x : cyclicTotalCochains R A M m) (q : ℕ) :
    (matrixCyclicTotalCochains R A M ι m x :
      ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin (k + 1) ↦ Matrix ι ι A) M) q =
      matrixCochainExtension ι q (x.1 q) := (rfl)
end HorizontalCochains

section NonUnital
variable (R : Type*) (A : Type u) (M : Type*) (ι : Type u) [CommRing R] [NonUnitalSemiring A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]
  [Fintype ι]

/-- Row-by-row matrix extension commutes with the total differential of the cyclic bicomplex. -/
theorem cyclicTotalDifferential_matrixCyclicTotalCochains {m : ℕ}
    (x : cyclicTotalCochains R A M m) :
    cyclicTotalDifferential R (Matrix ι ι A) M m (matrixCyclicTotalCochains R A M ι m x) =
      matrixCyclicTotalCochains R A M ι (m + 1) (cyclicTotalDifferential R A M m x) := by
  have hh (p q : ℕ) (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) M) :
      matrixCochainExtension ι q (cyclicBicomplexHorizontal R A M p q φ) =
        cyclicBicomplexHorizontal R (Matrix ι ι A) M p q (matrixCochainExtension ι q φ) := by
    rcases Nat.even_or_odd p with hp | hp <;>
      simp [hp, matrixCochainExtension_cyclicOperator, matrixCochainExtension_cyclicNorm]
  have hv (p q : ℕ) (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) M) :
      matrixCochainExtension ι (q + 1) (cyclicBicomplexVertical R A M p q φ) =
        cyclicBicomplexVertical R (Matrix ι ι A) M p q (matrixCochainExtension ι q φ) := by
    rcases Nat.even_or_odd p with hp | hp <;>
      simp [hp, matrixCochainExtension_hochschildCoboundary, matrixCochainExtension_barCoboundary]
  apply Subtype.ext; funext q; cases q <;> simp [hv, hh]

/-- The cochain map `Tot(A; M) ⟶ Tot(Matrix ι ι A; M)` induced by row-by-row matrix extension. -/
noncomputable def matrixCyclicTotalComplex :
    cyclicTotalComplex R A M ⟶ cyclicTotalComplex R (Matrix ι ι A) M where
  f m := (cyclicTotalComplexXIso R A M m).hom ≫
    ModuleCat.ofHom (matrixCyclicTotalCochains R A M ι m) ≫
    (cyclicTotalComplexXIso R (Matrix ι ι A) M m).inv
  comm' := by
    rintro m _ rfl; refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    apply (ModuleCat.mono_iff_injective (cyclicTotalComplexXIso R (Matrix ι ι A) M (m + 1)).hom).1
      inferInstance
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, cyclicTotalComplex_d_apply,
      Iso.inv_hom_id_apply, ModuleCat.hom_ofHom]
    exact cyclicTotalDifferential_matrixCyclicTotalCochains R A M ι
      ((cyclicTotalComplexXIso R A M m).hom x)

/-- Under `cyclicTotalComplexXIso`, the degree-`m` component of `matrixCyclicTotalComplex` is
`matrixCyclicTotalCochains`. -/
@[reassoc, elementwise] theorem matrixCyclicTotalComplex_f (m : ℕ) :
    (matrixCyclicTotalComplex R A M ι).f m ≫
        (cyclicTotalComplexXIso R (Matrix ι ι A) M m).hom =
      (cyclicTotalComplexXIso R A M m).hom ≫
        ModuleCat.ofHom (matrixCyclicTotalCochains R A M ι m) := by simp [matrixCyclicTotalComplex]

/-- Action of `HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) m` on a total
cocycle class `cyclicTotalHomologyMk`. -/
@[simp] theorem homologyMap_matrixCyclicTotalComplex_mk {m : ℕ}
    (x : LinearMap.ker (cyclicTotalDifferential R A M m)) :
    HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) m
        (cyclicTotalHomologyMk R A M m x) =
      cyclicTotalHomologyMk R (Matrix ι ι A) M m
        ⟨matrixCyclicTotalCochains R A M ι m x.1, by
          rw [LinearMap.mem_ker, cyclicTotalDifferential_matrixCyclicTotalCochains,
            LinearMap.mem_ker.1 x.2, map_zero]⟩ := by
  have hx := (mem_ker_cyclicTotalDifferential_iff R A M m x.1).1 x.2
  rw [cyclicTotalHomologyMk_eq_homologyπ x ((cyclicTotalComplex R A M).moduleCatCyclesMk _ (m + 1)
      (CochainComplex.next ℕ m) hx) (by simp),
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  exact (cyclicTotalHomologyMk_eq_homologyπ _ _ (by simp [matrixCyclicTotalComplex_f_apply])).symm

/-- On total bicomplex cohomology, `matrixCyclicTotalComplex` intertwines `I : H^m(Tot) → HH^m`
with `hochschildCohomology.matrixExtension`. -/
theorem homologyMap_cyclicTotalComplexToHochschild_matrixCyclicTotalComplex (m : ℕ)
    (c : (cyclicTotalComplex R A M).homology m) :
    HomologicalComplex.homologyMap (cyclicTotalComplexToHochschild R (Matrix ι ι A) M) m
        (HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) m c) =
      hochschildCohomology.matrixExtension M ι m
        (HomologicalComplex.homologyMap (cyclicTotalComplexToHochschild R A M) m c) := by
  obtain ⟨x, rfl⟩ := cyclicTotalHomologyMk_surjective m c
  simp only [homologyMap_matrixCyclicTotalComplex_mk,
    homologyMap_cyclicTotalComplexToHochschild_cyclicTotalHomologyMk,
    hochschildCohomology.matrixExtension_mk]; congr 1

/-- On total bicomplex cohomology, `matrixCyclicTotalComplex` commutes with `S_Tot`. -/
@[reassoc] theorem homologyMap_matrixCyclicTotalComplex_comp_periodicity (m : ℕ) :
    HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) m ≫
        cyclicTotalHomologyPeriodicity R (Matrix ι ι A) M m =
      cyclicTotalHomologyPeriodicity R A M m ≫
        HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) (m + 2) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  obtain ⟨x, rfl⟩ := cyclicTotalHomologyMk_surjective m c
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, homologyMap_matrixCyclicTotalComplex_mk,
    cyclicTotalHomologyPeriodicity_cyclicTotalHomologyMk]
  exact congrArg _ (Subtype.ext (Subtype.ext (by ext q; simp)))
end NonUnital

section Unital
variable (R : Type*) (A : Type u) (M : Type*) (ι : Type u) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- On cohomology, `matrixCyclicTotalComplex` intertwines `HC^n → H^n(Tot)` with
`cyclicCohomology.matrixExtension`. -/
theorem homologyMap_matrixCyclicTotalComplex_comp_toTotal (n : ℕ) (c : cyclicCohomology R A M n) :
    HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) n
        (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n c) =
      HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R (Matrix ι ι A) M) n
        (cyclicCohomology.matrixExtension M ι n c) := by
  obtain ⟨φ, rfl⟩ := cyclicCohomology.mk_surjective R A M n c
  simp only [cyclicCohomology.matrixExtension_mk, homologyMap_cyclicCochainComplexToTotal_mk,
    homologyMap_matrixCyclicTotalComplex_mk]
  refine congrArg _ (Subtype.ext (Subtype.ext (funext fun q ↦ ?_)))
  rcases eq_or_ne q n with rfl | hqn <;> simp [Pi.single_eq_of_ne, *]

/-- On cohomology, `matrixCyclicTotalComplex` intertwines `B : HH^{m+1} → H^m(Tot)` with
`hochschildCohomology.matrixExtension`. -/
theorem cyclicTotalHomologyConnesB_matrixExtension (m : ℕ)
    (c : hochschildCohomology R A M (m + 1)) :
    cyclicTotalHomologyConnesB R (Matrix ι ι A) M m
        (hochschildCohomology.matrixExtension M ι (m + 1) c) =
      HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) m
        (cyclicTotalHomologyConnesB R A M m c) := by
  obtain ⟨φ, rfl⟩ := hochschildCohomology.mk_surjective R A M (m + 1) c
  simp only [hochschildCohomology.matrixExtension_mk, cyclicTotalHomologyConnesB_mk,
    homologyMap_matrixCyclicTotalComplex_mk]
  refine congrArg _ (Subtype.ext (Subtype.ext (funext fun q ↦ ?_)))
  rcases eq_or_ne q m with rfl | hqm <;>
    simp [matrixCochainExtension_connesB, Pi.single_eq_of_ne, *]
end Unital

section UnitalNoDecEq
variable (R : Type*) (A : Type u) (M : Type*) (ι : Type u) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Fintype ι]

/-- **Total cyclic bicomplex Morita theorem:** over any commutative ring `R` and finite nonempty
`ι`, `matrixCyclicTotalComplex` induces a bijection on total bicomplex cohomology in all degrees. -/
theorem bijective_homologyMap_matrixCyclicTotalComplex [Nonempty ι] (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) n) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      have hIA : Function.Bijective
          (HomologicalComplex.homologyMap (cyclicTotalComplexToHochschild R A M) 0) :=
        (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
      have hIM : Function.Bijective (HomologicalComplex.homologyMap
          (cyclicTotalComplexToHochschild R (Matrix ι ι A) M) 0) :=
        (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
      refine (Function.Bijective.of_comp_iff' hIM _).1 ?_
      rw [show (HomologicalComplex.homologyMap
          (cyclicTotalComplexToHochschild R (Matrix ι ι A) M) 0) ∘
        (HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) 0) =
        hochschildCohomology.matrixExtension M ι 0 ∘
          (HomologicalComplex.homologyMap (cyclicTotalComplexToHochschild R A M) 0) from
        funext (homologyMap_cyclicTotalComplexToHochschild_matrixCyclicTotalComplex R A M ι 0)]
      exact (hochschildCohomology.bijective_matrixExtension M ι 0).comp hIA
    | 1 =>
      have hHH1 := hochschildCohomology.bijective_matrixExtension (R := R) (A := A) M ι 1
      have hexA := exact_homologyMap_cyclicTotalComplexToHochschild_cyclicTotalHomologyConnesB
        (R := R) (A := A) (M := M) 0
      have hexM := exact_homologyMap_cyclicTotalComplexToHochschild_cyclicTotalHomologyConnesB
        (R := R) (A := Matrix ι ι A) (M := M) 0
      refine ⟨fun x y hxy ↦ injective_homologyMap_cyclicTotalComplexToHochschild_one (hHH1.1 ?_),
        fun y ↦ ?_⟩
      · rw [← homologyMap_cyclicTotalComplexToHochschild_matrixCyclicTotalComplex,
          ← homologyMap_cyclicTotalComplexToHochschild_matrixCyclicTotalComplex, hxy]
      · obtain ⟨w, hw⟩ := hHH1.2
          (HomologicalComplex.homologyMap (cyclicTotalComplexToHochschild R (Matrix ι ι A) M) 1 y)
        obtain ⟨x, rfl⟩ := (hexA w).1 <| (ih 0 Nat.zero_lt_one).1 <| by
          rw [← cyclicTotalHomologyConnesB_matrixExtension, hw, hexM.apply_apply_eq_zero, map_zero]
        exact ⟨x, injective_homologyMap_cyclicTotalComplexToHochschild_one <| by
          rw [homologyMap_cyclicTotalComplexToHochschild_matrixCyclicTotalComplex, hw]⟩
    | m + 2 =>
      let f₁ := (cyclicTotalHomologyConnesB R A M m).hom
      let f₂ := (cyclicTotalHomologyPeriodicity R A M m).hom
      let f₃ := (HomologicalComplex.homologyMap (cyclicTotalComplexToHochschild R A M) (m + 2)).hom
      let g₁ := (cyclicTotalHomologyConnesB R (Matrix ι ι A) M m).hom
      let g₂ := (cyclicTotalHomologyPeriodicity R (Matrix ι ι A) M m).hom
      let g₃ := (HomologicalComplex.homologyMap
        (cyclicTotalComplexToHochschild R (Matrix ι ι A) M) (m + 2)).hom
      let α₂ := (HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) m).hom
      let α₃ := (HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) (m + 2)).hom
      have hexM₁ : Function.Exact f₁ f₂ :=
        exact_cyclicTotalHomologyConnesB_cyclicTotalHomologyPeriodicity m
      have hexM₂ : Function.Exact f₂ f₃ :=
        exact_cyclicTotalHomologyPeriodicity_homologyMap_cyclicTotalComplexToHochschild R A M m
      have hexM₃ := exact_homologyMap_cyclicTotalComplexToHochschild_cyclicTotalHomologyConnesB
        (R := R) (A := A) (M := M) (m + 1)
      have hexN₁ : Function.Exact g₁ g₂ :=
        exact_cyclicTotalHomologyConnesB_cyclicTotalHomologyPeriodicity m
      have hexN₂ : Function.Exact g₂ g₃ :=
        exact_cyclicTotalHomologyPeriodicity_homologyMap_cyclicTotalComplexToHochschild
          R (Matrix ι ι A) M m
      have hexN₃ := exact_homologyMap_cyclicTotalComplexToHochschild_cyclicTotalHomologyConnesB
        (R := R) (A := Matrix ι ι A) (M := M) (m + 1)
      have hc₂ (x) : g₂ (α₂ x) = α₃ (f₂ x) := ConcreteCategory.congr_hom
        (homologyMap_matrixCyclicTotalComplex_comp_periodicity R A M ι m) x
      have hc₃ :=
        homologyMap_cyclicTotalComplexToHochschild_matrixCyclicTotalComplex R A M ι (m + 2)
      have h₂ := ih m (by omega)
      have h₄ := hochschildCohomology.bijective_matrixExtension (R := R) (A := A) M ι (m + 2)
      change Function.Bijective α₃
      refine ⟨(injective_iff_map_eq_zero _).2 fun x₃ hx₃ ↦ ?_, fun y₃ ↦ ?_⟩
      · obtain ⟨x₂, rfl⟩ := (hexM₂ x₃).1 (h₄.1 (by rw [← hc₃, hx₃, map_zero, map_zero]))
        obtain ⟨y₁, hy₁⟩ := (hexN₁ (α₂ x₂)).1 (by rw [hc₂, hx₃])
        obtain ⟨x₁, rfl⟩ := (hochschildCohomology.bijective_matrixExtension M ι (m + 1)).2 y₁
        rw [show x₂ = f₁ x₁ from h₂.1 (by
          rw [← cyclicTotalHomologyConnesB_matrixExtension R A M ι m x₁, hy₁]),
          hexM₁.apply_apply_eq_zero]
      · obtain ⟨x₄, hx₄⟩ := h₄.2 (g₃ y₃)
        obtain ⟨z₃, rfl⟩ := (hexM₃ x₄).1 <| (ih (m + 1) (by omega)).1 <| by
          rw [← cyclicTotalHomologyConnesB_matrixExtension R A M ι (m + 1) x₄, hx₄,
            hexN₃.apply_apply_eq_zero, map_zero]
        obtain ⟨y₂, hy₂⟩ := (hexN₂ (y₃ - α₃ z₃)).1 (by rw [map_sub, hc₃, hx₄, sub_self])
        obtain ⟨x₂, rfl⟩ := h₂.2 y₂; exact ⟨z₃ + f₂ x₂, by rw [map_add, ← hc₂, hy₂, add_sub_cancel]⟩

/-- `matrixCyclicTotalComplex` induces an isomorphism on total bicomplex cohomology in all degrees
over any commutative ring `R`. -/
instance isIso_homologyMap_matrixCyclicTotalComplex [Nonempty ι] (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) n) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_homologyMap_matrixCyclicTotalComplex R A M ι n)

/-- **Matrix Morita isomorphism on total cyclic bicomplex cohomology** over any `CommRing R`. -/
noncomputable def cyclicTotalHomologyMatrixEquiv [Nonempty ι] (n : ℕ) :
    (cyclicTotalComplex R A M).homology n ≃ₗ[R]
      (cyclicTotalComplex R (Matrix ι ι A) M).homology n :=
  (asIso (HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) n)).toLinearEquiv

/-- Applying `cyclicTotalHomologyMatrixEquiv` agrees with the induced homology map of
`matrixCyclicTotalComplex`. -/
@[simp] theorem cyclicTotalHomologyMatrixEquiv_apply [Nonempty ι] (n : ℕ)
    (c : (cyclicTotalComplex R A M).homology n) :
    cyclicTotalHomologyMatrixEquiv R A M ι n c =
      HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) n c := by
  simp [cyclicTotalHomologyMatrixEquiv]
end UnitalNoDecEq

end TotalBicomplex

/-! ### Matrix Morita isomorphisms on cyclic cohomology -/

section CyclicMorita
universe u

namespace cyclicCohomology

section PullbackLeftInv
variable {R : Type*} {A : Type u} {M : Type*} {ι : Type u} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- Pulling back along `matrixCornerNonUnitalAlgHom R A ι r` is a left inverse to
`cyclicCohomology.matrixExtension` in every degree `n` and over every commutative ring `R`. -/
@[simp] theorem map_matrixCornerNonUnitalAlgHom_comp_matrixExtension (r : ι) (n : ℕ) :
    (map M (matrixCornerNonUnitalAlgHom R A ι r) n).hom ∘ₗ matrixExtension M ι n =
      LinearMap.id := by
  ext φ
  change map M (matrixCornerNonUnitalAlgHom R A ι r) n (matrixExtension M ι n (mk R A M n φ)) =
    mk R A M n φ
  rw [matrixExtension_mk, map_mk]
  exact congrArg (mk R A M n) (Subtype.ext (Subtype.ext (by
    rw [coe_cyclicCochainsMap_matrixCornerNonUnitalAlgHom, coe_matrixCyclicCochainExtension_apply,
      matrixCornerCochainPullback_matrixCochainExtension])))

/-- Pointwise left-inverse identity: pulling `matrixExtension M ι n c` back along
`matrixCornerNonUnitalAlgHom R A ι r` recovers `c`. -/
@[simp] theorem map_matrixCornerNonUnitalAlgHom_matrixExtension_apply (r : ι) (n : ℕ)
    (c : cyclicCohomology R A M n) :
    map M (matrixCornerNonUnitalAlgHom R A ι r) n (matrixExtension M ι n c) = c :=
  LinearMap.congr_fun (map_matrixCornerNonUnitalAlgHom_comp_matrixExtension r n) c
end PullbackLeftInv

section MoritaIso
variable (R : Type*) (A : Type u) (M : Type*) (ι : Type u) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- Whenever `q + 1` is a unit in `R` for all `q < n`, `cyclicCohomology.matrixExtension M ι n` is
bijective for nonempty `ι`. -/
theorem bijective_matrixExtension [Nonempty ι] (n : ℕ) (hR : ∀ q < n, IsUnit ((q : R) + 1)) :
    Function.Bijective (matrixExtension (R := R) (A := A) M ι n) := by
  have htoA : Function.Bijective
      (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n) :=
    (ConcreteCategory.isIso_iff_bijective _).1
      ((quasiIsoAt_iff_isIso_homologyMap _ _).1 (quasiIsoAt_cyclicCochainComplexToTotal R A M n hR))
  have htoM : Function.Bijective
      (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R (Matrix ι ι A) M) n) :=
    (ConcreteCategory.isIso_iff_bijective _).1 ((quasiIsoAt_iff_isIso_homologyMap _ _).1
      (quasiIsoAt_cyclicCochainComplexToTotal R (Matrix ι ι A) M n hR))
  refine (Function.Bijective.of_comp_iff' htoM _).1 ?_
  rw [show HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R (Matrix ι ι A) M) n ∘
      matrixExtension M ι n =
    HomologicalComplex.homologyMap (matrixCyclicTotalComplex R A M ι) n ∘
      HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n from
    funext fun c ↦ (homologyMap_matrixCyclicTotalComplex_comp_toTotal R A M ι n c).symm]
  exact (bijective_homologyMap_matrixCyclicTotalComplex R A M ι n).comp htoA

variable {R A M ι} in
/-- Whenever `q + 1` is a unit in `R` for all `q < n`, matrix extension composed with diagonal
corner pullback is `id` on `HC^n(Matrix ι ι A; M)`. -/
theorem matrixExtension_comp_map_matrixCornerNonUnitalAlgHom (r : ι) (n : ℕ)
    (hR : ∀ q < n, IsUnit ((q : R) + 1)) :
    matrixExtension M ι n ∘ₗ (map M (matrixCornerNonUnitalAlgHom R A ι r) n).hom =
      LinearMap.id := by
  have hne : Nonempty ι := ⟨r⟩; refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (bijective_matrixExtension R A M ι n hR).2 y
  change matrixExtension M ι n
    (map M (matrixCornerNonUnitalAlgHom R A ι r) n (matrixExtension M ι n x)) = _
  rw [map_matrixCornerNonUnitalAlgHom_matrixExtension_apply]; rfl

variable {R A M ι} in
/-- Whenever `q + 1` is a unit in `R` for all `q < n`, diagonal corner pullback on `HC^n` is
independent of `r : ι`. -/
theorem map_matrixCornerNonUnitalAlgHom_eq (r s : ι) (n : ℕ)
    (hR : ∀ q < n, IsUnit ((q : R) + 1)) :
    map M (matrixCornerNonUnitalAlgHom R A ι r) n =
      map M (matrixCornerNonUnitalAlgHom R A ι s) n := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  have h1 := map_matrixCornerNonUnitalAlgHom_matrixExtension_apply r n
    (map M (matrixCornerNonUnitalAlgHom R A ι s) n c)
  have h2 := LinearMap.congr_fun
    (matrixExtension_comp_map_matrixCornerNonUnitalAlgHom (R := R) (A := A) (M := M) s n hR) c
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
  change map M (matrixCornerNonUnitalAlgHom R A ι r) n c =
    map M (matrixCornerNonUnitalAlgHom R A ι s) n c
  rwa [h2] at h1

/-- **Matrix Morita isomorphism on cyclic cohomology** when `q + 1 ∈ Rˣ` for all `q < n`. -/
noncomputable def matrixMoritaEquiv [Nonempty ι] (n : ℕ) (hR : ∀ q < n, IsUnit ((q : R) + 1)) :
    cyclicCohomology R A M n ≃ₗ[R] cyclicCohomology R (Matrix ι ι A) M n :=
  LinearEquiv.ofLinearMap (matrixExtension M ι n)
    (map M (matrixCornerNonUnitalAlgHom R A ι (Classical.arbitrary ι)) n).hom
    (matrixExtension_comp_map_matrixCornerNonUnitalAlgHom (Classical.arbitrary ι) n hR)
    (map_matrixCornerNonUnitalAlgHom_comp_matrixExtension (Classical.arbitrary ι) n)

/-- Applying `cyclicCohomology.matrixMoritaEquiv` agrees with `matrixExtension`. -/
@[simp] theorem matrixMoritaEquiv_apply [Nonempty ι] (n : ℕ) (hR : ∀ q < n, IsUnit ((q : R) + 1))
    (c : cyclicCohomology R A M n) :
    matrixMoritaEquiv R A M ι n hR c = matrixExtension M ι n c := (rfl)

/-- The inverse of `cyclicCohomology.matrixMoritaEquiv` equals diagonal corner pullback along
any `r : ι`. -/
theorem matrixMoritaEquiv_symm_apply [Nonempty ι] (r : ι) (n : ℕ)
    (hR : ∀ q < n, IsUnit ((q : R) + 1)) (c : cyclicCohomology R (Matrix ι ι A) M n) :
    (matrixMoritaEquiv R A M ι n hR).symm c =
      map M (matrixCornerNonUnitalAlgHom R A ι r) n c := by
  apply (matrixMoritaEquiv R A M ι n hR).injective
  rw [LinearEquiv.apply_symm_apply, matrixMoritaEquiv_apply]
  exact (LinearMap.congr_fun (matrixExtension_comp_map_matrixCornerNonUnitalAlgHom r n hR) c).symm

/-- Unconditional degree-zero matrix Morita isomorphism `HC^0(A; M) ≃ₗ[R] HC^0(Matrix ι ι A; M)`. -/
noncomputable def matrixMoritaEquivZero [Nonempty ι] :
    cyclicCohomology R A M 0 ≃ₗ[R] cyclicCohomology R (Matrix ι ι A) M 0 :=
  matrixMoritaEquiv R A M ι 0 fun q hq ↦ absurd hq (Nat.not_lt_zero q)

/-- Applying `cyclicCohomology.matrixMoritaEquivZero` agrees with `matrixExtension` in
degree `0`. -/
@[simp] theorem matrixMoritaEquivZero_apply [Nonempty ι] (c : cyclicCohomology R A M 0) :
    matrixMoritaEquivZero R A M ι c = matrixExtension M ι 0 c := (rfl)

/-- The inverse of `matrixMoritaEquivZero` equals diagonal corner pullback along any `r : ι`. -/
theorem matrixMoritaEquivZero_symm_apply [Nonempty ι] (r : ι)
    (c : cyclicCohomology R (Matrix ι ι A) M 0) :
    (matrixMoritaEquivZero R A M ι).symm c = map M (matrixCornerNonUnitalAlgHom R A ι r) 0 c :=
  matrixMoritaEquiv_symm_apply R A M ι r 0 (fun q hq ↦ absurd hq (Nat.not_lt_zero q)) c

/-- Unconditional degree-one matrix Morita isomorphism `HC^1(A; M) ≃ₗ[R] HC^1(Matrix ι ι A; M)`. -/
noncomputable def matrixMoritaEquivOne [Nonempty ι] :
    cyclicCohomology R A M 1 ≃ₗ[R] cyclicCohomology R (Matrix ι ι A) M 1 :=
  matrixMoritaEquiv R A M ι 1 fun q hq ↦ by obtain rfl : q = 0 := Nat.lt_one_iff.1 hq; simp

/-- Applying `cyclicCohomology.matrixMoritaEquivOne` agrees with `matrixExtension` in
degree `1`. -/
@[simp] theorem matrixMoritaEquivOne_apply [Nonempty ι] (c : cyclicCohomology R A M 1) :
    matrixMoritaEquivOne R A M ι c = matrixExtension M ι 1 c := (rfl)

/-- The inverse of `matrixMoritaEquivOne` equals diagonal corner pullback along any `r : ι`. -/
theorem matrixMoritaEquivOne_symm_apply [Nonempty ι] (r : ι)
    (c : cyclicCohomology R (Matrix ι ι A) M 1) :
    (matrixMoritaEquivOne R A M ι).symm c = map M (matrixCornerNonUnitalAlgHom R A ι r) 1 c :=
  matrixMoritaEquiv_symm_apply R A M ι r 1
    (fun q hq ↦ by obtain rfl : q = 0 := Nat.lt_one_iff.1 hq; simp) c

/-- Matrix Morita isomorphism `HC^n(A; M) ≃ₗ[R] HC^n(Matrix ι ι A; M)` over any `ℚ`-algebra `R`. -/
noncomputable def matrixMoritaEquivOfRat [Algebra ℚ R] [Nonempty ι] (n : ℕ) :
    cyclicCohomology R A M n ≃ₗ[R] cyclicCohomology R (Matrix ι ι A) M n :=
  matrixMoritaEquiv R A M ι n fun q _ ↦ by
    simpa using (Nat.cast_add_one_ne_zero (R := ℚ) q).isUnit.map (algebraMap ℚ R)

/-- Applying `cyclicCohomology.matrixMoritaEquivOfRat` agrees with `matrixExtension`. -/
@[simp] theorem matrixMoritaEquivOfRat_apply [Algebra ℚ R] [Nonempty ι] (n : ℕ)
    (c : cyclicCohomology R A M n) :
    matrixMoritaEquivOfRat R A M ι n c = matrixExtension M ι n c := (rfl)

/-- The inverse of `matrixMoritaEquivOfRat` equals diagonal corner pullback along any `r : ι`. -/
theorem matrixMoritaEquivOfRat_symm_apply [Algebra ℚ R] [Nonempty ι] (r : ι) (n : ℕ)
    (c : cyclicCohomology R (Matrix ι ι A) M n) :
    (matrixMoritaEquivOfRat R A M ι n).symm c = map M (matrixCornerNonUnitalAlgHom R A ι r) n c :=
  matrixMoritaEquiv_symm_apply R A M ι r n _ c
end MoritaIso

/-! ### Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℤ` -/

/-- Non-vacuity witness: on `Matrix (Fin 2) (Fin 2) ℤ` over `ℤ`, `matrixMoritaEquivZero` maps the
`0`-cocycle `1 ↦ 1` of `ℤ` to the nonzero class of `2 × 2` matrix trace (`1 ↦ 2`). -/
theorem matrixMoritaEquivZero_fin_two_int_ne_zero :
    ∃ c : cyclicCohomology ℤ ℤ ℤ 0, matrixMoritaEquivZero ℤ ℤ ℤ (Fin 2) c ≠ 0 ∧
      (((zeroEquiv ℤ (Matrix (Fin 2) (Fin 2) ℤ) ℤ).symm
          (matrixMoritaEquivZero ℤ ℤ ℤ (Fin 2) c) :
            cyclicCocycles ℤ (Matrix (Fin 2) (Fin 2) ℤ) ℤ 0).1 :
          MultilinearMap (RingHom.id ℤ) (fun _ : Fin 1 ↦ Matrix (Fin 2) (Fin 2) ℤ) ℤ)
            (fun _ ↦ 1) = 2 := by
  let φ₀ : cyclicCocycles ℤ ℤ ℤ 0 := ⟨⟨MultilinearMap.mkPiRing ℤ (Fin 1) (1 : ℤ), by simp⟩, by
    rw [mem_cyclicCocycles_zero_iff]; intro x y; simp [mul_comm]⟩
  have hval : (((zeroEquiv ℤ (Matrix (Fin 2) (Fin 2) ℤ) ℤ).symm
      (matrixMoritaEquivZero ℤ ℤ ℤ (Fin 2) (mk ℤ ℤ ℤ 0 φ₀)) :
        cyclicCocycles ℤ (Matrix (Fin 2) (Fin 2) ℤ) ℤ 0).1 :
      MultilinearMap (RingHom.id ℤ) (fun _ : Fin 1 ↦ Matrix (Fin 2) (Fin 2) ℤ) ℤ)
        (fun _ ↦ 1) = 2 := by
    rw [show (zeroEquiv ℤ (Matrix (Fin 2) (Fin 2) ℤ) ℤ).symm
        (matrixMoritaEquivZero ℤ ℤ ℤ (Fin 2) (mk ℤ ℤ ℤ 0 φ₀)) =
      ⟨matrixCyclicCochainExtension (Fin 2) 0 φ₀.1,
        matrixCyclicCochainExtension_mem_cyclicCocycles φ₀.2⟩ by
      rw [LinearEquiv.symm_apply_eq, zeroEquiv_apply, matrixMoritaEquivZero_apply,
        matrixExtension_mk]]
    simp [φ₀, Matrix.trace_one]
  refine ⟨mk ℤ ℤ ℤ 0 φ₀, fun h0 ↦ ?_, hval⟩; rw [h0, map_zero] at hval; norm_num at hval

end cyclicCohomology
end CyclicMorita
end TauCeti
