module

public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Cohomology Isomorphism via Reduction and Extension Cochain Maps

Over an arbitrary ring `R`, this module formalizes concrete `ℕ`-indexed cochain cohomology of
`R`-modules, the Di Pietro–Droniou reduction/extension cohomology isomorphism and exact-kernel
criterion, a natural equivalence with Mathlib's categorical homology of
`CochainComplex (ModuleCat R) ℕ`, and `[Nontrivial]` non-vacuity and sharpness witnesses.

## Main declarations

* `cocycles`, `coboundaries`, `coboundaries_le_cocycles`, `coboundariesSub`, `Cohomology`,
  `cohomologyMk`, `cohomologyMk_surjective`, `cohomologyMk_eq_zero_iff`, `cohomologyMk_eq_iff`,
  `cohomology_induction`: concrete `ℕ`-indexed cochain cohomology of `R`-modules.
* `cocyclesMap`, `cohomologyMap`, `cohomologyMap_mk`, `cohomologyMap_id`, `cohomologyMap_comp`,
  `cohomologyMap_eq_of_sub_mem_coboundaries`, `cohomologyEquivOfIso`: functoriality and
  isomorphism invariance.
* `dY_eq_red_comp_dX_comp_ext`, `cohomologyEquivOfReductionExtension`,
  `cohomologyEquivOfReductionExtensionEq`, `ext_red_sub_mem_coboundaries_of_exactKernel`,
  `cohomologyEquivOfExactKernel`: Di Pietro–Droniou reduction/extension cohomology isomorphism
  and exact-kernel criterion.
* `cochainComplexOf`, `cochainComplexOfXIso`, `cochainMapOf`, `cohomologyEquivModuleCatHomology`,
  `cohomologyEquivModuleCatHomology_naturality`, `isIso_homologyMap_cochainMapOf_red`: natural
  equivalence with categorical homology in `ModuleCat R`.
* `witness_exactKernel`, `witness_not_equiv_without_C1`, `witness_not_injective_without_C2`,
  `witness_not_equiv_without_C2`: `[Nontrivial]` non-vacuity and sharpness witnesses.
-/

public section

open CategoryTheory

namespace TauCeti.ModuleCochain

/-! ### Concrete `ℕ`-indexed cochain cohomology -/

section SingleComplex
variable {R : Type*} [Ring R]
variable {X : ℕ → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)]
variable (dX : ∀ k, X k →ₗ[R] X (k + 1))

/-- The submodule of degree-`k` cocycles `ker (dX k)` of an `ℕ`-indexed cochain complex of
`R`-modules. -/
def cocycles (k : ℕ) : Submodule R (X k) := LinearMap.ker (dX k)

theorem cocycles_def (k : ℕ) : cocycles dX k = LinearMap.ker (dX k) := by rfl

@[simp, grind =] theorem mem_cocycles_iff {k : ℕ} {x : X k} :
    x ∈ cocycles dX k ↔ dX k x = 0 := LinearMap.mem_ker

/-- The submodule of degree-`k` coboundaries of an `ℕ`-indexed cochain complex of `R`-modules:
`⊥` in degree `0` and `range (dX k)` in degree `k + 1`. -/
def coboundaries : (k : ℕ) → Submodule R (X k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (dX k)

@[simp, grind =] theorem coboundaries_zero : coboundaries dX 0 = ⊥ := by rfl

@[simp, grind =] theorem coboundaries_succ (k : ℕ) :
    coboundaries dX (k + 1) = LinearMap.range (dX k) := by rfl

/-- An element of degree `0` is a coboundary iff it is zero. -/
theorem mem_coboundaries_zero_iff {x : X 0} :
    x ∈ coboundaries dX 0 ↔ x = 0 := Submodule.mem_bot R

/-- An element of degree `k + 1` is a coboundary iff it lies in the image of `dX k`. -/
theorem mem_coboundaries_succ_iff {k : ℕ} {x : X (k + 1)} :
    x ∈ coboundaries dX (k + 1) ↔ ∃ y : X k, dX k y = x := LinearMap.mem_range

/-- Every value of the degree-`k` differential lies in the degree-`(k + 1)` coboundaries. -/
theorem apply_mem_coboundaries (k : ℕ) (x : X k) : dX k x ∈ coboundaries dX (k + 1) :=
  LinearMap.mem_range_self (dX k) x

section WithSquareZero
variable (hdX : ∀ k, (dX (k + 1)).comp (dX k) = 0)
include hdX

/-- Every coboundary is a cocycle when `dX (k + 1) ∘ dX k = 0` for all `k`. -/
theorem coboundaries_le_cocycles (k : ℕ) : coboundaries dX k ≤ cocycles dX k := by
  cases k with
  | zero => exact bot_le
  | succ k => exact LinearMap.range_le_ker_iff.mpr (hdX k)

/-- The differential of any cochain is a cocycle. -/
theorem apply_mem_cocycles (k : ℕ) (x : X k) : dX k x ∈ cocycles dX (k + 1) :=
  coboundaries_le_cocycles dX hdX (k + 1) (apply_mem_coboundaries dX k x)

/-- The submodule of degree-`k` coboundaries inside `cocycles dX k`. -/
def coboundariesSub (k : ℕ) : Submodule R (cocycles dX k) :=
  LinearMap.range (Submodule.inclusion (coboundaries_le_cocycles dX hdX k))

theorem coboundariesSub_def (k : ℕ) :
    coboundariesSub dX hdX k =
      LinearMap.range (Submodule.inclusion (coboundaries_le_cocycles dX hdX k)) := by rfl

@[simp, grind =] theorem mem_coboundariesSub_iff {k : ℕ} (z : cocycles dX k) :
    z ∈ coboundariesSub dX hdX k ↔ (z : X k) ∈ coboundaries dX k := by
  simp only [coboundariesSub, LinearMap.mem_range]
  exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ b.2, fun hz ↦ ⟨⟨z.1, hz⟩, rfl⟩⟩

/-- Inside `cocycles dX k`, `coboundariesSub dX hdX k` equals the preimage of `coboundaries dX k`
along the subtype inclusion. -/
theorem coboundariesSub_eq_comap (k : ℕ) :
    coboundariesSub dX hdX k = (coboundaries dX k).comap (cocycles dX k).subtype := by ext z; simp

/-- The degree-`k` cohomology `R`-module of an `ℕ`-indexed cochain complex `(X, dX, hdX)`, defined
as the quotient of degree-`k` cocycles by degree-`k` coboundaries. -/
abbrev Cohomology (k : ℕ) : Type _ := cocycles dX k ⧸ coboundariesSub dX hdX k

/-- The canonical quotient `R`-linear map sending a degree-`k` cocycle to its cohomology class. -/
def cohomologyMk (k : ℕ) : cocycles dX k →ₗ[R] Cohomology dX hdX k := (coboundariesSub dX hdX k).mkQ

theorem cohomologyMk_def (k : ℕ) : cohomologyMk dX hdX k = (coboundariesSub dX hdX k).mkQ := by rfl

theorem cohomologyMk_surjective (k : ℕ) : Function.Surjective (cohomologyMk dX hdX k) :=
  Submodule.mkQ_surjective _

@[simp, grind =] theorem cohomologyMk_eq_zero_iff {k : ℕ} (z : cocycles dX k) :
    cohomologyMk dX hdX k z = 0 ↔ (z : X k) ∈ coboundaries dX k := by
  rw [cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_coboundariesSub_iff]

/-- Two cocycles represent the same cohomology class iff their difference is a coboundary. -/
theorem cohomologyMk_eq_iff {k : ℕ} (z w : cocycles dX k) :
    cohomologyMk dX hdX k z = cohomologyMk dX hdX k w ↔
      (z : X k) - (w : X k) ∈ coboundaries dX k := by
  rw [← sub_eq_zero, ← map_sub, cohomologyMk_eq_zero_iff, Submodule.coe_sub]

/-- The kernel of `cohomologyMk dX hdX k` is `coboundariesSub dX hdX k`. -/
theorem ker_cohomologyMk (k : ℕ) :
    LinearMap.ker (cohomologyMk dX hdX k) = coboundariesSub dX hdX k := Submodule.ker_mkQ _

/-- Induction principle on cohomology classes via cocycle representatives. -/
@[elab_as_elim] theorem cohomology_induction {k : ℕ} {P : Cohomology dX hdX k → Prop}
    (c : Cohomology dX hdX k) (h : ∀ z : cocycles dX k, P (cohomologyMk dX hdX k z)) : P c := by
  obtain ⟨z, rfl⟩ := cohomologyMk_surjective dX hdX k c; exact h z

end WithSquareZero
end SingleComplex

/-! ### Cochain maps and functoriality on cohomology -/

section CochainMap
variable {R : Type*} [Ring R]
variable {X : ℕ → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)]
variable {Y : ℕ → Type*} [∀ k, AddCommGroup (Y k)] [∀ k, Module R (Y k)]
variable (dX : ∀ k, X k →ₗ[R] X (k + 1))

/-- A cochain map `f` restricts to an `R`-linear map on degree-`k` cocycles. -/
def cocyclesMap (dY : ∀ k, Y k →ₗ[R] Y (k + 1)) (f : ∀ k, X k →ₗ[R] Y k)
    (hf : ∀ k, (dY k).comp (f k) = (f (k + 1)).comp (dX k)) (k : ℕ) :
    cocycles dX k →ₗ[R] cocycles dY k :=
  (f k).restrict fun x hx ↦ by
    rw [mem_cocycles_iff] at hx ⊢
    have h := LinearMap.congr_fun (hf k) x
    simp only [LinearMap.comp_apply, hx, map_zero] at h; exact h

@[simp, grind =] theorem coe_cocyclesMap (dY : ∀ k, Y k →ₗ[R] Y (k + 1)) (f : ∀ k, X k →ₗ[R] Y k)
    (hf : ∀ k, (dY k).comp (f k) = (f (k + 1)).comp (dX k)) (k : ℕ) (z : cocycles dX k) :
    (cocyclesMap dX dY f hf k z : Y k) = f k z := by rfl

/-- A cochain map carries coboundaries to coboundaries in every degree. -/
theorem map_mem_coboundaries (dY : ∀ k, Y k →ₗ[R] Y (k + 1)) (f : ∀ k, X k →ₗ[R] Y k)
    (hf : ∀ k, (dY k).comp (f k) = (f (k + 1)).comp (dX k))
    {k : ℕ} {x : X k} (hx : x ∈ coboundaries dX k) : f k x ∈ coboundaries dY k := by
  cases k with
  | zero => rw [mem_coboundaries_zero_iff] at hx ⊢; rw [hx, map_zero]
  | succ k =>
    rw [mem_coboundaries_succ_iff] at hx ⊢
    obtain ⟨u, rfl⟩ := hx; exact ⟨f k u, LinearMap.congr_fun (hf k) u⟩

/-- The inverse of a degreewise `R`-linear equivalence commuting with differentials also commutes
with the differentials. -/
theorem cochainMap_symm_comm (dY : ∀ k, Y k →ₗ[R] Y (k + 1)) (e : ∀ k, X k ≃ₗ[R] Y k)
    (he : ∀ k, (dY k).comp (e k).toLinearMap = (e (k + 1)).toLinearMap.comp (dX k)) (n : ℕ) :
    (dX n).comp (e n).symm.toLinearMap = (e (n + 1)).symm.toLinearMap.comp (dY n) := by
  ext y; apply (e (n + 1)).injective
  have h := LinearMap.congr_fun (he n) ((e n).symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
  exact h.symm

section InducedMap
variable (hdX : ∀ k, (dX (k + 1)).comp (dX k) = 0)
variable (dY : ∀ k, Y k →ₗ[R] Y (k + 1)) (hdY : ∀ k, (dY (k + 1)).comp (dY k) = 0)
include hdX hdY

/-- The `R`-linear map on degree-`k` cohomology induced by a cochain map `f`. -/
def cohomologyMap (f : ∀ k, X k →ₗ[R] Y k)
    (hf : ∀ k, (dY k).comp (f k) = (f (k + 1)).comp (dX k)) (k : ℕ) :
    Cohomology dX hdX k →ₗ[R] Cohomology dY hdY k :=
  (coboundariesSub dX hdX k).liftQ
    ((cohomologyMk dY hdY k).comp (cocyclesMap dX dY f hf k)) fun z hz ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, cohomologyMk_eq_zero_iff, coe_cocyclesMap]
      exact map_mem_coboundaries dX dY f hf ((mem_coboundariesSub_iff dX hdX z).mp hz)

@[simp, grind =] theorem cohomologyMap_mk (f : ∀ k, X k →ₗ[R] Y k)
    (hf : ∀ k, (dY k).comp (f k) = (f (k + 1)).comp (dX k)) (k : ℕ) (z : cocycles dX k) :
    cohomologyMap dX hdX dY hdY f hf k (cohomologyMk dX hdX k z) =
      cohomologyMk dY hdY k (cocyclesMap dX dY f hf k z) := by rfl

/-- Two cochain maps whose difference maps every degree-`k` cocycle into the degree-`k`
coboundaries induce the same map on degree-`k` cohomology. -/
theorem cohomologyMap_eq_of_sub_mem_coboundaries (f g : ∀ k, X k →ₗ[R] Y k)
    (hf : ∀ k, (dY k).comp (f k) = (f (k + 1)).comp (dX k))
    (hg : ∀ k, (dY k).comp (g k) = (g (k + 1)).comp (dX k))
    {k : ℕ} (hfg : ∀ x : X k, dX k x = 0 → f k x - g k x ∈ coboundaries dY k) :
    cohomologyMap dX hdX dY hdY f hf k = cohomologyMap dX hdX dY hdY g hg k := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨z, rfl⟩ := cohomologyMk_surjective dX hdX k c
  rw [cohomologyMap_mk, cohomologyMap_mk, cohomologyMk_eq_iff, coe_cocyclesMap, coe_cocyclesMap]
  exact hfg z.1 ((mem_cocycles_iff dX).mp z.2)

/-- A degreewise `R`-linear equivalence commuting with differentials induces an `R`-linear
equivalence on cohomology in every degree. -/
def cohomologyEquivOfIso (e : ∀ k, X k ≃ₗ[R] Y k)
    (he : ∀ k, (dY k).comp (e k).toLinearMap = (e (k + 1)).toLinearMap.comp (dX k)) (k : ℕ) :
    Cohomology dX hdX k ≃ₗ[R] Cohomology dY hdY k :=
  LinearEquiv.ofLinearMap
    (cohomologyMap dX hdX dY hdY (fun n ↦ (e n).toLinearMap) he k)
    (cohomologyMap dY hdY dX hdX (fun n ↦ (e n).symm.toLinearMap)
      (cochainMap_symm_comm dX dY e he) k)
    (LinearMap.ext fun c ↦ by
      obtain ⟨z, rfl⟩ := cohomologyMk_surjective dY hdY k c; simp [cohomologyMk_eq_iff])
    (LinearMap.ext fun c ↦ by
      obtain ⟨z, rfl⟩ := cohomologyMk_surjective dX hdX k c; simp [cohomologyMk_eq_iff])

@[simp, grind =] theorem cohomologyEquivOfIso_apply (e : ∀ k, X k ≃ₗ[R] Y k)
    (he : ∀ k, (dY k).comp (e k).toLinearMap = (e (k + 1)).toLinearMap.comp (dX k))
    (k : ℕ) (c : Cohomology dX hdX k) :
    cohomologyEquivOfIso dX hdX dY hdY e he k c =
      cohomologyMap dX hdX dY hdY (fun n ↦ (e n).toLinearMap) he k c := by rfl

@[simp, grind =] theorem cohomologyEquivOfIso_symm_apply (e : ∀ k, X k ≃ₗ[R] Y k)
    (he : ∀ k, (dY k).comp (e k).toLinearMap = (e (k + 1)).toLinearMap.comp (dX k))
    (k : ℕ) (c : Cohomology dY hdY k) :
    (cohomologyEquivOfIso dX hdX dY hdY e he k).symm c =
      cohomologyMap dY hdY dX hdX (fun n ↦ (e n).symm.toLinearMap)
        (cochainMap_symm_comm dX dY e he) k c := by rfl
end InducedMap
end CochainMap

section Functoriality
variable {R : Type*} [Ring R]
variable {X : ℕ → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)]

@[simp, grind =] theorem cohomologyMap_id (dX : ∀ k, X k →ₗ[R] X (k + 1))
    (hdX : ∀ k, (dX (k + 1)).comp (dX k) = 0) (k : ℕ) :
    cohomologyMap dX hdX dX hdX (fun _ ↦ LinearMap.id) (fun _ ↦ rfl) k = LinearMap.id := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨z, rfl⟩ := cohomologyMk_surjective dX hdX k c; simp [cohomologyMk_eq_iff]

variable {Y : ℕ → Type*} [∀ k, AddCommGroup (Y k)] [∀ k, Module R (Y k)]
variable {Z : ℕ → Type*} [∀ k, AddCommGroup (Z k)] [∀ k, Module R (Z k)]

@[simp] theorem cohomologyMap_comp
    (dX : ∀ k, X k →ₗ[R] X (k + 1)) (hdX : ∀ k, (dX (k + 1)).comp (dX k) = 0)
    (dY : ∀ k, Y k →ₗ[R] Y (k + 1)) (hdY : ∀ k, (dY (k + 1)).comp (dY k) = 0)
    (dZ : ∀ k, Z k →ₗ[R] Z (k + 1)) (hdZ : ∀ k, (dZ (k + 1)).comp (dZ k) = 0)
    (f : ∀ k, X k →ₗ[R] Y k) (hf : ∀ k, (dY k).comp (f k) = (f (k + 1)).comp (dX k))
    (g : ∀ k, Y k →ₗ[R] Z k) (hg : ∀ k, (dZ k).comp (g k) = (g (k + 1)).comp (dY k)) (k : ℕ) :
    (cohomologyMap dY hdY dZ hdZ g hg k).comp (cohomologyMap dX hdX dY hdY f hf k) =
      cohomologyMap dX hdX dZ hdZ (fun n ↦ (g n).comp (f n))
        (fun n ↦ by
          rw [← LinearMap.comp_assoc, hg n, LinearMap.comp_assoc, hf n, ← LinearMap.comp_assoc])
        k := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨z, rfl⟩ := cohomologyMk_surjective dX hdX k c; simp [cohomologyMk_eq_iff]
end Functoriality

/-! ### Reduction/Extension Cohomology Isomorphism (Di Pietro–Droniou) -/

section ReductionExtension
variable {R : Type*} [Ring R]
variable {X : ℕ → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)]
variable {Y : ℕ → Type*} [∀ k, AddCommGroup (Y k)] [∀ k, Module R (Y k)]

/-- If `red ∘ ext = id` on `dY`-cocycles and `ext` is a cochain map, then the differential `dY k`
is recovered as `red (k + 1) ∘ dX k ∘ ext k`. -/
theorem dY_eq_red_comp_dX_comp_ext
    (dX : ∀ k, X k →ₗ[R] X (k + 1)) (dY : ∀ k, Y k →ₗ[R] Y (k + 1))
    (hdY : ∀ k, (dY (k + 1)).comp (dY k) = 0)
    (red : ∀ k, X k →ₗ[R] Y k) (ext : ∀ k, Y k →ₗ[R] X k)
    (hC1 : ∀ k (y : Y k), dY k y = 0 → red k (ext k y) = y)
    (hC3_ext : ∀ k, (dX k).comp (ext k) = (ext (k + 1)).comp (dY k)) (k : ℕ) :
    (red (k + 1)).comp ((dX k).comp (ext k)) = dY k := by
  ext y
  have hcomm : dX k (ext k y) = ext (k + 1) (dY k y) := LinearMap.congr_fun (hC3_ext k) y
  have hcyc : dY (k + 1) (dY k y) = 0 := LinearMap.congr_fun (hdY k) y
  simp only [LinearMap.comp_apply, hcomm, hC1 (k + 1) (dY k y) hcyc]

/-- If `red` and `ext` are cochain maps with `red k (ext k y) = y` on `dY`-cocycles and every
`dX`-cocycle in `ker (red k)` is a `dX`-coboundary, then `ext k (red k x) - x` is a `dX`-coboundary
for every `dX`-cocycle `x`. -/
theorem ext_red_sub_mem_coboundaries_of_exactKernel
    (dX : ∀ k, X k →ₗ[R] X (k + 1)) (dY : ∀ k, Y k →ₗ[R] Y (k + 1))
    (red : ∀ k, X k →ₗ[R] Y k) (ext : ∀ k, Y k →ₗ[R] X k)
    (hC1 : ∀ k (y : Y k), dY k y = 0 → red k (ext k y) = y)
    (hC3_red : ∀ k, (dY k).comp (red k) = (red (k + 1)).comp (dX k))
    (hC3_ext : ∀ k, (dX k).comp (ext k) = (ext (k + 1)).comp (dY k))
    (hker : ∀ k (x : X k), red k x = 0 → dX k x = 0 → x ∈ coboundaries dX k)
    (k : ℕ) (x : X k) (hx : dX k x = 0) : ext k (red k x) - x ∈ coboundaries dX k := by
  have hdy : dY k (red k x) = 0 := by
    simpa only [LinearMap.comp_apply, hx, map_zero] using LinearMap.congr_fun (hC3_red k) x
  have hred0 : red k (ext k (red k x) - x) = 0 := by rw [map_sub, hC1 k (red k x) hdy, sub_self]
  have hd0 : dX k (ext k (red k x) - x) = 0 := by
    rw [map_sub, hx, sub_zero]
    simpa only [LinearMap.comp_apply, hdy, map_zero] using LinearMap.congr_fun (hC3_ext k) (red k x)
  exact hker k (ext k (red k x) - x) hred0 hd0

section Equivs
variable (dX : ∀ k, X k →ₗ[R] X (k + 1)) (hdX : ∀ k, (dX (k + 1)).comp (dX k) = 0)
variable (dY : ∀ k, Y k →ₗ[R] Y (k + 1)) (hdY : ∀ k, (dY (k + 1)).comp (dY k) = 0)
variable (red : ∀ k, X k →ₗ[R] Y k) (ext : ∀ k, Y k →ₗ[R] X k)
include hdX hdY

section GeneralC1
variable (hC1' : ∀ k (y : Y k), dY k y = 0 → red k (ext k y) - y ∈ coboundaries dY k)
variable (hC2 : ∀ k (x : X k), dX k x = 0 → ext k (red k x) - x ∈ coboundaries dX k)
variable (hC3_red : ∀ k, (dY k).comp (red k) = (red (k + 1)).comp (dX k))
variable (hC3_ext : ∀ k, (dX k).comp (ext k) = (ext (k + 1)).comp (dY k))
include hC1' hC2 hC3_red hC3_ext

/-- **Reduction/Extension Cohomology Isomorphism**: if `red` and `ext` are cochain maps such that
`red ∘ ext - id` maps `dY`-cocycles to `dY`-coboundaries and `ext ∘ red - id` maps `dX`-cocycles
to `dX`-coboundaries, then `cohomologyMap red` and `cohomologyMap ext` are mutually inverse
`R`-linear equivalences `Cohomology dX hdX k ≃ₗ[R] Cohomology dY hdY k`. -/
def cohomologyEquivOfReductionExtension (k : ℕ) : Cohomology dX hdX k ≃ₗ[R] Cohomology dY hdY k :=
  LinearEquiv.ofLinearMap
    (cohomologyMap dX hdX dY hdY red hC3_red k)
    (cohomologyMap dY hdY dX hdX ext hC3_ext k)
    (by
      rw [cohomologyMap_comp, ← cohomologyMap_id dY hdY k]
      exact cohomologyMap_eq_of_sub_mem_coboundaries dY hdY dY hdY _ _ _ _ (hC1' k))
    (by
      rw [cohomologyMap_comp, ← cohomologyMap_id dX hdX k]
      exact cohomologyMap_eq_of_sub_mem_coboundaries dX hdX dX hdX _ _ _ _ (hC2 k))

@[simp, grind =] theorem cohomologyEquivOfReductionExtension_apply (k : ℕ)
    (c : Cohomology dX hdX k) :
    cohomologyEquivOfReductionExtension dX hdX dY hdY red ext hC1' hC2 hC3_red hC3_ext k c =
      cohomologyMap dX hdX dY hdY red hC3_red k c := by rfl

@[simp, grind =] theorem cohomologyEquivOfReductionExtension_symm_apply (k : ℕ)
    (c : Cohomology dY hdY k) :
    (cohomologyEquivOfReductionExtension dX hdX dY hdY red ext hC1' hC2 hC3_red hC3_ext k).symm c =
      cohomologyMap dY hdY dX hdX ext hC3_ext k c := by rfl
end GeneralC1

section StrictC1
variable (hC1 : ∀ k (y : Y k), dY k y = 0 → red k (ext k y) = y)
variable (hC2 : ∀ k (x : X k), dX k x = 0 → ext k (red k x) - x ∈ coboundaries dX k)
variable (hC3_red : ∀ k, (dY k).comp (red k) = (red (k + 1)).comp (dX k))
variable (hC3_ext : ∀ k, (dX k).comp (ext k) = (ext (k + 1)).comp (dY k))
include hC1 hC2 hC3_red hC3_ext

/-- Specialization of `cohomologyEquivOfReductionExtension` when `red k (ext k y) = y` holds
strictly on `dY`-cocycles. -/
def cohomologyEquivOfReductionExtensionEq (k : ℕ) :
    Cohomology dX hdX k ≃ₗ[R] Cohomology dY hdY k :=
  cohomologyEquivOfReductionExtension dX hdX dY hdY red ext
    (fun n y hy ↦ by rw [hC1 n y hy, sub_self]; exact Submodule.zero_mem _) hC2 hC3_red hC3_ext k

@[simp, grind =] theorem cohomologyEquivOfReductionExtensionEq_apply (k : ℕ)
    (c : Cohomology dX hdX k) :
    cohomologyEquivOfReductionExtensionEq dX hdX dY hdY red ext hC1 hC2 hC3_red hC3_ext k c =
      cohomologyMap dX hdX dY hdY red hC3_red k c := by rfl

@[simp, grind =] theorem cohomologyEquivOfReductionExtensionEq_symm_apply (k : ℕ)
    (c : Cohomology dY hdY k) :
    (cohomologyEquivOfReductionExtensionEq dX hdX dY hdY red ext hC1 hC2 hC3_red hC3_ext k).symm
        c =
      cohomologyMap dY hdY dX hdX ext hC3_ext k c := by rfl
end StrictC1

section ExactKernel
variable (hC1 : ∀ k (y : Y k), dY k y = 0 → red k (ext k y) = y)
variable (hC3_red : ∀ k, (dY k).comp (red k) = (red (k + 1)).comp (dX k))
variable (hC3_ext : ∀ k, (dX k).comp (ext k) = (ext (k + 1)).comp (dY k))
variable (hker : ∀ k (x : X k), red k x = 0 → dX k x = 0 → x ∈ coboundaries dX k)
include hC1 hC3_red hC3_ext hker

/-- **Exact-Kernel-Subcomplex Criterion**: if `red` and `ext` are cochain maps satisfying
`red k (ext k y) = y` on `dY`-cocycles (in particular whenever `red k (ext k y) = y` for all `y`)
and every `dX`-cocycle in `ker (red k)` is a `dX`-coboundary, then `cohomologyMap red` and
`cohomologyMap ext` are mutually inverse `R`-linear equivalences on cohomology. -/
def cohomologyEquivOfExactKernel (k : ℕ) : Cohomology dX hdX k ≃ₗ[R] Cohomology dY hdY k :=
  cohomologyEquivOfReductionExtensionEq dX hdX dY hdY red ext hC1
    (ext_red_sub_mem_coboundaries_of_exactKernel dX dY red ext hC1 hC3_red hC3_ext hker)
    hC3_red hC3_ext k

@[simp, grind =] theorem cohomologyEquivOfExactKernel_apply (k : ℕ) (c : Cohomology dX hdX k) :
    cohomologyEquivOfExactKernel dX hdX dY hdY red ext hC1 hC3_red hC3_ext hker k c =
      cohomologyMap dX hdX dY hdY red hC3_red k c := by rfl

@[simp, grind =] theorem cohomologyEquivOfExactKernel_symm_apply (k : ℕ)
    (c : Cohomology dY hdY k) :
    (cohomologyEquivOfExactKernel dX hdX dY hdY red ext hC1 hC3_red hC3_ext hker k).symm c =
      cohomologyMap dY hdY dX hdX ext hC3_ext k c := by rfl
end ExactKernel

end Equivs
end ReductionExtension

/-! ### Categorical bridge to `CochainComplex (ModuleCat R) ℕ` -/

section ModuleCatBridge
universe u v
variable (R : Type u) [Ring R]

section SingleBridge
variable (X : ℕ → Type v) [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)]
variable (dX : ∀ k, X k →ₗ[R] X (k + 1)) (hdX : ∀ k, (dX (k + 1)).comp (dX k) = 0)
include hdX

/-- The `ℕ`-indexed cochain complex in `ModuleCat R` built from a concrete family of `R`-modules
and differentials `dX` satisfying `dX (k + 1) ∘ dX k = 0`. -/
def cochainComplexOf : CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of R (X k)) (fun k ↦ ModuleCat.ofHom (dX k))
    (fun k ↦ ModuleCat.hom_ext (hdX k))

/-- Canonical degree-`k` identification of `(cochainComplexOf R X dX hdX).X k` with
`ModuleCat.of R (X k)`, exposing the carrier without unfolding `cochainComplexOf`. -/
def cochainComplexOfXIso (k : ℕ) : (cochainComplexOf R X dX hdX).X k ≅ ModuleCat.of R (X k) := by
  unfold cochainComplexOf; exact Iso.refl _

/-- Under `cochainComplexOfXIso`, the differential of `cochainComplexOf` is `dX`. -/
@[reassoc] theorem cochainComplexOf_d (k : ℕ) :
    (cochainComplexOf R X dX hdX).d k (k + 1) ≫ (cochainComplexOfXIso R X dX hdX (k + 1)).hom =
      (cochainComplexOfXIso R X dX hdX k).hom ≫ ModuleCat.ofHom (dX k) := by
  dsimp +instances [cochainComplexOfXIso, cochainComplexOf]; simp

private theorem cochainComplexOf_mem_cocycles_iff (n : ℕ) (z : X n) :
    z ∈ cocycles dX n ↔
      (cochainComplexOf R X dX hdX).d n (n + 1) ((cochainComplexOfXIso R X dX hdX n).inv z) = 0 :=
  by rw [mem_cocycles_iff, ← (cochainComplexOf R X dX hdX).moduleCat_d_inv_eq_zero_iff dX
    (cochainComplexOf_d R X dX hdX) z]

private theorem cochainComplexOf_mem_coboundaries_iff (n : ℕ) (z : X n) :
    z ∈ coboundaries dX n ↔
      ∃ y : (cochainComplexOf R X dX hdX).X ((ComplexShape.up ℕ).prev n),
        (cochainComplexOf R X dX hdX).d ((ComplexShape.up ℕ).prev n) n y =
          (cochainComplexOfXIso R X dX hdX n).inv z :=
  (cochainComplexOf R X dX hdX).moduleCat_mem_iff_exists_d_eq_inv (coboundaries dX) dX
    (cochainComplexOf_d R X dX hdX) rfl (fun _ ↦ rfl) n z

/-- The canonical `R`-linear map from degree-`k` concrete cocycles to the categorical homology
`(cochainComplexOf R X dX hdX).homology k`. -/
noncomputable def cocyclesToModuleCatHomology (k : ℕ) :
    cocycles dX k →ₗ[R] (cochainComplexOf R X dX hdX).homology k :=
  (cochainComplexOf R X dX hdX).moduleCatCohomologyClassOfIso X (cocycles dX)
    (cochainComplexOfXIso R X dX hdX) (cochainComplexOf_mem_cocycles_iff R X dX hdX) k

/-- The canonical class map from degree-`k` concrete cocycles to categorical homology is
surjective. -/
theorem cocyclesToModuleCatHomology_surjective (k : ℕ) :
    Function.Surjective (cocyclesToModuleCatHomology R X dX hdX k) :=
  (cochainComplexOf R X dX hdX).moduleCatCohomologyClassOfIso_surjective X (cocycles dX)
    (cochainComplexOfXIso R X dX hdX) (cochainComplexOf_mem_cocycles_iff R X dX hdX) k

/-- The kernel of `cocyclesToModuleCatHomology` is the submodule of coboundaries inside
`cocycles dX k`. -/
theorem ker_cocyclesToModuleCatHomology (k : ℕ) :
    LinearMap.ker (cocyclesToModuleCatHomology R X dX hdX k) = coboundariesSub dX hdX k := by
  ext z; rw [LinearMap.mem_ker, mem_coboundariesSub_iff]
  exact (cochainComplexOf R X dX hdX).moduleCatCohomologyClassOfIso_eq_zero_iff X (cocycles dX)
    (coboundaries dX) (cochainComplexOfXIso R X dX hdX)
    (cochainComplexOf_mem_cocycles_iff R X dX hdX)
    (cochainComplexOf_mem_coboundaries_iff R X dX hdX) k z

/-- Canonical `R`-linear equivalence identifying the concrete degree-`k` cohomology
`Cohomology dX hdX k` with Mathlib's categorical homology
`(cochainComplexOf R X dX hdX).homology k`. -/
noncomputable def cohomologyEquivModuleCatHomology (k : ℕ) :
    Cohomology dX hdX k ≃ₗ[R] (cochainComplexOf R X dX hdX).homology k :=
  (Submodule.quotEquivOfEq (coboundariesSub dX hdX k)
      (LinearMap.ker (cocyclesToModuleCatHomology R X dX hdX k))
      (ker_cocyclesToModuleCatHomology R X dX hdX k).symm).trans
    ((cocyclesToModuleCatHomology R X dX hdX k).quotKerEquivOfSurjective
      (cocyclesToModuleCatHomology_surjective R X dX hdX k))

@[simp, grind =] theorem cohomologyEquivModuleCatHomology_mk (k : ℕ) (z : cocycles dX k) :
    cohomologyEquivModuleCatHomology R X dX hdX k (cohomologyMk dX hdX k z) =
      cocyclesToModuleCatHomology R X dX hdX k z := by rfl
end SingleBridge

section MapBridge
variable (X : ℕ → Type v) [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)]
variable (dX : ∀ k, X k →ₗ[R] X (k + 1)) (hdX : ∀ k, (dX (k + 1)).comp (dX k) = 0)
variable (Y : ℕ → Type v) [∀ k, AddCommGroup (Y k)] [∀ k, Module R (Y k)]
variable (dY : ∀ k, Y k →ₗ[R] Y (k + 1)) (hdY : ∀ k, (dY (k + 1)).comp (dY k) = 0)
include hdX hdY

/-- The morphism of `ℕ`-indexed cochain complexes in `ModuleCat R` induced by a concrete cochain
map `f`. -/
def cochainMapOf (f : ∀ k, X k →ₗ[R] Y k)
    (hf : ∀ k, (dY k).comp (f k) = (f (k + 1)).comp (dX k)) :
    cochainComplexOf R X dX hdX ⟶ cochainComplexOf R Y dY hdY where
  f k := (cochainComplexOfXIso R X dX hdX k).hom ≫ ModuleCat.ofHom (f k) ≫
    (cochainComplexOfXIso R Y dY hdY k).inv
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hX := cochainComplexOf_d R X dX hdX i; have hY := cochainComplexOf_d R Y dY hdY i
    rw [← cancel_mono (cochainComplexOfXIso R Y dY hdY (i + 1)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hY, Iso.inv_hom_id_assoc, reassoc_of% hX, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
      hf i]

@[reassoc (attr := simp)] theorem cochainMapOf_f_comp_iso (f : ∀ k, X k →ₗ[R] Y k)
    (hf : ∀ k, (dY k).comp (f k) = (f (k + 1)).comp (dX k)) (k : ℕ) :
    (cochainMapOf R X dX hdX Y dY hdY f hf).f k ≫ (cochainComplexOfXIso R Y dY hdY k).hom =
      (cochainComplexOfXIso R X dX hdX k).hom ≫ ModuleCat.ofHom (f k) := by simp [cochainMapOf]

/-- `cohomologyEquivModuleCatHomology` is natural with respect to cochain maps: it intertwines
concrete `cohomologyMap` with categorical `HomologicalComplex.homologyMap`. -/
theorem cohomologyEquivModuleCatHomology_naturality (f : ∀ k, X k →ₗ[R] Y k)
    (hf : ∀ k, (dY k).comp (f k) = (f (k + 1)).comp (dX k))
    (k : ℕ) (c : Cohomology dX hdX k) :
    HomologicalComplex.homologyMap (cochainMapOf R X dX hdX Y dY hdY f hf) k
        (cohomologyEquivModuleCatHomology R X dX hdX k c) =
      cohomologyEquivModuleCatHomology R Y dY hdY k (cohomologyMap dX hdX dY hdY f hf k c) := by
  obtain ⟨z, rfl⟩ := cohomologyMk_surjective dX hdX k c
  rw [cohomologyMap_mk, cohomologyEquivModuleCatHomology_mk, cohomologyEquivModuleCatHomology_mk,
    cocyclesToModuleCatHomology, cocyclesToModuleCatHomology,
    HomologicalComplex.moduleCatCohomologyClassOfIso_apply,
    HomologicalComplex.moduleCat_homologyMap_homologyπ]
  refine ((cochainComplexOf R Y dY hdY).moduleCatCohomologyClassOfIso_eq_homologyπ Y
    (cocycles dY) (cochainComplexOfXIso R Y dY hdY)
    (cochainComplexOf_mem_cocycles_iff R Y dY hdY) (cocyclesMap dX dY f hf k z) _ ?_).symm
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, ← ModuleCat.comp_apply,
    cochainMapOf_f_comp_iso, ModuleCat.comp_apply, Iso.inv_hom_id_apply, ModuleCat.ofHom_apply,
    coe_cocyclesMap]

/-- Under reduction/extension hypotheses, the categorical morphism induced by `red` on
`cochainComplexOf` is a quasi-isomorphism in every degree `k`. -/
theorem isIso_homologyMap_cochainMapOf_red
    (red : ∀ k, X k →ₗ[R] Y k) (ext : ∀ k, Y k →ₗ[R] X k)
    (hC1' : ∀ k (y : Y k), dY k y = 0 → red k (ext k y) - y ∈ coboundaries dY k)
    (hC2 : ∀ k (x : X k), dX k x = 0 → ext k (red k x) - x ∈ coboundaries dX k)
    (hC3_red : ∀ k, (dY k).comp (red k) = (red (k + 1)).comp (dX k))
    (hC3_ext : ∀ k, (dX k).comp (ext k) = (ext (k + 1)).comp (dY k)) (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap (cochainMapOf R X dX hdX Y dY hdY red hC3_red) k) := by
  let eX := cohomologyEquivModuleCatHomology R X dX hdX k
  let eY := cohomologyEquivModuleCatHomology R Y dY hdY k
  let eRE := cohomologyEquivOfReductionExtension dX hdX dY hdY red ext hC1' hC2 hC3_red hC3_ext k
  have hfun : (HomologicalComplex.homologyMap
      (cochainMapOf R X dX hdX Y dY hdY red hC3_red) k : _ → _) =
      (eX.symm.trans (eRE.trans eY) : _ → _) := by
    funext x
    simpa [eX, eY, eRE] using
      cohomologyEquivModuleCatHomology_naturality R X dX hdX Y dY hdY red hC3_red k (eX.symm x)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (hfun ▸ (eX.symm.trans (eRE.trans eY)).bijective)

end MapBridge
end ModuleCatBridge

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
variable (R : Type*) [Ring R]

private def altDiff (k : ℕ) : R →ₗ[R] R := if Even k then LinearMap.id else 0

private theorem altDiff_comp_altDiff (k : ℕ) : (altDiff R (k + 1)).comp (altDiff R k) = 0 := by
  by_cases hk : Even k
  · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
    simp [altDiff, hodd]
  · simp [altDiff, hk]

private theorem altDiff_exact (k : ℕ) (x : R) (hx : altDiff R k x = 0) :
    x ∈ coboundaries (altDiff R) k := by
  by_cases hk : Even k
  · simp only [altDiff, hk, ↓reduceIte, LinearMap.id_apply] at hx
    rw [hx]; exact Submodule.zero_mem _
  · cases k with
    | zero => exact (hk Even.zero).elim
    | succ m =>
      have hm : Even m := by simpa [Nat.even_add_one] using hk
      rw [mem_coboundaries_succ_iff]; exact ⟨x, by simp [altDiff, hm]⟩

private theorem cohomology_altDiff_eq_zero (k : ℕ)
    (c : Cohomology (altDiff R) (altDiff_comp_altDiff R) k) : c = 0 := by
  obtain ⟨z, rfl⟩ := cohomologyMk_surjective (altDiff R) (altDiff_comp_altDiff R) k c
  rw [cohomologyMk_eq_zero_iff]
  exact altDiff_exact R k z.1 ((mem_cocycles_iff (altDiff R)).mp z.2)

private theorem zeroDiff_sq : ∀ _ : ℕ, ((0 : R →ₗ[R] R)).comp (0 : R →ₗ[R] R) = 0 := fun _ ↦ by
  ext; simp

private theorem nontrivial_cohomology_zeroDiff [Nontrivial R] (k : ℕ) :
    Nontrivial (Cohomology (fun _ : ℕ ↦ (0 : R →ₗ[R] R)) (zeroDiff_sq R) k) := by
  refine ⟨⟨cohomologyMk _ _ k ⟨1, (mem_cocycles_iff _).mpr rfl⟩, 0, ?_⟩⟩
  rw [ne_eq, cohomologyMk_eq_zero_iff]; cases k <;> simp

private def extDiff (k : ℕ) : R × R →ₗ[R] R × R := LinearMap.prodMap (0 : R →ₗ[R] R) (altDiff R k)

private theorem extDiff_comp_extDiff (k : ℕ) : (extDiff R (k + 1)).comp (extDiff R k) = 0 := by
  refine LinearMap.ext fun p ↦ Prod.ext (by simp [extDiff]) ?_
  simpa [extDiff] using LinearMap.congr_fun (altDiff_comp_altDiff R k) p.2

/-- Positive non-vacuity witness for `cohomologyEquivOfExactKernel` over any nontrivial ring `R`:
`X k = R × R` with an acyclic second summand is a genuine non-isomorphic extension of `Y k = R`
with zero differentials; `red = fst` is not injective, both cohomology modules are nontrivial in
every degree `k`, and `cohomologyEquivOfExactKernel` yields an `R`-linear cohomology equivalence. -/
theorem witness_exactKernel [Nontrivial R] (k : ℕ) :
    ∃ (dX : ℕ → R × R →ₗ[R] R × R) (hdX : ∀ n, (dX (n + 1)).comp (dX n) = 0)
      (dY : ℕ → R →ₗ[R] R) (hdY : ∀ n, (dY (n + 1)).comp (dY n) = 0)
      (red : ℕ → R × R →ₗ[R] R) (ext : ℕ → R →ₗ[R] R × R),
      ¬ Function.Injective (red k) ∧
      (∀ n (y : R), dY n y = 0 → red n (ext n y) = y) ∧
      (∀ n, (dY n).comp (red n) = (red (n + 1)).comp (dX n)) ∧
      (∀ n, (dX n).comp (ext n) = (ext (n + 1)).comp (dY n)) ∧
      (∀ n (x : R × R), red n x = 0 → dX n x = 0 → x ∈ coboundaries dX n) ∧
      Nontrivial (Cohomology dX hdX k) ∧ Nontrivial (Cohomology dY hdY k) ∧
      Nonempty (Cohomology dX hdX k ≃ₗ[R] Cohomology dY hdY k) := by
  have hC3_red : ∀ n, (0 : R →ₗ[R] R).comp (LinearMap.fst R R R) =
      (LinearMap.fst R R R).comp (extDiff R n) := fun _ ↦ LinearMap.ext fun _ ↦ by simp [extDiff]
  have hC3_ext : ∀ n, (extDiff R n).comp (LinearMap.inl R R R) =
      (LinearMap.inl R R R).comp (0 : R →ₗ[R] R) := fun _ ↦ LinearMap.ext fun _ ↦ by simp [extDiff]
  have hker : ∀ n (x : R × R), LinearMap.fst R R R x = 0 → extDiff R n x = 0 →
      x ∈ coboundaries (extDiff R) n := by
    rintro n ⟨y, a⟩ hy ha; have hy0 : y = 0 := hy; subst hy0
    have hmem := altDiff_exact R n a (congrArg Prod.snd ha)
    cases n with
    | zero => rw [mem_coboundaries_zero_iff] at hmem ⊢; exact Prod.ext rfl hmem
    | succ m =>
      rw [mem_coboundaries_succ_iff] at hmem ⊢
      obtain ⟨b, hb⟩ := hmem; exact ⟨(0, b), Prod.ext rfl hb⟩
  let e := cohomologyEquivOfExactKernel (extDiff R) (extDiff_comp_extDiff R) (fun _ ↦ 0)
    (zeroDiff_sq R) (fun _ ↦ LinearMap.fst R R R) (fun _ ↦ LinearMap.inl R R R)
    (fun _ _ _ ↦ rfl) hC3_red hC3_ext hker k
  have hY := nontrivial_cohomology_zeroDiff R k
  refine ⟨extDiff R, extDiff_comp_extDiff R, fun _ ↦ 0, zeroDiff_sq R,
    fun _ ↦ LinearMap.fst R R R, fun _ ↦ LinearMap.inl R R R, ?_, fun _ _ _ ↦ rfl,
    hC3_red, hC3_ext, hker, e.toEquiv.nontrivial_congr.mpr hY, hY, ⟨e⟩⟩
  exact fun hinj ↦ one_ne_zero (congrArg Prod.snd (hinj (show LinearMap.fst R R R (0, (1 : R)) =
    LinearMap.fst R R R (0, 0) from rfl)))

/-- Sharpness witness showing that omitting `(C1')` breaks the cohomology isomorphism over every
nontrivial ring `R`: on nontrivial modules `X k = R` and `Y k = R`, `(C2)`, `(C3_red)`, and
`(C3_ext)` hold, yet `Cohomology dX hdX 0` and `Cohomology dY hdY 0` are not isomorphic. -/
theorem witness_not_equiv_without_C1 [Nontrivial R] :
    ∃ (dX : ℕ → R →ₗ[R] R) (hdX : ∀ n, (dX (n + 1)).comp (dX n) = 0)
      (dY : ℕ → R →ₗ[R] R) (hdY : ∀ n, (dY (n + 1)).comp (dY n) = 0)
      (red : ℕ → R →ₗ[R] R) (ext : ℕ → R →ₗ[R] R),
      (∀ n (x : R), dX n x = 0 → ext n (red n x) - x ∈ coboundaries dX n) ∧
      (∀ n, (dY n).comp (red n) = (red (n + 1)).comp (dX n)) ∧
      (∀ n, (dX n).comp (ext n) = (ext (n + 1)).comp (dY n)) ∧
      IsEmpty (Cohomology dX hdX 0 ≃ₗ[R] Cohomology dY hdY 0) := by
  refine ⟨altDiff R, altDiff_comp_altDiff R, fun _ ↦ 0, zeroDiff_sq R,
    fun _ ↦ 0, fun _ ↦ 0, ?_, fun _ ↦ by ext; simp, fun _ ↦ by ext; simp, ⟨fun e ↦ ?_⟩⟩
  · intro n x hx
    simpa only [LinearMap.zero_apply, zero_sub, neg_mem_iff] using altDiff_exact R n x hx
  · obtain ⟨a, b, hab⟩ := nontrivial_cohomology_zeroDiff R 0
    exact hab (e.symm.injective ((cohomology_altDiff_eq_zero R 0 _).trans
      (cohomology_altDiff_eq_zero R 0 _).symm))

/-- Sharpness witness showing that omitting `(C2)` breaks injectivity of `cohomologyMap red` even
when strict `(C1)` (`red ∘ ext = id`), `(C3_red)`, and `(C3_ext)` hold everywhere over any
nontrivial ring `R`. -/
theorem witness_not_injective_without_C2 [Nontrivial R] :
    ∃ (dX : ℕ → R × R →ₗ[R] R × R) (hdX : ∀ n, (dX (n + 1)).comp (dX n) = 0)
      (dY : ℕ → R →ₗ[R] R) (hdY : ∀ n, (dY (n + 1)).comp (dY n) = 0)
      (red : ℕ → R × R →ₗ[R] R) (ext : ℕ → R →ₗ[R] R × R)
      (hC3_red : ∀ n, (dY n).comp (red n) = (red (n + 1)).comp (dX n)),
      (∀ n (y : R), red n (ext n y) = y) ∧
      (∀ n, (dX n).comp (ext n) = (ext (n + 1)).comp (dY n)) ∧
      ¬ Function.Injective (cohomologyMap dX hdX dY hdY red hC3_red 0) := by
  have hdX : ∀ _ : ℕ, ((0 : R × R →ₗ[R] R × R)).comp (0 : R × R →ₗ[R] R × R) = 0 := fun _ ↦
    LinearMap.ext fun _ ↦ rfl
  refine ⟨fun _ ↦ 0, hdX, fun _ ↦ 0, zeroDiff_sq R,
    fun _ ↦ LinearMap.fst R R R, fun _ ↦ LinearMap.inl R R R,
    fun _ ↦ LinearMap.ext fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ LinearMap.ext fun _ ↦ rfl, ?_⟩
  intro hinj
  let z0 : cocycles (fun _ : ℕ ↦ (0 : R × R →ₗ[R] R × R)) 0 :=
    ⟨(0, 1), (mem_cocycles_iff _).mpr rfl⟩
  have hne : cohomologyMk (fun _ : ℕ ↦ (0 : R × R →ₗ[R] R × R)) hdX 0 z0 ≠ 0 := by
    rw [ne_eq, cohomologyMk_eq_zero_iff, mem_coboundaries_zero_iff]
    exact fun h ↦ one_ne_zero (congrArg Prod.snd h)
  exact hne (hinj (by rw [cohomologyMap_mk, map_zero, cohomologyMk_eq_zero_iff, coe_cocyclesMap]
                      simp [z0]))

/-- Sharpness witness showing that omitting `(C2)` while retaining `(C1')`, `(C3_red)`, and
`(C3_ext)` over any nontrivial ring `R` can yield non-isomorphic cohomology modules. -/
theorem witness_not_equiv_without_C2 [Nontrivial R] :
    ∃ (dX : ℕ → R →ₗ[R] R) (hdX : ∀ n, (dX (n + 1)).comp (dX n) = 0)
      (dY : ℕ → R →ₗ[R] R) (hdY : ∀ n, (dY (n + 1)).comp (dY n) = 0)
      (red : ℕ → R →ₗ[R] R) (ext : ℕ → R →ₗ[R] R),
      (∀ n (y : R), dY n y = 0 → red n (ext n y) - y ∈ coboundaries dY n) ∧
      (∀ n, (dY n).comp (red n) = (red (n + 1)).comp (dX n)) ∧
      (∀ n, (dX n).comp (ext n) = (ext (n + 1)).comp (dY n)) ∧
      IsEmpty (Cohomology dX hdX 0 ≃ₗ[R] Cohomology dY hdY 0) := by
  refine ⟨fun _ ↦ 0, zeroDiff_sq R, altDiff R, altDiff_comp_altDiff R,
    fun _ ↦ 0, fun _ ↦ 0, ?_, fun _ ↦ by ext; simp, fun _ ↦ by ext; simp, ⟨fun e ↦ ?_⟩⟩
  · intro n y hy
    simpa only [LinearMap.zero_apply, zero_sub, neg_mem_iff] using altDiff_exact R n y hy
  · obtain ⟨a, b, hab⟩ := nontrivial_cohomology_zeroDiff R 0
    exact hab (e.injective ((cohomology_altDiff_eq_zero R 0 _).trans
      (cohomology_altDiff_eq_zero R 0 _).symm))

end Witnesses
end TauCeti.ModuleCochain
