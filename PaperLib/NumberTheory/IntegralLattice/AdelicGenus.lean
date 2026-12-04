module

public import TauCeti.LinearAlgebra.IntegralLattice.Unit
public import TauCeti.NumberTheory.IntegralLattice.Localization.Stabilizer
public import TauCeti.NumberTheory.IntegralLattice.ProperClassNumber
public import TauCeti.NumberTheory.QuadraticForm.OrthogonalGroup.DoubleCoset.Basic

import TauCeti.NumberTheory.IntegralLattice.Localization.ProperIndex

/-!
# Adelic Orthogonal Double Cosets and Genus Class Bijections

For a nondegenerate integral symmetric lattice `L` in a rational vector space `V` with ambient
bilinear form `B = L.form` and quadratic norm form `Q = L.norm`, the local stabilizers `K_p(L)`
assemble into `L.orthogonalCompactOpens` with finite adelic orthogonal and special orthogonal
groups `O(V)(𝔸_f)` and `SO(V)(𝔸_f)`. This module constructs the finite adelic lattice modification
`g · L` (`adelicModify`), proves its local–global characterization, action laws, and rational
diagonal equivariance, and establishes the canonical bijections between the finite adelic
double-coset quotients and the genus class sets.

## Main declarations

* `IntegralLattice.adelicCarrier`, `IntegralLattice.adelicModify`,
  `IntegralLattice.specialAdelicModify`, `IntegralLattice.ambientGenusClasses`,
  `IntegralLattice.specialAdelicGenusProperClasses`
* `IntegralLattice.padicLocalization_adelicModify`,
  `IntegralLattice.adelicModifyLocalIsometry`,
  `IntegralLattice.sameGenus_adelicModify`, `IntegralLattice.adelicModify_one`,
  `IntegralLattice.adelicModify_mul_of_mem_integralSubgroup`,
  `IntegralLattice.adelicModify_eq_self_iff`,
  `IntegralLattice.adelicModify_eq_adelicModify_iff`,
  `IntegralLattice.adelicModifyDiagonalIsometry`,
  `IntegralLattice.specialAdelicModifyDiagonalIsometry`,
  `IntegralLattice.isProper_specialAdelicModifyDiagonalIsometry`
* `IntegralLattice.adelicDoubleCosetEquivAmbientGenusClasses`,
  `IntegralLattice.adelicDoubleCosetEquivGenusClasses`,
  `IntegralLattice.natCard_finiteAdelicOrthogonalDoubleCoset_eq_classNumber`,
  `IntegralLattice.specialAdelicDoubleCosetEquivProperClasses`,
  `IntegralLattice.specialAdelicGenusProperClasses_eq_genusProperClasses`,
  `IntegralLattice.specialAdelicDoubleCosetEquivGenusProperClasses`,
  `IntegralLattice.natCard_finiteAdelicSpecialOrthogonalDoubleCoset_eq`
-/

public section

namespace IntegralLattice

open Filter Module TauCeti.QuadraticMap
open TauCeti (IntegralLattice integralSubgroup mem_integralSubgroup)
open TauCeti.IntegralLattice
open QuadraticMap (orthogonalDet orthogonalDet_apply orthogonalDet_reflectionOrthogonal
  specialOrthogonalWithin specialOrthogonalToOrthogonal coe_specialOrthogonalToOrthogonal)
open scoped TensorProduct

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

section LocalHelpers

variable (L : IntegralLattice V)

private noncomputable abbrev padicRestrictHom (p : ℕ) [Fact p.Prime]
    (f : ℚ_[p] ⊗[ℚ] V ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] V) :
    ℚ_[p] ⊗[ℚ] V →ₗ[ℤ_[p]] ℚ_[p] ⊗[ℚ] V := (f.restrictScalars ℤ_[p]).toLinearMap

private theorem polarBilin_norm_eq_two_smul_form : L.norm.polarBilin = (2 : ℚ) • L.form := by
  ext u v; rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, L.norm_add,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]; ring

private theorem form_apply_orthogonalGroup (γ : orthogonalGroup L.norm) (x y : V) :
    L.form ((γ : V ≃ₗ[ℚ] V) x) ((γ : V ≃ₗ[ℚ] V) y) = L.form x y := by
  have hpol := polar_apply_of_mem_orthogonalGroup γ.2 x y
  rw [← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply,
    polarBilin_norm_eq_two_smul_form L] at hpol
  simp only [LinearMap.smul_apply, smul_eq_mul] at hpol
  exact mul_left_cancel₀ (two_ne_zero (α := ℚ)) hpol

private theorem norm_baseChange_eq_toQuadraticMap (p : ℕ) [Fact p.Prime] :
    L.norm.baseChange ℚ_[p] = (L.completedRationalForm p).toQuadraticMap := by
  apply baseChange_ext; intro v
  simp [L.completedRationalForm_tmul, L.norm_apply, Algebra.smul_def]

private theorem completedRationalForm_apply_orthogonalGroup (p : ℕ) [Fact p.Prime]
    (gp : orthogonalGroup (L.norm.baseChange ℚ_[p])) (x y : ℚ_[p] ⊗[ℚ] V) :
    L.completedRationalForm p ((gp : ℚ_[p] ⊗[ℚ] V ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] V) x)
        ((gp : ℚ_[p] ⊗[ℚ] V ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] V) y) = L.completedRationalForm p x y := by
  have hbc : (L.norm.baseChange ℚ_[p]).polarBilin = (2 : ℚ_[p]) • L.completedRationalForm p := by
    rw [QuadraticForm.polarBilin_baseChange, polarBilin_norm_eq_two_smul_form L,
      L.completedRationalForm_def]; ext u v; simp [Algebra.smul_def]
  have hg := polar_apply_of_mem_orthogonalGroup gp.2 x y
  rw [← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply,
    hbc] at hg
  simp only [LinearMap.smul_apply, smul_eq_mul] at hg
  exact mul_left_cancel₀ (two_ne_zero (α := ℚ_[p])) hg

private theorem exists_padicInt_completedRationalForm_of_mem_padicLocalization
    (p : ℕ) [Fact p.Prime] {x y : ℚ_[p] ⊗[ℚ] V}
    (hx : x ∈ L.carrier.padicLocalization p) (hy : y ∈ L.carrier.padicLocalization p) :
    ∃ z : ℤ_[p], L.completedRationalForm p x y = algebraMap ℤ_[p] ℚ_[p] z := by
  rw [← L.range_localizationToCompletion p] at hx hy; obtain ⟨x₀, rfl⟩ := hx; obtain ⟨y₀, rfl⟩ := hy
  exact ⟨L.localIntegralForm p x₀ y₀, L.completedRationalForm_localizationToCompletion p x₀ y₀⟩

private theorem map_padicLocalization_eq_self_iff (p : ℕ) [Fact p.Prime]
    (gp : orthogonalGroup (L.norm.baseChange ℚ_[p])) :
    (L.carrier.padicLocalization p).map (padicRestrictHom p gp.1) =
      L.carrier.padicLocalization p ↔ gp ∈ L.localStabilizer p := by
  refine ⟨fun hmap ↦ ?_, fun hgp ↦ ?_⟩
  · rw [L.mem_localStabilizer_iff, L.range_localizationToCompletion p]; intro x
    have hx : gp.1 x ∈ (L.carrier.padicLocalization p).map (padicRestrictHom p gp.1) ↔
        x ∈ L.carrier.padicLocalization p := by
      rw [Submodule.mem_map_equiv]
      change gp.1.symm (gp.1 x) ∈ L.carrier.padicLocalization p ↔ _
      rw [LinearEquiv.symm_apply_apply]
    rwa [hmap] at hx
  · ext x; rw [Submodule.mem_map_equiv]
    change (gp⁻¹ : orthogonalGroup (L.norm.baseChange ℚ_[p])).1 x ∈
        L.carrier.padicLocalization p ↔ x ∈ L.carrier.padicLocalization p
    rw [← L.range_localizationToCompletion p]; exact L.mem_localStabilizer_iff.mp (inv_mem hgp) x

private theorem nontrivial_of_forall_exists_localStabilizer_det_eq_neg_one
    (himproper : ∀ p : Nat.Primes,
      ∃ r ∈ L.localStabilizer p, orthogonalDet (L.norm.baseChange ℚ_[p]) r = -1) :
    Nontrivial V := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨r, -, hr⟩ := himproper p2
  have h1 : orthogonalDet (L.norm.baseChange ℚ_[p2]) r = 1 := by
    rw [orthogonalDet_apply, ← QuadraticMap.mem_specialOrthogonalWithin_iff,
      QuadraticMap.specialOrthogonalWithin_eq_top]; exact Subgroup.mem_top r
  have hval := congrArg Units.val (h1.symm.trans hr)
  rw [Units.val_one, Units.val_neg, Units.val_one] at hval
  exact two_ne_zero (α := ℚ_[p2]) (by linear_combination hval)

end LocalHelpers

/-- The set `𝒢_B(L)` of isometry classes in `L.genusClasses` whose ambient rational bilinear form
is equivalent over `ℚ` to `L.form`. -/
def ambientGenusClasses (L : IntegralLattice V) : Set (IsometryQuotient V) :=
  {c ∈ L.genusClasses | L.form.Equivalent c.out.form}

/-- Definitional equation for `ambientGenusClasses L`. -/
theorem ambientGenusClasses_def (L : IntegralLattice V) :
    ambientGenusClasses L = {c ∈ L.genusClasses | L.form.Equivalent c.out.form} := by rfl

/-- An isometry class `c` lies in `ambientGenusClasses L` iff it belongs to `L.genusClasses` and
`L.form` is rationally equivalent to `c.out.form`. -/
@[grind =]
theorem mem_ambientGenusClasses_iff {L : IntegralLattice V} {c : IsometryQuotient V} :
    c ∈ ambientGenusClasses L ↔ c ∈ L.genusClasses ∧ L.form.Equivalent c.out.form := Iff.rfl

/-- `M.isometryClass ∈ ambientGenusClasses L` iff `L.SameGenus M` and
`L.form.Equivalent M.form`. -/
@[simp, grind =]
theorem isometryClass_mem_ambientGenusClasses_iff {L M : IntegralLattice V} :
    M.isometryClass ∈ ambientGenusClasses L ↔ L.SameGenus M ∧ L.form.Equivalent M.form := by
  rw [mem_ambientGenusClasses_iff, isometryClass_mem_genusClasses_iff]
  refine and_congr_right fun _ ↦ ?_
  obtain ⟨e⟩ := isometryClass_eq_isometryClass_iff.mp (isometryClass_out M.isometryClass)
  exact ⟨fun h ↦ h.trans ⟨e.toIsometryEquiv⟩, fun h ↦ h.trans ⟨e.symm.toIsometryEquiv⟩⟩

/-- Every lattice's own isometry class lies in `ambientGenusClasses L`. -/
theorem isometryClass_mem_ambientGenusClasses (L : IntegralLattice V) :
    L.isometryClass ∈ ambientGenusClasses L :=
  isometryClass_mem_ambientGenusClasses_iff.mpr ⟨.refl L, .refl L.form⟩

/-- Whenever every lattice `M` in `V` in the genus of `L` has ambient rational form equivalent to
`L.form`, `ambientGenusClasses L` coincides with `L.genusClasses`. -/
theorem ambientGenusClasses_eq_genusClasses {L : IntegralLattice V}
    (hHM : ∀ M : IntegralLattice V, L.SameGenus M → L.form.Equivalent M.form) :
    ambientGenusClasses L = L.genusClasses := by
  ext c; obtain ⟨M, rfl⟩ := isometryClass_surjective c
  rw [isometryClass_mem_ambientGenusClasses_iff, isometryClass_mem_genusClasses_iff]
  exact ⟨And.left, fun h ↦ ⟨h, hHM M h⟩⟩

section AdelicModify

variable (L : IntegralLattice V) [L.IsNondegenerate]

/-- The carrier `(g · L)_carrier`: vectors `v ∈ V` with `1 ⊗ v ∈ g_p(L_p)` for all primes `p`. -/
noncomputable def adelicCarrier (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    Submodule ℤ V where
  carrier := {v : V | ∀ p : Nat.Primes,
    (1 : ℚ_[p]) ⊗ₜ[ℚ] v ∈ (L.carrier.padicLocalization p).map (padicRestrictHom p (g p).1)}
  add_mem' ha hb p := by simpa only [TensorProduct.tmul_add] using add_mem (ha p) (hb p)
  zero_mem' p := by simp
  smul_mem' n v hv p := by simpa only [TensorProduct.tmul_smul] using zsmul_mem (hv p) n

/-- Definitional equation for the underlying set of `adelicCarrier L g`. -/
theorem adelicCarrier_def (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    (adelicCarrier L g : Set V) = {v : V | ∀ p : Nat.Primes, (1 : ℚ_[p]) ⊗ₜ[ℚ] v ∈
      (L.carrier.padicLocalization p).map
        ((g p : ℚ_[p] ⊗[ℚ] V ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] V).restrictScalars ℤ_[p]).toLinearMap} := by rfl

/-- Membership characterization of `adelicCarrier L g` via `1 ⊗ v ∈ g_p(L_p)` at every prime
`p`. -/
@[simp, grind =]
theorem mem_adelicCarrier_iff {g : L.orthogonalCompactOpens.finiteAdelicOrthogonal} {v : V} :
    v ∈ adelicCarrier L g ↔ ∀ p : Nat.Primes, (1 : ℚ_[p]) ⊗ₜ[ℚ] v ∈
      (L.carrier.padicLocalization p).map
        ((g p : ℚ_[p] ⊗[ℚ] V ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] V).restrictScalars ℤ_[p]).toLinearMap := Iff.rfl

private theorem isLattice_and_padicLocalization_adelicCarrier
    (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    (adelicCarrier L g).IsFullLattice ℚ ∧
      ∀ p : Nat.Primes, (adelicCarrier L g).padicLocalization p =
        (L.carrier.padicLocalization p).map (padicRestrictHom p (g p).1) := by
  let X : ∀ p : Nat.Primes, Submodule ℤ_[p] (ℚ_[p] ⊗[ℚ] V) := fun p ↦
    (L.carrier.padicLocalization p).map (padicRestrictHom p (g p).1)
  let _ : ∀ p : Nat.Primes, (X p).IsFullLattice ℚ_[p] := fun p ↦
    Submodule.isFullLattice_map (L.carrier.padicLocalization p) (g p).1.toLinearMap
      (g p).1.surjective
  have hX : ∀ᶠ p : Nat.Primes in cofinite, X p = L.carrier.padicLocalization p := by
    filter_upwards [g.2] with p hp
    exact (map_padicLocalization_eq_self_iff L p (g p)).mpr
      (L.orthogonalCompactOpens_orthogonal p ▸ hp)
  obtain ⟨M, ⟨hM, hMX⟩, -⟩ :=
    Submodule.existsUnique_isFullLattice_padicLocalization_eq (N := L.carrier) X hX
  have hMeq : adelicCarrier L g = M := Submodule.ext fun v ↦ by
    rw [mem_adelicCarrier_iff, Submodule.mem_iff_forall_one_tmul_mem_padicLocalization (N := M)]
    exact forall_congr' fun p ↦ by rw [hMX p]
  exact hMeq ▸ ⟨hM, hMX⟩

/-- The adelic carrier `adelicCarrier L g` is a full `ℤ`-lattice in `V`. -/
instance isFullLattice_adelicCarrier (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    (adelicCarrier L g).IsFullLattice ℚ := (isLattice_and_padicLocalization_adelicCarrier L g).1

/-- The adelic carrier `adelicCarrier L g` is a `ℤ`-lattice in `V`. -/
theorem isLattice_adelicCarrier (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    (adelicCarrier L g).IsLattice ℚ := (isFullLattice_adelicCarrier L g).toIsLattice

/-- At every prime `p`, the `p`-adic localization of `adelicCarrier L g` equals `g_p(L_p)`. -/
@[simp]
theorem padicLocalization_adelicCarrier (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal)
    (p : Nat.Primes) :
    (adelicCarrier L g).padicLocalization p = (L.carrier.padicLocalization p).map
      ((g p : ℚ_[p] ⊗[ℚ] V ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] V).restrictScalars ℤ_[p]).toLinearMap :=
  (isLattice_and_padicLocalization_adelicCarrier L g).2 p

/-- The ambient rational bilinear form `L.form` takes integer values on `adelicCarrier L g`. -/
theorem adelicCarrier_le_dualSubmodule (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    adelicCarrier L g ≤ L.form.dualSubmodule (adelicCarrier L g) := by
  intro u hu; rw [LinearMap.BilinForm.mem_dualSubmodule]; intro v hv
  have hnorm : ∀ p : Nat.Primes, ‖(L.form u v : ℚ_[p])‖ ≤ 1 := fun p ↦ by
    obtain ⟨x, hx, hxu⟩ := (mem_adelicCarrier_iff L).mp hu p
    obtain ⟨y, hy, hyv⟩ := (mem_adelicCarrier_iff L).mp hv p
    obtain ⟨z, hz⟩ := exists_padicInt_completedRationalForm_of_mem_padicLocalization L p hx hy
    have heq : (L.form u v : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] z := by
      calc (L.form u v : ℚ_[p])
          = L.completedRationalForm p ((1 : ℚ_[p]) ⊗ₜ[ℚ] u) ((1 : ℚ_[p]) ⊗ₜ[ℚ] v) := by
              rw [L.completedRationalForm_tmul, one_mul, one_mul]
        _ = L.completedRationalForm p ((g p).1 x) ((g p).1 y) := by rw [← hxu, ← hyv]; rfl
        _ = algebraMap ℤ_[p] ℚ_[p] z :=
              (completedRationalForm_apply_orthogonalGroup L p (g p) x y).trans hz
    rw [heq, PadicInt.algebraMap_apply]; exact PadicInt.norm_le_one z
  have hden := Padic.forall_norm_rat_le_one_iff_den_eq_one.mp hnorm
  exact Submodule.mem_one.mpr
    ⟨(L.form u v).num, (eq_intCast (algebraMap ℤ ℚ) _).trans ((Rat.den_eq_one_iff _).mp hden)⟩

/-- The finite adelic lattice modification `g · L` of `L` by `g ∈ O(V)(𝔸_f)` on `(V, L.form)`. -/
noncomputable def adelicModify (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    IntegralLattice V :=
  ofSubmodule (adelicCarrier L g) L.form L.isSymm (adelicCarrier_le_dualSubmodule L g)

/-- Definitional equation for `adelicModify L g`. -/
theorem adelicModify_def (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    adelicModify L g =
      ofSubmodule (adelicCarrier L g) L.form L.isSymm (adelicCarrier_le_dualSubmodule L g) := by rfl

/-- The `ℤ`-carrier of `adelicModify L g` is `adelicCarrier L g`. -/
@[simp, grind =]
theorem adelicModify_carrier (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    (adelicModify L g).carrier = adelicCarrier L g := ofSubmodule_carrier _ _ _ _

/-- Adelic lattice modification leaves the ambient rational bilinear form unchanged. -/
@[simp, grind =]
theorem adelicModify_form (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    (adelicModify L g).form = L.form := ofSubmodule_form _ _ _ _

private theorem adelicModify_norm (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    (adelicModify L g).norm = L.norm := by rw [norm_def, adelicModify_form, ← norm_def]

/-- Adelic modification preserves nondegeneracy of the ambient rational form. -/
instance instIsNondegenerateAdelicModify (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    (adelicModify L g).IsNondegenerate := ⟨by rw [adelicModify_form]; exact L.form_nondegenerate⟩

/-- The special finite adelic modification `h · L` for `h ∈ SO(V)(𝔸_f)`. -/
noncomputable def specialAdelicModify
    (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) : IntegralLattice V :=
  adelicModify L (L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalToOrthogonal h)

/-- Definitional equation for `specialAdelicModify L h`. -/
theorem specialAdelicModify_def (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) :
    specialAdelicModify L h =
      adelicModify L (L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalToOrthogonal h) := by
  rfl

/-- The `ℤ`-carrier of `specialAdelicModify L h` is `adelicCarrier L` of the image of `h` in
`O(V)(𝔸_f)`. -/
@[simp, grind =]
theorem specialAdelicModify_carrier (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) :
    (specialAdelicModify L h).carrier =
      adelicCarrier L (L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalToOrthogonal h) :=
  adelicModify_carrier L _

/-- Special adelic lattice modification leaves the ambient rational bilinear form unchanged. -/
@[simp, grind =]
theorem specialAdelicModify_form (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) :
    (specialAdelicModify L h).form = L.form := adelicModify_form L _

private theorem specialAdelicModify_norm
    (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) :
    (specialAdelicModify L h).norm = L.norm := by
  rw [norm_def, specialAdelicModify_form, ← norm_def]

/-- Special adelic modification preserves nondegeneracy of the ambient rational form. -/
instance instIsNondegenerateSpecialAdelicModify
    (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) :
    (specialAdelicModify L h).IsNondegenerate := instIsNondegenerateAdelicModify L _

/-- The set `𝒢_B⁺(L)` of proper isometry classes of `h · L` for `h ∈ SO(V)(𝔸_f)`. -/
noncomputable def specialAdelicGenusProperClasses : Set (ProperIsometryQuotient V) :=
  Set.range fun h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal ↦
    (specialAdelicModify L h).properIsometryClass

/-- Definitional equation for `specialAdelicGenusProperClasses L`. -/
theorem specialAdelicGenusProperClasses_def :
    specialAdelicGenusProperClasses L =
      Set.range fun h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal ↦
        (specialAdelicModify L h).properIsometryClass := by rfl

/-- A proper isometry class `d` lies in `specialAdelicGenusProperClasses L` iff it equals
`(specialAdelicModify L h).properIsometryClass` for some `h ∈ SO(V)(𝔸_f)`. -/
@[simp, grind =]
theorem mem_specialAdelicGenusProperClasses_iff {d : ProperIsometryQuotient V} :
    d ∈ specialAdelicGenusProperClasses L ↔
      ∃ h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal,
        (specialAdelicModify L h).properIsometryClass = d := Iff.rfl

/-- At every prime `p`, the `p`-adic localization of `(g · L).carrier` is `g_p(L_p)`. -/
theorem padicLocalization_adelicModify (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal)
    (p : Nat.Primes) :
    (adelicModify L g).carrier.padicLocalization p = (L.carrier.padicLocalization p).map
      ((g p : ℚ_[p] ⊗[ℚ] V ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] V).restrictScalars ℤ_[p]).toLinearMap := by
  rw [adelicModify_carrier, padicLocalization_adelicCarrier]

private noncomputable def adelicModifyLocalEquiv
    (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) (p : Nat.Primes) :
    L.LocalCarrier p ≃ₗ[ℤ_[p]] (adelicModify L g).LocalCarrier p :=
  have hmap : LinearMap.range ((adelicModify L g).localizationToCompletion p) =
      (LinearMap.range (L.localizationToCompletion p)).map (padicRestrictHom p (g p).1) := by
    rw [(adelicModify L g).range_localizationToCompletion p,
      L.range_localizationToCompletion p, padicLocalization_adelicModify L g p]
  ((LinearEquiv.ofInjective (L.localizationToCompletion p)
    (L.localizationToCompletion_injective p)).trans
    (((g p).1.restrictScalars ℤ_[p]).ofSubmodules _ _ hmap.symm)).trans
    (LinearEquiv.ofInjective ((adelicModify L g).localizationToCompletion p)
      ((adelicModify L g).localizationToCompletion_injective p)).symm

private theorem localizationToCompletion_adelicModifyLocalEquiv
    (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) (p : Nat.Primes) (x : L.LocalCarrier p) :
    (adelicModify L g).localizationToCompletion p (adelicModifyLocalEquiv L g p x) =
      (g p : ℚ_[p] ⊗[ℚ] V ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] V) (L.localizationToCompletion p x) := by
  dsimp only [adelicModifyLocalEquiv]
  set eM := LinearEquiv.ofInjective ((adelicModify L g).localizationToCompletion p)
    ((adelicModify L g).localizationToCompletion_injective p)
  have hM (y : (adelicModify L g).LocalCarrier p) :
      (adelicModify L g).localizationToCompletion p y = (eM y : ℚ_[p] ⊗[ℚ] V) := rfl
  rw [hM, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; rfl

/-- The explicit `ℤ_p`-linear isometry `(L_p, B_{L, p}) ≃ ((g · L)_p, B_{g · L, p})` induced by
`g_p ∈ O(V_p)` along the canonical injections into `V_p`. -/
noncomputable def adelicModifyLocalIsometry (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal)
    (p : Nat.Primes) :
    (L.localIntegralForm p).IsometryEquiv ((adelicModify L g).localIntegralForm p) where
  toLinearEquiv := adelicModifyLocalEquiv L g p
  map_app' x y := FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] <| by
    rw [← (adelicModify L g).completedRationalForm_localizationToCompletion p,
      ← L.completedRationalForm_localizationToCompletion p]
    change (adelicModify L g).completedRationalForm p
      ((adelicModify L g).localizationToCompletion p (adelicModifyLocalEquiv L g p x))
      ((adelicModify L g).localizationToCompletion p (adelicModifyLocalEquiv L g p y)) = _
    rw [localizationToCompletion_adelicModifyLocalEquiv,
      localizationToCompletion_adelicModifyLocalEquiv,
      completedRationalForm_def, adelicModify_form, ← completedRationalForm_def]
    exact completedRationalForm_apply_orthogonalGroup L p (g p) _ _

/-- The canonical injection into `ℚ_[p] ⊗[ℚ] V` intertwines `adelicModifyLocalIsometry L g p` with
the local orthogonal transformation `g p`. -/
@[simp]
theorem localizationToCompletion_adelicModifyLocalIsometry
    (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) (p : Nat.Primes) (x : L.LocalCarrier p) :
    (adelicModify L g).localizationToCompletion p (adelicModifyLocalIsometry L g p x) =
      (g p : ℚ_[p] ⊗[ℚ] V ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] V) (L.localizationToCompletion p x) :=
  localizationToCompletion_adelicModifyLocalEquiv L g p x

/-- Every adelic lattice modification `g · L` belongs to the genus of `L`. -/
theorem sameGenus_adelicModify (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    L.SameGenus (adelicModify L g) :=
  (sameGenus_iff_localIntegralForm_equivalent (by rw [adelicModify_form])).mpr fun p _ ↦
    ⟨adelicModifyLocalIsometry L g ⟨p, Fact.out⟩⟩

/-- Every special adelic lattice modification `h · L` belongs to the genus of `L`. -/
theorem sameGenus_specialAdelicModify
    (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) :
    L.SameGenus (specialAdelicModify L h) := sameGenus_adelicModify L _

/-- The isometry class of `adelicModify L g` lies in `ambientGenusClasses L`. -/
theorem adelicModify_isometryClass_mem_ambientGenusClasses
    (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    (adelicModify L g).isometryClass ∈ ambientGenusClasses L := by
  rw [isometryClass_mem_ambientGenusClasses_iff, adelicModify_form]
  exact ⟨sameGenus_adelicModify L g, .refl L.form⟩

/-- Every proper isometry class in `specialAdelicGenusProperClasses L` lies in
`L.genusProperClasses`. -/
theorem specialAdelicGenusProperClasses_subset_genusProperClasses :
    specialAdelicGenusProperClasses L ⊆ L.genusProperClasses := by
  rintro _ ⟨h, rfl⟩
  exact properIsometryClass_mem_genusProperClasses_iff.mpr (sameGenus_specialAdelicModify L h)

/-- Modifying `L` by the identity adele returns `L`. -/
@[simp]
theorem adelicModify_one : adelicModify L 1 = L := by
  refine TauCeti.IntegralLattice.ext ?_ (adelicModify_form L 1)
  rw [adelicModify_carrier]
  refine (Submodule.eq_iff_forall_padicLocalization_eq (adelicCarrier L 1)).mpr fun p ↦ ?_
  rw [padicLocalization_adelicCarrier L 1 p]; ext x; simp

/-- Special adelic modification by the identity adele returns `L`. -/
@[simp]
theorem specialAdelicModify_one : specialAdelicModify L 1 = L := by
  rw [specialAdelicModify_def, map_one, adelicModify_one]

/-- At every prime `p`, the localization of `((g * g') · L).carrier` is `g_p((g' · L)_p)`. -/
theorem padicLocalization_adelicModify_mul
    (g g' : L.orthogonalCompactOpens.finiteAdelicOrthogonal) (p : Nat.Primes) :
    (adelicModify L (g * g')).carrier.padicLocalization p =
      ((adelicModify L g').carrier.padicLocalization p).map
        ((g p : ℚ_[p] ⊗[ℚ] V ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] V).restrictScalars ℤ_[p]).toLinearMap := by
  rw [padicLocalization_adelicModify L (g * g') p, padicLocalization_adelicModify L g' p,
    ← Submodule.map_comp]; rfl

/-- Right multiplication by `k ∈ K_{𝔸_f}(L)` leaves `g · L` unchanged. -/
theorem adelicModify_mul_of_mem_integralSubgroup
    (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal)
    {k : L.orthogonalCompactOpens.finiteAdelicOrthogonal}
    (hk : k ∈ integralSubgroup L.orthogonalCompactOpens.orthogonal) :
    adelicModify L (g * k) = adelicModify L g := by
  refine TauCeti.IntegralLattice.ext
      ((Submodule.eq_iff_forall_padicLocalization_eq _).mpr fun p ↦ ?_)
      (by rw [adelicModify_form, adelicModify_form])
  have hkp : k p ∈ L.localStabilizer p :=
    L.orthogonalCompactOpens_orthogonal p ▸ (mem_integralSubgroup _ k).mp hk p
  rw [padicLocalization_adelicModify_mul L g k p, padicLocalization_adelicModify L k p,
    (map_padicLocalization_eq_self_iff L p (k p)).mpr hkp, padicLocalization_adelicModify L g p]

private theorem specialAdelicModify_mul_of_mem_integralSubgroup
    (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal)
    {k : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal}
    (hk : k ∈ integralSubgroup L.orthogonalCompactOpens.specialOrthogonal) :
    specialAdelicModify L (h * k) = specialAdelicModify L h := by
  rw [specialAdelicModify_def, map_mul, specialAdelicModify_def]
  refine adelicModify_mul_of_mem_integralSubgroup L _ (mem_integralSubgroup _ _ |>.mpr fun p ↦ ?_)
  rw [OrthogonalCompactOpens.finiteAdelicSpecialOrthogonalToOrthogonal_apply,
    ← L.orthogonalCompactOpens.mem_specialOrthogonal_iff p (k p)]
  exact (mem_integralSubgroup _ k).mp hk p

/-- Two adelic modifications `g · L` and `g' · L` coincide iff `g⁻¹ * g' ∈ K_{𝔸_f}(L)`. -/
theorem adelicModify_eq_adelicModify_iff
    {g g' : L.orthogonalCompactOpens.finiteAdelicOrthogonal} :
    adelicModify L g = adelicModify L g' ↔
      g⁻¹ * g' ∈ integralSubgroup L.orthogonalCompactOpens.orthogonal := by
  refine ⟨fun heq ↦ (mem_integralSubgroup _ _).mpr fun p ↦ ?_, fun hmem ↦ ?_⟩
  · rw [L.orthogonalCompactOpens_orthogonal p, ← map_padicLocalization_eq_self_iff L p]
    have hp := congrArg (fun M : IntegralLattice V ↦ M.carrier.padicLocalization p) heq
    rw [padicLocalization_adelicModify L g p, padicLocalization_adelicModify L g' p] at hp
    have hmap := congrArg (Submodule.map (padicRestrictHom p (g⁻¹ p).1)) hp.symm
    rw [← Submodule.map_comp, ← Submodule.map_comp] at hmap
    have hid : (padicRestrictHom p (g⁻¹ p).1).comp (padicRestrictHom p (g p).1) = LinearMap.id :=
      LinearMap.ext fun x ↦ by
        change ((g p)⁻¹ * g p : orthogonalGroup (L.norm.baseChange ℚ_[p])).1 x = x
        rw [inv_mul_cancel]; rfl
    rwa [hid, Submodule.map_id] at hmap
  · have hmul := adelicModify_mul_of_mem_integralSubgroup L g hmem
    rwa [mul_inv_cancel_left, eq_comm] at hmul

/-- An adelic modification `g · L` equals `L` if and only if `g ∈ K_{𝔸_f}(L)`. -/
@[simp]
theorem adelicModify_eq_self_iff {g : L.orthogonalCompactOpens.finiteAdelicOrthogonal} :
    adelicModify L g = L ↔ g ∈ integralSubgroup L.orthogonalCompactOpens.orthogonal := by
  calc adelicModify L g = L ↔ L = adelicModify L g := eq_comm
    _ ↔ adelicModify L 1 = adelicModify L g := by rw [adelicModify_one]
    _ ↔ (1 : L.orthogonalCompactOpens.finiteAdelicOrthogonal)⁻¹ * g ∈
          integralSubgroup L.orthogonalCompactOpens.orthogonal :=
        adelicModify_eq_adelicModify_iff L
    _ ↔ g ∈ integralSubgroup L.orthogonalCompactOpens.orthogonal := by rw [inv_one, one_mul]

private theorem specialAdelicModify_eq_specialAdelicModify_iff
    {h h' : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal} :
    specialAdelicModify L h = specialAdelicModify L h' ↔
      h⁻¹ * h' ∈ integralSubgroup L.orthogonalCompactOpens.specialOrthogonal := by
  rw [specialAdelicModify_def, specialAdelicModify_def, adelicModify_eq_adelicModify_iff,
    ← map_inv, ← map_mul, mem_integralSubgroup, mem_integralSubgroup]
  refine forall_congr' fun p ↦ ?_
  rw [OrthogonalCompactOpens.finiteAdelicSpecialOrthogonalToOrthogonal_apply,
    L.orthogonalCompactOpens.mem_specialOrthogonal_iff]

/-- Every rational orthogonal transformation `γ ∈ O(V)(ℚ)` restricts to an integral-lattice
isometry `g · L ≃ (Δ(γ) * g) · L`. -/
noncomputable def adelicModifyDiagonalIsometry (γ : orthogonalGroup L.norm)
    (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    Isometry (adelicModify L g)
      (adelicModify L (L.orthogonalCompactOpens.finiteAdelicOrthogonalDiagonal γ * g)) where
  toIsometryEquiv :=
    { toLinearEquiv := (γ : V ≃ₗ[ℚ] V)
      map_app' := fun x y ↦ by
        rw [adelicModify_form, adelicModify_form]; exact form_apply_orthogonalGroup L γ x y }
  map_carrier := by
    ext w; rw [Submodule.mem_map_equiv]
    change (γ⁻¹ : orthogonalGroup L.norm).1 w ∈ (adelicModify L g).carrier ↔
      w ∈ (adelicModify L
        (L.orthogonalCompactOpens.finiteAdelicOrthogonalDiagonal γ * g)).carrier
    rw [adelicModify_carrier, adelicModify_carrier, mem_adelicCarrier_iff,
      mem_adelicCarrier_iff]
    refine forall_congr' fun p ↦ ?_
    let γp := orthogonalGroupBaseChange (A := ℚ_[p]) L.norm γ
    have hγw : (1 : ℚ_[p]) ⊗ₜ[ℚ] ((γ⁻¹ : orthogonalGroup L.norm) : V ≃ₗ[ℚ] V) w =
        (γp⁻¹ : orthogonalGroup (L.norm.baseChange ℚ_[p])).1 ((1 : ℚ_[p]) ⊗ₜ[ℚ] w) := by
      rw [← map_inv (orthogonalGroupBaseChange (A := ℚ_[p]) L.norm) γ,
        orthogonalGroupBaseChange_apply_tmul]
    have hmul (x : ℚ_[p] ⊗[ℚ] V) :
        ((L.orthogonalCompactOpens.finiteAdelicOrthogonalDiagonal γ * g) p).1 x =
          γp.1 ((g p).1 x) := by
      rw [RestrictedProduct.mul_apply, OrthogonalCompactOpens.finiteAdelicOrthogonalDiagonal_apply]
      rfl
    rw [hγw]; refine ⟨fun ⟨x, hx, hxw⟩ ↦ ?_, fun ⟨x, hx, hxw⟩ ↦ ?_⟩
    · have hrhs : γp.1 ((γp⁻¹).1 ((1 : ℚ_[p]) ⊗ₜ[ℚ] w)) = (1 : ℚ_[p]) ⊗ₜ[ℚ] w := by
        change (γp * γp⁻¹).1 ((1 : ℚ_[p]) ⊗ₜ[ℚ] w) = _; rw [mul_inv_cancel]; rfl
      exact ⟨x, hx, (hmul x).trans ((congrArg γp.1 hxw).trans hrhs)⟩
    · have hlhs : (γp⁻¹).1 (γp.1 ((g p).1 x)) = (g p).1 x := by
        change (γp⁻¹ * γp).1 ((g p).1 x) = _; rw [inv_mul_cancel]; rfl
      exact ⟨x, hx, hlhs.symm.trans (congrArg (γp⁻¹).1 ((hmul x).symm.trans hxw))⟩

/-- Evaluation formula for the diagonal equivariance isometry
`adelicModifyDiagonalIsometry L γ g`. -/
@[simp]
theorem adelicModifyDiagonalIsometry_apply (γ : orthogonalGroup L.norm)
    (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) (x : V) :
    adelicModifyDiagonalIsometry L γ g x = (γ : V ≃ₗ[ℚ] V) x := by rfl

/-- Every rational proper orthogonal transformation `γ ∈ SO(V)(ℚ)` restricts to an
integral-lattice isometry `h · L ≃ (Δ⁺(γ) * h) · L`. -/
noncomputable def specialAdelicModifyDiagonalIsometry [FiniteDimensional ℚ V]
    (γ : TauCeti.QuadraticMap.specialOrthogonalGroup L.norm)
    (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) :
    Isometry (specialAdelicModify L h)
      (specialAdelicModify L
        (L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalDiagonal γ * h)) where
  toIsometryEquiv :=
    { toLinearEquiv := (γ : V ≃ₗ[ℚ] V)
      map_app' := fun x y ↦ by
        rw [specialAdelicModify_form, specialAdelicModify_form]
        have hform := form_apply_orthogonalGroup L (specialOrthogonalToOrthogonal L.norm γ) x y
        rwa [coe_specialOrthogonalToOrthogonal] at hform }
  map_carrier := by
    let U := L.orthogonalCompactOpens
    have heq : specialAdelicModify L (U.finiteAdelicSpecialOrthogonalDiagonal γ * h) =
        adelicModify L (U.finiteAdelicOrthogonalDiagonal (specialOrthogonalToOrthogonal L.norm γ) *
          U.finiteAdelicSpecialOrthogonalToOrthogonal h) := by
      rw [specialAdelicModify_def, map_mul,
        U.finiteAdelicSpecialOrthogonalToOrthogonal_finiteAdelicSpecialOrthogonalDiagonal]
    have hmap := (adelicModifyDiagonalIsometry L (specialOrthogonalToOrthogonal L.norm γ)
      (U.finiteAdelicSpecialOrthogonalToOrthogonal h)).map_carrier
    change ((adelicModify L (U.finiteAdelicSpecialOrthogonalToOrthogonal h)).carrier).map
      ((((specialOrthogonalToOrthogonal L.norm γ : orthogonalGroup L.norm) : V ≃ₗ[ℚ] V)
        |>.restrictScalars ℤ).toLinearMap) = _ at hmap
    rwa [coe_specialOrthogonalToOrthogonal, ← specialAdelicModify_def L h, ← heq] at hmap

/-- Evaluation formula for the special diagonal equivariance isometry
`specialAdelicModifyDiagonalIsometry L γ h`. -/
@[simp]
theorem specialAdelicModifyDiagonalIsometry_apply [FiniteDimensional ℚ V]
    (γ : TauCeti.QuadraticMap.specialOrthogonalGroup L.norm)
    (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) (x : V) :
    specialAdelicModifyDiagonalIsometry L γ h x = (γ : V ≃ₗ[ℚ] V) x := by rfl

/-- When `γ ∈ SO(V)(ℚ)`, the diagonal equivariance isometry on `specialAdelicModify` is proper. -/
theorem isProper_specialAdelicModifyDiagonalIsometry [FiniteDimensional ℚ V]
    (γ : TauCeti.QuadraticMap.specialOrthogonalGroup L.norm)
    (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) :
    (specialAdelicModifyDiagonalIsometry L γ h).IsProper := by
  have hcoe : (specialAdelicModifyDiagonalIsometry L γ h : V ≃ₗ[ℚ] V) = (γ : V ≃ₗ[ℚ] V) :=
    LinearEquiv.ext fun x ↦ specialAdelicModifyDiagonalIsometry_apply L γ h x
  rw [Isometry.isProper_iff, hcoe, det_coe_specialOrthogonalGroup]; exact zero_lt_one

private theorem exists_adelicModify_eq_of_form_eq {M' : IntegralLattice V}
    (hM'form : M'.form = L.form) (hgen : L.SameGenus M') :
    ∃ g : L.orthogonalCompactOpens.finiteAdelicOrthogonal, adelicModify L g = M' := by
  classical
  have hev := Submodule.eventually_padicLocalization_eq (N := L.carrier) M'.carrier
  have hloc : ∀ p : Nat.Primes, ∃ gp : orthogonalGroup (L.norm.baseChange ℚ_[p]),
      (L.carrier.padicLocalization p).map (padicRestrictHom p gp.1) =
        M'.carrier.padicLocalization p ∧
      (M'.carrier.padicLocalization p = L.carrier.padicLocalization p →
        gp ∈ L.orthogonalCompactOpens.orthogonal p) := fun p ↦ by
    by_cases hp : M'.carrier.padicLocalization p = L.carrier.padicLocalization p
    · refine ⟨1, ?_, fun _ ↦ one_mem _⟩; rw [hp]; ext z; simp [padicRestrictHom]
    · obtain ⟨σ⟩ := hgen.localIntegralForm_equivalent p
      let φ := completedIsometryEquiv p σ
      have hgp_orth : φ.toLinearEquiv ∈ orthogonalGroup (L.norm.baseChange ℚ_[p]) :=
        mem_orthogonalGroup_iff.mpr fun x ↦ by
          rw [norm_baseChange_eq_toQuadraticMap L p, LinearMap.BilinMap.toQuadraticMap_apply,
            LinearMap.BilinMap.toQuadraticMap_apply]
          have hcomp : L.completedRationalForm p = M'.completedRationalForm p := by
            rw [L.completedRationalForm_def, ← hM'form, M'.completedRationalForm_def]
          exact (congrFun (congrArg DFunLike.coe
            (congrFun (congrArg DFunLike.coe hcomp) (φ x))) (φ x)).trans (φ.map_app x x)
      refine ⟨⟨φ.toLinearEquiv, hgp_orth⟩, ?_, fun h ↦ absurd h hp⟩
      rw [← L.range_localizationToCompletion p, ← M'.range_localizationToCompletion p]
      ext z; simp only [Submodule.mem_map, LinearMap.mem_range]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨σ x, (completedIsometryEquiv_localizationToCompletion p σ x).symm⟩
      · rintro ⟨y, rfl⟩
        refine ⟨L.localizationToCompletion p (σ.symm y), ⟨σ.symm y, rfl⟩, ?_⟩
        change completedIsometryEquiv p σ (L.localizationToCompletion p (σ.symm y)) = _
        rw [completedIsometryEquiv_localizationToCompletion, σ.apply_symm_apply]
  choose gp hgp_map hgp_mem using hloc
  let g : L.orthogonalCompactOpens.finiteAdelicOrthogonal :=
    ⟨gp, by filter_upwards [hev] with p hp using hgp_mem p hp⟩
  exact ⟨g, TauCeti.IntegralLattice.ext ((Submodule.eq_iff_forall_padicLocalization_eq _).mpr
    fun p ↦ (padicLocalization_adelicModify L g p).trans (hgp_map p))
    ((adelicModify_form L g).trans hM'form.symm)⟩

/-- The canonical bijection `Φ_L : O(V)(ℚ) \ O(V)(𝔸_f) / K_{𝔸_f}(L) ≃ 𝒢_B(L)` sending the double
coset of `g` to `[g · L]`. -/
noncomputable def adelicDoubleCosetEquivAmbientGenusClasses :
    L.orthogonalCompactOpens.finiteAdelicOrthogonalDoubleCoset ≃ ambientGenusClasses L :=
  Equiv.ofBijective
    (Quotient.lift
      (fun g : L.orthogonalCompactOpens.finiteAdelicOrthogonal ↦
        (⟨(adelicModify L g).isometryClass,
          adelicModify_isometryClass_mem_ambientGenusClasses L g⟩ : ambientGenusClasses L))
      fun g g' hrel ↦ by
        obtain ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hrel
        apply Subtype.ext; dsimp only; rw [adelicModify_mul_of_mem_integralSubgroup L _ hk]
        exact (adelicModifyDiagonalIsometry L γ g).isometryClass_eq)
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂' q₁ q₂ (fun g g' hgg' ↦ by
      obtain ⟨e⟩ := isometryClass_eq_isometryClass_iff.mp (congrArg Subtype.val hgg')
      let γ : orthogonalGroup L.norm := ⟨(e : V ≃ₗ[ℚ] V), mem_orthogonalGroup_iff.mpr fun x ↦ by
        have h := e.norm_apply x; rwa [adelicModify_norm, adelicModify_norm] at h⟩
      have hmod := (adelicModifyDiagonalIsometry L γ g).transport_eq.symm.trans e.transport_eq
      exact Quotient.sound' (DoubleCoset.rel_iff.mpr
        ⟨L.orthogonalCompactOpens.finiteAdelicOrthogonalDiagonal γ, ⟨γ, rfl⟩,
          (L.orthogonalCompactOpens.finiteAdelicOrthogonalDiagonal γ * g)⁻¹ * g',
          (adelicModify_eq_adelicModify_iff L).mp hmod, (mul_inv_cancel_left _ g').symm⟩)) hq,
    fun ⟨c, hc⟩ ↦ by
      obtain ⟨M, rfl⟩ := isometryClass_surjective c
      obtain ⟨hgen, ⟨ψ⟩⟩ := isometryClass_mem_ambientGenusClasses_iff.mp hc
      have hM'form : (M.transport (ψ.symm : V ≃ₗ[ℚ] V)).form = L.form := by
        ext x y; rw [transport_form, LinearMap.BilinForm.comp_apply]; exact ψ.map_app y x
      obtain ⟨g, hg⟩ := exists_adelicModify_eq_of_form_eq L hM'form
        (hgen.trans (M.transportIsometry (ψ.symm : V ≃ₗ[ℚ] V)).sameGenus)
      refine ⟨DoubleCoset.mk _ _ g, Subtype.ext ?_⟩
      change (adelicModify L g).isometryClass = M.isometryClass
      rw [hg]; exact (M.transportIsometry (ψ.symm : V ≃ₗ[ℚ] V)).symm.isometryClass_eq⟩

/-- Evaluation of `adelicDoubleCosetEquivAmbientGenusClasses L` on the double coset of `g`. -/
@[simp]
theorem adelicDoubleCosetEquivAmbientGenusClasses_apply_mk
    (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    adelicDoubleCosetEquivAmbientGenusClasses L
        (DoubleCoset.mk L.orthogonalCompactOpens.finiteAdelicOrthogonalDiagonal.range
          (integralSubgroup L.orthogonalCompactOpens.orthogonal) g) =
      ⟨(adelicModify L g).isometryClass,
        adelicModify_isometryClass_mem_ambientGenusClasses L g⟩ := by rfl

/-- Whenever every lattice `M` in `V` in the genus of `L` has ambient rational form equivalent to
`L.form`, `O(V)(ℚ) \ O(V)(𝔸_f) / K_{𝔸_f}(L)` is in bijection with `L.genusClasses`. -/
noncomputable def adelicDoubleCosetEquivGenusClasses
    (hHM : ∀ M : IntegralLattice V, L.SameGenus M → L.form.Equivalent M.form) :
    L.orthogonalCompactOpens.finiteAdelicOrthogonalDoubleCoset ≃ L.genusClasses :=
  (adelicDoubleCosetEquivAmbientGenusClasses L).trans
    (Equiv.subtypeEquivRight fun c ↦ Set.ext_iff.mp (ambientGenusClasses_eq_genusClasses hHM) c)

/-- Evaluation of `adelicDoubleCosetEquivGenusClasses L hHM` on the double coset of `g`. -/
@[simp]
theorem adelicDoubleCosetEquivGenusClasses_apply_mk
    (hHM : ∀ M : IntegralLattice V, L.SameGenus M → L.form.Equivalent M.form)
    (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    adelicDoubleCosetEquivGenusClasses L hHM
        (DoubleCoset.mk L.orthogonalCompactOpens.finiteAdelicOrthogonalDiagonal.range
          (integralSubgroup L.orthogonalCompactOpens.orthogonal) g) =
      ⟨(adelicModify L g).isometryClass,
        isometryClass_mem_genusClasses_iff.mpr (sameGenus_adelicModify L g)⟩ := by
  apply Subtype.ext; simp [adelicDoubleCosetEquivGenusClasses]

/-- Under rational equivalence on `gen(L)`, the cardinality of the finite adelic orthogonal
double-coset quotient equals `L.classNumber`. -/
theorem natCard_finiteAdelicOrthogonalDoubleCoset_eq_classNumber
    (hHM : ∀ M : IntegralLattice V, L.SameGenus M → L.form.Equivalent M.form) :
    Nat.card L.orthogonalCompactOpens.finiteAdelicOrthogonalDoubleCoset = L.classNumber :=
  L.classNumber_def ▸ Nat.card_congr (adelicDoubleCosetEquivGenusClasses L hHM)

section ProperBijection

variable [FiniteDimensional ℚ V]

/-- The canonical bijection `Φ_L⁺ : SO(V)(ℚ) \ SO(V)(𝔸_f) / K_{𝔸_f}⁺(L) ≃ 𝒢_B⁺(L)` sending the
special orthogonal double coset of `h` to `[h · L]⁺`. -/
noncomputable def specialAdelicDoubleCosetEquivProperClasses :
    L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalDoubleCoset ≃
      specialAdelicGenusProperClasses L :=
  Equiv.ofBijective
    (Quotient.lift
      (fun h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal ↦
        (⟨(specialAdelicModify L h).properIsometryClass,
          (mem_specialAdelicGenusProperClasses_iff L).mpr ⟨h, rfl⟩⟩ :
            specialAdelicGenusProperClasses L))
      fun h h' hrel ↦ by
        obtain ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hrel
        apply Subtype.ext; dsimp only
        rw [specialAdelicModify_mul_of_mem_integralSubgroup L _ hk]
        exact (isProper_specialAdelicModifyDiagonalIsometry L γ h).properIsometryClass_eq)
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂' q₁ q₂ (fun h h' hhh' ↦ by
      obtain ⟨e, he_prop⟩ :=
        properIsometryClass_eq_properIsometryClass_iff.mp (congrArg Subtype.val hhh')
      have he_orth : (e : V ≃ₗ[ℚ] V) ∈ orthogonalGroup L.norm :=
        mem_orthogonalGroup_iff.mpr fun x ↦ by
          have hx := e.norm_apply x
          rwa [specialAdelicModify_norm, specialAdelicModify_norm] at hx
      have he_det : LinearEquiv.det (e : V ≃ₗ[ℚ] V) = 1 := by
        have hsep := (QuadraticMap.nondegenerate_polar_iff.mpr L.nondegenerate_norm).1
        have hsq := congrArg (fun u : ℚˣ ↦ (u : ℚ))
          (orthogonalDet_sq hsep ⟨(e : V ≃ₗ[ℚ] V), he_orth⟩)
        rw [orthogonalDet_apply] at hsq
        rcases sq_eq_one_iff.mp hsq with hd | hd
        · exact Units.ext hd
        · exfalso; linarith [(Isometry.isProper_iff e).mp he_prop]
      let γ : TauCeti.QuadraticMap.specialOrthogonalGroup L.norm :=
        ⟨(e : V ≃ₗ[ℚ] V), TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mpr ⟨he_orth, he_det⟩⟩
      have hmod : specialAdelicModify L
          (L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalDiagonal γ * h) =
            specialAdelicModify L h' := by
        have h1 := (specialAdelicModifyDiagonalIsometry L γ h).transport_eq
        have hcoe : (specialAdelicModifyDiagonalIsometry L γ h : V ≃ₗ[ℚ] V) = (e : V ≃ₗ[ℚ] V) :=
          LinearEquiv.ext fun x ↦ specialAdelicModifyDiagonalIsometry_apply L γ h x
        rw [hcoe] at h1; exact h1.symm.trans e.transport_eq
      exact Quotient.sound' (DoubleCoset.rel_iff.mpr
        ⟨L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalDiagonal γ, ⟨γ, rfl⟩,
          (L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalDiagonal γ * h)⁻¹ * h',
          (specialAdelicModify_eq_specialAdelicModify_iff L).mp hmod,
          (mul_inv_cancel_left _ h').symm⟩)) hq,
    fun ⟨d, hd⟩ ↦ by
      obtain ⟨h, rfl⟩ := (mem_specialAdelicGenusProperClasses_iff L).mp hd
      exact ⟨DoubleCoset.mk _ _ h, rfl⟩⟩

/-- Evaluation of `specialAdelicDoubleCosetEquivProperClasses L` on the special double coset of
`h`. -/
@[simp]
theorem specialAdelicDoubleCosetEquivProperClasses_apply_mk
    (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) :
    specialAdelicDoubleCosetEquivProperClasses L
        (DoubleCoset.mk L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalDiagonal.range
          (integralSubgroup L.orthogonalCompactOpens.specialOrthogonal) h) =
      ⟨(specialAdelicModify L h).properIsometryClass,
        (mem_specialAdelicGenusProperClasses_iff L).mpr ⟨h, rfl⟩⟩ := by rfl

private theorem exists_improper_rational_isometry [Nontrivial V] :
    ∃ τ : L.form.IsometryEquiv L.form, (LinearEquiv.det (τ : V ≃ₗ[ℚ] V) : ℚ) < 0 := by
  obtain ⟨u, hu⟩ := L.exists_integralNorm_ne_zero
  let _ : Invertible (L.norm (u : V)) :=
    invertibleOfNonzero (L.integralNorm_cast u ▸ Int.cast_ne_zero.mpr hu)
  let r := reflectionOrthogonal L.norm (u : V)
  have hdet : LinearEquiv.det (r : V ≃ₗ[ℚ] V) = (-1 : ℚˣ) := by
    rw [← orthogonalDet_apply, orthogonalDet_reflectionOrthogonal]
  exact ⟨{ toLinearEquiv := r, map_app' := fun x y ↦ form_apply_orthogonalGroup L r x y },
    by rw [hdet]; norm_num⟩

private theorem exists_specialAdelicModify_eq_adelicModify
    (himproper : ∀ p : Nat.Primes,
      ∃ r ∈ L.localStabilizer p, orthogonalDet (L.norm.baseChange ℚ_[p]) r = -1)
    (g : L.orthogonalCompactOpens.finiteAdelicOrthogonal) :
    ∃ h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal,
      specialAdelicModify L h = adelicModify L g := by
  classical
  choose r hr_mem hr_det using himproper
  let kFun : ∀ p : Nat.Primes, orthogonalGroup (L.norm.baseChange ℚ_[p]) := fun p ↦
    if orthogonalDet (L.norm.baseChange ℚ_[p]) (g p) = 1 then 1 else r p
  have hk_mem : ∀ p : Nat.Primes, kFun p ∈ L.orthogonalCompactOpens.orthogonal p := fun p ↦ by
    rw [L.orthogonalCompactOpens_orthogonal p]; dsimp only [kFun]
    split_ifs; exacts [one_mem _, hr_mem p]
  let k : L.orthogonalCompactOpens.finiteAdelicOrthogonal := ⟨kFun, .of_forall hk_mem⟩
  have hgk_so : ∀ p : Nat.Primes, (g * k⁻¹) p ∈
      specialOrthogonalWithin (L.norm.baseChange ℚ_[p]) := fun p ↦ by
    rw [QuadraticMap.mem_specialOrthogonalWithin_iff, ← orthogonalDet_apply,
      RestrictedProduct.mul_apply, RestrictedProduct.inv_apply, map_mul, map_inv]
    change orthogonalDet (L.norm.baseChange ℚ_[p]) (g p) *
      (orthogonalDet (L.norm.baseChange ℚ_[p]) (kFun p))⁻¹ = 1
    have hQ := QuadraticForm.Nondegenerate.baseChange (L := ℚ_[p]) L.nondegenerate_norm
    have hsq := congrArg (fun u : ℚ_[p]ˣ ↦ (u : ℚ_[p]))
      (orthogonalDet_sq (QuadraticMap.nondegenerate_polar_iff.mpr hQ).1 (g p))
    rcases sq_eq_one_iff.mp hsq with hd | hd
    · have hd' : orthogonalDet (L.norm.baseChange ℚ_[p]) (g p) = 1 := Units.ext hd
      have hk1 : kFun p = 1 := by simp only [kFun, hd', ↓reduceIte]
      rw [hd', hk1, map_one, inv_one, mul_one]
    · have hd' : orthogonalDet (L.norm.baseChange ℚ_[p]) (g p) = -1 := Units.ext hd
      have hne : orthogonalDet (L.norm.baseChange ℚ_[p]) (g p) ≠ 1 := fun heq ↦ by
        have hval := congrArg Units.val (heq.symm.trans hd')
        rw [Units.val_one, Units.val_neg, Units.val_one] at hval
        exact two_ne_zero (α := ℚ_[p]) (by linear_combination hval)
      have hkr : kFun p = r p := by simp only [kFun, hne, ↓reduceIte]
      rw [hd', hkr, hr_det p, inv_neg, inv_one, neg_mul_neg, mul_one]
  obtain ⟨h, hh⟩ :=
    (L.orthogonalCompactOpens.mem_range_finiteAdelicSpecialOrthogonalToOrthogonal_iff
      (g * k⁻¹)).mpr hgk_so
  have hg_eq : g = L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalToOrthogonal h * k := by
    rw [hh, inv_mul_cancel_right]
  exact ⟨h, by
    rw [hg_eq, adelicModify_mul_of_mem_integralSubgroup L _ ((mem_integralSubgroup _ k).mpr hk_mem),
      ← specialAdelicModify_def]⟩

/-- If every local stabilizer `K_p(L)` contains an improper local isometry (`det = -1`) and every
lattice `M` in `V` in the genus of `L` has ambient rational form equivalent to `L.form`, then
`specialAdelicGenusProperClasses L` equals `L.genusProperClasses`. -/
theorem specialAdelicGenusProperClasses_eq_genusProperClasses
    (himproper : ∀ p : Nat.Primes,
      ∃ r ∈ L.localStabilizer p, orthogonalDet (L.norm.baseChange ℚ_[p]) r = -1)
    (hHM : ∀ M : IntegralLattice V, L.SameGenus M → L.form.Equivalent M.form) :
    specialAdelicGenusProperClasses L = L.genusProperClasses := by
  refine Set.Subset.antisymm (specialAdelicGenusProperClasses_subset_genusProperClasses L) ?_
  intro d hd; obtain ⟨M, rfl⟩ := properIsometryClass_surjective d
  have hgen : L.SameGenus M := properIsometryClass_mem_genusProperClasses_iff.mp hd
  have : Nontrivial V := nontrivial_of_forall_exists_localStabilizer_det_eq_neg_one L himproper
  obtain ⟨ψ₀⟩ := (hHM M hgen).symm
  obtain ⟨ψ, hψ_pos⟩ : ∃ ψ : M.form.IsometryEquiv L.form,
      0 < (LinearEquiv.det (ψ : V ≃ₗ[ℚ] V) : ℚ) := by
    by_cases hpos : 0 < (LinearEquiv.det (ψ₀ : V ≃ₗ[ℚ] V) : ℚ)
    · exact ⟨ψ₀, hpos⟩
    · obtain ⟨τ, hτ_neg⟩ := exists_improper_rational_isometry L
      refine ⟨ψ₀.trans τ, ?_⟩
      change 0 < (LinearEquiv.det ((ψ₀ : V ≃ₗ[ℚ] V).trans (τ : V ≃ₗ[ℚ] V)) : ℚ)
      rw [LinearEquiv.det_trans, Units.val_mul]
      exact mul_pos_of_neg_of_neg hτ_neg (((Units.ne_zero _).le_iff_lt).mp (not_lt.mp hpos))
  have hM'form : (M.transport (ψ : V ≃ₗ[ℚ] V)).form = L.form := by
    ext x y; rw [transport_form, LinearMap.BilinForm.comp_apply]; exact ψ.symm.map_app y x
  obtain ⟨g, hg⟩ := exists_adelicModify_eq_of_form_eq L hM'form
    (hgen.trans (M.transportIsometry (ψ : V ≃ₗ[ℚ] V)).sameGenus)
  obtain ⟨h, hh⟩ := exists_specialAdelicModify_eq_adelicModify L himproper g
  rw [mem_specialAdelicGenusProperClasses_iff]
  refine ⟨h, ?_⟩
  rw [hh, hg]
  exact ((Isometry.isProper_transportIsometry_iff M (ψ : V ≃ₗ[ℚ] V)).mpr
    hψ_pos).symm.properIsometryClass_eq

/-- Reformulation of `specialAdelicGenusProperClasses_eq_genusProperClasses` via
`[K_p(L) : K_p⁺(L)] = 2` at every prime `p`. -/
theorem specialAdelicGenusProperClasses_eq_of_relIndex
    (hindex : ∀ p : Nat.Primes,
      (specialOrthogonalWithin (L.norm.baseChange ℚ_[p])).relIndex (L.localStabilizer p) = 2)
    (hHM : ∀ M : IntegralLattice V, L.SameGenus M → L.form.Equivalent M.form) :
    specialAdelicGenusProperClasses L = L.genusProperClasses :=
  specialAdelicGenusProperClasses_eq_genusProperClasses L
    (fun p ↦ (L.relIndex_localStabilizer_eq_two_iff p).mp (hindex p)) hHM

/-- Under the local improper-stabilizer hypothesis and rational equivalence on `gen(L)`, the
special adelic double-coset quotient is canonically in bijection with `L.genusProperClasses`. -/
noncomputable def specialAdelicDoubleCosetEquivGenusProperClasses
    (himproper : ∀ p : Nat.Primes,
      ∃ r ∈ L.localStabilizer p, orthogonalDet (L.norm.baseChange ℚ_[p]) r = -1)
    (hHM : ∀ M : IntegralLattice V, L.SameGenus M → L.form.Equivalent M.form) :
    L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalDoubleCoset ≃ L.genusProperClasses :=
  (specialAdelicDoubleCosetEquivProperClasses L).trans
    (Equiv.subtypeEquivRight fun d ↦
      Set.ext_iff.mp (specialAdelicGenusProperClasses_eq_genusProperClasses L himproper hHM) d)

/-- Evaluation of `specialAdelicDoubleCosetEquivGenusProperClasses L himproper hHM` on the special
double coset of `h`. -/
@[simp]
theorem specialAdelicDoubleCosetEquivGenusProperClasses_apply_mk
    (himproper : ∀ p : Nat.Primes,
      ∃ r ∈ L.localStabilizer p, orthogonalDet (L.norm.baseChange ℚ_[p]) r = -1)
    (hHM : ∀ M : IntegralLattice V, L.SameGenus M → L.form.Equivalent M.form)
    (h : L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonal) :
    specialAdelicDoubleCosetEquivGenusProperClasses L himproper hHM
        (DoubleCoset.mk L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalDiagonal.range
          (integralSubgroup L.orthogonalCompactOpens.specialOrthogonal) h) =
      ⟨(specialAdelicModify L h).properIsometryClass,
        properIsometryClass_mem_genusProperClasses_iff.mpr
          (sameGenus_specialAdelicModify L h)⟩ := by
  apply Subtype.ext; simp [specialAdelicDoubleCosetEquivGenusProperClasses]

/-- Under the local improper-stabilizer hypothesis and rational equivalence on `gen(L)`, the
cardinality of `SO(V)(ℚ) \ SO(V)(𝔸_f) / K_{𝔸_f}⁺(L)` equals `L.properClassNumber`. -/
theorem natCard_finiteAdelicSpecialOrthogonalDoubleCoset_eq
    (himproper : ∀ p : Nat.Primes,
      ∃ r ∈ L.localStabilizer p, orthogonalDet (L.norm.baseChange ℚ_[p]) r = -1)
    (hHM : ∀ M : IntegralLattice V, L.SameGenus M → L.form.Equivalent M.form) :
    Nat.card L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalDoubleCoset =
      L.properClassNumber :=
  L.properClassNumber_def ▸
    Nat.card_congr (specialAdelicDoubleCosetEquivGenusProperClasses L himproper hHM)

/-- Relative-index form of `natCard_finiteAdelicSpecialOrthogonalDoubleCoset_eq`. -/
theorem natCard_finiteAdelicSpecialOrthogonalDoubleCoset_eq_of_relIndex
    (hindex : ∀ p : Nat.Primes,
      (specialOrthogonalWithin (L.norm.baseChange ℚ_[p])).relIndex (L.localStabilizer p) = 2)
    (hHM : ∀ M : IntegralLattice V, L.SameGenus M → L.form.Equivalent M.form) :
    Nat.card L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalDoubleCoset =
      L.properClassNumber :=
  natCard_finiteAdelicSpecialOrthogonalDoubleCoset_eq L
    (fun p ↦ (L.relIndex_localStabilizer_eq_two_iff p).mp (hindex p)) hHM

end ProperBijection

end AdelicModify

section Witnesses

private theorem not_sameGenus_unitLattice_fin_two_two_smul :
    ¬ (unitLattice (Fin 2)).SameGenus ((2 : ℤ) • unitLattice (Fin 2)) := fun h ↦ by
  have hd := h.determinant_eq
  rw [determinant_smul, unitLattice_determinant, finrank_unitLattice] at hd; norm_num at hd

private theorem unitLattice_fin_two_isometryClass_ne_two_smul :
    (unitLattice (Fin 2)).isometryClass ≠ ((2 : ℤ) • unitLattice (Fin 2)).isometryClass :=
  fun h ↦ not_sameGenus_unitLattice_fin_two_two_smul
    (Classical.choice (isometryClass_eq_isometryClass_iff.mp h)).sameGenus

/-- The isometry quotient of integral lattices on `ℚ²` is nontrivial. -/
scoped instance instNontrivialIsometryQuotientFinTwoRat :
    Nontrivial (IsometryQuotient (Fin 2 → ℚ)) :=
  ⟨⟨(unitLattice (Fin 2)).isometryClass, ((2 : ℤ) • unitLattice (Fin 2)).isometryClass,
    unitLattice_fin_two_isometryClass_ne_two_smul⟩⟩

/-- The proper isometry quotient of integral lattices on `ℚ²` is nontrivial. -/
scoped instance instNontrivialProperIsometryQuotientFinTwoRat :
    Nontrivial (ProperIsometryQuotient (Fin 2 → ℚ)) :=
  ⟨⟨(unitLattice (Fin 2)).properIsometryClass, ((2 : ℤ) • unitLattice (Fin 2)).properIsometryClass,
    fun h ↦ unitLattice_fin_two_isometryClass_ne_two_smul
      (by simpa using congrArg ProperIsometryQuotient.toIsometryQuotient h)⟩⟩

/-- Positive and negative membership witnesses for `ambientGenusClasses` on `ℚ²`. -/
theorem exists_mem_and_notMem_ambientGenusClasses :
    (∃ c : IsometryQuotient (Fin 2 → ℚ), c ∈ ambientGenusClasses (unitLattice (Fin 2))) ∧
      ∃ c : IsometryQuotient (Fin 2 → ℚ), c ∉ ambientGenusClasses (unitLattice (Fin 2)) :=
  ⟨⟨(unitLattice (Fin 2)).isometryClass,
      isometryClass_mem_ambientGenusClasses (unitLattice (Fin 2))⟩,
    ⟨((2 : ℤ) • unitLattice (Fin 2)).isometryClass,
      fun hm ↦ not_sameGenus_unitLattice_fin_two_two_smul
        (isometryClass_mem_ambientGenusClasses_iff.mp hm).1⟩⟩

/-- Positive and negative membership witnesses for `specialAdelicGenusProperClasses` on `ℚ²`. -/
theorem exists_mem_and_notMem_specialAdelicGenusProperClasses :
    (∃ d : ProperIsometryQuotient (Fin 2 → ℚ),
      d ∈ specialAdelicGenusProperClasses (unitLattice (Fin 2))) ∧
      ∃ d : ProperIsometryQuotient (Fin 2 → ℚ),
        d ∉ specialAdelicGenusProperClasses (unitLattice (Fin 2)) :=
  ⟨⟨(unitLattice (Fin 2)).properIsometryClass,
      (mem_specialAdelicGenusProperClasses_iff (unitLattice (Fin 2))).mpr
        ⟨1, by rw [specialAdelicModify_one]⟩⟩,
    ⟨((2 : ℤ) • unitLattice (Fin 2)).properIsometryClass, fun hm ↦
      not_sameGenus_unitLattice_fin_two_two_smul (properIsometryClass_mem_genusProperClasses_iff.mp
        (specialAdelicGenusProperClasses_subset_genusProperClasses (unitLattice (Fin 2)) hm))⟩⟩

/-- On `unitLattice (Fin 2)` in `ℚ²`, there exists `h ∈ SO(V)(𝔸_f)` with `h · I₂ ≠ I₂`. -/
theorem exists_specialAdelicModify_ne_self :
    ∃ h : (unitLattice (Fin 2)).orthogonalCompactOpens.finiteAdelicSpecialOrthogonal,
      specialAdelicModify (unitLattice (Fin 2)) h ≠ unitLattice (Fin 2) := by
  let L := unitLattice (Fin 2)
  let v : Fin 2 → ℚ := ![2, 1]
  let _ : Invertible (L.norm v) := invertibleOfNonzero
    (by simp [L, v, unitLattice_norm_apply, Fin.sum_univ_two]; norm_num)
  let e₀ : Fin 2 → ℚ := ![1, 0]
  let _ : Invertible (L.norm e₀) := invertibleOfNonzero
    (by simp [L, e₀, unitLattice_norm_apply, Fin.sum_univ_two])
  let r₁ := reflectionOrthogonal L.norm v
  let r₂ := reflectionOrthogonal L.norm e₀
  have hdet : LinearEquiv.det
      ((r₁ * r₂ : orthogonalGroup L.norm) : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) = 1 := by
    rw [← orthogonalDet_apply, map_mul, orthogonalDet_reflectionOrthogonal,
      orthogonalDet_reflectionOrthogonal, neg_mul_neg, one_mul]
  let γ : TauCeti.QuadraticMap.specialOrthogonalGroup L.norm :=
    ⟨(r₁ * r₂ : orthogonalGroup L.norm).1,
      TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mpr ⟨(r₁ * r₂).2, hdet⟩⟩
  let h := L.orthogonalCompactOpens.finiteAdelicSpecialOrthogonalDiagonal γ
  refine ⟨h, fun heq ↦ ?_⟩
  have h0 : specialAdelicModifyDiagonalIsometry L γ 1 (Pi.single 0 1) ∈
      (specialAdelicModify L (h * 1)).carrier := by
    rw [Isometry.apply_mem_carrier_iff, specialAdelicModify_one]
    exact single_one_mem_unitLattice_carrier (Fin 2) 0
  rw [specialAdelicModifyDiagonalIsometry_apply, mul_one, heq, mem_unitLattice_carrier_iff] at h0
  obtain ⟨z, hz⟩ := h0 0
  have hγ : (γ : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) (Pi.single 0 1) 0 = 3 / 5 := by
    have he₀_eq : (Pi.single 0 (1 : ℚ) : Fin 2 → ℚ) = e₀ := by ext i; fin_cases i <;> rfl
    rw [he₀_eq]; change (r₁ : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))
      ((r₂ : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) e₀) 0 = 3 / 5
    rw [coe_reflectionOrthogonal, coe_reflectionOrthogonal,
      TauCeti.QuadraticMap.reflection_apply_self, map_neg, reflection_apply_eq_sub_div]
    simp [L, v, e₀, QuadraticMap.polar, unitLattice_norm_apply, Fin.sum_univ_two]; norm_num
  rw [hγ] at hz
  have h5 : (5 : ℤ) * z = 3 := by exact_mod_cast (show (5 : ℚ) * z = 3 by linarith)
  omega

end Witnesses

end IntegralLattice
