module

public import TauCeti.Algebra.Lie.AdjointAction.Basic
public import TauCeti.Algebra.Lie.AdjointAction.CentralizerFiltration
public import TauCeti.Algebra.Lie.AdjointAction.ExpAdSubgroup
public import PaperLib.Algebra.Lie.Abelianization
public import Mathlib.Algebra.Lie.Killing

import Mathlib.Tactic.Abel

/-!
# Adjoint-Exponential Automorphisms, Centralizer Filtrations, and Abelianization

This module bridges the adjoint-action exponential machinery (`TauCeti.expAd`,
`TauCeti.intLieAlgebra`, `TauCeti.expAdSubgroup`) with the Killing form, descending and ascending
centralizer filtrations, and Lie algebra abelianization (`LieAlgebra.Abelianization`), under
standard Lean axioms:

1. **Killing form invariance**: Every locally `ad`-nilpotent exponential `TauCeti.expAd x hx`,
   `TauCeti.intLieAlgebra R L`, every element of Kostant's centralizer-exponential subgroup
   `TauCeti.expAdSubgroup R e`, and `exp (ad a)` for an element `a` of an associative algebra
   differing from a scalar by a nilpotent element (`isNilpotent_ad_assocAlg_sub_scalar`,
   `expAd_assocAlg_sub_scalar_preserves_killingForm`) preserves `LieAlgebra.killingForm`.
2. **Centralizer filtrations**: The descending centralizer filtration
   `centralizerFiltration R L e k = ker (ad e) ⊓ range (ad e ^ k)` (a filtration by Lie
   subalgebras in characteristic zero) and the ascending filtration
   `ascendingCentralizerFiltration R L e k = ker (ad e ^ k)` (whose supremum is the Engel
   subalgebra `LieSubalgebra.engel R e`) are equivariant under Lie equivalences, conjugated by
   `TauCeti.expAd` and `TauCeti.intLieAlgebra`, and stabilized by `TauCeti.expAdSubgroup R e`.
3. **Abelianization and inner automorphisms**: The universal equivalence
   `abelianization_universal_property_equiv`, closure of `derivedSeries R L 1` under `ℚ`-scalar
   multiplication, triviality of the induced action of `TauCeti.expAd`,
   `TauCeti.intLieAlgebra`, and `TauCeti.expAdSubgroup` on `LieAlgebra.Abelianization R L`, and
   invariance of Lie homomorphisms into abelian targets and Lie characters under `TauCeti.expAd`.
4. **Heisenberg witnesses**: Concrete non-degenerate witnesses on `TauCeti.heisenberg ℚ` showing
   strictness of the centralizer filtration at `k = 1` vs `k = 2` and a nontrivial inner
   automorphism acting trivially on abelianization.
-/

public section

namespace LieAlgebra.AdjointCartanInterop

open LieAlgebra

/-! ### 1. Killing form and trace-form invariance -/

private theorem generalLinearEquiv_symm_smul {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ψ : L ≃ₗ[R] L) (v : L) :
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R L).symm ψ • v = ψ v := by
  rw [Units.smul_def, Module.End.smul_def]
  have h := congrFun (LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R L).symm ψ)) v
  simpa using h.symm

section KillingInvariance

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L]

/-- Every locally `ad`-nilpotent inner automorphism `TauCeti.expAd x hx` preserves the Killing
form `LieAlgebra.killingForm R L`. -/
theorem expAd_preserves_killingForm {x : L}
    (hx : ∀ y, ∃ k, ((ad R L x) ^ k) y = 0) (u v : L) :
    killingForm R L (TauCeti.expAd x hx u) (TauCeti.expAd x hx v) = killingForm R L u v :=
  killingForm_of_equiv_apply (TauCeti.expAd x hx) u v

/-- For an element `x` with nilpotent adjoint action `ad R L x`, `TauCeti.expAd x` preserves
the Killing form `LieAlgebra.killingForm R L`. -/
theorem expAd_nilpotent_preserves_killingForm {x : L} (hn : IsNilpotent (ad R L x)) (u v : L) :
    killingForm R L (TauCeti.expAd x hn.exists_pow_apply_eq_zero u)
      (TauCeti.expAd x hn.exists_pow_apply_eq_zero v) = killingForm R L u v :=
  expAd_preserves_killingForm hn.exists_pow_apply_eq_zero u v

/-- Every element of the inner automorphism group `TauCeti.intLieAlgebra R L` preserves the
Killing form `LieAlgebra.killingForm R L`. -/
theorem intLieAlgebra_preserves_killingForm (g : TauCeti.intLieAlgebra R L) (u v : L) :
    killingForm R L (TauCeti.intLieAlgebraLieEquiv g u) (TauCeti.intLieAlgebraLieEquiv g v) =
      killingForm R L u v :=
  killingForm_of_equiv_apply (TauCeti.intLieAlgebraLieEquiv g) u v

/-- Action form of `intLieAlgebra_preserves_killingForm` for elements
`g ∈ TauCeti.intLieAlgebra R L`. -/
theorem intLieAlgebra_smul_preserves_killingForm {g : LinearMap.GeneralLinearGroup R L}
    (hg : g ∈ TauCeti.intLieAlgebra R L) (u v : L) :
    killingForm R L (g • u) (g • v) = killingForm R L u v := by
  simpa only [TauCeti.intLieAlgebraLieEquiv_apply] using
    intLieAlgebra_preserves_killingForm ⟨g, hg⟩ u v

/-- Every element `ψ ∈ TauCeti.expAdSubgroup R e` preserves the Killing form
`LieAlgebra.killingForm R L`. -/
theorem expAdSubgroup_preserves_killingForm {e : L} {ψ : L ≃ₗ[R] L}
    (hψ : ψ ∈ TauCeti.expAdSubgroup R e) (u v : L) :
    killingForm R L (ψ u) (ψ v) = killingForm R L u v := by
  have hg :
      (LinearMap.GeneralLinearGroup.generalLinearEquiv R L).symm ψ ∈
        TauCeti.intLieAlgebra R L :=
    TauCeti.map_expAdSubgroup_le_intLieAlgebra e ⟨ψ, hψ, rfl⟩
  rw [← generalLinearEquiv_symm_smul ψ u, ← generalLinearEquiv_symm_smul ψ v]
  exact intLieAlgebra_smul_preserves_killingForm hg u v

end KillingInvariance

section AssocKilling

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In an associative algebra `A` over `R`, if `a - algebraMap R A c` is nilpotent, then `ad R A a`
is nilpotent. -/
theorem isNilpotent_ad_assocAlg_sub_scalar {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {a : A} {c : R} (h : IsNilpotent (a - algebraMap R A c)) :
    IsNilpotent (ad R A a) :=
  TauCeti.LieAlgebra.isNilpotent_ad_of_isNilpotent_sub_algebraMap h

/-- In an associative algebra `A` over `R` equipped with a `ℚ`-Lie algebra structure, if
`a - algebraMap R A c` is nilpotent, then `TauCeti.expAd a` preserves the Killing form of `A`. -/
theorem expAd_assocAlg_sub_scalar_preserves_killingForm {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [LieAlgebra ℚ A] {a : A} {c : R}
    (h : IsNilpotent (a - algebraMap R A c)) (u v : A) :
    killingForm R A
        (TauCeti.expAd a
          (TauCeti.LieAlgebra.isNilpotent_ad_of_isNilpotent_sub_algebraMap
            h).exists_pow_apply_eq_zero u)
        (TauCeti.expAd a
          (TauCeti.LieAlgebra.isNilpotent_ad_of_isNilpotent_sub_algebraMap
            h).exists_pow_apply_eq_zero v) =
      killingForm R A u v :=
  expAd_nilpotent_preserves_killingForm
    (TauCeti.LieAlgebra.isNilpotent_ad_of_isNilpotent_sub_algebraMap h) u v

end AssocKilling

/-! ### 2. Ascending and descending centralizer filtrations -/

section CentralizerFiltration

section Descending

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `k`-th step of the descending centralizer filtration of `e` in `L`, namely
`ker (ad e) ⊓ range (ad e ^ k)`. -/
def centralizerFiltration (e : L) (k : ℕ) : Submodule R L :=
  LinearMap.ker (ad R L e) ⊓ LinearMap.range (ad R L e ^ k)

/-- Unfolding identity for `centralizerFiltration`. -/
theorem centralizerFiltration_def (e : L) (k : ℕ) :
    centralizerFiltration R L e k = LinearMap.ker (ad R L e) ⊓ LinearMap.range (ad R L e ^ k) := by
  rfl

variable {R L}

/-- Membership characterization for `centralizerFiltration`. -/
@[simp]
theorem mem_centralizerFiltration_iff {e x : L} {k : ℕ} :
    x ∈ centralizerFiltration R L e k ↔ ⁅e, x⁆ = 0 ∧ x ∈ LinearMap.range (ad R L e ^ k) := by
  rw [centralizerFiltration_def, Submodule.mem_inf, LinearMap.mem_ker, ad_apply]

/-- At `k = 0`, `centralizerFiltration` equals the full centralizer `ker (ad R L e)`. -/
@[simp]
theorem centralizerFiltration_zero (e : L) :
    centralizerFiltration R L e 0 = LinearMap.ker (ad R L e) := by
  rw [centralizerFiltration_def, pow_zero, Module.End.one_eq_id, LinearMap.range_id, inf_top_eq]

/-- The descending centralizer filtration is antitone in `k`. -/
theorem centralizerFiltration_antitone (e : L) :
    Antitone (centralizerFiltration R L e) := by
  intro i j hij
  rw [centralizerFiltration_def, centralizerFiltration_def]
  exact TauCeti.antitone_ker_inf_range_pow (R := R) e hij

/-- Every step of `centralizerFiltration` is contained in the centralizer `ker (ad R L e)`. -/
theorem centralizerFiltration_le_ker_ad (e : L) (k : ℕ) :
    centralizerFiltration R L e k ≤ LinearMap.ker (ad R L e) := by
  rw [centralizerFiltration_def]
  exact inf_le_left

/-- Every step of `centralizerFiltration` is contained in `range (ad R L e ^ k)`. -/
theorem centralizerFiltration_le_range_pow (e : L) (k : ℕ) :
    centralizerFiltration R L e k ≤ LinearMap.range (ad R L e ^ k) := by
  rw [centralizerFiltration_def]
  exact inf_le_right

end Descending

section DescendingCharZero

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- Over a field of characteristic zero, the descending centralizer filtration is compatible with
brackets: `⁅x, y⁆` lies in step `i + j` when `x` is in step `i` and `y` is in step `j`. -/
theorem lie_mem_centralizerFiltration_add {e x y : L} {i j : ℕ}
    (hx : x ∈ centralizerFiltration K L e i) (hy : y ∈ centralizerFiltration K L e j) :
    ⁅x, y⁆ ∈ centralizerFiltration K L e (i + j) := by
  rw [centralizerFiltration_def] at hx hy ⊢
  exact TauCeti.lie_mem_ker_inf_range_pow_add hx hy

variable (K L)

/-- Each step `centralizerFiltration K L e k` is a Lie subalgebra of `L` over a field of
characteristic zero. -/
def centralizerFiltrationLieSubalgebra (e : L) (k : ℕ) : LieSubalgebra K L :=
  { centralizerFiltration K L e k with
    lie_mem' := fun hx hy ↦
      centralizerFiltration_antitone e (Nat.le_add_right k k)
        (lie_mem_centralizerFiltration_add hx hy) }

variable {K L}

/-- Underlying submodule of `centralizerFiltrationLieSubalgebra`. -/
theorem centralizerFiltrationLieSubalgebra_toSubmodule (e : L) (k : ℕ) :
    (centralizerFiltrationLieSubalgebra K L e k).toSubmodule =
      centralizerFiltration K L e k := by
  rfl

/-- Membership characterization for `centralizerFiltrationLieSubalgebra`. -/
@[simp]
theorem mem_centralizerFiltrationLieSubalgebra_iff {e x : L} {k : ℕ} :
    x ∈ centralizerFiltrationLieSubalgebra K L e k ↔ x ∈ centralizerFiltration K L e k := by
  rfl

end DescendingCharZero

section Ascending

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `k`-th step of the ascending centralizer filtration of `e` in `L`, namely
`ker (ad e ^ k)`. -/
def ascendingCentralizerFiltration (e : L) (k : ℕ) : Submodule R L :=
  LinearMap.ker (ad R L e ^ k)

/-- Unfolding identity for `ascendingCentralizerFiltration`. -/
theorem ascendingCentralizerFiltration_def (e : L) (k : ℕ) :
    ascendingCentralizerFiltration R L e k = LinearMap.ker (ad R L e ^ k) := by
  rfl

variable {R L}

/-- Membership characterization for `ascendingCentralizerFiltration`. -/
@[simp]
theorem mem_ascendingCentralizerFiltration_iff {e x : L} {k : ℕ} :
    x ∈ ascendingCentralizerFiltration R L e k ↔ (ad R L e ^ k) x = 0 := by
  rw [ascendingCentralizerFiltration_def, LinearMap.mem_ker]

/-- At `k = 0`, `ascendingCentralizerFiltration` is `⊥`. -/
@[simp]
theorem ascendingCentralizerFiltration_zero (e : L) :
    ascendingCentralizerFiltration R L e 0 = ⊥ := by
  rw [ascendingCentralizerFiltration_def, pow_zero, Module.End.one_eq_id, LinearMap.ker_id]

/-- At `k = 1`, `ascendingCentralizerFiltration` is the centralizer `ker (ad R L e)`. -/
theorem ascendingCentralizerFiltration_one (e : L) :
    ascendingCentralizerFiltration R L e 1 = LinearMap.ker (ad R L e) := by
  rw [ascendingCentralizerFiltration_def, pow_one]

/-- The ascending centralizer filtration is monotone in `k`. -/
theorem ascendingCentralizerFiltration_monotone (e : L) :
    Monotone (ascendingCentralizerFiltration R L e) := by
  intro i j hij x hx
  rw [mem_ascendingCentralizerFiltration_iff] at hx ⊢
  exact Module.End.pow_map_zero_of_le hij hx

/-- The supremum of `ascendingCentralizerFiltration R L e k` over `k : ℕ` is the Engel
subalgebra `LieSubalgebra.engel R e`. -/
theorem iSup_ascendingCentralizerFiltration_eq_engel (e : L) :
    ⨆ k : ℕ, ascendingCentralizerFiltration R L e k = (LieSubalgebra.engel R e).toSubmodule := by
  ext x
  rw [Submodule.mem_iSup_of_directed _ (ascendingCentralizerFiltration_monotone e).directed_le,
    LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_engel_iff]
  simp only [mem_ascendingCentralizerFiltration_iff]

end Ascending

section Equivariance

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- A Lie algebra equivalence transports `centralizerFiltration` equivariantly. -/
theorem lieEquiv_map_centralizerFiltration (φ : L ≃ₗ⁅R⁆ L') (e : L) (k : ℕ) :
    (centralizerFiltration R L e k).map φ.toLinearMap =
      centralizerFiltration R L' (φ e) k := by
  ext y
  simp only [Submodule.mem_map, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
    mem_centralizerFiltration_iff]
  have hpow (a : L) : φ ((ad R L e ^ k) a) = (ad R L' (φ e) ^ k) (φ a) := by
    have h := φ.toLieHom.map_ad_pow e k a
    simpa only [LieEquiv.coe_toLieHom] using h
  constructor
  · rintro ⟨x, ⟨hxe, z, rfl⟩, rfl⟩
    refine ⟨?_, φ z, (hpow z).symm⟩
    rw [← φ.map_lie, hxe, map_zero]
  · rintro ⟨hy, w, hwy⟩
    refine ⟨φ.symm y, ⟨φ.injective ?_, φ.symm w, φ.injective ?_⟩, φ.apply_symm_apply y⟩
    · simp only [LieEquiv.coe_toLieHom, φ.map_lie, φ.apply_symm_apply, hy, map_zero]
    · simp only [LieEquiv.coe_toLieHom]
      rw [hpow, φ.apply_symm_apply, hwy, φ.apply_symm_apply]

/-- A Lie algebra equivalence transports `ascendingCentralizerFiltration` equivariantly. -/
theorem lieEquiv_map_ascendingCentralizerFiltration (φ : L ≃ₗ⁅R⁆ L') (e : L) (k : ℕ) :
    (ascendingCentralizerFiltration R L e k).map φ.toLinearMap =
      ascendingCentralizerFiltration R L' (φ e) k := by
  ext y
  simp only [Submodule.mem_map, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
    mem_ascendingCentralizerFiltration_iff]
  have hpow (a : L) : φ ((ad R L e ^ k) a) = (ad R L' (φ e) ^ k) (φ a) := by
    have h := φ.toLieHom.map_ad_pow e k a
    simpa only [LieEquiv.coe_toLieHom] using h
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hpow, hx, map_zero]
  · intro hy
    refine ⟨φ.symm y, φ.injective ?_, φ.apply_symm_apply y⟩
    simp only [LieEquiv.coe_toLieHom]
    rw [hpow, φ.apply_symm_apply, hy, map_zero]

section ExponentialConjugation

variable [LieAlgebra ℚ L]

/-- `TauCeti.expAd x hx` conjugates `centralizerFiltration R L e k` to
`centralizerFiltration R L (TauCeti.expAd x hx e) k`. -/
theorem expAd_conjugates_centralizerFiltration {x : L}
    (hx : ∀ y, ∃ n, ((ad R L x) ^ n) y = 0) (e : L) (k : ℕ) :
    (centralizerFiltration R L e k).map (TauCeti.expAd x hx).toLinearMap =
      centralizerFiltration R L (TauCeti.expAd x hx e) k :=
  lieEquiv_map_centralizerFiltration (TauCeti.expAd x hx) e k

/-- `TauCeti.expAd x hx` conjugates `ascendingCentralizerFiltration R L e k` to
`ascendingCentralizerFiltration R L (TauCeti.expAd x hx e) k`. -/
theorem expAd_conjugates_ascendingCentralizerFiltration {x : L}
    (hx : ∀ y, ∃ n, ((ad R L x) ^ n) y = 0) (e : L) (k : ℕ) :
    (ascendingCentralizerFiltration R L e k).map (TauCeti.expAd x hx).toLinearMap =
      ascendingCentralizerFiltration R L (TauCeti.expAd x hx e) k :=
  lieEquiv_map_ascendingCentralizerFiltration (TauCeti.expAd x hx) e k

/-- An inner automorphism `g : TauCeti.intLieAlgebra R L` conjugates `centralizerFiltration R L e k`
to `centralizerFiltration R L (TauCeti.intLieAlgebraLieEquiv g e) k`. -/
theorem intLieAlgebra_conjugates_centralizerFiltration (g : TauCeti.intLieAlgebra R L)
    (e : L) (k : ℕ) :
    (centralizerFiltration R L e k).map (TauCeti.intLieAlgebraLieEquiv g).toLinearMap =
      centralizerFiltration R L (TauCeti.intLieAlgebraLieEquiv g e) k :=
  lieEquiv_map_centralizerFiltration (TauCeti.intLieAlgebraLieEquiv g) e k

/-- If `⁅x, e⁆ = 0`, then `TauCeti.expAd x hx` stabilizes every step of
`centralizerFiltration R L e`. -/
theorem expAd_stabilizes_centralizerFiltration {x e : L}
    (hx : ∀ y, ∃ n, ((ad R L x) ^ n) y = 0) (hxe : ⁅x, e⁆ = 0) (k : ℕ) :
    (centralizerFiltration R L e k).map (TauCeti.expAd x hx).toLinearMap =
      centralizerFiltration R L e k := by
  rw [expAd_conjugates_centralizerFiltration, TauCeti.expAd_apply_of_lie_eq_zero hx hxe]

/-- If `⁅x, e⁆ = 0`, then `TauCeti.expAd x hx` stabilizes every step of
`ascendingCentralizerFiltration R L e`. -/
theorem expAd_stabilizes_ascendingCentralizerFiltration {x e : L}
    (hx : ∀ y, ∃ n, ((ad R L x) ^ n) y = 0) (hxe : ⁅x, e⁆ = 0) (k : ℕ) :
    (ascendingCentralizerFiltration R L e k).map (TauCeti.expAd x hx).toLinearMap =
      ascendingCentralizerFiltration R L e k := by
  rw [expAd_conjugates_ascendingCentralizerFiltration,
    TauCeti.expAd_apply_of_lie_eq_zero hx hxe]

/-- Every element `ψ ∈ TauCeti.expAdSubgroup R e` maps `centralizerFiltration R L e k` onto
itself. -/
theorem expAdSubgroup_stabilizes_centralizerFiltration {e : L} {ψ : L ≃ₗ[R] L}
    (hψ : ψ ∈ TauCeti.expAdSubgroup R e) (k : ℕ) :
    (centralizerFiltration R L e k).map (ψ : L →ₗ[R] L) = centralizerFiltration R L e k := by
  have hg :
      (LinearMap.GeneralLinearGroup.generalLinearEquiv R L).symm ψ ∈
        TauCeti.intLieAlgebra R L :=
    TauCeti.map_expAdSubgroup_le_intLieAlgebra e ⟨ψ, hψ, rfl⟩
  let φ : L ≃ₗ⁅R⁆ L := TauCeti.intLieAlgebraLieEquiv ⟨_, hg⟩
  have hφ_lin : φ.toLinearMap = (ψ : L →ₗ[R] L) := by
    ext v
    simp [φ, generalLinearEquiv_symm_smul]
  have hφ_e : φ e = e := by
    simpa [φ, generalLinearEquiv_symm_smul] using
      TauCeti.apply_eq_self_of_mem_expAdSubgroup hψ
  rw [← hφ_lin, lieEquiv_map_centralizerFiltration φ e k, hφ_e]

/-- Every element `ψ ∈ TauCeti.expAdSubgroup R e` maps `ascendingCentralizerFiltration R L e k`
onto itself. -/
theorem expAdSubgroup_stabilizes_ascendingCentralizerFiltration {e : L} {ψ : L ≃ₗ[R] L}
    (hψ : ψ ∈ TauCeti.expAdSubgroup R e) (k : ℕ) :
    (ascendingCentralizerFiltration R L e k).map (ψ : L →ₗ[R] L) =
      ascendingCentralizerFiltration R L e k := by
  have hg :
      (LinearMap.GeneralLinearGroup.generalLinearEquiv R L).symm ψ ∈
        TauCeti.intLieAlgebra R L :=
    TauCeti.map_expAdSubgroup_le_intLieAlgebra e ⟨ψ, hψ, rfl⟩
  let φ : L ≃ₗ⁅R⁆ L := TauCeti.intLieAlgebraLieEquiv ⟨_, hg⟩
  have hφ_lin : φ.toLinearMap = (ψ : L →ₗ[R] L) := by
    ext v
    simp [φ, generalLinearEquiv_symm_smul]
  have hφ_e : φ e = e := by
    simpa [φ, generalLinearEquiv_symm_smul] using
      TauCeti.apply_eq_self_of_mem_expAdSubgroup hψ
  rw [← hφ_lin, lieEquiv_map_ascendingCentralizerFiltration φ e k, hφ_e]

end ExponentialConjugation

end Equivariance

section FiltrationStep

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [LieAlgebra ℚ L]

/-- Bridge for `TauCeti.expAd_apply_sub_sub_mem` in terms of `centralizerFiltration`: if `y` and
`⁅y, v⁆` lie in `centralizerFiltration K L e k` and `ad K L y` is nilpotent, then
`expAd y ... v - v - ⁅y, v⁆` lies in `centralizerFiltration K L e (k + k)`. -/
theorem expAd_centralizerFiltration_step {e y v : L} {k : ℕ} (hy : IsNilpotent (ad K L y))
    (hyk : y ∈ centralizerFiltration K L e k) (hyv : ⁅y, v⁆ ∈ centralizerFiltration K L e k) :
    TauCeti.expAd y hy.exists_pow_apply_eq_zero v - v - ⁅y, v⁆ ∈
      centralizerFiltration K L e (k + k) := by
  let _ := ‹CharZero K›
  rw [centralizerFiltration_def] at hyk hyv ⊢
  exact TauCeti.expAd_apply_sub_sub_mem hy.exists_pow_apply_eq_zero hyk hyv

end FiltrationStep

end CentralizerFiltration

/-! ### 3. Abelianization universal property and trivial action of inner automorphisms -/

section AbelianizationAction

section UniversalProperty

variable (R L A : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing A] [LieAlgebra R A] [IsLieAbelian A]

/-- Universal `R`-linear equivalence `(L →ₗ⁅R⁆ A) ≃ₗ[R] (LieAlgebra.Abelianization R L →ₗ⁅R⁆ A)`
for any abelian `R`-Lie algebra `A`. -/
def abelianizationUniversalPropertyEquiv :
    (L →ₗ⁅R⁆ A) ≃ₗ[R] (LieAlgebra.Abelianization R L →ₗ⁅R⁆ A) :=
  (LieAlgebra.Abelianization.homLinearEquiv R L A).symm

/-- Unfolding identity for `abelianizationUniversalPropertyEquiv`. -/
theorem abelianizationUniversalPropertyEquiv_def :
    abelianizationUniversalPropertyEquiv R L A =
      (LieAlgebra.Abelianization.homLinearEquiv R L A).symm := by
  rfl

variable {R L A}

/-- Applying `abelianizationUniversalPropertyEquiv` to `f` yields `Abelianization.lift f`. -/
@[simp]
theorem abelianizationUniversalPropertyEquiv_apply (f : L →ₗ⁅R⁆ A) :
    abelianizationUniversalPropertyEquiv R L A f = LieAlgebra.Abelianization.lift f := by
  rw [abelianizationUniversalPropertyEquiv_def,
    LieAlgebra.Abelianization.homLinearEquiv_symm_apply]

/-- Applying the inverse of `abelianizationUniversalPropertyEquiv` to `g` yields
`g.comp (Abelianization.mk R L)`. -/
@[simp]
theorem abelianizationUniversalPropertyEquiv_symm_apply
    (g : LieAlgebra.Abelianization R L →ₗ⁅R⁆ A) :
    (abelianizationUniversalPropertyEquiv R L A).symm g =
      g.comp (LieAlgebra.Abelianization.mk R L) := by
  rw [abelianizationUniversalPropertyEquiv_def, LinearEquiv.symm_symm,
    LieAlgebra.Abelianization.homLinearEquiv_apply]

/-- Evaluating `abelianizationUniversalPropertyEquiv R L A f` on `Abelianization.mk R L x`
recovers `f x`. -/
theorem abelianizationUniversalPropertyEquiv_mk (f : L →ₗ⁅R⁆ A) (x : L) :
    abelianizationUniversalPropertyEquiv R L A f (LieAlgebra.Abelianization.mk R L x) =
      f x := by
  rw [abelianizationUniversalPropertyEquiv_apply, LieAlgebra.Abelianization.lift_mk]

/-- Universal property of `abelianizationUniversalPropertyEquiv`: every Lie algebra
homomorphism `f : L →ₗ⁅R⁆ A` into an abelian target factors uniquely through
`Abelianization.mk R L`, realized by `abelianizationUniversalPropertyEquiv R L A f`. -/
theorem abelianization_universal_property_equiv (f : L →ₗ⁅R⁆ A) :
    (abelianizationUniversalPropertyEquiv R L A f).comp (LieAlgebra.Abelianization.mk R L) = f ∧
      ∀ g : LieAlgebra.Abelianization R L →ₗ⁅R⁆ A,
        g.comp (LieAlgebra.Abelianization.mk R L) = f →
          g = abelianizationUniversalPropertyEquiv R L A f := by
  refine ⟨?_, fun g hg ↦ ?_⟩
  · ext x
    simp
  · rw [← hg, ← abelianizationUniversalPropertyEquiv_symm_apply]
    exact ((abelianizationUniversalPropertyEquiv R L A).apply_symm_apply g).symm

/-- Naturality of `abelianizationUniversalPropertyEquiv` under precomposition with a Lie
algebra homomorphism `φ : L' →ₗ⁅R⁆ L`. -/
theorem abelianization_universal_property_natural {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (φ : L' →ₗ⁅R⁆ L) (f : L →ₗ⁅R⁆ A) :
    (abelianizationUniversalPropertyEquiv R L A f).comp φ.abelianizationMap =
      abelianizationUniversalPropertyEquiv R L' A (f.comp φ) := by
  ext x
  simp

end UniversalProperty

section DerivedQSMul

/-- The first derived ideal `derivedSeries R L 1` is closed under `ℚ`-scalar multiplication
whenever `L` carries a `ℚ`-Lie algebra structure. -/
theorem qsmul_mem_derivedSeries_one {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieAlgebra ℚ L] {x : L} (hx : x ∈ derivedSeries R L 1) (q : ℚ) :
    q • x ∈ derivedSeries R L 1 := by
  have hcomm : ∀ (r : R) (z : L), q • (r • z) = r • (q • z) := fun r z ↦ by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    apply (smul_right_inj hden).mp
    calc
      (q.den : ℚ) • (q • (r • z)) = ((q.den : ℚ) * q) • (r • z) := by rw [smul_smul]
      _ = (q.num : ℚ) • (r • z) := by rw [mul_comm, Rat.mul_den_eq_num]
      _ = q.num • (r • z) := by rw [Int.cast_smul_eq_zsmul]
      _ = r • (q.num • z) := smul_comm q.num r z
      _ = r • ((q.num : ℚ) • z) := by rw [Int.cast_smul_eq_zsmul]
      _ = r • (((q.den : ℚ) * q) • z) := by rw [mul_comm, Rat.mul_den_eq_num]
      _ = r • ((q.den : ℚ) • (q • z)) := by rw [smul_smul]
      _ = q.den • (r • (q • z)) := by rw [Nat.cast_smul_eq_nsmul, smul_comm]
      _ = (q.den : ℚ) • (r • (q • z)) := by rw [Nat.cast_smul_eq_nsmul]
  replace hx : x ∈ Submodule.span R {⁅a, b⁆ | (a : L) (b : L)} := by
    rw [← coe_derivedSeries_one_eq]
    exact hx
  suffices h : q • x ∈ Submodule.span R {⁅a, b⁆ | (a : L) (b : L)} by
    rwa [← coe_derivedSeries_one_eq] at h
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨a, b, rfl⟩
    rw [← smul_lie]
    exact Submodule.subset_span ⟨q • a, b, rfl⟩
  | zero => simp
  | add u v _ _ hu hv =>
    rw [smul_add]
    exact add_mem hu hv
  | smul r u _ hu =>
    rw [hcomm r u]
    exact Submodule.smul_mem _ r hu

end DerivedQSMul

section TrivialInnerAction

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L]

/-- For every `x` with locally nilpotent adjoint action and every `y : L`, the displacement
`TauCeti.expAd x hx y - y` lies in the first derived ideal `derivedSeries R L 1`. -/
theorem expAd_sub_self_mem_derivedSeries_one (x : L)
    (hx : ∀ z, ∃ k, ((ad R L x) ^ k) z = 0) (y : L) :
    TauCeti.expAd x hx y - y ∈ derivedSeries R L 1 := by
  obtain ⟨k, hk⟩ := hx y
  have hk1 : ((ad R L x) ^ (k + 1)) y = 0 := by
    rw [pow_succ', mul_apply_eq_comp, hk, map_zero]
  rw [TauCeti.expAd_apply_eq_sum hx hk1, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_apply_eq_self,
    one_smul, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [pow_succ', mul_apply_eq_comp, ad_apply]
  refine qsmul_mem_derivedSeries_one ?_ _
  rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
    coe_derivedSeries_one_eq]
  exact Submodule.subset_span ⟨x, ((ad R L x) ^ i) y, rfl⟩

/-- `TauCeti.expAd x hx` induces the identity on `LieAlgebra.Abelianization R L` at the element
level. -/
theorem expAd_abelianization_mk_eq {x : L}
    (hx : ∀ z, ∃ k, ((ad R L x) ^ k) z = 0) (y : L) :
    Abelianization.mk R L (TauCeti.expAd x hx y) = Abelianization.mk R L y := by
  rw [Abelianization.mk_eq_mk_iff]
  exact expAd_sub_self_mem_derivedSeries_one x hx y

/-- `TauCeti.expAd x hx` induces the identity equivalence on `LieAlgebra.Abelianization R L`. -/
@[simp]
theorem expAd_abelianizationCongr_eq_refl {x : L}
    (hx : ∀ z, ∃ k, ((ad R L x) ^ k) z = 0) :
    (TauCeti.expAd x hx).abelianizationCongr = LieEquiv.refl := by
  ext q
  obtain ⟨y, rfl⟩ := Abelianization.mk_surjective R L q
  simp [expAd_abelianization_mk_eq]

/-- For an element `x` with nilpotent adjoint action, `TauCeti.expAd x` induces the identity
equivalence on `LieAlgebra.Abelianization R L`. -/
theorem expAd_acts_trivially_on_abelianization_nilp {x : L}
    (hn : IsNilpotent (ad R L x)) :
    (TauCeti.expAd x hn.exists_pow_apply_eq_zero).abelianizationCongr = LieEquiv.refl :=
  expAd_abelianizationCongr_eq_refl hn.exists_pow_apply_eq_zero

/-- Elementwise trivial action on `Abelianization R L` for nilpotent `ad R L x`. -/
theorem expAd_nilpotent_abelianization_mk_eq {x : L}
    (hn : IsNilpotent (ad R L x)) (y : L) :
    Abelianization.mk R L (TauCeti.expAd x hn.exists_pow_apply_eq_zero y) =
      Abelianization.mk R L y :=
  expAd_abelianization_mk_eq hn.exists_pow_apply_eq_zero y

/-- Every element `g ∈ TauCeti.intLieAlgebra R L` acts trivially on `Abelianization R L`. -/
theorem intLieAlgebra_smul_abelianization_mk_eq {g : LinearMap.GeneralLinearGroup R L}
    (hg : g ∈ TauCeti.intLieAlgebra R L) (y : L) :
    Abelianization.mk R L (g • y) = Abelianization.mk R L y := by
  let H : Subgroup (LinearMap.GeneralLinearGroup R L) :=
    { carrier := {h | ∀ z : L, Abelianization.mk R L (h • z) = Abelianization.mk R L z}
      mul_mem' := fun {a b} ha hb z ↦ by rw [mul_smul, ha, hb]
      one_mem' := fun z ↦ by rw [one_smul]
      inv_mem' := fun {a} ha z ↦ by
        calc
          Abelianization.mk R L (a⁻¹ • z) = Abelianization.mk R L (a • (a⁻¹ • z)) :=
            (ha _).symm
          _ = Abelianization.mk R L z := by rw [smul_inv_smul] }
  have hle : TauCeti.intLieAlgebra R L ≤ H := by
    refine TauCeti.intLieAlgebra_le_iff.mpr fun x hx z ↦ ?_
    have hact :
        LinearMap.GeneralLinearGroup.ofLinearEquiv
            (TauCeti.expAd x hx.exists_pow_apply_eq_zero).toLinearEquiv • z =
          TauCeti.expAd x hx.exists_pow_apply_eq_zero z :=
      rfl
    rw [hact]
    exact expAd_nilpotent_abelianization_mk_eq hx z
  exact hle hg y

/-- Every element of `TauCeti.intLieAlgebra R L` induces the identity equivalence on
`LieAlgebra.Abelianization R L`. -/
@[simp]
theorem intLieAlgebra_acts_trivially_on_abelianization (g : TauCeti.intLieAlgebra R L) :
    (TauCeti.intLieAlgebraLieEquiv g).abelianizationCongr = LieEquiv.refl := by
  ext q
  obtain ⟨y, rfl⟩ := Abelianization.mk_surjective R L q
  rw [LieEquiv.abelianizationCongr_mk, LieEquiv.refl_apply, TauCeti.intLieAlgebraLieEquiv_apply]
  exact intLieAlgebra_smul_abelianization_mk_eq g.2 y

/-- Every element `ψ ∈ TauCeti.expAdSubgroup R e` acts trivially on `Abelianization R L`. -/
theorem expAdSubgroup_acts_trivially_on_abelianization {e : L} {ψ : L ≃ₗ[R] L}
    (hψ : ψ ∈ TauCeti.expAdSubgroup R e) (y : L) :
    Abelianization.mk R L (ψ y) = Abelianization.mk R L y := by
  have hg :
      (LinearMap.GeneralLinearGroup.generalLinearEquiv R L).symm ψ ∈
        TauCeti.intLieAlgebra R L :=
    TauCeti.map_expAdSubgroup_le_intLieAlgebra e ⟨ψ, hψ, rfl⟩
  rw [← generalLinearEquiv_symm_smul ψ y]
  exact intLieAlgebra_smul_abelianization_mk_eq hg y

/-- Any Lie algebra homomorphism `f : L →ₗ⁅R⁆ A` into an abelian `R`-Lie algebra `A` is invariant
under `TauCeti.expAd x hx`. -/
@[simp]
theorem lieHom_abelian_comp_expAd_eq {A : Type*} [LieRing A] [LieAlgebra R A] [IsLieAbelian A]
    (f : L →ₗ⁅R⁆ A) {x : L} (hx : ∀ z, ∃ k, ((ad R L x) ^ k) z = 0) (y : L) :
    f (TauCeti.expAd x hx y) = f y := by
  have hker : TauCeti.expAd x hx y - y ∈ f.ker :=
    derivedSeries_one_le_ker f (expAd_sub_self_mem_derivedSeries_one x hx y)
  rw [LieHom.mem_ker, map_sub, sub_eq_zero] at hker
  exact hker

section Character

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every Lie character `χ : LieCharacter R L` is invariant under `TauCeti.expAd x hx`. -/
theorem lieCharacter_expAd_eq (χ : LieCharacter R L) {x : L}
    (hx : ∀ z, ∃ k, ((ad R L x) ^ k) z = 0) (y : L) :
    χ (TauCeti.expAd x hx y) = χ y :=
  lieHom_abelian_comp_expAd_eq χ hx y

end Character

end TrivialInnerAction

end AbelianizationAction

/-! ### 4. Concrete non-degenerate witnesses on the Heisenberg Lie algebra -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In `TauCeti.heisenberg ℚ`, `(ad ℚ _ (TauCeti.heisenbergX ℚ)) ^ 2 = 0`. -/
private theorem heisenberg_ad_X_sq_eq_zero :
    ad ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenbergX ℚ) ^ 2 = 0 := by
  ext A
  simp [pow_two]

/-- Strictness of `centralizerFiltration` on `TauCeti.heisenberg ℚ`: at step `1`, the central
element `heisenbergZ ℚ` witnesses nontriviality, while step `2` collapses to `⊥`. -/
theorem heisenberg_centralizerFiltration_strict :
    centralizerFiltration ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenbergX ℚ) 1 ≠ ⊥ ∧
      centralizerFiltration ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenbergX ℚ) 2 = ⊥ := by
  constructor
  · intro hbot
    have hz_mem :
        TauCeti.heisenbergZ ℚ ∈
          centralizerFiltration ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenbergX ℚ) 1 := by
      rw [mem_centralizerFiltration_iff]
      refine ⟨TauCeti.lie_heisenbergZ (TauCeti.heisenbergX ℚ), TauCeti.heisenbergY ℚ, ?_⟩
      simp
    rw [hbot, Submodule.mem_bot] at hz_mem
    exact TauCeti.heisenbergZ_ne_zero hz_mem
  · rw [centralizerFiltration_def, heisenberg_ad_X_sq_eq_zero, LinearMap.range_zero, inf_bot_eq]

/-- Non-degenerate witness on `TauCeti.heisenberg ℚ`: `TauCeti.expAd (heisenbergX ℚ)` acts
nontrivially on `heisenbergY ℚ` (sending it to `heisenbergY ℚ + heisenbergZ ℚ`), yet induces the
identity on `LieAlgebra.Abelianization ℚ (TauCeti.heisenberg ℚ)` and preserves the image under
`TauCeti.heisenbergAbelianizationEquiv ℚ`. -/
theorem heisenberg_expAd_nontrivial_trivial_on_abelianization :
    let hx : ∀ w, ∃ k, ((ad ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenbergX ℚ)) ^ k) w = 0 :=
      fun w ↦ ⟨2, by rw [heisenberg_ad_X_sq_eq_zero, LinearMap.zero_apply]⟩
    TauCeti.expAd (TauCeti.heisenbergX ℚ) hx (TauCeti.heisenbergY ℚ) =
        TauCeti.heisenbergY ℚ + TauCeti.heisenbergZ ℚ ∧
      TauCeti.expAd (TauCeti.heisenbergX ℚ) hx (TauCeti.heisenbergY ℚ) ≠
        TauCeti.heisenbergY ℚ ∧
      (TauCeti.expAd (TauCeti.heisenbergX ℚ) hx).abelianizationCongr = LieEquiv.refl ∧
      TauCeti.heisenbergAbelianizationEquiv ℚ
          (Abelianization.mk ℚ (TauCeti.heisenberg ℚ)
            (TauCeti.expAd (TauCeti.heisenbergX ℚ) hx (TauCeti.heisenbergY ℚ))) =
        TauCeti.heisenbergAbelianizationEquiv ℚ
          (Abelianization.mk ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenbergY ℚ)) := by
  let hx : ∀ w, ∃ k, ((ad ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenbergX ℚ)) ^ k) w = 0 :=
    fun w ↦ ⟨2, by rw [heisenberg_ad_X_sq_eq_zero, LinearMap.zero_apply]⟩
  have hval :
      TauCeti.expAd (TauCeti.heisenbergX ℚ) hx (TauCeti.heisenbergY ℚ) =
        TauCeti.heisenbergY ℚ + TauCeti.heisenbergZ ℚ := by
    rw [TauCeti.expAd_apply_of_lie_lie_eq_zero hx (by simp), TauCeti.lie_heisenbergX_heisenbergY]
  refine ⟨hval, ?_, expAd_abelianizationCongr_eq_refl hx, ?_⟩
  · rw [hval]
    intro h
    exact TauCeti.heisenbergZ_ne_zero (add_eq_left.mp h)
  · rw [expAd_abelianization_mk_eq hx]

end Witnesses

end LieAlgebra.AdjointCartanInterop
