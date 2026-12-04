module

public import PaperLib.RingTheory.FinitisticDimension.Basic
public import PaperLib.RingTheory.Flat.WeakGlobalDimension
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.RingTheory.GlobalDimension

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# Bridge Between Flat Dimension, Weak Global Dimension, and Finitistic Flat Dimension

This module connects the universe-polymorphic flat-resolution dimension `Module.flatDimension` and
big finitistic flat dimension `Ring.finitisticFlatDimension` from
`PaperLib.RingTheory.FinitisticDimension.{FlatDimension,Basic}` with the canonical `Tor`-based
`ModuleCat.flatDimension` and `Ring.weakGlobalDimension` from
`PaperLib.RingTheory.Flat.WeakGlobalDimension`.

Isolating the `PaperLib.RingTheory.Flat.WeakGlobalDimension` import in this module keeps the core
homological files (`FlatDimension`, `Basic`, `RegularShift`, `FlatGluing`, `Idealization`, etc.)
lightweight and free of topological von Neumann regular ring imports.

## Main declarations

* `ModuleCat.hasFlatDimensionLE_iff_module`, `ModuleCat.flatDimension_eq_module`: equivalence of
  `Tor`-based `ModuleCat.HasFlatDimensionLE` / `ModuleCat.flatDimension` with
  `Module.HasFlatDimensionLE` / `Module.flatDimension`.
* `Ring.weakGlobalDimension_le_natCast_iff`, `Ring.weakGlobalDimension_le_globalDimension`,
  `Ring.weakGlobalDimension_le_zero_iff_forall_flat`,
  `Ring.module_flatDimension_le_weakGlobalDimension`,
  `Ring.weakGlobalDimension_prod`, `RingEquiv.weakGlobalDimension_eq`: comparison with global
  dimension, product-ring formula, and ring-isomorphism invariance for `Ring.weakGlobalDimension`.
* `Ring.finitisticFlatDimension_le_weakGlobalDimension`,
  `Ring.finitisticFlatDimension_eq_weakGlobalDimension_of_ne_top`: comparison and finiteness
  collapse between `Ring.finitisticFlatDimension` and `Ring.weakGlobalDimension`.
* `Ring.weakGlobalDimension_field`: non-vacuity witness showing every field has weak global
  dimension `0`.
-/

@[expose] public section

universe u

open CategoryTheory LinearMap Submodule

/-! ### Helper lemma for `WithBot ℕ∞` -/

private theorem withBot_enat_eq_of_le_iff {a b : WithBot ℕ∞}
    (hbot : a = ⊥ ↔ b = ⊥) (hnat : ∀ n : ℕ, a ≤ n ↔ b ≤ n) : a = b := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  induction d with
  | bot => simpa only [le_bot_iff] using hbot
  | coe d =>
    induction d with
    | top => simp
    | coe n => exact hnat n

/-! ### Identification of `ModuleCat.flatDimension` and `Module.flatDimension` -/

namespace ModuleCat

section Bridge

variable {R : Type u} [CommRing R]

/-- A module `X : ModuleCat.{u} R` has `Tor`-based flat dimension at most `n` if and only if it
satisfies `Module.HasFlatDimensionLE R X n`. -/
theorem hasFlatDimensionLE_iff_module (X : ModuleCat.{u} R) (n : ℕ) :
    ModuleCat.HasFlatDimensionLE X n ↔ Module.HasFlatDimensionLE R X n := by
  induction n generalizing X with
  | zero =>
    exact (ModuleCat.hasFlatDimensionLE_zero_iff_flat X).trans
      (Module.hasFlatDimensionLE_zero_iff (R := R) (M := X)).symm
  | succ n ih =>
    let p : (X →₀ R) →ₗ[R] X := Finsupp.linearCombination R _root_.id
    have hp : Function.Surjective p := Finsupp.linearCombination_surjective R Function.surjective_id
    let S : ShortComplex (ModuleCat.{u} R) :=
      ModuleCat.shortComplexOfCompEqZero (LinearMap.ker p).subtype p (by ext k; exact k.2)
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      (fun x ↦ by
        change p x = 0 ↔ x ∈ LinearMap.range (LinearMap.ker p).subtype
        rw [Submodule.range_subtype, LinearMap.mem_ker])
      (LinearMap.ker p).injective_subtype hp
    have : Module.Flat R S.X₂ := inferInstanceAs (Module.Flat R (X →₀ R))
    have hcat : ModuleCat.HasFlatDimensionLE X (n + 1) ↔ ModuleCat.HasFlatDimensionLE S.X₁ n := by
      refine ⟨fun hX ↦ ?_, fun h₁ ↦ hS.hasFlatDimensionLE_succ_of_flat_mid h₁⟩
      rw [ModuleCat.hasFlatDimensionLE_iff, ModuleCat.hasFlatDimensionLT_iff] at hX ⊢
      intro j hj M
      exact (hS.isZero_Tor_succ_X₃_iff_of_flat_mid M (by omega)).mp (hX (j + 1) (by omega) M)
    exact hcat.trans ((ih S.X₁).trans (Module.hasFlatDimensionLE_succ_iff_ker p hp n).symm)

/-- The `Tor`-based `ModuleCat.flatDimension` agrees with the flat-resolution
`Module.flatDimension` on every `X : ModuleCat.{u} R`. -/
theorem flatDimension_eq_module (X : ModuleCat.{u} R) :
    ModuleCat.flatDimension X = Module.flatDimension R X :=
  withBot_enat_eq_of_le_iff
    (by rw [ModuleCat.flatDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton,
      Module.flatDimension_eq_bot_iff])
    (fun n ↦ by
      rw [ModuleCat.flatDimension_le_iff, Module.flatDimension_le_iff,
        hasFlatDimensionLE_iff_module])

end Bridge

end ModuleCat

/-! ### Weak global dimension and finitistic flat dimension API -/

namespace Ring

section WeakGlobalDimension

variable (R : Type u) [CommRing R]

/-- The weak global dimension of `R` is at most `n : ℕ` iff every `R`-module in `ModuleCat.{u} R`
satisfies `Module.HasFlatDimensionLE R M n`. -/
theorem weakGlobalDimension_le_natCast_iff (n : ℕ) :
    weakGlobalDimension R ≤ n ↔
      ∀ M : ModuleCat.{u} R, Module.HasFlatDimensionLE R M n := by
  simp only [weakGlobalDimension_le_iff_hasFlatDimensionLE, ModuleCat.hasFlatDimensionLE_iff_module]

/-- The weak global dimension of `R` is at most its global dimension. -/
theorem weakGlobalDimension_le_globalDimension :
    weakGlobalDimension R ≤ TauCeti.globalDimension.{u} R :=
  (weakGlobalDimension_le_iff R _).mpr fun M ↦ by
    rw [ModuleCat.flatDimension_eq_module]
    exact (Module.flatDimension_le_projectiveDimension (R := R) M).trans
      (ModuleCat.projectiveDimension_le_globalDimension M)

/-- A commutative ring has weak global dimension at most `0` if and only if every `R`-module
in `ModuleCat.{u} R` is flat (i.e., `R` is von Neumann regular). -/
theorem weakGlobalDimension_le_zero_iff_forall_flat :
    weakGlobalDimension R ≤ 0 ↔ ∀ M : ModuleCat.{u} R, Module.Flat R M := by
  simpa using weakGlobalDimension_le_natCast_iff R 0

end WeakGlobalDimension

/-- Every `R`-module in `ModuleCat.{u} R` has `Module.flatDimension` at most
`weakGlobalDimension R`. -/
theorem module_flatDimension_le_weakGlobalDimension {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) :
    Module.flatDimension R M ≤ weakGlobalDimension R := by
  rw [← ModuleCat.flatDimension_eq_module]
  exact flatDimension_le_weakGlobalDimension M

section FinitisticBridge

variable (R : Type u) [CommRing R]

/-- The finitistic flat dimension of `R` (over `ModuleCat.{u} R`) is at most its weak global
dimension. -/
theorem finitisticFlatDimension_le_weakGlobalDimension :
    finitisticFlatDimension.{u} R ≤ weakGlobalDimension R :=
  iSup₂_le fun M _ ↦ module_flatDimension_le_weakGlobalDimension M

/-- When the weak global dimension of `R` is finite (not `⊤`), it equals the finitistic flat
dimension. -/
theorem finitisticFlatDimension_eq_weakGlobalDimension_of_ne_top
    (h : weakGlobalDimension R ≠ ⊤) :
    finitisticFlatDimension.{u} R = weakGlobalDimension R := by
  refine le_antisymm (finitisticFlatDimension_le_weakGlobalDimension R) ?_
  rw [weakGlobalDimension_le_iff]
  intro M
  rw [ModuleCat.flatDimension_eq_module]
  have hM : Module.flatDimension R M ≠ ⊤ := fun htop ↦
    h (top_unique (htop ▸ module_flatDimension_le_weakGlobalDimension M))
  exact flatDimension_le_finitisticFlatDimension M hM

end FinitisticBridge

/-- **Weak global dimension of a product ring**:
`weakGlobalDimension (R × S) = weakGlobalDimension R ⊔ weakGlobalDimension S`. -/
theorem weakGlobalDimension_prod {R S : Type u} [CommRing R] [CommRing S] :
    weakGlobalDimension (R × S) = weakGlobalDimension R ⊔ weakGlobalDimension S := by
  refine withBot_enat_eq_of_le_iff ?_ ?_
  · simp only [weakGlobalDimension_eq_bot_iff, sup_eq_bot_iff]
    exact ⟨fun _ ↦ ⟨⟨fun a b ↦ congrArg Prod.fst (Subsingleton.elim (a, (0 : S)) (b, (0 : S)))⟩,
        ⟨fun a b ↦ congrArg Prod.snd (Subsingleton.elim ((0 : R), a) ((0 : R), b))⟩⟩,
      fun ⟨_, _⟩ ↦ inferInstance⟩
  · intro n
    simp only [sup_le_iff, weakGlobalDimension_le_natCast_iff]
    refine ⟨fun h ↦ ⟨fun M ↦ ?_, fun N ↦ ?_⟩, fun ⟨hR, hS⟩ M ↦
      (Module.hasFlatDimensionLE_prodRing_iff (R := R) (S := S) (M := M) n).mpr
        ⟨hR (ModuleCat.of R (Module.prodRingFstSubmodule R S M)),
          hS (ModuleCat.of S (Module.prodRingSndSubmodule R S M))⟩⟩
    · let : Module (R × S) M := Module.compHom M (RingHom.fst R S)
      let e : Module.prodRingFstSubmodule R S M ≃ₗ[R] M :=
        { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          invFun := fun m ↦ ⟨m, ⟨m, one_smul R m⟩⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact (Module.hasFlatDimensionLE_congr e n).mp
        ((Module.hasFlatDimensionLE_prodRing_iff (R := R) (S := S) (M := M) n).mp
          (h (ModuleCat.of (R × S) M))).1
    · let : Module (R × S) N := Module.compHom N (RingHom.snd R S)
      let e : Module.prodRingSndSubmodule R S N ≃ₗ[S] N :=
        { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          invFun := fun m ↦ ⟨m, ⟨m, one_smul S m⟩⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact (Module.hasFlatDimensionLE_congr e n).mp
        ((Module.hasFlatDimensionLE_prodRing_iff (R := R) (S := S) (M := N) n).mp
          (h (ModuleCat.of (R × S) N))).2

/-- Every field `K` has weak global dimension `0`. -/
theorem weakGlobalDimension_field (K : Type u) [Field K] :
    weakGlobalDimension K = 0 :=
  le_antisymm
    ((weakGlobalDimension_le_globalDimension K).trans
      (TauCeti.globalDimension_eq_zero_of_isSemisimpleRing K).le)
    (((Module.zero_le_flatDimension_iff (R := K) (M := K)).mpr inferInstance).trans
      (module_flatDimension_le_weakGlobalDimension (ModuleCat.of K K)))

end Ring

/-- Isomorphic commutative rings have the same weak global dimension. -/
theorem RingEquiv.weakGlobalDimension_eq {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Ring.weakGlobalDimension R = Ring.weakGlobalDimension S := by
  refine withBot_enat_eq_of_le_iff (by simp [Ring.weakGlobalDimension_eq_bot_iff,
    e.toEquiv.subsingleton_congr]) fun n ↦ ?_
  simp only [Ring.weakGlobalDimension_le_natCast_iff]
  refine ⟨fun hR N ↦ ?_, fun hS M ↦ ?_⟩
  · let : Module R N := Module.compHom N e.toRingHom
    exact (Module.hasFlatDimensionLE_of_ringEquiv e (AddEquiv.refl N) (fun _ _ ↦ rfl) n).mp
      (hR (ModuleCat.of R N))
  · let : Module S M := Module.compHom M e.symm.toRingHom
    exact (Module.hasFlatDimensionLE_of_ringEquiv e (AddEquiv.refl M)
      (fun r m ↦ by change r • m = e.symm (e r) • m; rw [e.symm_apply_apply]) n).mpr
      (hS (ModuleCat.of S M))
