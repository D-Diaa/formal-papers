module

public import PaperLib.RingTheory.FinitisticDimension.FlatDimension
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.ENat.Lattice
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.GlobalDimension

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# Big Finitistic Projective and Flat Dimensions of Commutative Rings

This module defines and develops the basic theory of the big finitistic projective dimension
`Ring.finitisticProjectiveDimension` and the big finitistic flat dimension
`Ring.finitisticFlatDimension` of a commutative ring `R`, valued in `WithBot ℕ∞` in keeping with
`CategoryTheory.projectiveDimension`, `Module.flatDimension`, `TauCeti.globalDimension`, and
`Ring.weakGlobalDimension`.

## Main declarations

* `Ring.finitisticProjectiveDimension`, `Ring.finitisticFlatDimension`: supremum of
  `CategoryTheory.projectiveDimension M` (resp. `Module.flatDimension R M`) over all modules
  `M : ModuleCat.{v} R` of finite projective (resp. flat) dimension.
* `Ring.finitisticProjectiveDimension_def`, `Ring.finitisticProjectiveDimension_le_iff`,
  `Ring.finitisticProjectiveDimension_le_natCast_iff`,
  `Ring.finitisticProjectiveDimension_eq_bot_iff_subsingleton`,
  `Ring.zero_le_finitisticProjectiveDimension`,
  `Ring.finitisticProjectiveDimension_le_globalDimension`,
  `Ring.finitisticProjectiveDimension_eq_finitisticProjectiveDimension`,
  `RingEquiv.finitisticProjectiveDimension_eq`: core API for `finitisticProjectiveDimension`.
* `Ring.finitisticFlatDimension_def`, `Ring.finitisticFlatDimension_le_iff`,
  `Ring.finitisticFlatDimension_le_natCast_iff`,
  `Ring.finitisticFlatDimension_eq_bot_iff_subsingleton`,
  `Ring.zero_le_finitisticFlatDimension`,
  `Ring.finitisticFlatDimension_le_globalDimension`,
  `RingEquiv.finitisticFlatDimension_eq`: core API for `finitisticFlatDimension` (comparison with
  `Ring.weakGlobalDimension` is in
  `PaperLib.RingTheory.FinitisticDimension.WeakGlobalDimension`).
* `ModuleCat.hasProjectiveDimensionLE_prodRing_iff`, `Ring.finitisticProjectiveDimension_prod`,
  `Ring.finitisticFlatDimension_prod`, `PowerSeries.prodRingEquiv`: product-ring decomposition,
  product formulas for FPD and FFD, and the power-series product isomorphism
  `(R × S)⟦X⟧ ≃+* R⟦X⟧ × S⟦X⟧`.
* `Module.flatDimension_restrictScalars_localization`,
  `Ring.finitisticFlatDimension_eq_iSup_isMaximal`: invariance of flat dimension along restriction
  from a localization and the local-to-global formula for finitistic flat dimension over maximal
  ideals.
* `Ring.finitisticProjectiveDimension_field`, `Ring.finitisticFlatDimension_field`,
  `Ring.finitisticProjectiveDimension_int`, `Ring.finitisticFlatDimension_int`: non-vacuity
  witnesses on fields and `ℤ`.
-/

@[expose] public section

universe v v' u u' w

open CategoryTheory LinearMap Submodule TensorProduct

/-! ### Helper lemmas for `WithBot ℕ∞` -/

section Helpers

private theorem withBot_enat_eq_of_le_iff {a b : WithBot ℕ∞}
    (hbot : a = ⊥ ↔ b = ⊥) (hnat : ∀ n : ℕ, a ≤ n ↔ b ≤ n) : a = b := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  induction d with
  | bot => simpa only [le_bot_iff] using hbot
  | coe d =>
    induction d with
    | top => simp
    | coe n => exact hnat n

private theorem withBot_enat_le_of_le {a b : WithBot ℕ∞}
    (hbot : b = ⊥ → a = ⊥) (hnat : ∀ n : ℕ, b ≤ n → a ≤ n) : a ≤ b := by
  refine le_of_forall_ge fun d ↦ ?_
  induction d with
  | bot => simpa only [le_bot_iff] using hbot
  | coe d =>
    induction d with
    | top => simp
    | coe n => exact hnat n

end Helpers

/-! ### Big finitistic projective and flat dimensions -/

namespace Ring

section Defs

variable (R : Type u) [CommRing R]

/-- The **big finitistic projective dimension** of a commutative ring `R`, defined as the supremum
of `CategoryTheory.projectiveDimension M` over all modules `M : ModuleCat.{v} R` of finite
projective dimension, valued in `WithBot ℕ∞`. -/
noncomputable def finitisticProjectiveDimension : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{v} R) (_ : projectiveDimension M ≠ ⊤), projectiveDimension M

/-- The **big finitistic flat dimension** of a commutative ring `R`, defined as the supremum of
`Module.flatDimension R M` over all modules `M : ModuleCat.{v} R` of finite flat dimension, valued
in `WithBot ℕ∞`. -/
noncomputable def finitisticFlatDimension : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{v} R) (_ : Module.flatDimension R M ≠ ⊤), Module.flatDimension R M

/-- Unfolding lemma for `Ring.finitisticProjectiveDimension`. -/
theorem finitisticProjectiveDimension_def :
    finitisticProjectiveDimension.{v} R =
      ⨆ (M : ModuleCat.{v} R) (_ : projectiveDimension M ≠ ⊤), projectiveDimension M :=
  rfl

/-- Unfolding lemma for `Ring.finitisticFlatDimension`. -/
theorem finitisticFlatDimension_def :
    finitisticFlatDimension.{v} R =
      ⨆ (M : ModuleCat.{v} R) (_ : Module.flatDimension R M ≠ ⊤), Module.flatDimension R M :=
  rfl

/-- `finitisticProjectiveDimension R ≤ d` iff every `R`-module of finite projective dimension has
projective dimension at most `d`. -/
theorem finitisticProjectiveDimension_le_iff (d : WithBot ℕ∞) :
    finitisticProjectiveDimension.{v} R ≤ d ↔
      ∀ M : ModuleCat.{v} R, projectiveDimension M ≠ ⊤ → projectiveDimension M ≤ d :=
  iSup₂_le_iff

/-- `finitisticFlatDimension R ≤ d` iff every `R`-module of finite flat dimension has flat
dimension at most `d`. -/
theorem finitisticFlatDimension_le_iff (d : WithBot ℕ∞) :
    finitisticFlatDimension.{v} R ≤ d ↔
      ∀ M : ModuleCat.{v} R, Module.flatDimension R M ≠ ⊤ → Module.flatDimension R M ≤ d :=
  iSup₂_le_iff

/-- `finitisticProjectiveDimension R ≤ n` iff every `R`-module of finite projective dimension
satisfies `HasProjectiveDimensionLE M n`. -/
theorem finitisticProjectiveDimension_le_natCast_iff (n : ℕ) :
    finitisticProjectiveDimension.{v} R ≤ n ↔
      ∀ (M : ModuleCat.{v} R) (m : ℕ), HasProjectiveDimensionLE M m →
        HasProjectiveDimensionLE M n := by
  simp only [finitisticProjectiveDimension_le_iff, CategoryTheory.projectiveDimension_ne_top_iff,
    projectiveDimension_le_iff, forall_exists_index]

/-- `finitisticFlatDimension R ≤ n` iff every `R`-module of finite flat dimension satisfies
`Module.HasFlatDimensionLE R M n`. -/
theorem finitisticFlatDimension_le_natCast_iff (n : ℕ) :
    finitisticFlatDimension.{v} R ≤ n ↔
      ∀ (M : ModuleCat.{v} R) (m : ℕ), Module.HasFlatDimensionLE R M m →
        Module.HasFlatDimensionLE R M n := by
  simp only [finitisticFlatDimension_le_iff, Module.flatDimension_ne_top_iff,
    Module.flatDimension_le_iff, forall_exists_index]

variable {R} in
/-- Every `R`-module of finite projective dimension has projective dimension at most
`finitisticProjectiveDimension.{v} R`. -/
theorem projectiveDimension_le_finitisticProjectiveDimension
    (M : ModuleCat.{v} R) (hM : projectiveDimension M ≠ ⊤) :
    projectiveDimension M ≤ finitisticProjectiveDimension.{v} R :=
  le_iSup₂ (f := fun (N : ModuleCat.{v} R) (_ : projectiveDimension N ≠ ⊤) ↦
    projectiveDimension N) M hM

variable {R} in
/-- Every `R`-module of finite flat dimension has flat dimension at most
`finitisticFlatDimension.{v} R`. -/
theorem flatDimension_le_finitisticFlatDimension
    (M : ModuleCat.{v} R) (hM : Module.flatDimension R M ≠ ⊤) :
    Module.flatDimension R M ≤ finitisticFlatDimension.{v} R :=
  le_iSup₂ (f := fun (N : ModuleCat.{v} R) (_ : Module.flatDimension R N ≠ ⊤) ↦
    Module.flatDimension R N) M hM

/-- A commutative ring has finitistic projective dimension `⊥` if and only if it is the zero
ring. -/
@[simp]
theorem finitisticProjectiveDimension_eq_bot_iff_subsingleton [Small.{v} R] :
    finitisticProjectiveDimension.{v} R = ⊥ ↔ Subsingleton R := by
  simp only [finitisticProjectiveDimension, iSup_eq_bot, projectiveDimension_eq_bot_iff,
    ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun h ↦ ?_, fun _ M _ ↦ Module.subsingleton R M⟩
  have hproj : Module.Projective R (Shrink.{v} R) :=
    Module.Projective.of_equiv (Shrink.linearEquiv.{v} R R).symm
  have : Projective (ModuleCat.of R (Shrink.{v} R)) :=
    (IsProjective.iff_projective (R := R) (Shrink.{v} R)).mp hproj
  have hne : projectiveDimension (ModuleCat.of R (Shrink.{v} R)) ≠ ⊤ :=
    (CategoryTheory.projectiveDimension_ne_top_iff _).mpr
      ⟨0, (projective_iff_hasProjectiveDimensionLE_zero _).mp ‹_›⟩
  exact (equivShrink.{v} R).subsingleton_congr.mpr (h (ModuleCat.of R (Shrink.{v} R)) hne)

/-- A commutative ring has finitistic flat dimension `⊥` if and only if it is the zero ring. -/
@[simp]
theorem finitisticFlatDimension_eq_bot_iff_subsingleton [Small.{v} R] :
    finitisticFlatDimension.{v} R = ⊥ ↔ Subsingleton R := by
  simp only [finitisticFlatDimension, iSup_eq_bot, Module.flatDimension_eq_bot_iff]
  refine ⟨fun h ↦ ?_, fun _ M _ ↦ Module.subsingleton R M⟩
  have hflat : Module.Flat R (Shrink.{v} R) :=
    Module.Flat.of_linearEquiv (Shrink.linearEquiv.{v} R R)
  have hne : Module.flatDimension R (Shrink.{v} R) ≠ ⊤ :=
    Module.flatDimension_ne_top_iff.mpr ⟨0, hflat⟩
  exact (equivShrink.{v} R).subsingleton_congr.mpr (h (ModuleCat.of R (Shrink.{v} R)) hne)

/-- Every nontrivial commutative ring has `0 ≤ finitisticProjectiveDimension R`. -/
theorem zero_le_finitisticProjectiveDimension [Small.{v} R] [Nontrivial R] :
    (0 : WithBot ℕ∞) ≤ finitisticProjectiveDimension.{v} R := by
  rw [← not_lt, WithBot.lt_zero_iff_eq_bot, finitisticProjectiveDimension_eq_bot_iff_subsingleton]
  exact not_subsingleton R

/-- Every nontrivial commutative ring has `0 ≤ finitisticFlatDimension R`. -/
theorem zero_le_finitisticFlatDimension [Small.{v} R] [Nontrivial R] :
    (0 : WithBot ℕ∞) ≤ finitisticFlatDimension.{v} R := by
  rw [← not_lt, WithBot.lt_zero_iff_eq_bot, finitisticFlatDimension_eq_bot_iff_subsingleton]
  exact not_subsingleton R

/-- The finitistic projective dimension of `R` is at most its global dimension. -/
theorem finitisticProjectiveDimension_le_globalDimension :
    finitisticProjectiveDimension.{v} R ≤ TauCeti.globalDimension.{v} R :=
  iSup₂_le fun M _ ↦ ModuleCat.projectiveDimension_le_globalDimension M

/-- The finitistic flat dimension of `R` is at most its global dimension. -/
theorem finitisticFlatDimension_le_globalDimension [Small.{v} R] :
    finitisticFlatDimension.{v} R ≤ TauCeti.globalDimension.{v} R :=
  iSup₂_le fun M _ ↦ (Module.flatDimension_le_projectiveDimension (R := R) M).trans
    (ModuleCat.projectiveDimension_le_globalDimension M)

/-- When the global dimension of `R` is finite (not `⊤`), it equals the finitistic projective
dimension. -/
theorem finitisticProjectiveDimension_eq_globalDimension_of_ne_top
    (h : TauCeti.globalDimension.{v} R ≠ ⊤) :
    finitisticProjectiveDimension.{v} R = TauCeti.globalDimension.{v} R := by
  refine le_antisymm (finitisticProjectiveDimension_le_globalDimension R) ?_
  rw [TauCeti.globalDimension_le_iff]
  intro M
  have hM : projectiveDimension M ≠ ⊤ := fun htop ↦
    h (top_unique (htop ▸ ModuleCat.projectiveDimension_le_globalDimension M))
  exact projectiveDimension_le_finitisticProjectiveDimension M hM

end Defs

/-! ### Universe monotonicity and `RingEquiv` invariance -/

section UniverseMonotonicity

variable (R : Type u) [CommRing R]

/-- Raising the module universe cannot decrease `finitisticProjectiveDimension`. -/
theorem finitisticProjectiveDimension_le_ulift [Small.{v} R] :
    finitisticProjectiveDimension.{v} R ≤ finitisticProjectiveDimension.{max v v'} R := by
  have : Small.{max v v'} R := small_lift R
  refine iSup₂_le fun M hM ↦ ?_
  let Mu : ModuleCat.{max v v'} R := ModuleCat.of R (ULift.{v'} M)
  have heq : projectiveDimension M = projectiveDimension Mu :=
    ModuleCat.projectiveDimension_eq_of_linearEquiv.{v, max v v'} ULift.moduleEquiv.symm
  rw [heq] at hM ⊢
  exact projectiveDimension_le_finitisticProjectiveDimension Mu hM

/-- Raising the module universe cannot decrease `finitisticFlatDimension`. -/
theorem finitisticFlatDimension_le_ulift [Small.{v} R] :
    finitisticFlatDimension.{v} R ≤ finitisticFlatDimension.{max v v'} R := by
  refine iSup₂_le fun M hM ↦ ?_
  let Mu : ModuleCat.{max v v'} R := ModuleCat.of R (ULift.{v'} M)
  have heq : Module.flatDimension R M = Module.flatDimension R Mu :=
    (Module.flatDimension_ulift.{v, u, v'} (R := R) M).symm
  rw [heq] at hM ⊢
  exact flatDimension_le_finitisticFlatDimension Mu hM

end UniverseMonotonicity

/-! ### `RingEquiv` invariance -/

section RingEquivInvariance

private theorem finitisticProjectiveDimension_le_of_ringEquiv {A : Type u} {B : Type u'}
    [CommRing A] [CommRing B] [Small.{v} A] [Small.{v} B] (f : A ≃+* B) :
    finitisticProjectiveDimension.{v} A ≤ finitisticProjectiveDimension.{v} B := by
  refine iSup₂_le fun M hM ↦ ?_
  let : Module B M := Module.compHom M f.symm.toRingHom
  let N : ModuleCat.{v} B := ModuleCat.of B M
  have := RingHomInvPair.of_ringEquiv f
  have := RingHomInvPair.symm (f : A →+* B) (f.symm : B →+* A)
  let eMN : M ≃ₛₗ[RingHomClass.toRingHom f] N :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun a m ↦ by
        change a • m = f.symm (f a) • m
        rw [f.symm_apply_apply] }
  have heq : projectiveDimension M = projectiveDimension N :=
    ModuleCat.projectiveDimension_eq_of_semiLinearEquiv.{v, v} f eMN
  rw [heq] at hM ⊢
  exact projectiveDimension_le_finitisticProjectiveDimension N hM

/-- Isomorphic commutative rings have the same finitistic projective dimension in the same module
universe `v`. -/
theorem _root_.RingEquiv.finitisticProjectiveDimension_eq {R : Type u} {S : Type u'}
    [CommRing R] [CommRing S] [Small.{v} R] [Small.{v} S] (e : R ≃+* S) :
    finitisticProjectiveDimension.{v} R = finitisticProjectiveDimension.{v} S :=
  le_antisymm (finitisticProjectiveDimension_le_of_ringEquiv e)
    (finitisticProjectiveDimension_le_of_ringEquiv e.symm)

/-- Isomorphic commutative rings have the same finitistic flat dimension in the same module
universe `v`. -/
theorem _root_.RingEquiv.finitisticFlatDimension_eq {R : Type u} {S : Type u'}
    [CommRing R] [CommRing S] [Small.{v} R] [Small.{v} S] (e : R ≃+* S) :
    finitisticFlatDimension.{v} R = finitisticFlatDimension.{v} S := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun M hM ↦ ?_
    let : Module S M := Module.compHom M e.symm.toRingHom
    let N : ModuleCat.{v} S := ModuleCat.of S M
    have heq : Module.flatDimension R M = Module.flatDimension S N :=
      Module.flatDimension_eq_of_ringEquiv e (AddEquiv.refl M) fun r m ↦ by
        change r • m = e.symm (e r) • m; rw [e.symm_apply_apply]
    rw [heq] at hM ⊢
    exact flatDimension_le_finitisticFlatDimension N hM
  · refine iSup₂_le fun N hN ↦ ?_
    let : Module R N := Module.compHom N e.toRingHom
    let M : ModuleCat.{v} R := ModuleCat.of R N
    have heq : Module.flatDimension S N = Module.flatDimension R M :=
      Module.flatDimension_eq_of_ringEquiv e.symm (AddEquiv.refl N) fun s n ↦ by
        change s • n = e (e.symm s) • n; rw [e.apply_symm_apply]
    rw [heq] at hN ⊢
    exact flatDimension_le_finitisticFlatDimension M hN

end RingEquivInvariance

end Ring

/-! ### Product-ring decomposition for projective dimension and finitistic dimensions -/

section ProductRing

variable {R : Type u} {S : Type u'} [CommRing R] [CommRing S]

private theorem hasProjectiveDimensionLE_prod_iff
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (n : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of R (M × N)) n ↔
      HasProjectiveDimensionLE (ModuleCat.of R M) n ∧
      HasProjectiveDimensionLE (ModuleCat.of R N) n := by
  let f : ModuleCat.of R M ⟶ ModuleCat.of R (M × N) := ModuleCat.ofHom (LinearMap.inl R M N)
  let g : ModuleCat.of R (M × N) ⟶ ModuleCat.of R N := ModuleCat.ofHom (LinearMap.snd R M N)
  let rM : ModuleCat.of R (M × N) ⟶ ModuleCat.of R M := ModuleCat.ofHom (LinearMap.fst R M N)
  let iN : ModuleCat.of R N ⟶ ModuleCat.of R (M × N) := ModuleCat.ofHom (LinearMap.inr R M N)
  constructor
  · intro _
    exact ⟨(Retract.mk f rM (by ext; simp [f, rM])).hasProjectiveDimensionLT (n + 1),
      (Retract.mk iN g (by ext; simp [iN, g])).hasProjectiveDimensionLT (n + 1)⟩
  · rintro ⟨hM, hN⟩
    have hfg : f ≫ g = 0 := by ext; simp [f, g]
    have hEx : Function.Exact (LinearMap.inl R M N) (LinearMap.snd R M N) := fun x ↦ by
      simp only [LinearMap.snd_apply, Set.mem_range, LinearMap.inl_apply]
      exact ⟨fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩, fun ⟨a, ha⟩ ↦ by rw [← ha]⟩
    have hS : (ShortComplex.mk f g hfg).ShortExact :=
      ModuleCat.shortComplex_shortExact _ hEx (fun _ _ h ↦ congrArg Prod.fst h) Prod.snd_surjective
    exact hS.hasProjectiveDimensionLT_X₂ (n + 1) hM hN

private theorem projective_prodRing_fst
    {M : Type v} [AddCommGroup M] [Module (R × S) M] [Module.Projective (R × S) M] :
    Module.Projective R (Module.prodRingFstSubmodule R S M) := by
  refine Module.Projective.of_lifting_property'' fun {f} hf ↦ ?_
  let p : M →ₗ[R × S] Module.prodRingFstSubmodule R S M :=
    { toFun := fun m ↦ ⟨((1 : R), (0 : S)) • m, ⟨m, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun rs m ↦ Subtype.ext (by
        change ((1 : R), (0 : S)) • (rs • m) = rs • (((1 : R), (0 : S)) • m)
        rw [smul_comm]) }
  let : Module (R × S) (Module.prodRingFstSubmodule R S M →₀ R) :=
    Module.compHom _ (RingHom.fst R S)
  let fRS : (Module.prodRingFstSubmodule R S M →₀ R) →ₗ[R × S]
      Module.prodRingFstSubmodule R S M :=
    { toFun := f, map_add' := f.map_add,
      map_smul' := fun rs x ↦ by
        change f (rs.1 • x) = rs • f x
        rw [f.map_smul]
        apply Subtype.ext
        change (rs.1, (0 : S)) • (f x).1 = rs • (f x).1
        conv_rhs => rw [← Module.smul_fst_idem (f x)]
        rw [← mul_smul, Prod.mk_mul_mk, mul_one, mul_zero] }
  obtain ⟨s, hs⟩ := Module.projective_lifting_property fRS p hf
  refine ⟨{ toFun := fun x ↦ s x.1
            map_add' := fun _ _ ↦ map_add s _ _
            map_smul' := fun r x ↦ by
              change s ((r, (0 : S)) • x.1) = r • s x.1
              rw [map_smul]; rfl }, LinearMap.ext fun x ↦ ?_⟩
  change f (s x.1) = x
  have hx := LinearMap.congr_fun hs x.1
  simpa [p, fRS, Module.smul_fst_idem] using hx

private theorem hasProjectiveDimensionLE_prodRing_fst [Small.{v} R] [Small.{v} S]
    {M : Type v} [AddCommGroup M] [Module (R × S) M] (n : ℕ)
    (hM : HasProjectiveDimensionLE (ModuleCat.of (R × S) M) n) :
    HasProjectiveDimensionLE (ModuleCat.of R (Module.prodRingFstSubmodule R S M)) n := by
  have : Small.{v} (R × S) := inferInstance
  induction n generalizing M with
  | zero =>
    have hproj : Projective (ModuleCat.of (R × S) M) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
    have : Module.Projective (R × S) M :=
      (IsProjective.iff_projective (R := R × S) M).mpr hproj
    have hRproj : Module.Projective R (Module.prodRingFstSubmodule R S M) :=
      projective_prodRing_fst
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp
      ((IsProjective.iff_projective (R := R) _).mp hRproj)
  | succ n ih =>
    let F := M →₀ Shrink.{v} (R × S)
    let p : F →ₗ[R × S] M :=
      (Finsupp.linearCombination (R × S) _root_.id).comp
        (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{v} (R × S) (R × S))).toLinearMap
    have hp : Function.Surjective p := fun m ↦ by
      let eF := Finsupp.mapRange.linearEquiv (α := M) (Shrink.linearEquiv.{v} (R × S) (R × S))
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective (R × S) Function.surjective_id m
      exact ⟨eF.symm y, by
        change (Finsupp.linearCombination (R × S) _root_.id) (eF (eF.symm y)) = m
        rw [eF.apply_symm_apply, hy]⟩
    have : Module.Projective (R × S) F :=
      Module.Projective.of_equiv
        (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{v} (R × S) (R × S))).symm
    have hker : HasProjectiveDimensionLE (ModuleCat.of (R × S) (LinearMap.ker p)) n :=
      (p.hasProjectiveDimensionLE_succ_iff_ker hp n).mp hM
    have : Module.Projective R (Module.prodRingFstSubmodule R S F) :=
      projective_prodRing_fst
    let p1 : Module.prodRingFstSubmodule R S F →ₗ[R] Module.prodRingFstSubmodule R S M :=
      { toFun := fun x ↦ ⟨p x.1, by
          obtain ⟨y, hy⟩ := x.2
          exact ⟨p y, by
            change ((1 : R), (0 : S)) • p y = p x.1
            rw [← map_smul]; exact congrArg p hy⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add p _ _)
        map_smul' := fun r x ↦ Subtype.ext (by
          change p ((r, (0 : S)) • x.1) = (r, (0 : S)) • p x.1; exact map_smul p _ _) }
    have hp1 : Function.Surjective p1 := fun ⟨m, ⟨m₀, hm₀⟩⟩ ↦ by
      obtain ⟨x, rfl⟩ := hp m₀
      refine ⟨⟨((1 : R), (0 : S)) • x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
      change p (((1 : R), (0 : S)) • x) = m
      rw [map_smul]; exact hm₀
    let eKer : LinearMap.ker p1 ≃ₗ[R] Module.prodRingFstSubmodule R S (LinearMap.ker p) :=
      { toFun := fun ⟨⟨x, hx⟩, hpx⟩ ↦
          ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val hpx)⟩,
            ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val hpx)⟩,
              Subtype.ext (Module.smul_fst_idem ⟨x, hx⟩)⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun z ↦
          ⟨⟨z.1.1, ⟨z.1.1, congrArg Subtype.val (Module.smul_fst_idem z)⟩⟩,
            Subtype.ext (LinearMap.mem_ker.mp z.1.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hker1 : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker p1)) n :=
      have := ih hker
      ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, v}
        (M := ModuleCat.of R (Module.prodRingFstSubmodule R S (LinearMap.ker p)))
        (N := ModuleCat.of R (LinearMap.ker p1)) eKer.symm n
    exact (p1.hasProjectiveDimensionLE_succ_iff_ker hp1 n).mpr hker1

private theorem projective_restrictScalars_prodFst
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Projective R M] :
    let _ : Module (R × S) M := Module.compHom M (RingHom.fst R S)
    Module.Projective (R × S) M := by
  let : Module (R × S) M := Module.compHom M (RingHom.fst R S)
  refine Module.Projective.of_lifting_property'' fun {f} hf ↦ ?_
  let f₁ : Module.prodRingFstSubmodule R S (M →₀ (R × S)) →ₗ[R] M :=
    { toFun := fun x ↦ f x.1
      map_add' := fun _ _ ↦ map_add f _ _
      map_smul' := fun r x ↦ by
        change f ((r, (0 : S)) • x.1) = r • f x.1
        exact map_smul f (r, (0 : S)) x.1 }
  have hf₁ : Function.Surjective f₁ := fun m ↦ by
    obtain ⟨y, rfl⟩ := hf m
    refine ⟨⟨((1 : R), (0 : S)) • y, ⟨y, rfl⟩⟩, ?_⟩
    change f (((1 : R), (0 : S)) • y) = f y
    rw [map_smul]
    exact one_smul R (f y)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f₁ LinearMap.id hf₁
  refine ⟨{ toFun := fun m ↦ (s m).1
            map_add' := fun _ _ ↦ congrArg Subtype.val (map_add s _ _)
            map_smul' := fun rs m ↦ by
              change (s (rs.1 • m)).1 = rs • (s m).1
              rw [map_smul]
              change (rs.1, (0 : S)) • (s m).1 = rs • (s m).1
              conv_rhs => rw [← Module.smul_fst_idem (s m)]
              rw [← mul_smul, Prod.mk_mul_mk, mul_one, mul_zero] }, LinearMap.ext fun m ↦ ?_⟩
  exact LinearMap.congr_fun hs m

private theorem hasProjectiveDimensionLE_restrictScalars_prodFst [Small.{v} R] [Small.{v} S]
    {M : Type v} [AddCommGroup M] [Module R M] (n : ℕ)
    (hM : HasProjectiveDimensionLE (ModuleCat.of R M) n) :
    let _ : Module (R × S) M := Module.compHom M (RingHom.fst R S)
    HasProjectiveDimensionLE (ModuleCat.of (R × S) M) n := by
  have : Small.{v} (R × S) := inferInstance
  induction n generalizing M with
  | zero =>
    let : Module (R × S) M := Module.compHom M (RingHom.fst R S)
    have : Module.Projective R M :=
      (IsProjective.iff_projective (R := R) M).mpr
        ((projective_iff_hasProjectiveDimensionLE_zero _).mpr hM)
    have hRSproj : Module.Projective (R × S) M := projective_restrictScalars_prodFst
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp
      ((IsProjective.iff_projective (R := R × S) M).mp hRSproj)
  | succ n ih =>
    let : Module (R × S) M := Module.compHom M (RingHom.fst R S)
    let F := M →₀ Shrink.{v} R
    let p : F →ₗ[R] M :=
      (Finsupp.linearCombination R _root_.id).comp
        (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{v} R R)).toLinearMap
    have hp : Function.Surjective p := fun m ↦ by
      let eF := Finsupp.mapRange.linearEquiv (α := M) (Shrink.linearEquiv.{v} R R)
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective R Function.surjective_id m
      exact ⟨eF.symm y, by
        change (Finsupp.linearCombination R _root_.id) (eF (eF.symm y)) = m
        rw [eF.apply_symm_apply, hy]⟩
    have : Module.Projective R F :=
      Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{v} R R)).symm
    have hkerR : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker p)) n :=
      (p.hasProjectiveDimensionLE_succ_iff_ker hp n).mp hM
    let : Module (R × S) F := Module.compHom F (RingHom.fst R S)
    have : Module.Projective (R × S) F := projective_restrictScalars_prodFst
    let pRS : F →ₗ[R × S] M :=
      { toFun := p, map_add' := p.map_add,
        map_smul' := fun rs x ↦ p.map_smul rs.1 x }
    let : Module (R × S) (LinearMap.ker p) := Module.compHom (LinearMap.ker p) (RingHom.fst R S)
    let eKer : LinearMap.ker p ≃ₗ[R × S] LinearMap.ker pRS :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun y ↦ ⟨y.1, y.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hkerRS : HasProjectiveDimensionLE (ModuleCat.of (R × S) (LinearMap.ker pRS)) n :=
      have := ih hkerR
      ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, v}
        (M := ModuleCat.of (R × S) (LinearMap.ker p))
        (N := ModuleCat.of (R × S) (LinearMap.ker pRS)) eKer n
    exact (pRS.hasProjectiveDimensionLE_succ_iff_ker hp n).mpr hkerRS

/-- **Product-ring decomposition for `HasProjectiveDimensionLE`**: an `(R × S)`-module `M` has
projective dimension at most `n` over `R × S` if and only if its two idempotent pieces
`Module.prodRingFstSubmodule` and `Module.prodRingSndSubmodule` have projective dimension at most
`n` over `R` and `S` respectively. -/
theorem ModuleCat.hasProjectiveDimensionLE_prodRing_iff [Small.{v} R] [Small.{v} S]
    {M : Type v} [AddCommGroup M] [Module (R × S) M] (n : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of (R × S) M) n ↔
      HasProjectiveDimensionLE (ModuleCat.of R (Module.prodRingFstSubmodule R S M)) n ∧
      HasProjectiveDimensionLE (ModuleCat.of S (Module.prodRingSndSubmodule R S M)) n := by
  have : Small.{v} (R × S) := inferInstance
  have hswap : HasProjectiveDimensionLE (ModuleCat.of (R × S) M) n ↔
      let _ : Module (S × R) M := Module.compHom M RingEquiv.prodComm.symm.toRingHom
      HasProjectiveDimensionLE (ModuleCat.of (S × R) M) n := by
    let : Module (S × R) M := Module.compHom M RingEquiv.prodComm.symm.toRingHom
    have := RingHomInvPair.of_ringEquiv (RingEquiv.prodComm (R := R) (S := S))
    have := RingHomInvPair.symm ((RingEquiv.prodComm (R := R) (S := S)) : R × S →+* S × R)
      ((RingEquiv.prodComm (R := R) (S := S)).symm : S × R →+* R × S)
    let eM : (ModuleCat.of (R × S) M) ≃ₛₗ[
        RingHomClass.toRingHom (RingEquiv.prodComm (R := R) (S := S))]
        (ModuleCat.of (S × R) M) :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    constructor
    · intro _; exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv.{v, v}
        RingEquiv.prodComm eM n
    · intro _; exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv.{v, v}
        RingEquiv.prodComm.symm eM.symm n
  constructor
  · intro hM
    refine ⟨hasProjectiveDimensionLE_prodRing_fst n hM, ?_⟩
    let : Module (S × R) M := Module.compHom M RingEquiv.prodComm.symm.toRingHom
    have hM' : HasProjectiveDimensionLE (ModuleCat.of (S × R) M) n := hswap.mp hM
    have hfst' : HasProjectiveDimensionLE (ModuleCat.of S (Module.prodRingFstSubmodule S R M)) n :=
      hasProjectiveDimensionLE_prodRing_fst n hM'
    let eSub : Module.prodRingFstSubmodule S R M ≃ₗ[S] Module.prodRingSndSubmodule R S M :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun y ↦ ⟨y.1, y.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, v}
      (M := ModuleCat.of S (Module.prodRingFstSubmodule S R M))
      (N := ModuleCat.of S (Module.prodRingSndSubmodule R S M)) eSub n
  · rintro ⟨h₁, h₂⟩
    have h₁RS : let _ : Module (R × S) (Module.prodRingFstSubmodule R S M) :=
        Module.compHom _ (RingHom.fst R S)
        HasProjectiveDimensionLE (ModuleCat.of (R × S) (Module.prodRingFstSubmodule R S M)) n :=
      hasProjectiveDimensionLE_restrictScalars_prodFst n h₁
    have h₂RS : let _ : Module (R × S) (Module.prodRingSndSubmodule R S M) :=
        Module.compHom _ (RingHom.snd R S)
        HasProjectiveDimensionLE (ModuleCat.of (R × S) (Module.prodRingSndSubmodule R S M)) n := by
      have h₂SR := hasProjectiveDimensionLE_restrictScalars_prodFst (R := S) (S := R) n h₂
      let : Module (S × R) (Module.prodRingSndSubmodule R S M) :=
        Module.compHom _ (RingHom.fst S R)
      let : Module (R × S) (Module.prodRingSndSubmodule R S M) :=
        Module.compHom _ (RingHom.snd R S)
      have := RingHomInvPair.of_ringEquiv (RingEquiv.prodComm (R := S) (S := R))
      have := RingHomInvPair.symm ((RingEquiv.prodComm (R := S) (S := R)) : S × R →+* R × S)
        ((RingEquiv.prodComm (R := S) (S := R)).symm : R × S →+* S × R)
      let eSwap : ModuleCat.of (S × R) (Module.prodRingSndSubmodule R S M) ≃ₛₗ[
          RingHomClass.toRingHom (RingEquiv.prodComm (R := S) (S := R))]
          ModuleCat.of (R × S) (Module.prodRingSndSubmodule R S M) :=
        { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv.{v, v}
        RingEquiv.prodComm eSwap n
    let : Module (R × S) (Module.prodRingFstSubmodule R S M) :=
      Module.compHom _ (RingHom.fst R S)
    let : Module (R × S) (Module.prodRingSndSubmodule R S M) :=
      Module.compHom _ (RingHom.snd R S)
    have hProd : HasProjectiveDimensionLE (ModuleCat.of (R × S)
        (Module.prodRingFstSubmodule R S M × Module.prodRingSndSubmodule R S M)) n :=
      (hasProjectiveDimensionLE_prod_iff n).mpr ⟨h₁RS, h₂RS⟩
    let eDecomp : M ≃ₗ[R × S]
        (Module.prodRingFstSubmodule R S M × Module.prodRingSndSubmodule R S M) :=
      { toFun := fun m ↦ (⟨((1 : R), (0 : S)) • m, ⟨m, rfl⟩⟩, ⟨((0 : R), (1 : S)) • m, ⟨m, rfl⟩⟩)
        map_add' := fun _ _ ↦ by ext <;> simp [smul_add]
        map_smul' := fun rs m ↦ by
          ext
          · change ((1 : R), (0 : S)) • (rs • m) = (rs.1, (0 : S)) • (((1 : R), (0 : S)) • m)
            rw [← mul_smul, ← mul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, zero_mul,
              mul_one, mul_zero]
          · change ((0 : R), (1 : S)) • (rs • m) = ((0 : R), rs.2) • (((0 : R), (1 : S)) • m)
            rw [← mul_smul, ← mul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, zero_mul, one_mul,
              mul_zero, mul_one]
        invFun := fun p ↦ p.1.1 + p.2.1
        left_inv := fun m ↦ by
          change ((1 : R), (0 : S)) • m + ((0 : R), (1 : S)) • m = m
          rw [← add_smul, Prod.mk_add_mk, add_zero, zero_add]; exact one_smul (R × S) m
        right_inv := fun ⟨x, y⟩ ↦ by
          ext
          · change ((1 : R), (0 : S)) • (x.1 + y.1) = x.1
            rw [smul_add, Module.smul_fst_idem, ← Module.smul_snd_idem y, ← mul_smul,
              Prod.mk_mul_mk, mul_zero, zero_mul,
              show ((0 : R), (0 : S)) • y.1 = 0 from zero_smul (R × S) y.1, add_zero]
          · change ((0 : R), (1 : S)) • (x.1 + y.1) = y.1
            rw [smul_add, Module.smul_snd_idem, ← Module.smul_fst_idem x, ← mul_smul,
              Prod.mk_mul_mk, zero_mul, mul_zero,
              show ((0 : R), (0 : S)) • x.1 = 0 from zero_smul (R × S) x.1, zero_add] }
    exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, v}
      (M := ModuleCat.of (R × S)
        (Module.prodRingFstSubmodule R S M × Module.prodRingSndSubmodule R S M))
      (N := ModuleCat.of (R × S) M) eDecomp.symm n

/-- **Product formula for finitistic projective dimension**:
`finitisticProjectiveDimension (R × S) =
  finitisticProjectiveDimension R ⊔ finitisticProjectiveDimension S`. -/
theorem Ring.finitisticProjectiveDimension_prod [Small.{v} R] [Small.{v} S] :
    Ring.finitisticProjectiveDimension.{v} (R × S) =
      Ring.finitisticProjectiveDimension.{v} R ⊔ Ring.finitisticProjectiveDimension.{v} S := by
  have : Small.{v} (R × S) := inferInstance
  refine withBot_enat_eq_of_le_iff ?_ ?_
  · simp only [Ring.finitisticProjectiveDimension_eq_bot_iff_subsingleton, sup_eq_bot_iff]
    exact ⟨fun _ ↦ ⟨⟨fun a b ↦ congrArg Prod.fst (Subsingleton.elim (a, (0 : S)) (b, (0 : S)))⟩,
        ⟨fun a b ↦ congrArg Prod.snd (Subsingleton.elim ((0 : R), a) ((0 : R), b))⟩⟩,
      fun ⟨_, _⟩ ↦ inferInstance⟩
  · intro n
    simp only [sup_le_iff, Ring.finitisticProjectiveDimension_le_natCast_iff]
    refine ⟨fun h ↦ ⟨fun M m hm ↦ ?_, fun N m hm ↦ ?_⟩, fun ⟨hR, hS⟩ M m hm ↦ ?_⟩
    · let : Module (R × S) M := Module.compHom M (RingHom.fst R S)
      have hRS : HasProjectiveDimensionLE (ModuleCat.of (R × S) M) m :=
        hasProjectiveDimensionLE_restrictScalars_prodFst m hm
      have hRSn : HasProjectiveDimensionLE (ModuleCat.of (R × S) M) n :=
        h (ModuleCat.of (R × S) M) m hRS
      let e : Module.prodRingFstSubmodule R S M ≃ₗ[R] M :=
        { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          invFun := fun x ↦ ⟨x, ⟨x, one_smul R x⟩⟩, left_inv := fun _ ↦ rfl,
          right_inv := fun _ ↦ rfl }
      have h1 := ((ModuleCat.hasProjectiveDimensionLE_prodRing_iff (R := R) (S := S) (M := M) n).mp
        hRSn).1
      exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, v}
        (M := ModuleCat.of R (Module.prodRingFstSubmodule R S M)) (N := M) e n
    · let : Module (R × S) N := Module.compHom N (RingHom.snd R S)
      have hRS : HasProjectiveDimensionLE (ModuleCat.of (R × S) N) m := by
        have hSR := hasProjectiveDimensionLE_restrictScalars_prodFst (R := S) (S := R) m hm
        let : Module (S × R) N := Module.compHom N (RingHom.fst S R)
        have := RingHomInvPair.of_ringEquiv (RingEquiv.prodComm (R := S) (S := R))
        have := RingHomInvPair.symm ((RingEquiv.prodComm (R := S) (S := R)) : S × R →+* R × S)
          ((RingEquiv.prodComm (R := S) (S := R)).symm : R × S →+* S × R)
        let eSwap : ModuleCat.of (S × R) N ≃ₛₗ[
            RingHomClass.toRingHom (RingEquiv.prodComm (R := S) (S := R))]
            ModuleCat.of (R × S) N :=
          { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv.{v, v}
          RingEquiv.prodComm eSwap m
      have hRSn : HasProjectiveDimensionLE (ModuleCat.of (R × S) N) n :=
        h (ModuleCat.of (R × S) N) m hRS
      let e : Module.prodRingSndSubmodule R S N ≃ₗ[S] N :=
        { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          invFun := fun x ↦ ⟨x, ⟨x, one_smul S x⟩⟩, left_inv := fun _ ↦ rfl,
          right_inv := fun _ ↦ rfl }
      have h2 := ((ModuleCat.hasProjectiveDimensionLE_prodRing_iff (R := R) (S := S) (M := N) n).mp
        hRSn).2
      exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, v}
        (M := ModuleCat.of S (Module.prodRingSndSubmodule R S N)) (N := N) e n
    · obtain ⟨h1, h2⟩ := (ModuleCat.hasProjectiveDimensionLE_prodRing_iff (R := R) (S := S)
        (M := M) m).mp hm
      exact (ModuleCat.hasProjectiveDimensionLE_prodRing_iff (R := R) (S := S) (M := M) n).mpr
        ⟨hR (ModuleCat.of R (Module.prodRingFstSubmodule R S M)) m h1,
          hS (ModuleCat.of S (Module.prodRingSndSubmodule R S M)) m h2⟩

/-- **Product formula for finitistic flat dimension**:
`finitisticFlatDimension (R × S) = finitisticFlatDimension R ⊔ finitisticFlatDimension S`. -/
theorem Ring.finitisticFlatDimension_prod [Small.{v} R] [Small.{v} S] :
    Ring.finitisticFlatDimension.{v} (R × S) =
      Ring.finitisticFlatDimension.{v} R ⊔ Ring.finitisticFlatDimension.{v} S := by
  have : Small.{v} (R × S) := inferInstance
  refine withBot_enat_eq_of_le_iff ?_ ?_
  · simp only [Ring.finitisticFlatDimension_eq_bot_iff_subsingleton, sup_eq_bot_iff]
    exact ⟨fun _ ↦ ⟨⟨fun a b ↦ congrArg Prod.fst (Subsingleton.elim (a, (0 : S)) (b, (0 : S)))⟩,
        ⟨fun a b ↦ congrArg Prod.snd (Subsingleton.elim ((0 : R), a) ((0 : R), b))⟩⟩,
      fun ⟨_, _⟩ ↦ inferInstance⟩
  · intro n
    simp only [sup_le_iff, Ring.finitisticFlatDimension_le_natCast_iff]
    refine ⟨fun h ↦ ⟨fun M m hm ↦ ?_, fun N m hm ↦ ?_⟩, fun ⟨hR, hS⟩ M m hm ↦ ?_⟩
    · let : Module (R × S) M := Module.compHom M (RingHom.fst R S)
      let e : Module.prodRingFstSubmodule R S M ≃ₗ[R] M :=
        { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          invFun := fun x ↦ ⟨x, ⟨x, one_smul R x⟩⟩, left_inv := fun _ ↦ rfl,
          right_inv := fun _ ↦ rfl }
      have hsub2 : Subsingleton (Module.prodRingSndSubmodule R S M) :=
        ⟨fun ⟨a, ⟨x, hx⟩⟩ ⟨b, ⟨y, hy⟩⟩ ↦ Subtype.ext <| by
          have ha : a = 0 := by
            have := hx.symm; change a = (0 : R) • x at this; simpa using this
          have hb : b = 0 := by
            have := hy.symm; change b = (0 : R) • y at this; simpa using this
          exact ha.trans hb.symm⟩
      have hRS : Module.HasFlatDimensionLE (R × S) M m :=
        (Module.hasFlatDimensionLE_prodRing_iff (R := R) (S := S) (M := M) m).mpr
          ⟨(Module.hasFlatDimensionLE_congr e m).mpr hm,
            Module.hasFlatDimensionLE_of_subsingleton m⟩
      exact (Module.hasFlatDimensionLE_congr e n).mp
        ((Module.hasFlatDimensionLE_prodRing_iff (R := R) (S := S) (M := M) n).mp
          (h (ModuleCat.of (R × S) M) m hRS)).1
    · let : Module (R × S) N := Module.compHom N (RingHom.snd R S)
      let e : Module.prodRingSndSubmodule R S N ≃ₗ[S] N :=
        { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          invFun := fun x ↦ ⟨x, ⟨x, one_smul S x⟩⟩, left_inv := fun _ ↦ rfl,
          right_inv := fun _ ↦ rfl }
      have hsub1 : Subsingleton (Module.prodRingFstSubmodule R S N) :=
        ⟨fun ⟨a, ⟨x, hx⟩⟩ ⟨b, ⟨y, hy⟩⟩ ↦ Subtype.ext <| by
          have ha : a = 0 := by
            have := hx.symm; change a = (0 : S) • x at this; simpa using this
          have hb : b = 0 := by
            have := hy.symm; change b = (0 : S) • y at this; simpa using this
          exact ha.trans hb.symm⟩
      have hRS : Module.HasFlatDimensionLE (R × S) N m :=
        (Module.hasFlatDimensionLE_prodRing_iff (R := R) (S := S) (M := N) m).mpr
          ⟨Module.hasFlatDimensionLE_of_subsingleton m,
            (Module.hasFlatDimensionLE_congr e m).mpr hm⟩
      exact (Module.hasFlatDimensionLE_congr e n).mp
        ((Module.hasFlatDimensionLE_prodRing_iff (R := R) (S := S) (M := N) n).mp
          (h (ModuleCat.of (R × S) N) m hRS)).2
    · obtain ⟨h1, h2⟩ :=
        (Module.hasFlatDimensionLE_prodRing_iff (R := R) (S := S) (M := M) m).mp hm
      exact (Module.hasFlatDimensionLE_prodRing_iff (R := R) (S := S) (M := M) n).mpr
        ⟨hR (ModuleCat.of R (Module.prodRingFstSubmodule R S M)) m h1,
          hS (ModuleCat.of S (Module.prodRingSndSubmodule R S M)) m h2⟩

end ProductRing

/-! ### Power series over a product ring `(R × S)⟦X⟧ ≃+* R⟦X⟧ × S⟦X⟧` -/

namespace PowerSeries

variable (R : Type u) (S : Type u') [CommSemiring R] [CommSemiring S]

/-- The canonical ring isomorphism `(R × S)⟦X⟧ ≃+* R⟦X⟧ × S⟦X⟧` taking components
coefficientwise. -/
noncomputable def prodRingEquiv : (R × S)⟦X⟧ ≃+* R⟦X⟧ × S⟦X⟧ :=
  RingEquiv.ofBijective (RingHom.prod (PowerSeries.map (RingHom.fst R S))
      (PowerSeries.map (RingHom.snd R S)))
    ⟨fun f g h ↦ by
      ext n
      · have h1 := congrArg (fun p : R⟦X⟧ × S⟦X⟧ ↦ PowerSeries.coeff n p.1) h
        simpa [PowerSeries.coeff_map] using h1
      · have h2 := congrArg (fun p : R⟦X⟧ × S⟦X⟧ ↦ PowerSeries.coeff n p.2) h
        simpa [PowerSeries.coeff_map] using h2,
     fun ⟨f, g⟩ ↦ ⟨PowerSeries.mk fun n ↦ (PowerSeries.coeff n f, PowerSeries.coeff n g), by
      ext n <;> simp [PowerSeries.coeff_map]⟩⟩

/-- Definitional unfolding of `PowerSeries.prodRingEquiv`. -/
theorem prodRingEquiv_apply (f : (R × S)⟦X⟧) :
    prodRingEquiv R S f =
      (PowerSeries.map (RingHom.fst R S) f, PowerSeries.map (RingHom.snd R S) f) :=
  rfl

/-- Applying the inverse of `PowerSeries.prodRingEquiv` extracts pairs of coefficients. -/
@[simp]
theorem coeff_prodRingEquiv_symm (p : R⟦X⟧ × S⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((prodRingEquiv R S).symm p) =
      (PowerSeries.coeff n p.1, PowerSeries.coeff n p.2) := by
  have h := (prodRingEquiv R S).apply_symm_apply p
  have h1 : PowerSeries.coeff n (PowerSeries.map (RingHom.fst R S) ((prodRingEquiv R S).symm p)) =
      PowerSeries.coeff n p.1 := congrArg (fun q : R⟦X⟧ × S⟦X⟧ ↦ PowerSeries.coeff n q.1) h
  have h2 : PowerSeries.coeff n (PowerSeries.map (RingHom.snd R S) ((prodRingEquiv R S).symm p)) =
      PowerSeries.coeff n p.2 := congrArg (fun q : R⟦X⟧ × S⟦X⟧ ↦ PowerSeries.coeff n q.2) h
  rw [PowerSeries.coeff_map] at h1 h2
  exact Prod.ext h1 h2

@[simp]
theorem prodRingEquiv_fst (f : (R × S)⟦X⟧) :
    (prodRingEquiv R S f).1 = PowerSeries.map (RingHom.fst R S) f :=
  rfl

@[simp]
theorem prodRingEquiv_snd (f : (R × S)⟦X⟧) :
    (prodRingEquiv R S f).2 = PowerSeries.map (RingHom.snd R S) f :=
  rfl

end PowerSeries

/-! ### Localization invariance of flat dimension and local-to-global formula for FFD -/

section FlatLocal

variable {R : Type u} [CommRing R]

/-- **Localization invariance of flat dimension**: if `S : Submonoid R` and `M` is a
`Localization S`-module (with `R` acting via `algebraMap R (Localization S)`), then
`Module.flatDimension R M = Module.flatDimension (Localization S) M`. -/
theorem Module.flatDimension_restrictScalars_localization [Small.{v} R] (S : Submonoid R)
    (M : Type v) [AddCommGroup M] [Module R M] [Module (Localization S) M]
    [IsScalarTower R (Localization S) M] :
    Module.flatDimension R M = Module.flatDimension (Localization S) M := by
  have : Module.Flat R (Localization S) := IsLocalization.flat (Localization S) S
  have : Small.{v} (Localization S) := small_of_surjective Localization.mkHom_surjective
  have : IsLocalizedModule S (LinearMap.id : M →ₗ[R] M) :=
    isLocalizedModule_id S M (Localization S)
  let eLoc : LocalizedModule S M ≃ₗ[Localization S] M :=
    (IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S M)
      (LinearMap.id : M →ₗ[R] M)).extendScalarsOfIsLocalization S (Localization S)
  refine withBot_enat_eq_of_le_iff
    (by simp only [Module.flatDimension_eq_bot_iff]) fun n ↦ ?_
  simp only [Module.flatDimension_le_iff]
  exact ⟨fun hR ↦ (Module.hasFlatDimensionLE_of_linearEquiv eLoc n).mp (hR.localizedModule S),
    fun hLoc ↦ hLoc.restrictScalars⟩

variable (R) in
/-- **Local-to-global formula for finitistic flat dimension**: for every commutative ring `R`,
`FFD(R) = ⨆ (p : Ideal R) (_ : p.IsMaximal), FFD(R_p)`. -/
theorem Ring.finitisticFlatDimension_eq_iSup_isMaximal [Small.{v} R] :
    Ring.finitisticFlatDimension.{v} R =
      ⨆ (p : Ideal R) (_ : p.IsMaximal),
        Ring.finitisticFlatDimension.{v} (Localization.AtPrime p) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun M hM ↦ ?_
    obtain ⟨m, hm⟩ := Module.flatDimension_ne_top_iff.mp hM
    refine withBot_enat_le_of_le ?_ fun n hn ↦ ?_
    · intro hbot
      have hsubR : Subsingleton R := by
        by_contra hnt
        rw [not_subsingleton_iff_nontrivial] at hnt
        obtain ⟨p, hp⟩ := Ideal.exists_maximal R
        have hloc_bot : Ring.finitisticFlatDimension.{v} (Localization.AtPrime p) = ⊥ :=
          iSup_eq_bot.mp (iSup_eq_bot.mp hbot p) hp
        have : Small.{v} (Localization.AtPrime p) :=
          small_of_surjective Localization.mkHom_surjective
        have hsubP : Subsingleton (Localization.AtPrime p) :=
          (Ring.finitisticFlatDimension_eq_bot_iff_subsingleton _).mp hloc_bot
        exact not_subsingleton (Localization.AtPrime p) hsubP
      exact (Module.flatDimension_eq_bot_iff).mpr (Module.subsingleton R M)
    · rw [Module.flatDimension_le_iff]
      rw [Module.hasFlatDimensionLE_iff_forall_isMaximal]
      intro p hp
      have hloc_le : Ring.finitisticFlatDimension.{v} (Localization.AtPrime p) ≤ n :=
        (le_iSup₂ (f := fun (q : Ideal R) (_ : q.IsMaximal) ↦
          Ring.finitisticFlatDimension.{v} (Localization.AtPrime q)) p hp).trans hn
      have : Small.{v} (Localization.AtPrime p) :=
        small_of_surjective Localization.mkHom_surjective
      have : Small.{v} (LocalizedModule p.primeCompl M) :=
        small_of_surjective (IsLocalizedModule.mk'_surjective p.primeCompl
          (LocalizedModule.mkLinearMap p.primeCompl M))
      let Mp : ModuleCat.{v} (Localization.AtPrime p) :=
        ModuleCat.of (Localization.AtPrime p) (Shrink.{v} (LocalizedModule p.primeCompl M))
      have hmP : Module.HasFlatDimensionLE (Localization.AtPrime p) Mp m :=
        (Module.hasFlatDimensionLE_of_linearEquiv
          (Shrink.linearEquiv.{v} (Localization.AtPrime p)
            (LocalizedModule p.primeCompl M)).symm m).mp
          (hm.localizedModule p.primeCompl)
      have hnP : Module.HasFlatDimensionLE (Localization.AtPrime p) Mp n :=
        (Ring.finitisticFlatDimension_le_natCast_iff (Localization.AtPrime p) n).mp hloc_le Mp m hmP
      exact (Module.hasFlatDimensionLE_of_linearEquiv
        (Shrink.linearEquiv.{v} (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) n).mp hnP
  · refine iSup₂_le fun p hp ↦ iSup₂_le fun N hN ↦ ?_
    let : Module R N := Module.compHom N (algebraMap R (Localization.AtPrime p))
    have : IsScalarTower R (Localization.AtPrime p) N :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have heq : Module.flatDimension R N = Module.flatDimension (Localization.AtPrime p) N :=
      Module.flatDimension_restrictScalars_localization p.primeCompl N
    rw [← heq] at hN ⊢
    exact Ring.flatDimension_le_finitisticFlatDimension (ModuleCat.of R N) hN

end FlatLocal

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Every field `K` has finitistic projective dimension `0`. -/
theorem Ring.finitisticProjectiveDimension_field (K : Type u) [Field K] [Small.{v} K] :
    Ring.finitisticProjectiveDimension.{v} K = 0 :=
  le_antisymm
    ((Ring.finitisticProjectiveDimension_le_globalDimension K).trans
      (TauCeti.globalDimension_eq_zero_of_isSemisimpleRing K).le)
    (Ring.zero_le_finitisticProjectiveDimension K)

/-- Every field `K` has finitistic flat dimension `0`. -/
theorem Ring.finitisticFlatDimension_field (K : Type u) [Field K] [Small.{v} K] :
    Ring.finitisticFlatDimension.{v} K = 0 :=
  le_antisymm
    (iSup₂_le fun M _ ↦ (Module.flatDimension_le_projectiveDimension (R := K) M).trans
      ((ModuleCat.projectiveDimension_le_globalDimension M).trans
        (TauCeti.globalDimension_eq_zero_of_isSemisimpleRing K).le))
    (Ring.zero_le_finitisticFlatDimension K)

/-- The ring of integers `ℤ` has finitistic projective dimension `1`. -/
theorem Ring.finitisticProjectiveDimension_int :
    Ring.finitisticProjectiveDimension.{0} ℤ = 1 := by
  have hgld : TauCeti.globalDimension.{0} ℤ = 1 :=
    TauCeti.globalDimension_eq_one_of_isPrincipalIdealRing (R := ℤ) fun h ↦ by
      obtain ⟨u, hu⟩ := h.mul_inv_cancel (by decide : (2 : ℤ) ≠ 0)
      omega
  rw [Ring.finitisticProjectiveDimension_eq_globalDimension_of_ne_top ℤ
    (by rw [hgld]; decide), hgld]

/-- The ring of integers `ℤ` has finitistic flat dimension `1`. -/
theorem Ring.finitisticFlatDimension_int :
    Ring.finitisticFlatDimension.{0} ℤ = 1 := by
  have hgld : TauCeti.globalDimension.{0} ℤ = 1 :=
    TauCeti.globalDimension_eq_one_of_isPrincipalIdealRing (R := ℤ) fun h ↦ by
      obtain ⟨u, hu⟩ := h.mul_inv_cancel (by decide : (2 : ℤ) ≠ 0)
      omega
  refine le_antisymm ((Ring.finitisticFlatDimension_le_globalDimension ℤ).trans hgld.le) ?_
  have hfd : Module.flatDimension ℤ (ModuleCat.of ℤ (ZMod 2)) = 1 :=
    Module.flatDimension_int_zmod_two
  exact hfd ▸ Ring.flatDimension_le_finitisticFlatDimension (ModuleCat.of ℤ (ZMod 2))
    (by rw [hfd]; decide)

end Witnesses
