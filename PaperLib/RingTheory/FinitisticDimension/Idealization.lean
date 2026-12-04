module

public import PaperLib.RingTheory.FinitisticDimension.IdealizationTor
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Module.Projective.Quotient
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.QuotSMulTop

/-!
# Idealization Formulas and Bounds for Finitistic Dimensions

This module proves the flat and projective dimension comparison theorems, the supremum formulas
over `s`-regular modules, and the localization/quotient bounds for the idealization
`E = TrivSqZeroExt H (H ⧸ Ideal.span {s})` of a commutative ring `H` along a regular element `s`,
together with the canonical formal power series compatibility isomorphism
`PowerSeries.trivSqZeroExtQuotientSpanRingEquiv`.

## Main declarations

* `TrivSqZeroExt.instSmallIdealization`: smallness of `TrivSqZeroExt H (H ⧸ Ideal.span {s})`
  inherited from `[Small.{v} H]`.
* `TrivSqZeroExt.flatDimension_eq_quotient_kerIdeal`,
  `TrivSqZeroExt.projectiveDimension_eq_quotient_kerIdeal`: forward comparison — for any `E`-module
  `M` of finite flat dimension, `N = M ⧸ J • ⊤` satisfies `fd_E M = fd_H N`, and if `pd_E M ≠ ⊤`
  then `pd_E M = pd_H N`.
* `TrivSqZeroExt.flatDimension_baseChange_of_isSMulRegular`,
  `TrivSqZeroExt.projectiveDimension_baseChange_of_isSMulRegular`: converse comparison — if `s` is
  regular on an `H`-module `N`, then `E ⊗[H] N` has the same flat and projective dimension over `E`
  as `N` over `H`.
* `TrivSqZeroExt.finitisticFlatDimension_eq_iSup_isSMulRegular`,
  `TrivSqZeroExt.finitisticProjectiveDimension_eq_iSup_isSMulRegular`: supremum characterizations of
  `FFD(E)` and `FPD(E)` over `s`-regular `H`-modules.
* `TrivSqZeroExt.finitisticFlatDimension_localizationAway_le`,
  `TrivSqZeroExt.finitisticFlatDimension_le_max`,
  `TrivSqZeroExt.finitisticProjectiveDimension_le`: localization and quotient bounds
  `FFD(H_s) ≤ FFD(E) ≤ FFD(H ⧸ sH) ⊔ FFD(H_s)` and `FPD(E) ≤ FPD(H)`.
* `PowerSeries.trivSqZeroExtQuotientSpanRingEquiv`: canonical ring isomorphism
  `(TrivSqZeroExt R (R ⧸ Ideal.span {c}))⟦X⟧ ≃+* TrivSqZeroExt R⟦X⟧ (R⟦X⟧ ⧸ Ideal.span {C c})`.
-/

@[expose] public section

universe v u

open CategoryTheory LinearMap Submodule TensorProduct

namespace TrivSqZeroExt

open PaperLib.TrivSqZeroExt (isNilpotent_kerIdeal quotientKerIdealRingEquiv mem_kerIdeal_iff
  inr_mem_kerIdeal)

/-- Smallness of the idealization `TrivSqZeroExt H (H ⧸ Ideal.span {s})` inherited from
`[Small.{v} H]`. -/
instance instSmallIdealization {H : Type u} [CommRing H] [Small.{v} H] (s : H) :
    Small.{v} (TrivSqZeroExt H (H ⧸ Ideal.span {s})) :=
  small_of_injective (f := fun x : TrivSqZeroExt H (H ⧸ Ideal.span {s}) ↦ (x.fst, x.snd))
    fun _ _ h ↦ TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-! ### Forward comparison: `fd_E M = fd_H (M ⧸ J • ⊤)` and `pd_E M = pd_H (M ⧸ J • ⊤)` -/

section IdealizationForward

variable {H : Type u} [CommRing H] {s : H}

/-- An `R`-linear equivalence `e : M₁ ≃ₗ[R] M₂` induces an `(R ⧸ I)`-linear equivalence
`(M₁ ⧸ I • ⊤) ≃ₗ[R ⧸ I] (M₂ ⧸ I • ⊤)` via `Ideal.mapQSMulTop`. -/
private noncomputable def mapQSMulTopLinearEquiv {R : Type*} [CommRing R] (I : Ideal R)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) :
    (M₁ ⧸ I • (⊤ : Submodule R M₁)) ≃ₗ[R ⧸ I] (M₂ ⧸ I • (⊤ : Submodule R M₂)) :=
  LinearEquiv.ofLinearMap (I.mapQSMulTop e.toLinearMap) (I.mapQSMulTop e.symm.toLinearMap)
    (by rw [← I.mapQSMulTop_comp]; simp)
    (by rw [← I.mapQSMulTop_comp]; simp)

/-- Helper equivalence `((ker p) ⧸ I • ⊤) ≃ₗ[R ⧸ I] ker (I.mapQSMulTop p)` when `I.mapQSMulTop`
preserves injectivity of `(ker p).subtype`. -/
private noncomputable def kerMapQSMulTopEquiv {R : Type*} [CommRing R] (I : Ideal R)
    {F M : Type*} [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
    (p : F →ₗ[R] M) (hp : Function.Surjective p)
    (hinj : Function.Injective (I.mapQSMulTop (LinearMap.ker p).subtype)) :
    ((LinearMap.ker p) ⧸ I • (⊤ : Submodule R (LinearMap.ker p))) ≃ₗ[R ⧸ I]
      LinearMap.ker (I.mapQSMulTop p) := by
  have hex : Function.Exact (I.mapQSMulTop (LinearMap.ker p).subtype) (I.mapQSMulTop p) :=
    I.mapQSMulTop_exact (LinearMap.exact_subtype_ker_map p) hp
  let iBar := I.mapQSMulTop (LinearMap.ker p).subtype
  let eMap : ((LinearMap.ker p) ⧸ I • (⊤ : Submodule R (LinearMap.ker p))) →ₗ[R ⧸ I]
      LinearMap.ker (I.mapQSMulTop p) :=
    { toFun := fun x ↦ ⟨iBar x, hex.apply_apply_eq_zero x⟩
      map_add' := fun a b ↦ Subtype.ext (map_add iBar a b)
      map_smul' := fun r x ↦ Subtype.ext (map_smul iBar r x) }
  exact LinearEquiv.ofBijective eMap
    ⟨fun a b h ↦ hinj (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (hex y).mp hy; ⟨x, Subtype.ext hx⟩⟩

/-- Helper: `HasFlatDimensionLE E M n ↔ HasFlatDimensionLE (E ⧸ J) (M ⧸ J • ⊤) n` for
`M : Type (max u v)` with `fd_E M ≠ ⊤` (working in `Type (max u v)` keeps `M →₀ E` in the same
universe). -/
private theorem hasFlatDimensionLE_iff_quotient_kerIdeal_aux (hs : s ∈ nonZeroDivisors H) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    ∀ (n : ℕ) (M : Type (max u v)) [AddCommGroup M] [Module E M],
      Module.flatDimension E M ≠ ⊤ →
      (Module.HasFlatDimensionLE E M n ↔
        Module.HasFlatDimensionLE (E ⧸ J) (M ⧸ J • (⊤ : Submodule E M)) n) := by
  intro E J n
  induction n with
  | zero =>
    intro M _ _ hM
    rw [Module.hasFlatDimensionLE_zero_iff, Module.hasFlatDimensionLE_zero_iff]
    constructor
    · intro _
      exact Module.Flat.quotient_smul_top J
    · intro _
      have hJinj := (kerIdeal_rTensor_injective_and_isSMulRegular_of_flatDimension_ne_top
        hs hM).1
      exact Module.flat_of_flat_quotient_of_isNilpotent (isNilpotent_kerIdeal H _) hJinj
  | succ n ih =>
    intro M _ _ hM
    let F : Type (max u v) := M →₀ E
    let p : F →ₗ[E] M := Finsupp.linearCombination E _root_.id
    have hp : Function.Surjective p :=
      Finsupp.linearCombination_surjective E Function.surjective_id
    have hFflat : Module.Flat E F := Module.Flat.of_projective
    have hK_ne_top : Module.flatDimension E (LinearMap.ker p) ≠ ⊤ := by
      obtain ⟨m, hm⟩ := Module.flatDimension_ne_top_iff.mp hM
      have hKm : Module.HasFlatDimensionLE E (LinearMap.ker p) m :=
        (Module.hasFlatDimensionLE_succ_iff_ker p hp m).mp
          (Module.hasFlatDimensionLE_of_le (Nat.le_succ m) hm)
      exact Module.flatDimension_ne_top_iff.mpr ⟨m, hKm⟩
    have hJinj : Function.Injective (J.subtype.rTensor M) :=
      (kerIdeal_rTensor_injective_and_isSMulRegular_of_flatDimension_ne_top hs hM).1
    have hinjQ : Function.Injective (J.mapQSMulTop (LinearMap.ker p).subtype) :=
      Ideal.mapQSMulTop_injective_of_rTensor_injective (f := (LinearMap.ker p).subtype) (g := p)
        (Submodule.injective_subtype _) hp (LinearMap.exact_subtype_ker_map p) hJinj
    have hFBar : Module.Flat (E ⧸ J) (F ⧸ J • (⊤ : Submodule E F)) :=
      Module.Flat.quotient_smul_top J
    rw [Module.hasFlatDimensionLE_succ_iff_ker p hp n,
      Module.hasFlatDimensionLE_succ_iff_ker (J.mapQSMulTop p) (J.mapQSMulTop_surjective hp) n,
      ← Module.hasFlatDimensionLE_congr (kerMapQSMulTopEquiv J p hp hinjQ) n]
    exact ih (LinearMap.ker p) hK_ne_top

/-- Flat dimension equality modulo `kerIdeal` over `E ⧸ J` (before passing to `H`). -/
private theorem flatDimension_eq_quotient_kerIdeal_mod [Small.{v} H] (hs : s ∈ nonZeroDivisors H)
    {M : Type v} [AddCommGroup M] [Module (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M]
    (hM : Module.flatDimension (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M ≠ ⊤) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    Module.flatDimension E M = Module.flatDimension (E ⧸ J) (M ⧸ J • (⊤ : Submodule E M)) := by
  intro E J
  have : Small.{v} (E ⧸ J) := small_of_surjective Ideal.Quotient.mk_surjective
  let Mu : Type (max u v) := ULift.{u} M
  have hMu_fd : Module.flatDimension E Mu = Module.flatDimension E M :=
    Module.flatDimension_ulift (R := E) M
  have hMu_ne : Module.flatDimension E Mu ≠ ⊤ := hMu_fd.symm ▸ hM
  have hfd_qu : Module.flatDimension (E ⧸ J) (Mu ⧸ J • (⊤ : Submodule E Mu)) =
      Module.flatDimension (E ⧸ J) (M ⧸ J • (⊤ : Submodule E M)) :=
    Module.flatDimension_eq_of_linearEquiv
      (mapQSMulTopLinearEquiv J (ULift.moduleEquiv (R := E) (M := M)))
  rw [← hMu_fd, ← hfd_qu]
  refine eq_of_forall_ge_iff fun d ↦ ?_
  cases d with
  | bot =>
    simp only [le_bot_iff, Module.flatDimension_eq_bot_iff]
    constructor
    · intro _; exact ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
        rw [Subsingleton.elim x y]⟩
    · intro hsubQ
      have hJtop : J • (⊤ : Submodule E Mu) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)
      have hbot : (⊤ : Submodule E Mu) = ⊥ :=
        Module.eq_bot_of_isNilpotent_smul_eq (isNilpotent_kerIdeal H _) hJtop
      refine ⟨fun a b ↦ ?_⟩
      have ha : a ∈ (⊥ : Submodule E Mu) := by rw [← hbot]; exact Submodule.mem_top
      have hb : b ∈ (⊥ : Submodule E Mu) := by rw [← hbot]; exact Submodule.mem_top
      rw [(Submodule.mem_bot E).mp ha, (Submodule.mem_bot E).mp hb]
  | coe x =>
    cases x with
    | top => simp
    | coe n =>
      have hcast : ((n : ℕ∞) : WithBot ℕ∞) = (n : WithBot ℕ∞) := rfl
      rw [hcast, Module.flatDimension_le_iff, Module.flatDimension_le_iff]
      exact hasFlatDimensionLE_iff_quotient_kerIdeal_aux hs n Mu hMu_ne

/-- **Flat dimension equality for idealization**: for `s ∈ nonZeroDivisors H`,
`E = TrivSqZeroExt H (H ⧸ Ideal.span {s})`, `J = kerIdeal H (H ⧸ Ideal.span {s})`, and an
`E`-module `M` with `[Small.{v} H]` and `fd_E M ≠ ⊤`,
`Module.flatDimension E M = Module.flatDimension H (M ⧸ J • ⊤)`. -/
theorem flatDimension_eq_quotient_kerIdeal [Small.{v} H] (hs : s ∈ nonZeroDivisors H)
    {M : Type v} [AddCommGroup M] [Module (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M]
    (hM : Module.flatDimension (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M ≠ ⊤) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    let _ : Module H M := Module.compHom M (algebraMap H E)
    have : IsScalarTower H E M :=
      ⟨fun r e m ↦ by
        change (r • e) • m = (algebraMap H E r) • (e • m)
        rw [← mul_smul, ← Algebra.smul_def]⟩
    Module.flatDimension E M = Module.flatDimension H (M ⧸ J • (⊤ : Submodule E M)) := by
  intro E J _ _
  have : Small.{v} (E ⧸ J) := small_of_surjective Ideal.Quotient.mk_surjective
  let eQ : (E ⧸ J) ≃+* H := quotientKerIdealRingEquiv H (H ⧸ Ideal.span {s})
  rw [flatDimension_eq_quotient_kerIdeal_mod hs hM]
  exact Module.flatDimension_eq_of_ringEquiv eQ (AddEquiv.refl _) fun r x ↦ by
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
    change Submodule.Quotient.mk (e • m) = Submodule.Quotient.mk ((inl e.fst : E) • m)
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, ← sub_smul]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [mem_kerIdeal_iff, fst_sub, fst_inl, sub_self]

/-- Helper: `HasProjectiveDimensionLE (ModuleCat.of E M) n ↔
HasProjectiveDimensionLE (ModuleCat.of (E ⧸ J) (M ⧸ J • ⊤)) n` when `pd_E M ≠ ⊤` (using Stacks
Tag 05CG on the `n`-th syzygy). -/
private theorem hasProjectiveDimensionLE_iff_quotient_kerIdeal_aux [Small.{v} H]
    (hs : s ∈ nonZeroDivisors H) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    have : Small.{v} (E ⧸ J) := small_of_surjective Ideal.Quotient.mk_surjective
    ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module E M],
      projectiveDimension (ModuleCat.of E M) ≠ ⊤ →
      (HasProjectiveDimensionLE (ModuleCat.of E M) n ↔
        HasProjectiveDimensionLE (ModuleCat.of (E ⧸ J) (M ⧸ J • (⊤ : Submodule E M))) n) := by
  intro E J _ n
  induction n with
  | zero =>
    intro M _ _ hM
    rw [← projective_iff_hasProjectiveDimensionLE_zero,
      ← projective_iff_hasProjectiveDimensionLE_zero,
      ← IsProjective.iff_projective (R := E), ← IsProjective.iff_projective (R := E ⧸ J)]
    constructor
    · intro _
      let eBase : (E ⧸ J) ⊗[E] M ≃ₗ[E ⧸ J] (M ⧸ J • (⊤ : Submodule E M)) :=
        (TensorProduct.quotTensorEquivQuotSMul M J).extendScalarsOfSurjective
          Ideal.Quotient.mk_surjective
      exact Module.Projective.of_equiv eBase
    · intro _
      have hMfd_ne : Module.flatDimension E M ≠ ⊤ := fun htop ↦
        hM (top_unique (htop ▸ Module.flatDimension_le_projectiveDimension M))
      have hFlatQ : Module.Flat (E ⧸ J) (M ⧸ J • (⊤ : Submodule E M)) := Module.Flat.of_projective
      have hJinj := (kerIdeal_rTensor_injective_and_isSMulRegular_of_flatDimension_ne_top
        hs hMfd_ne).1
      have hFlatE : Module.Flat E M :=
        Module.flat_of_flat_quotient_of_isNilpotent (isNilpotent_kerIdeal H _) hJinj
      exact Module.projective_of_flat_of_projective_quotient_of_isNilpotent
        (isNilpotent_kerIdeal H _)
  | succ n ih =>
    intro M _ _ hM
    let eShE : Shrink.{v} E ≃ₗ[E] E := Shrink.linearEquiv.{v} E E
    let F : Type v := M →₀ Shrink.{v} E
    let p : F →ₗ[E] M :=
      (Finsupp.linearCombination E _root_.id).comp (Finsupp.mapRange.linearEquiv eShE).toLinearMap
    have hp : Function.Surjective p := fun x ↦ by
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective E Function.surjective_id x
      exact ⟨(Finsupp.mapRange.linearEquiv eShE).symm y, by
        change Finsupp.linearCombination E _root_.id
          ((Finsupp.mapRange.linearEquiv eShE) ((Finsupp.mapRange.linearEquiv eShE).symm y)) = x
        rw [LinearEquiv.apply_symm_apply, hy]⟩
    have hFproj : Module.Projective E F :=
      Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv eShE).symm
    have hK_ne_top : projectiveDimension (ModuleCat.of E (LinearMap.ker p)) ≠ ⊤ := by
      obtain ⟨m, hm⟩ := (CategoryTheory.projectiveDimension_ne_top_iff _).mp hM
      have hMm : HasProjectiveDimensionLE (ModuleCat.of E M) (m + 1) :=
        hasProjectiveDimensionLT_of_ge (ModuleCat.of E M) (m + 1) (m + 2) (by omega)
      have hKm : HasProjectiveDimensionLE (ModuleCat.of E (LinearMap.ker p)) m :=
        (p.hasProjectiveDimensionLE_succ_iff_ker hp m).mp hMm
      exact (CategoryTheory.projectiveDimension_ne_top_iff _).mpr ⟨m, hKm⟩
    have hMfd_ne : Module.flatDimension E M ≠ ⊤ := fun htop ↦
      hM (top_unique (htop ▸ Module.flatDimension_le_projectiveDimension M))
    have hJinj : Function.Injective (J.subtype.rTensor M) :=
      (kerIdeal_rTensor_injective_and_isSMulRegular_of_flatDimension_ne_top hs hMfd_ne).1
    have hinjQ : Function.Injective (J.mapQSMulTop (LinearMap.ker p).subtype) :=
      Ideal.mapQSMulTop_injective_of_rTensor_injective (f := (LinearMap.ker p).subtype) (g := p)
        (Submodule.injective_subtype _) hp (LinearMap.exact_subtype_ker_map p) hJinj
    have hFBar : Module.Projective (E ⧸ J) (F ⧸ J • (⊤ : Submodule E F)) :=
      (Ideal.Quotient.mk J).projective_quotient_smul_top Ideal.Quotient.mk_surjective
        (Ideal.mk_ker (I := J)).ge fun _ _ ↦ rfl
    let eKer := kerMapQSMulTopEquiv J p hp hinjQ
    rw [p.hasProjectiveDimensionLE_succ_iff_ker hp n,
      (J.mapQSMulTop p).hasProjectiveDimensionLE_succ_iff_ker (J.mapQSMulTop_surjective hp) n]
    have hcongr :
        HasProjectiveDimensionLE
          (ModuleCat.of (E ⧸ J) ((LinearMap.ker p) ⧸ J • (⊤ : Submodule E (LinearMap.ker p)))) n ↔
        HasProjectiveDimensionLE (ModuleCat.of (E ⧸ J) (LinearMap.ker (J.mapQSMulTop p))) n :=
      ⟨fun _ ↦ ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, v}
          (M := ModuleCat.of (E ⧸ J)
            ((LinearMap.ker p) ⧸ J • (⊤ : Submodule E (LinearMap.ker p))))
          (N := ModuleCat.of (E ⧸ J) (LinearMap.ker (J.mapQSMulTop p))) eKer n,
       fun _ ↦ ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, v}
          (M := ModuleCat.of (E ⧸ J) (LinearMap.ker (J.mapQSMulTop p)))
          (N := ModuleCat.of (E ⧸ J)
            ((LinearMap.ker p) ⧸ J • (⊤ : Submodule E (LinearMap.ker p)))) eKer.symm n⟩
    rw [← hcongr]
    exact ih (LinearMap.ker p) hK_ne_top

/-- Projective dimension equality modulo `kerIdeal` over `E ⧸ J` (before passing to `H`). -/
private theorem projectiveDimension_eq_quotient_kerIdeal_mod [Small.{v} H]
    (hs : s ∈ nonZeroDivisors H) {M : Type v} [AddCommGroup M]
    [Module (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M]
    (hM : projectiveDimension (ModuleCat.of (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M) ≠ ⊤) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    have : Small.{v} (E ⧸ J) := small_of_surjective Ideal.Quotient.mk_surjective
    projectiveDimension (ModuleCat.of E M) =
      projectiveDimension (ModuleCat.of (E ⧸ J) (M ⧸ J • (⊤ : Submodule E M))) := by
  intro E J _
  refine eq_of_forall_ge_iff fun d ↦ ?_
  cases d with
  | bot =>
    simp only [le_bot_iff, projectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton]
    constructor
    · intro _; exact ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
        rw [Subsingleton.elim x y]⟩
    · intro hsubQ
      have hJtop : J • (⊤ : Submodule E M) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)
      have hbot : (⊤ : Submodule E M) = ⊥ :=
        Module.eq_bot_of_isNilpotent_smul_eq (isNilpotent_kerIdeal H _) hJtop
      refine ⟨fun a b ↦ ?_⟩
      have ha : a ∈ (⊥ : Submodule E M) := by rw [← hbot]; exact Submodule.mem_top
      have hb : b ∈ (⊥ : Submodule E M) := by rw [← hbot]; exact Submodule.mem_top
      rw [(Submodule.mem_bot E).mp ha, (Submodule.mem_bot E).mp hb]
  | coe x =>
    cases x with
    | top => simp
    | coe n =>
      have hcast : ((n : ℕ∞) : WithBot ℕ∞) = (n : WithBot ℕ∞) := rfl
      rw [hcast, projectiveDimension_le_iff, projectiveDimension_le_iff]
      exact hasProjectiveDimensionLE_iff_quotient_kerIdeal_aux hs n M hM

/-- **Projective dimension equality for idealization**: for `s ∈ nonZeroDivisors H`,
`E = TrivSqZeroExt H (H ⧸ Ideal.span {s})`, `J = kerIdeal H (H ⧸ Ideal.span {s})`, and an
`E`-module `M : Type v` (with `[Small.{v} H]`) such that `pd_E M ≠ ⊤`,
`projectiveDimension (ModuleCat.of E M) = projectiveDimension (ModuleCat.of H (M ⧸ J • ⊤))`. -/
theorem projectiveDimension_eq_quotient_kerIdeal [Small.{v} H] (hs : s ∈ nonZeroDivisors H)
    {M : Type v} [AddCommGroup M] [Module (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M]
    (hM : projectiveDimension (ModuleCat.of (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M) ≠ ⊤) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    let _ : Module H M := Module.compHom M (algebraMap H E)
    have : IsScalarTower H E M :=
      ⟨fun r e m ↦ by
        change (r • e) • m = (algebraMap H E r) • (e • m)
        rw [← mul_smul, ← Algebra.smul_def]⟩
    projectiveDimension (ModuleCat.of E M) =
      projectiveDimension (ModuleCat.of H (M ⧸ J • (⊤ : Submodule E M))) := by
  intro E J _ _
  have : Small.{v} (E ⧸ J) := small_of_surjective Ideal.Quotient.mk_surjective
  let eQ : (E ⧸ J) ≃+* H := quotientKerIdealRingEquiv H (H ⧸ Ideal.span {s})
  have := RingHomInvPair.of_ringEquiv eQ
  have := RingHomInvPair.symm (eQ : (E ⧸ J) →+* H) (eQ.symm : H →+* (E ⧸ J))
  let eSemi : (M ⧸ J • (⊤ : Submodule E M)) ≃ₛₗ[RingHomClass.toRingHom eQ]
      (M ⧸ J • (⊤ : Submodule E M)) :=
    { toFun := _root_.id, invFun := _root_.id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun r x ↦ by
        obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective r
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
        change Submodule.Quotient.mk (e • m) = Submodule.Quotient.mk ((inl e.fst : E) • m)
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, ← sub_smul]
        refine Submodule.smul_mem_smul ?_ Submodule.mem_top
        rw [mem_kerIdeal_iff, fst_sub, fst_inl, sub_self] }
  rw [projectiveDimension_eq_quotient_kerIdeal_mod hs hM]
  exact ModuleCat.projectiveDimension_eq_of_semiLinearEquiv.{v, v} eQ eSemi

end IdealizationForward

/-! ### Converse comparison: base change of `s`-regular `H`-modules -/

section IdealizationConverse

variable {H : Type u} [CommRing H] {s : H}

/-- For `E = TrivSqZeroExt H (H ⧸ Ideal.span {s})` and an `s`-regular `H`-module `N`,
base change along `inl : H →+* E` preserves exactness of a short exact sequence ending at `N`:
if `0 → K → F → N → 0` is exact with `s` regular on `N`, then `0 → E ⊗ K → E ⊗ F → E ⊗ N → 0`
is exact. -/
private theorem baseChange_injective_idealization_of_isSMulRegular {K F N : Type*}
    [AddCommGroup K] [Module H K] [AddCommGroup F] [Module H F] [AddCommGroup N] [Module H N]
    {f : K →ₗ[H] F} {g : F →ₗ[H] N}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hNreg : IsSMulRegular N s) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    Function.Injective (f.baseChange E) := by
  intro E
  let Q := H ⧸ Ideal.span {s}
  let eE : E ≃ₗ[H] (H × Q) :=
    { toFun := fun x ↦ (x.fst, x.snd)
      invFun := fun p ↦ inl p.1 + inr p.2
      left_inv := fun x ↦ by
        apply TrivSqZeroExt.ext
        · rw [fst_add, fst_inl, fst_inr, add_zero]
        · rw [snd_add, snd_inl, snd_inr, zero_add]
      right_inv := fun p ↦ Prod.ext
        (show (inl p.1 + inr p.2 : E).fst = p.1 by rw [fst_add, fst_inl, fst_inr, add_zero])
        (show (inl p.1 + inr p.2 : E).snd = p.2 by rw [snd_add, snd_inl, snd_inr, zero_add])
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eK : E ⊗[H] K ≃ₗ[H] K × (K ⧸ Ideal.span {s} • (⊤ : Submodule H K)) :=
    (eE.rTensor K).trans
      ((TensorProduct.prodLeft H H H Q K).trans
        (LinearEquiv.prodCongr (TensorProduct.lid H K)
          (TensorProduct.quotTensorEquivQuotSMul K (Ideal.span {s}))))
  let eF : E ⊗[H] F ≃ₗ[H] F × (F ⧸ Ideal.span {s} • (⊤ : Submodule H F)) :=
    (eE.rTensor F).trans
      ((TensorProduct.prodLeft H H H Q F).trans
        (LinearEquiv.prodCongr (TensorProduct.lid H F)
          (TensorProduct.quotTensorEquivQuotSMul F (Ideal.span {s}))))
  have hsq : ∀ z : E ⊗[H] K,
      eF (f.baseChange E z) =
        (f (eK z).1, (Ideal.span {s}).mapQSMulTop f (eK z).2) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x k =>
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.snd
      change (x.fst • f k,
          TensorProduct.quotTensorEquivQuotSMul F (Ideal.span {s}) (x.snd ⊗ₜ[H] f k)) =
        (f (x.fst • k),
          (Ideal.span {s}).mapQSMulTop f
            (TensorProduct.quotTensorEquivQuotSMul K (Ideal.span {s}) (x.snd ⊗ₜ[H] k)))
      rw [← ha, map_smul, TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
        TensorProduct.quotTensorEquivQuotSMul_mk_tmul, Ideal.mapQSMulTop_mk, map_smul]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, hx, hy,
        Prod.mk_add_mk]
  have hmapQ_inj : Function.Injective ((Ideal.span {s}).mapQSMulTop f) :=
    Ideal.mapQSMulTop_span_singleton_injective hfg hf hNreg
  intro z₁ z₂ hz
  apply eK.injective
  have h' : eF (f.baseChange E z₁) = eF (f.baseChange E z₂) := congrArg eF hz
  rw [hsq, hsq] at h'
  exact Prod.ext (hf (congrArg Prod.fst h')) (hmapQ_inj (congrArg Prod.snd h'))

/-- Base change of an `s`-regular `H`-module `N` to `E = TrivSqZeroExt H (H ⧸ Ideal.span {s})`
preserves `HasFlatDimensionLE n`. -/
private theorem hasFlatDimensionLE_baseChange_of_isSMulRegular (hs : s ∈ nonZeroDivisors H) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    ∀ (n : ℕ) (N : Type (max u v)) [AddCommGroup N] [Module H N],
      IsSMulRegular N s → Module.HasFlatDimensionLE H N n →
      Module.HasFlatDimensionLE E (E ⊗[H] N) n := by
  intro E n
  induction n with
  | zero =>
    intro N _ _ _ hN0
    rw [Module.hasFlatDimensionLE_zero_iff] at hN0 ⊢
    infer_instance
  | succ n ih =>
    intro N _ _ hNreg hNsucc
    let F : Type (max u v) := N →₀ H
    let p : F →ₗ[H] N := Finsupp.linearCombination H _root_.id
    have hp : Function.Surjective p :=
      Finsupp.linearCombination_surjective H Function.surjective_id
    have hFflat : Module.Flat H F := Module.Flat.of_projective
    have hK_n : Module.HasFlatDimensionLE H (LinearMap.ker p) n :=
      (Module.hasFlatDimensionLE_succ_iff_ker p hp n).mp hNsucc
    have hKreg : IsSMulRegular (LinearMap.ker p) s :=
      (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := F) hs).submodule (LinearMap.ker p)
    have hEK_n : Module.HasFlatDimensionLE E (E ⊗[H] LinearMap.ker p) n :=
      ih (LinearMap.ker p) hKreg hK_n
    have hinj : Function.Injective ((LinearMap.ker p).subtype.baseChange E) :=
      baseChange_injective_idealization_of_isSMulRegular (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map p) hNreg
    have hex : Function.Exact ((LinearMap.ker p).subtype.baseChange E) (p.baseChange E) := by
      have hexL : Function.Exact (LinearMap.lTensor E (LinearMap.ker p).subtype)
          (LinearMap.lTensor E p) :=
        lTensor_exact E (f := (LinearMap.ker p).subtype) (g := p)
          (LinearMap.exact_subtype_ker_map p) hp
      intro y
      simpa only [LinearMap.baseChange_eq_lTensor] using hexL y
    have hsurj : Function.Surjective (p.baseChange E) := LinearMap.lTensor_surjective E hp
    have hEF_flat : Module.Flat E (E ⊗[H] F) := inferInstance
    let eKerMap : E ⊗[H] LinearMap.ker p →ₗ[E] LinearMap.ker (p.baseChange E) :=
      { toFun := fun x ↦ ⟨(LinearMap.ker p).subtype.baseChange E x,
          hex.apply_apply_eq_zero x⟩
        map_add' := fun a b ↦ Subtype.ext (map_add ((LinearMap.ker p).subtype.baseChange E) a b)
        map_smul' := fun r x ↦
          Subtype.ext (map_smul ((LinearMap.ker p).subtype.baseChange E) r x) }
    let eKer : E ⊗[H] LinearMap.ker p ≃ₗ[E] LinearMap.ker (p.baseChange E) :=
      LinearEquiv.ofBijective eKerMap
        ⟨fun a b h ↦ hinj (congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (hex y).mp hy; ⟨x, Subtype.ext hx⟩⟩
    exact (Module.hasFlatDimensionLE_succ_iff_ker (p.baseChange E) hsurj n).mpr
      ((Module.hasFlatDimensionLE_congr eKer n).mp hEK_n)

/-- Base change of an `s`-regular `H`-module `N` to `E = TrivSqZeroExt H (H ⧸ Ideal.span {s})`
preserves `HasProjectiveDimensionLE n`. -/
private theorem hasProjectiveDimensionLE_baseChange_of_isSMulRegular [Small.{v} H]
    (hs : s ∈ nonZeroDivisors H) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    ∀ (n : ℕ) (N : Type v) [AddCommGroup N] [Module H N],
      IsSMulRegular N s → HasProjectiveDimensionLE (ModuleCat.of H N) n →
      HasProjectiveDimensionLE (ModuleCat.of E (Shrink.{v} (E ⊗[H] N))) n := by
  intro E n
  induction n with
  | zero =>
    intro N _ _ _ hN0
    have : Module.Projective H N :=
      (IsProjective.iff_projective (R := H) N).mpr
        ((projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of H N)).mpr hN0)
    have : Small.{v} (E ⊗[H] N) := inferInstance
    have : Module.Projective E (Shrink.{v} (E ⊗[H] N)) :=
      Module.Projective.of_equiv (Shrink.linearEquiv.{v} E (E ⊗[H] N)).symm
    exact (projective_iff_hasProjectiveDimensionLE_zero
        (ModuleCat.of E (Shrink.{v} (E ⊗[H] N)))).mp
      ((IsProjective.iff_projective (R := E) _).mp inferInstance)
  | succ n ih =>
    intro N _ _ hNreg hNsucc
    let eShH : Shrink.{v} H ≃ₗ[H] H := Shrink.linearEquiv.{v} H H
    let F : Type v := N →₀ Shrink.{v} H
    let p : F →ₗ[H] N :=
      (Finsupp.linearCombination H _root_.id).comp (Finsupp.mapRange.linearEquiv eShH).toLinearMap
    have hp : Function.Surjective p := fun x ↦ by
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective H Function.surjective_id x
      exact ⟨(Finsupp.mapRange.linearEquiv eShH).symm y, by
        change Finsupp.linearCombination H _root_.id
          ((Finsupp.mapRange.linearEquiv eShH) ((Finsupp.mapRange.linearEquiv eShH).symm y)) = x
        rw [LinearEquiv.apply_symm_apply, hy]⟩
    have hFproj : Module.Projective H F :=
      Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv eShH).symm
    have hFflat : Module.Flat H F := Module.Flat.of_projective
    have hK_n : HasProjectiveDimensionLE (ModuleCat.of H (LinearMap.ker p)) n :=
      (p.hasProjectiveDimensionLE_succ_iff_ker hp n).mp hNsucc
    have hKreg : IsSMulRegular (LinearMap.ker p) s :=
      (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := F) hs).submodule (LinearMap.ker p)
    have hEK_n : HasProjectiveDimensionLE
        (ModuleCat.of E (Shrink.{v} (E ⊗[H] LinearMap.ker p))) n := ih (LinearMap.ker p) hKreg hK_n
    have hinj : Function.Injective ((LinearMap.ker p).subtype.baseChange E) :=
      baseChange_injective_idealization_of_isSMulRegular (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map p) hNreg
    have hex : Function.Exact ((LinearMap.ker p).subtype.baseChange E) (p.baseChange E) := by
      have hexL : Function.Exact (LinearMap.lTensor E (LinearMap.ker p).subtype)
          (LinearMap.lTensor E p) :=
        lTensor_exact E (f := (LinearMap.ker p).subtype) (g := p)
          (LinearMap.exact_subtype_ker_map p) hp
      intro y
      simpa only [LinearMap.baseChange_eq_lTensor] using hexL y
    have hsurj : Function.Surjective (p.baseChange E) := LinearMap.lTensor_surjective E hp
    have : Small.{v} (E ⊗[H] F) := inferInstance
    have : Small.{v} (E ⊗[H] N) := inferInstance
    have : Small.{v} (E ⊗[H] LinearMap.ker p) := inferInstance
    let eShEF : Shrink.{v} (E ⊗[H] F) ≃ₗ[E] (E ⊗[H] F) := Shrink.linearEquiv.{v} E (E ⊗[H] F)
    let eShEN : Shrink.{v} (E ⊗[H] N) ≃ₗ[E] (E ⊗[H] N) := Shrink.linearEquiv.{v} E (E ⊗[H] N)
    let eShEK : Shrink.{v} (E ⊗[H] LinearMap.ker p) ≃ₗ[E] (E ⊗[H] LinearMap.ker p) :=
      Shrink.linearEquiv.{v} E (E ⊗[H] LinearMap.ker p)
    let pE : Shrink.{v} (E ⊗[H] F) →ₗ[E] Shrink.{v} (E ⊗[H] N) :=
      eShEN.symm.toLinearMap ∘ₗ p.baseChange E ∘ₗ eShEF.toLinearMap
    have hpE_surj : Function.Surjective pE :=
      eShEN.symm.surjective.comp (hsurj.comp eShEF.surjective)
    have hEF_proj : Module.Projective E (Shrink.{v} (E ⊗[H] F)) :=
      Module.Projective.of_equiv eShEF.symm
    let iE : Shrink.{v} (E ⊗[H] LinearMap.ker p) →ₗ[E] LinearMap.ker pE :=
      { toFun := fun x ↦ ⟨eShEF.symm ((LinearMap.ker p).subtype.baseChange E (eShEK x)), by
          change eShEN.symm (p.baseChange E (eShEF (eShEF.symm _))) = 0
          rw [eShEF.apply_symm_apply, hex.apply_apply_eq_zero, map_zero]⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun r x ↦ Subtype.ext (by simp) }
    let eKerE : Shrink.{v} (E ⊗[H] LinearMap.ker p) ≃ₗ[E] LinearMap.ker pE :=
      LinearEquiv.ofBijective iE
        ⟨fun a b h ↦ eShEK.injective (hinj (eShEF.symm.injective (congrArg Subtype.val h))),
         fun ⟨y, hy⟩ ↦ by
          have hy' : p.baseChange E (eShEF y) = 0 :=
            eShEN.symm.injective (by simpa [pE] using hy)
          obtain ⟨x, hx⟩ := (hex (eShEF y)).mp hy'
          refine ⟨eShEK.symm x, Subtype.ext ?_⟩
          change eShEF.symm ((LinearMap.ker p).subtype.baseChange E (eShEK (eShEK.symm x))) = y
          rw [eShEK.apply_symm_apply, hx, eShEF.symm_apply_apply]⟩
    exact (pE.hasProjectiveDimensionLE_succ_iff_ker hpE_surj n).mpr
      (ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, v}
        (M := ModuleCat.of E (Shrink.{v} (E ⊗[H] LinearMap.ker p)))
        (N := ModuleCat.of E (LinearMap.ker pE)) eKerE n)

/-- Projection `E ⊗[H] N →ₗ[H] N` sending `e ⊗ₜ n ↦ e.fst • n`. -/
private noncomputable def baseChangeFstProj (s : H) (N : Type v) [AddCommGroup N] [Module H N] :
    TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⊗[H] N →ₗ[H] N :=
  TensorProduct.lift
    { toFun := fun e : TrivSqZeroExt H (H ⧸ Ideal.span {s}) ↦ e.fst • LinearMap.id
      map_add' := fun a b ↦ LinearMap.ext fun n ↦ by
        change (a + b).fst • n = a.fst • n + b.fst • n
        rw [fst_add, add_smul]
      map_smul' := fun r e ↦ LinearMap.ext fun n ↦ by
        change (r • e).fst • n = r • (e.fst • n)
        rw [fst_smul, smul_eq_mul, mul_smul] }

@[simp]
private theorem baseChangeFstProj_tmul (s : H) (N : Type v) [AddCommGroup N] [Module H N]
    (e : TrivSqZeroExt H (H ⧸ Ideal.span {s})) (n : N) :
    baseChangeFstProj s N (e ⊗ₜ[H] n) = e.fst • n :=
  rfl

private theorem baseChangeFstProj_mem_kerIdeal_smul (s : H) (N : Type v) [AddCommGroup N]
    [Module H N] {z : TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⊗[H] N}
    (hz : z ∈ kerIdeal H (H ⧸ Ideal.span {s}) •
      (⊤ : Submodule (TrivSqZeroExt H (H ⧸ Ideal.span {s}))
        (TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⊗[H] N))) :
    baseChangeFstProj s N z = 0 := by
  refine Submodule.smul_induction_on hz (fun e he t _ ↦ ?_)
    (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero])
  induction t using TensorProduct.inductionOn with
  | tmul e' n =>
    change baseChangeFstProj s N ((e * e') ⊗ₜ[H] n) = 0
    rw [baseChangeFstProj_tmul, fst_mul, mem_kerIdeal_iff.mp he, zero_mul, zero_smul]
  | add a b ha hb => rw [smul_add, map_add, ha Submodule.mem_top, hb Submodule.mem_top, add_zero]

private theorem sub_tmul_baseChangeFstProj_mem (s : H) (N : Type v) [AddCommGroup N] [Module H N]
    (t : TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⊗[H] N) :
    t - (1 : TrivSqZeroExt H (H ⧸ Ideal.span {s})) ⊗ₜ[H] (baseChangeFstProj s N t) ∈
      kerIdeal H (H ⧸ Ideal.span {s}) •
        (⊤ : Submodule (TrivSqZeroExt H (H ⧸ Ideal.span {s}))
          (TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⊗[H] N)) := by
  let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
  let J := kerIdeal H (H ⧸ Ideal.span {s})
  induction t using TensorProduct.inductionOn with
  | tmul e n =>
    rw [baseChangeFstProj_tmul]
    have he : e = inl e.fst + inr e.snd := by
      apply TrivSqZeroExt.ext
      · rw [fst_add, fst_inl, fst_inr, add_zero]
      · rw [snd_add, snd_inl, snd_inr, zero_add]
    have hinl : (inl e.fst : E) ⊗ₜ[H] n = (1 : E) ⊗ₜ[H] (e.fst • n) := by
      have hinl_eq : (inl e.fst : E) = e.fst • (1 : E) := by
        apply TrivSqZeroExt.ext
        · rw [fst_inl, fst_smul, fst_one, smul_eq_mul, mul_one]
        · rw [snd_inl, snd_smul, snd_one, smul_zero]
      rw [hinl_eq]
      exact TensorProduct.smul_tmul e.fst (1 : E) n
    have h1 : e ⊗ₜ[H] n - (1 : E) ⊗ₜ[H] (e.fst • n) =
        (inr e.snd : E) • ((1 : E) ⊗ₜ[H] n) := by
      calc e ⊗ₜ[H] n - (1 : E) ⊗ₜ[H] (e.fst • n)
          = (inl e.fst + inr e.snd) ⊗ₜ[H] n - (1 : E) ⊗ₜ[H] (e.fst • n) := by rw [← he]
        _ = inl e.fst ⊗ₜ[H] n + inr e.snd ⊗ₜ[H] n - (1 : E) ⊗ₜ[H] (e.fst • n) := by rw [add_tmul]
        _ = inr e.snd ⊗ₜ[H] n := by rw [hinl, add_sub_cancel_left]
        _ = (inr e.snd * (1 : E)) ⊗ₜ[H] n := by rw [mul_one]
        _ = (inr e.snd : E) • ((1 : E) ⊗ₜ[H] n) := rfl
    rw [h1]
    exact Submodule.smul_mem_smul (inr_mem_kerIdeal _) Submodule.mem_top
  | add a b ha hb =>
    rw [map_add, tmul_add]
    have hrearr : (a + b) - ((1 : E) ⊗ₜ[H] baseChangeFstProj s N a +
          (1 : E) ⊗ₜ[H] baseChangeFstProj s N b) =
        (a - (1 : E) ⊗ₜ[H] baseChangeFstProj s N a) +
          (b - (1 : E) ⊗ₜ[H] baseChangeFstProj s N b) := by abel
    rw [hrearr]
    exact Submodule.add_mem _ ha hb

/-- Canonical additive equivalence `((E ⊗[H] N) ⧸ J • ⊤) ≃+ N`, semilinear along
`eQ : E ⧸ J ≃+* H`. Working over `E ⧸ J` on the left avoids any `Module H` overrides on
`E ⊗[H] N`. -/
private noncomputable def quotientKerIdealBaseChangeAddEquiv (s : H) (N : Type v) [AddCommGroup N]
    [Module H N] :
    ((TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⊗[H] N) ⧸
      kerIdeal H (H ⧸ Ideal.span {s}) •
        (⊤ : Submodule (TrivSqZeroExt H (H ⧸ Ideal.span {s}))
          (TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⊗[H] N))) ≃+ N where
  toFun := QuotientAddGroup.lift
    (kerIdeal H (H ⧸ Ideal.span {s}) •
      (⊤ : Submodule (TrivSqZeroExt H (H ⧸ Ideal.span {s}))
        (TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⊗[H] N))).toAddSubgroup
    (baseChangeFstProj s N).toAddMonoidHom fun _ hz ↦ baseChangeFstProj_mem_kerIdeal_smul s N hz
  invFun n := Submodule.Quotient.mk ((1 : TrivSqZeroExt H (H ⧸ Ideal.span {s})) ⊗ₜ[H] n)
  left_inv x := by
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ x
    change Submodule.Quotient.mk
      ((1 : TrivSqZeroExt H (H ⧸ Ideal.span {s})) ⊗ₜ[H] (baseChangeFstProj s N t)) =
        Submodule.Quotient.mk t
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← Submodule.Quotient.mk_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (sub_tmul_baseChangeFstProj_mem s N t)
  right_inv n := by
    change baseChangeFstProj s N ((1 : TrivSqZeroExt H (H ⧸ Ideal.span {s})) ⊗ₜ[H] n) = n
    rw [baseChangeFstProj_tmul, fst_one, one_smul]
  map_add' := map_add _

@[simp]
private theorem quotientKerIdealBaseChangeAddEquiv_mk (s : H) (N : Type v) [AddCommGroup N]
    [Module H N] (t : TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⊗[H] N) :
    quotientKerIdealBaseChangeAddEquiv s N (Submodule.Quotient.mk t) = baseChangeFstProj s N t :=
  rfl

private theorem quotientKerIdealBaseChangeAddEquiv_smul (s : H) (N : Type v) [AddCommGroup N]
    [Module H N]
    (r : TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⧸ kerIdeal H (H ⧸ Ideal.span {s}))
    (x : (TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⊗[H] N) ⧸
      kerIdeal H (H ⧸ Ideal.span {s}) •
        (⊤ : Submodule (TrivSqZeroExt H (H ⧸ Ideal.span {s}))
          (TrivSqZeroExt H (H ⧸ Ideal.span {s}) ⊗[H] N))) :
    quotientKerIdealBaseChangeAddEquiv s N (r • x) =
      quotientKerIdealRingEquiv H (H ⧸ Ideal.span {s}) r •
        quotientKerIdealBaseChangeAddEquiv s N x := by
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ x
  change quotientKerIdealBaseChangeAddEquiv s N (Submodule.Quotient.mk (e • t)) =
    e.fst • quotientKerIdealBaseChangeAddEquiv s N (Submodule.Quotient.mk t)
  rw [quotientKerIdealBaseChangeAddEquiv_mk, quotientKerIdealBaseChangeAddEquiv_mk]
  induction t using TensorProduct.inductionOn with
  | tmul e' n =>
    change baseChangeFstProj s N ((e * e') ⊗ₜ[H] n) = e.fst • baseChangeFstProj s N (e' ⊗ₜ[H] n)
    rw [baseChangeFstProj_tmul, baseChangeFstProj_tmul, fst_mul, mul_smul]
  | add a b ha hb =>
    rw [smul_add, map_add, map_add, smul_add, ha, hb]

/-- **Flat dimension preservation under idealization base change**: if `s ∈ nonZeroDivisors H`
is regular on an `H`-module `N : Type v` (with `[Small.{v} H]`) of finite flat dimension, then
`Module.flatDimension E (E ⊗[H] N) = Module.flatDimension H N`. -/
theorem flatDimension_baseChange_of_isSMulRegular [Small.{v} H] (hs : s ∈ nonZeroDivisors H)
    {N : Type v} [AddCommGroup N] [Module H N] (hNreg : IsSMulRegular N s)
    (hN : Module.flatDimension H N ≠ ⊤) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    Module.flatDimension E (E ⊗[H] N) = Module.flatDimension H N := by
  intro E
  let J := kerIdeal H (H ⧸ Ideal.span {s})
  have : Small.{v} (E ⧸ J) := small_of_surjective Ideal.Quotient.mk_surjective
  have : Small.{max u v} E :=
    small_of_injective (f := ULift.up.{u} ∘ equivShrink.{v} E)
      (ULift.up_injective.comp (equivShrink.{v} E).injective)
  have : Small.{v} (E ⊗[H] N) := inferInstance
  let M : Type v := Shrink.{v} (E ⊗[H] N)
  let eSh : M ≃ₗ[E] (E ⊗[H] N) := Shrink.linearEquiv.{v} E (E ⊗[H] N)
  have hEN_eq_M : Module.flatDimension E (E ⊗[H] N) = Module.flatDimension E M :=
    (Module.flatDimension_eq_of_linearEquiv eSh).symm
  have hM_ne_top : Module.flatDimension E M ≠ ⊤ := by
    let Nu : Type (max u v) := ULift.{u} N
    have hNu_reg : IsSMulRegular Nu s := fun a b hab ↦
      ULift.ext (hNreg (congrArg ULift.down hab))
    have hNu_fd : Module.flatDimension H Nu = Module.flatDimension H N :=
      Module.flatDimension_ulift (R := H) N
    let eENu : E ⊗[H] Nu ≃ₗ[E] E ⊗[H] N :=
      LinearEquiv.ofLinearMap
        ((ULift.moduleEquiv (R := H) (M := N)).toLinearMap.baseChange E)
        ((ULift.moduleEquiv (R := H) (M := N)).symm.toLinearMap.baseChange E)
        (by rw [← LinearMap.baseChange_comp]; simp)
        (by rw [← LinearMap.baseChange_comp]; simp)
    obtain ⟨m, hm⟩ := Module.flatDimension_ne_top_iff.mp (hNu_fd.symm ▸ hN)
    have hENu_ne : Module.flatDimension E (E ⊗[H] Nu) ≠ ⊤ :=
      Module.flatDimension_ne_top_iff.mpr
        ⟨m, hasFlatDimensionLE_baseChange_of_isSMulRegular hs m Nu hNu_reg hm⟩
    rwa [Module.flatDimension_eq_of_linearEquiv eENu, hEN_eq_M] at hENu_ne
  rw [hEN_eq_M, flatDimension_eq_quotient_kerIdeal_mod hs hM_ne_top]
  let eQuSh := mapQSMulTopLinearEquiv J eSh
  let eQ : (E ⧸ J) ≃+* H := quotientKerIdealRingEquiv H (H ⧸ Ideal.span {s})
  exact Module.flatDimension_eq_of_ringEquiv eQ
    (eQuSh.toAddEquiv.trans (quotientKerIdealBaseChangeAddEquiv s N)) fun r x ↦ by
      change quotientKerIdealBaseChangeAddEquiv s N (eQuSh (r • x)) =
        eQ r • quotientKerIdealBaseChangeAddEquiv s N (eQuSh x)
      rw [map_smul, quotientKerIdealBaseChangeAddEquiv_smul]

/-- **Projective dimension preservation under idealization base change**: if
`s ∈ nonZeroDivisors H` is regular on an `H`-module `N : Type v` (with `[Small.{v} H]`) of finite
projective dimension, then `projectiveDimension (ModuleCat.of E (Shrink.{v} (E ⊗[H] N))) =
projectiveDimension (ModuleCat.of H N)`. -/
theorem projectiveDimension_baseChange_of_isSMulRegular [Small.{v} H] (hs : s ∈ nonZeroDivisors H)
    {N : Type v} [AddCommGroup N] [Module H N] (hNreg : IsSMulRegular N s)
    (hN : projectiveDimension (ModuleCat.of H N) ≠ ⊤) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    projectiveDimension (ModuleCat.of E (Shrink.{v} (E ⊗[H] N))) =
      projectiveDimension (ModuleCat.of H N) := by
  intro E
  let J := kerIdeal H (H ⧸ Ideal.span {s})
  have : Small.{v} (E ⧸ J) := small_of_surjective Ideal.Quotient.mk_surjective
  have : Small.{v} (E ⊗[H] N) := inferInstance
  let M : Type v := Shrink.{v} (E ⊗[H] N)
  have hM_ne_top : projectiveDimension (ModuleCat.of E M) ≠ ⊤ := by
    obtain ⟨m, hm⟩ := (CategoryTheory.projectiveDimension_ne_top_iff _).mp hN
    exact (CategoryTheory.projectiveDimension_ne_top_iff _).mpr
      ⟨m, hasProjectiveDimensionLE_baseChange_of_isSMulRegular hs m N hNreg hm⟩
  rw [projectiveDimension_eq_quotient_kerIdeal_mod hs hM_ne_top]
  let eQuSh := mapQSMulTopLinearEquiv J (Shrink.linearEquiv.{v} E (E ⊗[H] N))
  let eQ : (E ⧸ J) ≃+* H := quotientKerIdealRingEquiv H (H ⧸ Ideal.span {s})
  have := RingHomInvPair.of_ringEquiv eQ
  have := RingHomInvPair.symm (eQ : (E ⧸ J) →+* H) (eQ.symm : H →+* (E ⧸ J))
  let eAdd := eQuSh.toAddEquiv.trans (quotientKerIdealBaseChangeAddEquiv s N)
  let eSemi : (M ⧸ J • (⊤ : Submodule E M)) ≃ₛₗ[RingHomClass.toRingHom eQ] N :=
    { toFun := eAdd
      invFun := eAdd.symm
      left_inv := eAdd.left_inv
      right_inv := eAdd.right_inv
      map_add' := eAdd.map_add
      map_smul' := fun r x ↦ by
        change quotientKerIdealBaseChangeAddEquiv s N (eQuSh (r • x)) =
          eQ r • quotientKerIdealBaseChangeAddEquiv s N (eQuSh x)
        rw [map_smul, quotientKerIdealBaseChangeAddEquiv_smul] }
  exact ModuleCat.projectiveDimension_eq_of_semiLinearEquiv.{v, v} eQ eSemi

end IdealizationConverse

/-! ### Supremum formulas and localization/quotient bounds -/

section IdealizationFormulas

variable {H : Type u} [CommRing H] {s : H}

/-- **Finitistic flat dimension of idealization**: for `s ∈ nonZeroDivisors H` and
`E = TrivSqZeroExt H (H ⧸ Ideal.span {s})`,
`FFD(E) = ⨆ (N : ModuleCat.{v} H) (_ : IsSMulRegular N s) (_ : fd_H N ≠ ⊤), fd_H N`. -/
theorem finitisticFlatDimension_eq_iSup_isSMulRegular [Small.{v} H] (hs : s ∈ nonZeroDivisors H) :
    Ring.finitisticFlatDimension.{v} (TrivSqZeroExt H (H ⧸ Ideal.span {s})) =
      ⨆ (N : ModuleCat.{v} H) (_ : IsSMulRegular N s) (_ : Module.flatDimension H N ≠ ⊤),
        Module.flatDimension H N := by
  let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
  let J := kerIdeal H (H ⧸ Ideal.span {s})
  refine le_antisymm ?_ ?_
  · rw [Ring.finitisticFlatDimension_le_iff]
    intro M hM
    let : Module H M := Module.compHom M (algebraMap H E)
    have : IsScalarTower H E M :=
      ⟨fun r e m ↦ by
        change (r • e) • m = (algebraMap H E r) • (e • m)
        rw [← mul_smul, ← Algebra.smul_def]⟩
    have hreg : IsSMulRegular (M ⧸ J • (⊤ : Submodule E M)) s :=
      isSMulRegular_quotient_kerIdeal_of_flatDimension_ne_top hs hM
    have heq : Module.flatDimension E M =
        Module.flatDimension H (M ⧸ J • (⊤ : Submodule E M)) :=
      flatDimension_eq_quotient_kerIdeal hs hM
    rw [heq] at hM ⊢
    exact le_iSup₂_of_le (ModuleCat.of H (M ⧸ J • (⊤ : Submodule E M))) hreg
      (le_iSup_of_le hM le_rfl)
  · refine iSup₂_le fun N hNreg ↦ iSup_le fun hNfd ↦ ?_
    have : Small.{v} (E ⊗[H] N) := inferInstance
    let M : ModuleCat.{v} E := ModuleCat.of E (Shrink.{v} (E ⊗[H] N))
    have heq : Module.flatDimension E M = Module.flatDimension H N :=
      (Module.flatDimension_eq_of_linearEquiv (Shrink.linearEquiv.{v} E (E ⊗[H] N))).trans
        (flatDimension_baseChange_of_isSMulRegular hs hNreg hNfd)
    rw [← heq] at hNfd ⊢
    exact Ring.flatDimension_le_finitisticFlatDimension M hNfd

/-- **Finitistic projective dimension of idealization**: for `s ∈ nonZeroDivisors H` and
`E = TrivSqZeroExt H (H ⧸ Ideal.span {s})`,
`FPD(E) = ⨆ (N : ModuleCat.{v} H) (_ : IsSMulRegular N s) (_ : pd_H N ≠ ⊤), pd_H N`. -/
theorem finitisticProjectiveDimension_eq_iSup_isSMulRegular [Small.{v} H]
    (hs : s ∈ nonZeroDivisors H) :
    Ring.finitisticProjectiveDimension.{v} (TrivSqZeroExt H (H ⧸ Ideal.span {s})) =
      ⨆ (N : ModuleCat.{v} H) (_ : IsSMulRegular N s) (_ : projectiveDimension N ≠ ⊤),
        projectiveDimension N := by
  let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
  let J := kerIdeal H (H ⧸ Ideal.span {s})
  refine le_antisymm ?_ ?_
  · rw [Ring.finitisticProjectiveDimension_le_iff]
    intro M hM
    let : Module H M := Module.compHom M (algebraMap H E)
    have : IsScalarTower H E M :=
      ⟨fun r e m ↦ by
        change (r • e) • m = (algebraMap H E r) • (e • m)
        rw [← mul_smul, ← Algebra.smul_def]⟩
    have hMfd : Module.flatDimension E M ≠ ⊤ := fun htop ↦
      hM (top_unique (htop ▸ Module.flatDimension_le_projectiveDimension M))
    have hreg : IsSMulRegular (M ⧸ J • (⊤ : Submodule E M)) s :=
      isSMulRegular_quotient_kerIdeal_of_flatDimension_ne_top hs hMfd
    have heq : projectiveDimension M =
        projectiveDimension (ModuleCat.of H (M ⧸ J • (⊤ : Submodule E M))) :=
      projectiveDimension_eq_quotient_kerIdeal hs hM
    rw [heq] at hM ⊢
    exact le_iSup₂_of_le (ModuleCat.of H (M ⧸ J • (⊤ : Submodule E M))) hreg
      (le_iSup_of_le hM le_rfl)
  · refine iSup₂_le fun N hNreg ↦ iSup_le fun hNpd ↦ ?_
    have : Small.{v} (E ⊗[H] N) := inferInstance
    let M : ModuleCat.{v} E := ModuleCat.of E (Shrink.{v} (E ⊗[H] N))
    have heq : projectiveDimension M = projectiveDimension N :=
      projectiveDimension_baseChange_of_isSMulRegular hs hNreg hNpd
    rw [← heq] at hNpd ⊢
    exact Ring.projectiveDimension_le_finitisticProjectiveDimension M hNpd

/-- **Localization lower bound on finitistic flat dimension of idealization**: for
`s ∈ nonZeroDivisors H`,
`FFD(Localization.Away s) ≤ FFD(TrivSqZeroExt H (H ⧸ Ideal.span {s}))`. -/
theorem finitisticFlatDimension_localizationAway_le [Small.{v} H] (hs : s ∈ nonZeroDivisors H) :
    Ring.finitisticFlatDimension.{v} (Localization.Away s) ≤
      Ring.finitisticFlatDimension.{v} (TrivSqZeroExt H (H ⧸ Ideal.span {s})) := by
  let S : Submonoid H := Submonoid.powers s
  let U := Localization.Away s
  rw [finitisticFlatDimension_eq_iSup_isSMulRegular hs, Ring.finitisticFlatDimension_le_iff]
  intro M hM
  let : Module H M := Module.compHom M (algebraMap H U)
  have : IsScalarTower H U M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hMreg : IsSMulRegular M s := by
    have hu : IsUnit (algebraMap H U s) := IsLocalization.Away.algebraMap_isUnit s
    obtain ⟨u, hu'⟩ := hu
    intro a b hab
    have h1 : (u : U) • a = (u : U) • b := by
      rw [hu', algebraMap_smul, algebraMap_smul]; exact hab
    have h2 : (u⁻¹ : Uˣ) • ((u : U) • a) = (u⁻¹ : Uˣ) • ((u : U) • b) :=
      congrArg ((u⁻¹ : Uˣ) • ·) h1
    change ((u⁻¹ : Uˣ) : U) • ((u : U) • a) = ((u⁻¹ : Uˣ) : U) • ((u : U) • b) at h2
    rwa [← mul_smul, ← mul_smul, Units.inv_mul, one_smul, one_smul] at h2
  have heq : Module.flatDimension H M = Module.flatDimension U M :=
    Module.flatDimension_restrictScalars_localization S M
  rw [← heq] at hM ⊢
  exact le_iSup₂_of_le (ModuleCat.of H M) hMreg (le_iSup_of_le hM le_rfl)

/-- **Quotient-and-localization upper bound on finitistic flat dimension of idealization**: for
`s ∈ nonZeroDivisors H`,
`FFD(TrivSqZeroExt H (H ⧸ Ideal.span {s})) ≤ FFD(H ⧸ Ideal.span {s}) ⊔ FFD(Localization.Away s)`. -/
theorem finitisticFlatDimension_le_max [Small.{v} H] (hs : s ∈ nonZeroDivisors H) :
    Ring.finitisticFlatDimension.{v} (TrivSqZeroExt H (H ⧸ Ideal.span {s})) ≤
      Ring.finitisticFlatDimension.{v} (H ⧸ Ideal.span {s}) ⊔
        Ring.finitisticFlatDimension.{v} (Localization.Away s) := by
  let I : Ideal H := Ideal.span {s}
  let S : Submonoid H := Submonoid.powers s
  let U := Localization.Away s
  have : Small.{v} (H ⧸ I) := small_of_surjective Ideal.Quotient.mk_surjective
  have : Small.{v} U := small_of_surjective Localization.mkHom_surjective
  rw [finitisticFlatDimension_eq_iSup_isSMulRegular hs]
  cases hRHS : Ring.finitisticFlatDimension.{v} (H ⧸ I) ⊔ Ring.finitisticFlatDimension.{v} U with
  | bot =>
    have hQbot : Ring.finitisticFlatDimension.{v} (H ⧸ I) = ⊥ := (sup_eq_bot_iff.mp hRHS).1
    have hUbot : Ring.finitisticFlatDimension.{v} U = ⊥ := (sup_eq_bot_iff.mp hRHS).2
    have hsubQ : Subsingleton (H ⧸ I) :=
      (Ring.finitisticFlatDimension_eq_bot_iff_subsingleton (H ⧸ I)).mp hQbot
    have hsubU : Subsingleton U :=
      (Ring.finitisticFlatDimension_eq_bot_iff_subsingleton U).mp hUbot
    have h10 : (1 : U) = 0 := Subsingleton.elim 1 0
    have hunit : IsUnit s :=
      Ideal.span_singleton_eq_top.mp (Ideal.Quotient.subsingleton_iff.mp hsubQ)
    have hsubH : Subsingleton H := by
      have h0 : algebraMap H U 1 = algebraMap H U 0 := by simpa using h10
      obtain ⟨⟨t, ht⟩, hts⟩ := (IsLocalization.eq_iff_exists S U).mp h0
      obtain ⟨k, rfl⟩ := ht
      have hs0 : s ^ k = 0 := by simpa using hts
      have hku : IsUnit (s ^ k) := hunit.pow k
      rw [hs0] at hku
      obtain ⟨v, hv⟩ := hku
      have hv0 : (0 : H) = 1 := by
        calc (0 : H) = 0 * (v⁻¹ : Hˣ) := by simp
          _ = (v : H) * (v⁻¹ : Hˣ) := by rw [hv]
          _ = 1 := Units.mul_inv v
      exact subsingleton_of_zero_eq_one hv0
    refine iSup₂_le fun N _ ↦ iSup_le fun _ ↦ ?_
    have : Subsingleton N := Module.subsingleton H N
    rw [(Module.flatDimension_eq_bot_iff (R := H) (M := N)).mpr inferInstance]
  | coe y =>
    cases y with
    | top => simp
    | coe h =>
      have hcastH : ((h : ℕ∞) : WithBot ℕ∞) = (h : WithBot ℕ∞) := rfl
      have hQle : Ring.finitisticFlatDimension.{v} (H ⧸ I) ≤ (h : WithBot ℕ∞) :=
        le_sup_left.trans (hcastH ▸ hRHS.le)
      have hLocle : Ring.finitisticFlatDimension.{v} U ≤ (h : WithBot ℕ∞) :=
        le_sup_right.trans (hcastH ▸ hRHS.le)
      rw [hcastH]
      refine iSup₂_le fun N hNreg ↦ iSup_le fun hNfd ↦ ?_
      rw [Module.flatDimension_le_iff]
      obtain ⟨m, hm⟩ := Module.flatDimension_ne_top_iff.mp hNfd
      have hNQ_h : Module.HasFlatDimensionLE (H ⧸ I) (N ⧸ I • (⊤ : Submodule H N)) h :=
        (Ring.finitisticFlatDimension_le_natCast_iff (H ⧸ I) h).mp hQle
          (ModuleCat.of (H ⧸ I) (N ⧸ I • (⊤ : Submodule H N))) m
          (Module.hasFlatDimensionLE_quotient_smul_top hs m N hNreg hm)
      have hNloc_h : Module.HasFlatDimensionLE U (LocalizedModule S N) h := by
        have hMloc_m : Module.HasFlatDimensionLE U (LocalizedModule S N) m := hm.localizedModule S
        have : Small.{v} (LocalizedModule S N) :=
          small_of_surjective (IsLocalizedModule.mk'_surjective S (LocalizedModule.mkLinearMap S N))
        let Ns : ModuleCat.{v} U := ModuleCat.of U (Shrink.{v} (LocalizedModule S N))
        have hNs_m : Module.HasFlatDimensionLE U Ns m :=
          (Module.hasFlatDimensionLE_of_linearEquiv
            (Shrink.linearEquiv.{v} U (LocalizedModule S N)).symm m).mp hMloc_m
        have hNs_h : Module.HasFlatDimensionLE U Ns h :=
          (Ring.finitisticFlatDimension_le_natCast_iff U h).mp hLocle Ns m hNs_m
        exact (Module.hasFlatDimensionLE_of_linearEquiv
          (Shrink.linearEquiv.{v} U (LocalizedModule S N)) h).mp hNs_h
      suffices hGlue : ∀ (k : ℕ) (Z : Type v) [AddCommGroup Z] [Module H Z],
          IsSMulRegular Z s →
          Module.HasFlatDimensionLE (H ⧸ I) (Z ⧸ I • (⊤ : Submodule H Z)) k →
          Module.HasFlatDimensionLE U (LocalizedModule S Z) k →
          Module.HasFlatDimensionLE H Z k from hGlue h N hNreg hNQ_h hNloc_h
      intro k
      induction k with
      | zero =>
        intro Z _ _ hZreg hZQ0 hZloc0
        rw [Module.hasFlatDimensionLE_zero_iff] at hZQ0 hZloc0 ⊢
        exact (Module.flat_iff_flat_quotient_and_flat_localizedModule_away hs hZreg).mpr
          ⟨hZQ0, hZloc0⟩
      | succ k ihk =>
        intro Z _ _ hZreg hZQ_succ hZloc_succ
        let eShH : Shrink.{v} H ≃ₗ[H] H := Shrink.linearEquiv.{v} H H
        let FZ : Type v := Z →₀ Shrink.{v} H
        let pZ : FZ →ₗ[H] Z :=
          (Finsupp.linearCombination H _root_.id).comp
            (Finsupp.mapRange.linearEquiv eShH).toLinearMap
        have hpZ : Function.Surjective pZ := fun x ↦ by
          obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective H Function.surjective_id x
          exact ⟨(Finsupp.mapRange.linearEquiv eShH).symm y, by
            change Finsupp.linearCombination H _root_.id
              ((Finsupp.mapRange.linearEquiv eShH)
                ((Finsupp.mapRange.linearEquiv eShH).symm y)) = x
            rw [LinearEquiv.apply_symm_apply, hy]⟩
        have hFZproj : Module.Projective H FZ :=
          Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv eShH).symm
        have hFZflat : Module.Flat H FZ := Module.Flat.of_projective
        have hKZreg : IsSMulRegular (LinearMap.ker pZ) s :=
          (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := FZ) hs).submodule (LinearMap.ker pZ)
        refine (Module.hasFlatDimensionLE_succ_iff_ker pZ hpZ k).mpr
          (ihk (LinearMap.ker pZ) hKZreg ?_ ?_)
        · have hinjQ := Ideal.mapQSMulTop_span_singleton_injective
            (LinearMap.exact_subtype_ker_map pZ) (Submodule.injective_subtype _) hZreg
          have hFZQ : Module.Flat (H ⧸ I) (FZ ⧸ I • (⊤ : Submodule H FZ)) :=
            Module.Flat.quotient_smul_top I
          have hkerBar_k : Module.HasFlatDimensionLE (H ⧸ I) (LinearMap.ker (I.mapQSMulTop pZ)) k :=
            (Module.hasFlatDimensionLE_succ_iff_ker (I.mapQSMulTop pZ)
              (I.mapQSMulTop_surjective hpZ) k).mp hZQ_succ
          exact (Module.hasFlatDimensionLE_congr (kerMapQSMulTopEquiv I pZ hpZ hinjQ) k).mpr
            hkerBar_k
        · have hpZLoc : Function.Surjective (LocalizedModule.map S pZ) :=
            LocalizedModule.map_surjective S pZ hpZ
          have hFZLoc : Module.Flat U (LocalizedModule S FZ) := Module.Flat.localizedModule S
          have hkerLoc_k :
              Module.HasFlatDimensionLE U (LinearMap.ker (LocalizedModule.map S pZ)) k :=
            (Module.hasFlatDimensionLE_succ_iff_ker
              (LocalizedModule.map S pZ) hpZLoc k).mp hZloc_succ
          have hLocEx : Function.Exact (LocalizedModule.map S (LinearMap.ker pZ).subtype)
              (LocalizedModule.map S pZ) :=
            LocalizedModule.map_exact S (LinearMap.ker pZ).subtype pZ
              (LinearMap.exact_subtype_ker_map pZ)
          let eKLocMap : LocalizedModule S (LinearMap.ker pZ) →ₗ[U]
              LinearMap.ker (LocalizedModule.map S pZ) :=
            { toFun := fun x ↦ ⟨LocalizedModule.map S (LinearMap.ker pZ).subtype x,
                hLocEx.apply_apply_eq_zero x⟩
              map_add' := fun a b ↦
                Subtype.ext (map_add (LocalizedModule.map S (LinearMap.ker pZ).subtype) a b)
              map_smul' := fun r x ↦
                Subtype.ext (map_smul (LocalizedModule.map S (LinearMap.ker pZ).subtype) r x) }
          let eKLoc : LocalizedModule S (LinearMap.ker pZ) ≃ₗ[U]
              LinearMap.ker (LocalizedModule.map S pZ) :=
            LinearEquiv.ofBijective eKLocMap
              ⟨fun a b h ↦ LocalizedModule.map_injective S (LinearMap.ker pZ).subtype
                  (Submodule.injective_subtype _) (congrArg Subtype.val h),
               fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (hLocEx y).mp hy; ⟨x, Subtype.ext hx⟩⟩
          exact (Module.hasFlatDimensionLE_congr eKLoc k).mpr hkerLoc_k

/-- **Upper bound on finitistic projective dimension of idealization**: for `s ∈ nonZeroDivisors H`,
`FPD(TrivSqZeroExt H (H ⧸ Ideal.span {s})) ≤ FPD(H)`. -/
theorem finitisticProjectiveDimension_le [Small.{v} H] (hs : s ∈ nonZeroDivisors H) :
    Ring.finitisticProjectiveDimension.{v} (TrivSqZeroExt H (H ⧸ Ideal.span {s})) ≤
      Ring.finitisticProjectiveDimension.{v} H := by
  rw [finitisticProjectiveDimension_eq_iSup_isSMulRegular hs]
  exact iSup₂_le fun N _ ↦ iSup_le fun hNpd ↦
    Ring.projectiveDimension_le_finitisticProjectiveDimension N hNpd

end IdealizationFormulas

end TrivSqZeroExt

/-! ### Formal power series over cyclic idealizations -/

namespace PowerSeries

section TrivSqZeroExtQuotientSpan

variable (R : Type*) [CommRing R]

/-- Canonical ring isomorphism
`(TrivSqZeroExt R (R ⧸ Ideal.span {c}))⟦X⟧ ≃+* TrivSqZeroExt R⟦X⟧ (R⟦X⟧ ⧸ Ideal.span {C c})`. -/
noncomputable def trivSqZeroExtQuotientSpanRingEquiv (c : R) :
    (TrivSqZeroExt R (R ⧸ Ideal.span {c}))⟦X⟧ ≃+*
      TrivSqZeroExt R⟦X⟧ (R⟦X⟧ ⧸ Ideal.span {PowerSeries.C c}) := by
  let quotSeriesToSeriesQuot :
      (R⟦X⟧ ⧸ Ideal.span {PowerSeries.C c}) →+* (R ⧸ Ideal.span {c})⟦X⟧ :=
    Ideal.Quotient.lift (Ideal.span {PowerSeries.C c})
      (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {c}))) fun g hg ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
        ext n
        simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c)]
  have quotSeriesToSeriesQuot_bijective : Function.Bijective quotSeriesToSeriesQuot := by
    refine ⟨fun x y hxy ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      have hcoeff : ∀ n, PowerSeries.coeff n (f - g) ∈ Ideal.span {c} := fun n ↦ by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero]
        have hn := congrArg (PowerSeries.coeff n) hxy
        simpa only [quotSeriesToSeriesQuot, Ideal.Quotient.lift_mk, PowerSeries.coeff_map] using hn
      choose d hd using fun n ↦ Ideal.mem_span_singleton.mp (hcoeff n)
      refine ⟨PowerSeries.mk d, ?_⟩
      ext n
      simp [hd n]
    · choose a ha using fun n ↦ Ideal.Quotient.mk_surjective (PowerSeries.coeff n s)
      refine ⟨Ideal.Quotient.mk (Ideal.span {PowerSeries.C c}) (PowerSeries.mk a), ?_⟩
      ext n
      simp [quotSeriesToSeriesQuot, ha n]
  let eQ : (R⟦X⟧ ⧸ Ideal.span {PowerSeries.C c}) ≃+* (R ⧸ Ideal.span {c})⟦X⟧ :=
    RingEquiv.ofBijective quotSeriesToSeriesQuot quotSeriesToSeriesQuot_bijective
  let fstMap : (TrivSqZeroExt R (R ⧸ Ideal.span {c}))⟦X⟧ →+* R⟦X⟧ :=
    PowerSeries.map (TrivSqZeroExt.fstHom R R (R ⧸ Ideal.span {c})).toRingHom
  let sndMap : (TrivSqZeroExt R (R ⧸ Ideal.span {c}))⟦X⟧ → (R ⧸ Ideal.span {c})⟦X⟧ :=
    fun p ↦ PowerSeries.mk fun n ↦ (PowerSeries.coeff n p).snd
  refine
    { toFun := fun p ↦ TrivSqZeroExt.inl (fstMap p) +
        TrivSqZeroExt.inr (eQ.symm (sndMap p))
      invFun := fun z ↦ PowerSeries.mk fun n ↦
        TrivSqZeroExt.inl (PowerSeries.coeff n z.fst) +
          TrivSqZeroExt.inr (PowerSeries.coeff n (eQ z.snd))
      left_inv := fun p ↦ by
        ext n
        · simp [fstMap]
        · simp [sndMap]
      right_inv := fun z ↦ by
        have hf : fstMap (PowerSeries.mk fun n ↦
            TrivSqZeroExt.inl (PowerSeries.coeff n z.fst) +
              TrivSqZeroExt.inr (PowerSeries.coeff n (eQ z.snd))) = z.fst := by
          ext n; simp [fstMap]
        have hs : sndMap (PowerSeries.mk fun n ↦
            TrivSqZeroExt.inl (PowerSeries.coeff n z.fst) +
              TrivSqZeroExt.inr (PowerSeries.coeff n (eQ z.snd))) =
            eQ z.snd := by
          ext n; simp [sndMap]
        apply TrivSqZeroExt.ext
        · simp [hf]
        · simp [hs]
      map_mul' := fun p q ↦ by
        apply TrivSqZeroExt.ext
        · simp [map_mul]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add,
            TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, op_smul_eq_smul]
          apply eQ.injective
          have hsmul : ∀ (a : R⟦X⟧) (m : R⟦X⟧ ⧸ Ideal.span {PowerSeries.C c}),
              eQ (a • m) =
                PowerSeries.map (Ideal.Quotient.mk (Ideal.span {c})) a * eQ m := fun a m ↦ by
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective m
            change quotSeriesToSeriesQuot (Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ b) = _
            rw [map_mul]
            rfl
          rw [map_add, RingEquiv.apply_symm_apply, hsmul, hsmul, RingEquiv.apply_symm_apply,
            RingEquiv.apply_symm_apply]
          ext n
          simp only [map_add, PowerSeries.coeff_mul, sndMap, fstMap, PowerSeries.coeff_mk,
            PowerSeries.coeff_map, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
            Finset.sum_add_distrib, op_smul_eq_smul]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ij _ ↦ rfl) ?_
          rw [← Finset.Nat.sum_antidiagonal_swap]
          exact Finset.sum_congr rfl fun ij _ ↦ rfl
      map_add' := fun p q ↦ by
        have hs : sndMap (p + q) = sndMap p + sndMap q := by ext n; simp [sndMap]
        apply TrivSqZeroExt.ext
        · simp [map_add]
        · simp [hs, map_add] }

/-- First coordinate of `trivSqZeroExtQuotientSpanRingEquiv`. -/
@[simp]
theorem trivSqZeroExtQuotientSpanRingEquiv_fst (c : R)
    (p : (TrivSqZeroExt R (R ⧸ Ideal.span {c}))⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (trivSqZeroExtQuotientSpanRingEquiv R c p).fst =
      (PowerSeries.coeff n p).fst := by
  simp [trivSqZeroExtQuotientSpanRingEquiv]

/-- First coordinate of `(trivSqZeroExtQuotientSpanRingEquiv R c).symm`. -/
@[simp]
theorem fst_coeff_trivSqZeroExtQuotientSpanRingEquiv_symm (c : R)
    (z : TrivSqZeroExt R⟦X⟧ (R⟦X⟧ ⧸ Ideal.span {PowerSeries.C c})) (n : ℕ) :
    (PowerSeries.coeff n ((trivSqZeroExtQuotientSpanRingEquiv R c).symm z)).fst =
      PowerSeries.coeff n z.fst := by
  simp [trivSqZeroExtQuotientSpanRingEquiv]

end TrivSqZeroExtQuotientSpan

end PowerSeries
