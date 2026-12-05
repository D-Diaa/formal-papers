module

public import PaperLib.RingTheory.FinitisticDimension.Basic
public import PaperLib.RingTheory.Noetherian.FormalTriangular
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import PaperLib.Algebra.Module.ProjectiveCover
import PaperLib.RingTheory.LocalRing.Noncommutative
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Module.ProjectiveCover.Basic
import TauCeti.Algebra.Module.Submodule.Superfluous
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Left and Right Big Finitistic Projective Dimensions of Noncommutative Rings

This module defines `Ring.leftFinitisticProjectiveDimension` and
`Ring.rightFinitisticProjectiveDimension` in `WithBot ℕ∞`, proving under standard Lean axioms:
vanishing on local rings with nilpotent Jacobson radical, the Fossum–Griffith–Reiten bound on
formal `2 × 2` upper-triangular matrix rings, and sharpness over a field.

## Main declarations

* `Ring.leftFinitisticProjectiveDimension`, `Ring.rightFinitisticProjectiveDimension`,
  `RingEquiv.leftFinitisticProjectiveDimension_eq`,
  `RingEquiv.rightFinitisticProjectiveDimension_eq`.
* `Ring.leftFinitisticProjectiveDimension_eq_zero_of_isLocalRing`,
  `Ring.rightFinitisticProjectiveDimension_eq_zero_of_isLocalRing`,
  `Ring.leftFinitisticProjectiveDimension_formalTriangular_le`,
  `Ring.rightFinitisticProjectiveDimension_formalTriangular_le`,
  `Ring.leftFinitisticProjectiveDimension_formalTriangular_field`.
-/

public section

universe u
open CategoryTheory MulOpposite

private def InflMod (T : Type u) {S : Type u} [Semiring T] [Semiring S] (_ : T →+* S)
    (N : Type u) : Type u := N

private instance instAddCommGroupInflMod {T S : Type u} [Semiring T] [Semiring S] (φ : T →+* S)
    {N : Type u} [AddCommGroup N] : AddCommGroup (InflMod T φ N) := ‹AddCommGroup N›

private instance instModuleInflMod {T S : Type u} [Semiring T] [Semiring S] (φ : T →+* S)
    {N : Type u} [AddCommGroup N] [Module S N] : Module T (InflMod T φ N) := Module.compHom N φ

/-! ### 1. Left and right big finitistic projective dimensions -/

namespace Ring
section BasicAPI
variable (R : Type u) [Ring R]

/-- The **left big finitistic projective dimension** of a ring `R : Type u` in `WithBot ℕ∞`. -/
noncomputable def leftFinitisticProjectiveDimension : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{u} R) (_ : projectiveDimension M < ⊤), projectiveDimension M

/-- The **right big finitistic projective dimension** of `R : Type u`, defined on `Rᵐᵒᵖ`. -/
noncomputable def rightFinitisticProjectiveDimension : WithBot ℕ∞ :=
  leftFinitisticProjectiveDimension Rᵐᵒᵖ

/-- Definitional unfolding of `Ring.leftFinitisticProjectiveDimension`. -/
theorem leftFinitisticProjectiveDimension_def : leftFinitisticProjectiveDimension R =
    ⨆ (M : ModuleCat.{u} R) (_ : projectiveDimension M < ⊤), projectiveDimension M := by rfl

/-- Definitional unfolding of `Ring.rightFinitisticProjectiveDimension`. -/
theorem rightFinitisticProjectiveDimension_def :
    rightFinitisticProjectiveDimension R = leftFinitisticProjectiveDimension Rᵐᵒᵖ := by rfl

/-- Order characterization of `leftFinitisticProjectiveDimension R ≤ d`. -/
theorem leftFinitisticProjectiveDimension_le_iff (d : WithBot ℕ∞) :
    leftFinitisticProjectiveDimension R ≤ d ↔
      ∀ M : ModuleCat.{u} R, projectiveDimension M < ⊤ → projectiveDimension M ≤ d := by
  rw [leftFinitisticProjectiveDimension_def]; exact iSup₂_le_iff

/-- Natural-number bound characterization of `leftFinitisticProjectiveDimension R ≤ n`. -/
theorem leftFinitisticProjectiveDimension_le_natCast_iff (n : ℕ) :
    leftFinitisticProjectiveDimension R ≤ n ↔ ∀ (M : ModuleCat.{u} R) (m : ℕ),
      HasProjectiveDimensionLE M m → HasProjectiveDimensionLE M n := by
  simp only [leftFinitisticProjectiveDimension_le_iff, lt_top_iff_ne_top,
    CategoryTheory.projectiveDimension_ne_top_iff, projectiveDimension_le_iff, forall_exists_index]

variable {R} in
/-- Every left `R`-module of finite projective dimension is bounded by the finitistic dimension. -/
theorem le_leftFinitisticProjectiveDimension_of_lt_top {M : ModuleCat.{u} R}
    (hM : projectiveDimension M < ⊤) :
    projectiveDimension M ≤ leftFinitisticProjectiveDimension R :=
  le_iSup₂ (f := fun (N : ModuleCat.{u} R) (_ : projectiveDimension N < ⊤) ↦
    projectiveDimension N) M hM

/-- `leftFinitisticProjectiveDimension R = ⊥` holds if and only if `R` is the zero ring. -/
@[simp] theorem leftFinitisticProjectiveDimension_eq_bot_iff_subsingleton :
    leftFinitisticProjectiveDimension R = ⊥ ↔ Subsingleton R := by
  simp only [leftFinitisticProjectiveDimension_def, iSup_eq_bot, projectiveDimension_eq_bot_iff,
    ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun h ↦ h (ModuleCat.of R R) ?_, fun _ M _ ↦ Module.subsingleton R M⟩
  rw [lt_top_iff_ne_top, CategoryTheory.projectiveDimension_ne_top_iff]
  exact ⟨0, (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance⟩

/-- `rightFinitisticProjectiveDimension R = ⊥` holds if and only if `R` is the zero ring. -/
@[simp] theorem rightFinitisticProjectiveDimension_eq_bot_iff_subsingleton :
    rightFinitisticProjectiveDimension R = ⊥ ↔ Subsingleton R :=
  (leftFinitisticProjectiveDimension_eq_bot_iff_subsingleton Rᵐᵒᵖ).trans
    MulOpposite.opEquiv.symm.subsingleton_congr

/-- Every nontrivial ring satisfies `0 ≤ leftFinitisticProjectiveDimension R`. -/
theorem zero_le_leftFinitisticProjectiveDimension [Nontrivial R] :
    (0 : WithBot ℕ∞) ≤ leftFinitisticProjectiveDimension R := by
  rw [← not_lt, WithBot.lt_zero_iff_eq_bot,
    leftFinitisticProjectiveDimension_eq_bot_iff_subsingleton]; exact not_subsingleton R

/-- Every nontrivial ring satisfies `0 ≤ rightFinitisticProjectiveDimension R`. -/
theorem zero_le_rightFinitisticProjectiveDimension [Nontrivial R] :
    (0 : WithBot ℕ∞) ≤ rightFinitisticProjectiveDimension R :=
  zero_le_leftFinitisticProjectiveDimension Rᵐᵒᵖ

variable {R} in
/-- A module of projective dimension `1` gives `1 ≤ leftFinitisticProjectiveDimension R`. -/
theorem one_le_leftFinitisticProjectiveDimension_of_projectiveDimension_eq_one
    (h : ∃ X : ModuleCat.{u} R, projectiveDimension X = 1) :
    (1 : WithBot ℕ∞) ≤ leftFinitisticProjectiveDimension R := by
  obtain ⟨X, hX⟩ := h; exact hX ▸ le_leftFinitisticProjectiveDimension_of_lt_top
    (hX.trans_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 1)))

/-- `leftFinitisticProjectiveDimension R` is bounded above by `TauCeti.globalDimension.{u} R`. -/
theorem leftFinitisticProjectiveDimension_le_globalDimension :
    leftFinitisticProjectiveDimension R ≤ TauCeti.globalDimension.{u} R :=
  iSup₂_le fun M _ ↦ ModuleCat.projectiveDimension_le_globalDimension M
end BasicAPI

/-- Over a commutative ring `R`, `leftFinitisticProjectiveDimension` agrees with
`finitisticProjectiveDimension.{u} R`. -/
theorem leftFinitisticProjectiveDimension_eq_finitisticProjectiveDimension
    (R : Type u) [CommRing R] :
    leftFinitisticProjectiveDimension R = finitisticProjectiveDimension.{u} R := by
  simp only [leftFinitisticProjectiveDimension_def, finitisticProjectiveDimension_def,
    lt_top_iff_ne_top]
end Ring

namespace RingEquiv
private theorem leftFinitisticProjectiveDimension_le_of_equiv {R S : Type u} [Ring R] [Ring S]
    (e : R ≃+* S) :
    Ring.leftFinitisticProjectiveDimension R ≤ Ring.leftFinitisticProjectiveDimension S := by
  let _ := RingHomInvPair.of_ringEquiv e; let _ := RingHomInvPair.of_ringEquiv e.symm
  rw [Ring.leftFinitisticProjectiveDimension_le_iff]; intro M hM
  let N : ModuleCat.{u} S := ModuleCat.of S (InflMod S e.symm.toRingHom M)
  have heq : projectiveDimension M = projectiveDimension N :=
    ModuleCat.projectiveDimension_eq_of_semiLinearEquiv e
      { __ := AddEquiv.refl M
        map_smul' := fun r m ↦ by change r • m = e.symm (e r) • m; rw [e.symm_apply_apply] }
  exact heq.trans_le (Ring.le_leftFinitisticProjectiveDimension_of_lt_top (heq ▸ hM))

/-- Isomorphic rings have equal left big finitistic projective dimensions. -/
theorem leftFinitisticProjectiveDimension_eq {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.leftFinitisticProjectiveDimension R = Ring.leftFinitisticProjectiveDimension S :=
  le_antisymm (leftFinitisticProjectiveDimension_le_of_equiv e)
    (leftFinitisticProjectiveDimension_le_of_equiv e.symm)

/-- Isomorphic rings have equal right big finitistic projective dimensions. -/
theorem rightFinitisticProjectiveDimension_eq {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.rightFinitisticProjectiveDimension R = Ring.rightFinitisticProjectiveDimension S :=
  e.op.leftFinitisticProjectiveDimension_eq
end RingEquiv

/-! ### 2. Vanishing on local rings with nilpotent Jacobson radical -/

namespace Ring
private theorem projective_of_hasProjectiveDimensionLE_one_of_isLocalRing
    {R : Type u} [Ring R] [IsLocalRing R] (hJ : IsNilpotent (Ring.jacobson R))
    {M : Type u} [AddCommGroup M] [Module R M]
    (hpd1 : HasProjectiveDimensionLE (ModuleCat.of R M) 1) : Module.Projective R M := by
  classical
  let J : Ideal R := Ring.jacobson R
  have _ : IsSemiprimaryRing R := ⟨inferInstance, hJ⟩
  obtain ⟨P, _, _, f, hf⟩ :=
    (Ring.isLeftPerfect_iff.mp (Ring.IsLeftPerfect.of_isSemiprimaryRing (R := R))) M
  have _ : Module.Projective R P := hf.projective
  have hprojK : Module.Projective R (LinearMap.ker f) := (IsProjective.iff_projective _).mpr <|
    projective_iff_hasProjectiveDimensionLT_one.mpr
      ((f.hasProjectiveDimensionLE_succ_iff_ker hf.surjective 0).mp hpd1)
  have hker_le_J : LinearMap.ker f ≤ J • (⊤ : Submodule R P) := by
    have _ := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top R P
    refine hf.ker_le_jacobson.trans fun x hx ↦ ?_
    have hmap := Module.map_jacobson_le (J • (⊤ : Submodule R P)).mkQ
    rw [IsSemisimpleModule.jacobson_eq_bot R (P ⧸ J • (⊤ : Submodule R P)), le_bot_iff] at hmap
    exact (Submodule.Quotient.mk_eq_zero _).mp
      ((Submodule.mem_bot _).mp (hmap ▸ Submodule.mem_map_of_mem hx))
  have hker_bot : LinearMap.ker f = ⊥ := by
    obtain ⟨m₀, hm₀⟩ := id hJ
    have hex : ∃ k : ℕ, J ^ (k + 1) = ⊥ := ⟨m₀, le_bot_iff.mp
      ((Ideal.pow_le_pow_right (Nat.le_succ m₀)).trans (hm₀.trans Ideal.zero_eq_bot).le)⟩
    have hk_eq : J ^ (Nat.find hex + 1) = ⊥ := Nat.find_spec hex
    rcases hk_def : Nat.find hex with _ | k'
    · rw [hk_def, zero_add, Submodule.pow_one] at hk_eq
      exact le_bot_iff.mp (hker_le_J.trans (by rw [hk_eq, Submodule.bot_smul]))
    · rw [hk_def] at hk_eq
      obtain ⟨tR, htR_mem, htR_ne⟩ :=
        (Submodule.ne_bot_iff _).mp (Nat.find_min hex (by omega : k' < Nat.find hex))
      have htR_ann : ∀ r ∈ J, tR * r = 0 := fun r hr ↦ by
        have hmul : tR * r ∈ J ^ (k' + 1 + 1) := by
          rw [Submodule.pow_add J (one_ne_zero : (1 : ℕ) ≠ 0), Submodule.pow_one]
          exact Ideal.mul_mem_mul htR_mem hr
        rwa [hk_eq, Submodule.mem_bot] at hmul
      have htR_ker : ∀ x : LinearMap.ker f, tR • x = 0 := fun x ↦ Subtype.ext <|
        Submodule.smul_induction_on (p := fun p ↦ tR • p = 0) (hker_le_J x.2)
          (fun r hr p _ ↦ by rw [← mul_smul, htR_ann r hr, zero_smul])
          (fun u v hu hv ↦ by rw [smul_add, hu, hv, add_zero])
      obtain ⟨s, hs⟩ := Module.projective_def.mp hprojK
      have hK_top : J • (⊤ : Submodule R (LinearMap.ker f)) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        have hx_sum : ∑ q ∈ (s x).support, (s x q) • q = x := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hs x
        rw [← hx_sum]; refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem_smul
          (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr fun ⟨u, hu_eq⟩ ↦ ?_)
          Submodule.mem_top
        have h0 : tR • s x = 0 := by rw [← map_smul, htR_ker x, map_zero]
        have hq : tR * s x q = 0 := by
          simpa [Finsupp.smul_apply, smul_eq_mul] using congrArg (fun g : _ →₀ R ↦ g q) h0
        exact htR_ne (by rw [show tR = (tR * s x q) * ↑u⁻¹ by
          rw [← hu_eq, mul_assoc, Units.mul_inv, mul_one], hq, zero_mul])
      have _ : Subsingleton (LinearMap.ker f) := TauCeti.isSuperfluous_top_iff.mp
        (hK_top ▸ TauCeti.isSuperfluous_smul_top_of_isNilpotent hJ)
      exact eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot _).mpr <|
        congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker f) 0)
  exact Module.Projective.of_equiv
    (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker_bot, hf.surjective⟩)

private theorem projective_of_hasProjectiveDimensionLE_of_isLocalRing
    {R : Type u} [Ring R] [IsLocalRing R] (hJ : IsNilpotent (Ring.jacobson R)) (d : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M],
      HasProjectiveDimensionLE (ModuleCat.of R M) d → Module.Projective R M := by
  induction d with
  | zero =>
    exact fun M _ _ h0 ↦ (IsProjective.iff_projective M).mpr
      ((projective_iff_hasProjectiveDimensionLE_zero _).mpr h0)
  | succ d ih =>
    intro M _ _ hsucc; let π : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
    have hπ : Function.Surjective π := fun m ↦ ⟨Finsupp.single m 1, by simp [π]⟩
    have hK := (IsProjective.iff_projective _).mp
      (ih (LinearMap.ker π) ((π.hasProjectiveDimensionLE_succ_iff_ker hπ d).mp hsucc))
    exact projective_of_hasProjectiveDimensionLE_one_of_isLocalRing hJ
      ((π.hasProjectiveDimensionLE_succ_iff_ker hπ 0).mpr
        ((projective_iff_hasProjectiveDimensionLE_zero _).mp hK))

/-- A local ring with nilpotent Jacobson radical has `leftFinitisticProjectiveDimension R = 0`. -/
theorem leftFinitisticProjectiveDimension_eq_zero_of_isLocalRing
    {R : Type u} [Ring R] [IsLocalRing R] (hJ : IsNilpotent (Ring.jacobson R)) :
    leftFinitisticProjectiveDimension R = 0 :=
  le_antisymm ((leftFinitisticProjectiveDimension_le_natCast_iff R 0).mpr fun M m hm ↦
    (projective_iff_hasProjectiveDimensionLE_zero M).mp <| (IsProjective.iff_projective M).mp <|
      projective_of_hasProjectiveDimensionLE_of_isLocalRing hJ m M hm)
    (zero_le_leftFinitisticProjectiveDimension R)

/-- A local ring with nilpotent Jacobson radical has `rightFinitisticProjectiveDimension R = 0`. -/
theorem rightFinitisticProjectiveDimension_eq_zero_of_isLocalRing
    {R : Type u} [Ring R] [IsLocalRing R] (hJ : IsNilpotent (Ring.jacobson R)) :
    rightFinitisticProjectiveDimension R = 0 :=
  leftFinitisticProjectiveDimension_eq_zero_of_isLocalRing
    ((TauCeti.Ring.isNilpotent_jacobson_mulOpposite_iff R).mpr hJ)

/-- A commutative local ring with nilpotent maximal ideal has `leftFinitisticProjectiveDimension`
equal to `0`. -/
theorem leftFinitisticProjectiveDimension_eq_zero_of_maximalIdeal_isNilpotent
    {R : Type u} [CommRing R] [IsLocalRing R] (h𝔪 : IsNilpotent (IsLocalRing.maximalIdeal R)) :
    leftFinitisticProjectiveDimension R = 0 :=
  leftFinitisticProjectiveDimension_eq_zero_of_isLocalRing
    (IsLocalRing.ringJacobson_eq_maximalIdeal R ▸ h𝔪)

/-- Every division ring has left big finitistic projective dimension `0`. -/
@[simp] theorem leftFinitisticProjectiveDimension_divisionRing (D : Type u) [DivisionRing D] :
    leftFinitisticProjectiveDimension D = 0 := by
  have _ : IsLocalRing D := by
    classical exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
      if ha : a = 0 then Or.inr (by simp [ha]) else Or.inl (IsUnit.mk0 a ha)
  have hbot : Ring.jacobson D = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    rw [Submodule.mem_bot]; by_contra hx0
    exact TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp hx (IsUnit.mk0 x hx0)
  exact leftFinitisticProjectiveDimension_eq_zero_of_isLocalRing
    ⟨1, by rw [hbot, Submodule.pow_one, Ideal.zero_eq_bot]⟩
end Ring

/-! ### 3. Fossum–Griffith–Reiten bound on formal upper-triangular matrix rings -/

namespace Ring
section FormalTriangularBound
variable {A B M : Type u} [Ring A] [Ring B] [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
local notation "FT" => FormalTriangular A B M
local notation "e₁" => FormalTriangular.idemLeft A B M
local notation "e₂" => FormalTriangular.idemRight A B M
private theorem projective_of_retract {R P Q : Type u} [Ring R]
    [AddCommGroup P] [Module R P] [Module.Projective R P] [AddCommGroup Q] [Module R Q]
    (i : Q →ₗ[R] P) (r : P →ₗ[R] Q) (hri : ∀ q : Q, r (i q) = q) : Module.Projective R Q := by
  refine Module.Projective.of_lifting_property fun {M₁ M₂} _ _ _ _ f g hf ↦ ?_
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f (g ∘ₗ r) hf
  exact ⟨h ∘ₗ i, LinearMap.ext fun q ↦ (LinearMap.congr_fun hh (i q)).trans (congrArg g (hri q))⟩

private theorem hasPdLE_of_equiv {R X Y : Type u} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) {d : ℕ}
    (h : HasProjectiveDimensionLE (ModuleCat.of R X) d) :
    HasProjectiveDimensionLE (ModuleCat.of R Y) d :=
  ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{u, u}
    (M := ModuleCat.of R X) (N := ModuleCat.of R Y) e d

private theorem hasProjectiveDimensionLE_succ {R : Type u} [Ring R] {X : ModuleCat.{u} R} {m : ℕ}
    (h : HasProjectiveDimensionLE X m) : HasProjectiveDimensionLE X (m + 1) :=
  @CategoryTheory.hasProjectiveDimensionLT_of_ge _ _ _ X (m + 1) (m + 2) (Nat.le_succ _) h

variable (A B M) in
private abbrev InflLeft (N : Type u) : Type u := InflMod FT (FormalTriangular.fstHom A B M) N
local notation "IL" => InflLeft A B M
private def inflLeftMap {N₁ N₂ : Type u} [AddCommGroup N₁] [Module A N₁]
    [AddCommGroup N₂] [Module A N₂] (f : N₁ →ₗ[A] N₂) : IL N₁ →ₗ[FT] IL N₂ :=
  { toFun := f, map_add' := f.map_add, map_smul' := fun t x ↦ f.map_smul t.fst x }

private noncomputable def inflLeftFinsuppEmb (ι : Type u) : IL (ι →₀ A) →ₗ[FT] (ι →₀ FT) where
  toFun (f : ι →₀ A) := Finsupp.mapRange (fun a ↦ (⟨a, 0, 0⟩ : FT)) (by simp) f
  map_add' (f₁ : ι →₀ A) (f₂ : ι →₀ A) := Finsupp.ext fun j ↦ by
    change (⟨f₁ j + f₂ j, 0, 0⟩ : FT) = ⟨f₁ j, 0, 0⟩ + ⟨f₂ j, 0, 0⟩; ext <;> simp
  map_smul' t (f : ι →₀ A) := Finsupp.ext fun j ↦ by
    change (⟨t.fst * f j, 0, 0⟩ : FT) = t * ⟨f j, 0, 0⟩; ext <;> simp

private theorem projective_inflLeft_finsupp (ι : Type u) : Module.Projective FT (IL (ι →₀ A)) :=
  projective_of_retract (inflLeftFinsuppEmb ι)
    { toFun := fun g ↦ (Finsupp.mapRange FormalTriangular.fst rfl g : ι →₀ A)
      map_add' := fun _ _ ↦ Finsupp.ext fun _ ↦ rfl
      map_smul' := fun t g ↦ Finsupp.ext fun j ↦ by change (t * g j).fst = t.fst * (g j).fst; simp }
    fun _ ↦ Finsupp.ext fun _ ↦ rfl

private theorem projective_inflLeft_iff {N : Type u} [AddCommGroup N] [Module A N] :
    Module.Projective FT (IL N) ↔ Module.Projective A N := by
  let π : (N →₀ A) →ₗ[A] N := Finsupp.linearCombination A id
  have hπ : Function.Surjective π := fun n ↦ ⟨Finsupp.single n 1, by simp [π]⟩
  refine ⟨fun _ ↦ ?_, fun hprojA ↦ ?_⟩
  · obtain ⟨sT, hsT⟩ := Module.projective_lifting_property
      (inflLeftMap (A := A) (B := B) (M := M) π) LinearMap.id hπ
    exact Module.projective_def.mpr
      ⟨{ toFun := sT, map_add' := sT.map_add
         map_smul' := fun a x ↦ sT.map_smul (⟨a, 0, 0⟩ : FT) x }, fun n ↦ LinearMap.congr_fun hsT n⟩
  · obtain ⟨sA, hsA⟩ := Module.projective_def.mp hprojA
    have _ := projective_inflLeft_finsupp (A := A) (B := B) (M := M) N
    exact projective_of_retract (inflLeftMap sA) (inflLeftMap π) hsA

private theorem hasProjectiveDimensionLE_inflLeft_iff (d : ℕ) :
    ∀ (N : Type u) [AddCommGroup N] [Module A N],
      HasProjectiveDimensionLE (ModuleCat.of FT (IL N)) d ↔
        HasProjectiveDimensionLE (ModuleCat.of A N) d := by
  induction d with
  | zero =>
    intro N _ _; simp only [← projective_iff_hasProjectiveDimensionLE_zero,
      ← IsProjective.iff_projective]; exact projective_inflLeft_iff
  | succ d ih =>
    intro N _ _; let π : (N →₀ A) →ₗ[A] N := Finsupp.linearCombination A id
    have hπ : Function.Surjective π := fun n ↦ ⟨Finsupp.single n 1, by simp [π]⟩
    let πT := inflLeftMap (A := A) (B := B) (M := M) π
    have _ := projective_inflLeft_finsupp (A := A) (B := B) (M := M) N
    let eKer : LinearMap.ker πT ≃ₗ[FT] IL (LinearMap.ker π) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun y ↦ ⟨y.1, y.2⟩, left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [πT.hasProjectiveDimensionLE_succ_iff_ker hπ d,
      π.hasProjectiveDimensionLE_succ_iff_ker hπ d, ← ih (LinearMap.ker π)]
    exact ⟨hasPdLE_of_equiv eKer, hasPdLE_of_equiv eKer.symm⟩

private theorem hasProjectiveDimensionLE_of_idemRight_smul_zero
    {a m : ℕ} (hA : ∀ (N : ModuleCat.{u} A) (d : ℕ),
      HasProjectiveDimensionLE N d → HasProjectiveDimensionLE N a)
    {Z : Type u} [AddCommGroup Z] [Module FT Z] (hZ : ∀ z : Z, e₂ • z = 0)
    (hZm : HasProjectiveDimensionLE (ModuleCat.of FT Z) m) :
    HasProjectiveDimensionLE (ModuleCat.of FT Z) a := by
  let _ : Module A Z :=
    { smul := fun r z ↦ (⟨r, 0, 0⟩ : FT) • z
      one_smul := fun z ↦ by
        change e₁ • z = z; rw [← add_zero (_ • z), ← hZ z, ← add_smul,
          FormalTriangular.idemLeft_add_idemRight, one_smul]
      mul_smul := fun r₁ r₂ z ↦ by
        change (⟨r₁ * r₂, 0, 0⟩ : FT) • z = (⟨r₁, 0, 0⟩ : FT) • ((⟨r₂, 0, 0⟩ : FT) • z)
        rw [← mul_smul]; congr 1; ext <;> simp
      smul_zero := fun _ ↦ smul_zero _, smul_add := fun _ _ _ ↦ smul_add _ _ _
      add_smul := fun r₁ r₂ z ↦ by
        change (⟨r₁ + r₂, 0, 0⟩ : FT) • z = (⟨r₁, 0, 0⟩ : FT) • z + (⟨r₂, 0, 0⟩ : FT) • z
        rw [← add_smul]; congr 1; ext <;> simp
      zero_smul := fun z ↦ by change (⟨0, 0, 0⟩ : FT) • z = 0; simp }
  let eZ : Z ≃ₗ[FT] IL Z :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun t z ↦ by
        change t • z = (⟨t.fst, 0, 0⟩ : FT) • z
        rw [← FormalTriangular.mul_idemLeft t, mul_smul, ← add_zero (t • (_ • z)),
          ← show t • (e₂ • z) = 0 by rw [hZ z, smul_zero], ← smul_add, ← add_smul,
          FormalTriangular.idemLeft_add_idemRight, one_smul] }
  exact hasPdLE_of_equiv eZ.symm <| (hasProjectiveDimensionLE_inflLeft_iff a Z).mpr <|
    hA (ModuleCat.of A Z) m <| (hasProjectiveDimensionLE_inflLeft_iff m Z).mp
      (hasPdLE_of_equiv eZ hZm)

variable (A B M) in
@[ext] private structure CornerTwo (Y : Type u) [AddCommGroup Y] [Module FT Y] where
  val : Y
  idemLeft_smul : e₁ • val = 0
local notation "CT" => CornerTwo A B M

section CornerTwoInstances
variable {Y : Type u} [AddCommGroup Y] [Module (FormalTriangular A B M) Y]
private instance instZeroCornerTwo : Zero (CT Y) := ⟨⟨0, smul_zero _⟩⟩

private instance instAddCornerTwo : Add (CT Y) :=
  ⟨fun x y ↦ ⟨x.val + y.val, by rw [smul_add, x.idemLeft_smul, y.idemLeft_smul, add_zero]⟩⟩

private instance instNegCornerTwo : Neg (CT Y) :=
  ⟨fun x ↦ ⟨-x.val, by rw [smul_neg, x.idemLeft_smul, neg_zero]⟩⟩

private instance instSubCornerTwo : Sub (CT Y) :=
  ⟨fun x y ↦ ⟨x.val - y.val, by rw [smul_sub, x.idemLeft_smul, y.idemLeft_smul, sub_zero]⟩⟩

private instance instSMulNatCornerTwo : SMul ℕ (CT Y) :=
  ⟨fun n x ↦ ⟨n • x.val, by rw [smul_comm, x.idemLeft_smul, smul_zero]⟩⟩

private instance instSMulIntCornerTwo : SMul ℤ (CT Y) :=
  ⟨fun n x ↦ ⟨n • x.val, by rw [smul_comm, x.idemLeft_smul, smul_zero]⟩⟩

private instance instAddCommGroupCornerTwo : AddCommGroup (CT Y) :=
  Function.Injective.addCommGroup CornerTwo.val (fun _ _ h ↦ CornerTwo.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] private theorem cornerTwo_zero_val : (0 : CT Y).val = 0 := rfl

private theorem idemRight_smul_cornerTwo (x : CT Y) : e₂ • x.val = x.val := by
  rw [← zero_add (_ • x.val), ← x.idemLeft_smul, ← add_smul,
    FormalTriangular.idemLeft_add_idemRight, one_smul]

private instance instModuleCornerTwo : Module B (CT Y) where
  smul b x := ⟨(⟨0, 0, b⟩ : FT) • x.val, by rw [← mul_smul, FormalTriangular.idemLeft_mul]; simp⟩
  one_smul x := CornerTwo.ext (idemRight_smul_cornerTwo x)
  mul_smul b₁ b₂ x := CornerTwo.ext <| by
    change (⟨0, 0, b₁ * b₂⟩ : FT) • x.val = (⟨0, 0, b₁⟩ : FT) • ((⟨0, 0, b₂⟩ : FT) • x.val)
    rw [← mul_smul]; congr 1; ext <;> simp
  smul_zero _ := CornerTwo.ext (smul_zero _)
  smul_add _ _ _ := CornerTwo.ext (smul_add _ _ _)
  add_smul b₁ b₂ x := CornerTwo.ext <| by
    change (⟨0, 0, b₁ + b₂⟩ : FT) • x.val = (⟨0, 0, b₁⟩ : FT) • x.val + (⟨0, 0, b₂⟩ : FT) • x.val
    rw [← add_smul]; congr 1; ext <;> simp
  zero_smul x := CornerTwo.ext <| by change (⟨0, 0, 0⟩ : FT) • x.val = 0; simp
end CornerTwoInstances

section CornerTwoMaps
variable {Y₁ Y₂ : Type u} [AddCommGroup Y₁] [Module (FormalTriangular A B M) Y₁]
  [AddCommGroup Y₂] [Module (FormalTriangular A B M) Y₂]
private def mapCornerTwo (f : Y₁ →ₗ[FT] Y₂) : CT Y₁ →ₗ[B] CT Y₂ :=
  { toFun := fun x ↦ ⟨f x.val, by rw [← map_smul, x.idemLeft_smul, map_zero]⟩
    map_add' := fun x y ↦ CornerTwo.ext (map_add f x.val y.val)
    map_smul' := fun b x ↦ CornerTwo.ext (map_smul f (⟨0, 0, b⟩ : FT) x.val) }

private theorem mapCornerTwo_surjective {f : Y₁ →ₗ[FT] Y₂} (hf : Function.Surjective f) :
    Function.Surjective (mapCornerTwo f) := fun y ↦ by
  obtain ⟨w, hw⟩ := hf y.val
  exact ⟨⟨e₂ • w, by rw [← mul_smul, FormalTriangular.idemLeft_mul_idemRight, zero_smul]⟩,
    CornerTwo.ext <| by change f (e₂ • w) = y.val; rw [map_smul, hw, idemRight_smul_cornerTwo y]⟩

private def kerMapCornerTwoEquiv (f : Y₁ →ₗ[FT] Y₂) :
    LinearMap.ker (mapCornerTwo f) ≃ₗ[B] CT (LinearMap.ker f) :=
  { toFun := fun x ↦ ⟨⟨x.1.val, congrArg CornerTwo.val x.2⟩, Subtype.ext x.1.idemLeft_smul⟩
    invFun := fun z ↦ ⟨⟨z.val.1, congrArg Subtype.val z.idemLeft_smul⟩, CornerTwo.ext z.val.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
end CornerTwoMaps

private def cornerTwoSelfEquiv : CT FT ≃ₗ[B] B :=
  { toFun := fun x ↦ x.val.snd, invFun := fun b ↦ ⟨⟨0, 0, b⟩, by simp⟩
    left_inv := by
      rintro ⟨⟨a, m, b⟩, hx⟩
      have h0 : (e₁ * ⟨a, m, b⟩).fst = 0 ∧ (e₁ * ⟨a, m, b⟩).offDiag = 0 :=
        ⟨congrArg FormalTriangular.fst hx, congrArg FormalTriangular.offDiag hx⟩
      simp only [FormalTriangular.idemLeft_mul] at h0; rcases h0 with ⟨rfl, rfl⟩; rfl
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def cornerTwoFinsuppEquiv (ι : Type u) {Z : Type u} [AddCommGroup Z] [Module FT Z] :
    CT (ι →₀ Z) ≃ₗ[B] (ι →₀ CT Z) :=
  { toFun := fun x ↦
      { toFun := fun i ↦ ⟨x.val i, by
          simpa only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply] using
            congrArg (fun g : ι →₀ Z ↦ g i) x.idemLeft_smul⟩
        support := x.val.support, mem_support_toFun := fun _ ↦ by simp [CornerTwo.ext_iff] }
    invFun := fun f ↦
      ⟨{ toFun := fun i ↦ (f i).val, support := f.support
         mem_support_toFun := fun _ ↦ by simp [CornerTwo.ext_iff] },
        Finsupp.ext fun i ↦ (f i).idemLeft_smul⟩
    left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl
    map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }

private noncomputable def cornerTwoFreeEquiv (ι : Type u) : CT (ι →₀ FT) ≃ₗ[B] (ι →₀ B) :=
  (cornerTwoFinsuppEquiv ι).trans (Finsupp.mapRange.linearEquiv cornerTwoSelfEquiv)

private theorem projective_cornerTwo {Q : Type u} [AddCommGroup Q] [Module FT Q]
    [Module.Projective FT Q] : Module.Projective B (CT Q) := by
  classical obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective FT Q›
  have _ : Module.Projective B (CT (Q →₀ FT)) :=
    Module.Projective.of_equiv (cornerTwoFreeEquiv Q).symm
  exact projective_of_retract (mapCornerTwo s) (mapCornerTwo (Finsupp.linearCombination FT id))
    fun x ↦ CornerTwo.ext (hs x.val)

private theorem hasProjectiveDimensionLE_cornerTwo (n : ℕ) :
    ∀ (Y : Type u) [AddCommGroup Y] [Module FT Y],
      HasProjectiveDimensionLE (ModuleCat.of FT Y) n →
        HasProjectiveDimensionLE (ModuleCat.of B (CT Y)) n := by
  induction n with
  | zero =>
    intro Y _ _ h0; have _ := (IsProjective.iff_projective Y).mpr
      ((projective_iff_hasProjectiveDimensionLE_zero _).mpr h0)
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp
      ((IsProjective.iff_projective _).mp projective_cornerTwo)
  | succ n ih =>
    intro Y _ _ hsucc; let π : (Y →₀ FT) →ₗ[FT] Y := Finsupp.linearCombination FT id
    have hπ : Function.Surjective π := fun y ↦ ⟨Finsupp.single y 1, by simp [π]⟩
    have _ : Module.Projective B (CT (Y →₀ FT)) := projective_cornerTwo
    rw [(mapCornerTwo π).hasProjectiveDimensionLE_succ_iff_ker (mapCornerTwo_surjective hπ) n]
    exact hasPdLE_of_equiv (kerMapCornerTwoEquiv π).symm
      (ih (LinearMap.ker π) ((π.hasProjectiveDimensionLE_succ_iff_ker hπ n).mp hsucc))

private noncomputable def liftCornerTwoFree {ι Z : Type u} [AddCommGroup Z] [Module FT Z]
    (β : (ι →₀ B) →ₗ[B] CT Z) : (ι →₀ FT) →ₗ[FT] Z :=
  Finsupp.linearCombination FT fun i ↦ (β (Finsupp.single i 1)).val

private theorem mapCornerTwo_liftCornerTwoFree {ι Z : Type u} [AddCommGroup Z] [Module FT Z]
    (β : (ι →₀ B) →ₗ[B] CT Z) (x : CT (ι →₀ FT)) :
    mapCornerTwo (liftCornerTwoFree β) x = β (cornerTwoFreeEquiv ι x) := by
  classical
  suffices hsymm : ∀ v : ι →₀ B,
      mapCornerTwo (liftCornerTwoFree β) ((cornerTwoFreeEquiv ι).symm v) = β v by
    have h := hsymm (cornerTwoFreeEquiv ι x); rwa [LinearEquiv.symm_apply_apply] at h
  intro v; induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => rw [map_add, map_add, map_add, hu, hw]
  | single i b =>
    rw [show (Finsupp.single i b : ι →₀ B) = b • Finsupp.single i (1 : B) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, map_smul]
    refine congrArg (b • ·) (CornerTwo.ext ?_)
    have hval : ((cornerTwoFreeEquiv (A := A) (B := B) (M := M) ι).symm (Finsupp.single i 1)).val =
        Finsupp.single i e₂ := Finsupp.ext fun j ↦ by
      by_cases hj : i = j <;> simp [hj, cornerTwoFreeEquiv, cornerTwoFinsuppEquiv,
        cornerTwoSelfEquiv, Finsupp.single_apply]
    change liftCornerTwoFree β (((cornerTwoFreeEquiv ι).symm (Finsupp.single i 1)).val) = _
    rw [hval, liftCornerTwoFree, Finsupp.linearCombination_single]
    exact idemRight_smul_cornerTwo (β (Finsupp.single i 1))

private theorem finsupp_free_ext {ι Z : Type u} [AddCommGroup Z] [Module FT Z]
    {g₁ g₂ : (ι →₀ FT) →ₗ[FT] Z}
    (h : ∀ i : ι, g₁ (Finsupp.single i 1) = g₂ (Finsupp.single i 1)) : g₁ = g₂ := by
  classical refine LinearMap.ext fun f ↦ ?_
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single i t =>
    rw [show Finsupp.single i t = t • Finsupp.single i (1 : FT) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, h i]

private theorem hasProjectiveDimensionLE_of_projective_cornerTwo
    {a : ℕ} (hA : ∀ (N : ModuleCat.{u} A) (m : ℕ),
      HasProjectiveDimensionLE N m → HasProjectiveDimensionLE N a)
    {Y : Type u} [AddCommGroup Y] [Module FT Y]
    {m : ℕ} (hYm : HasProjectiveDimensionLE (ModuleCat.of FT Y) m)
    (hYB : Module.Projective B (CT Y)) :
    HasProjectiveDimensionLE (ModuleCat.of FT Y) (1 + a) := by
  classical
  let L := CT Y; have _ := projective_inflLeft_finsupp (A := A) (B := B) (M := M) Y
  obtain ⟨sB, hsB⟩ := Module.projective_def.mp hYB
  let rB : (L →₀ B) →ₗ[B] L := Finsupp.linearCombination B id; have hsB' : ∀ z, rB (sB z) = z := hsB
  let eF := cornerTwoFreeEquiv (A := A) (B := B) (M := M) L
  have hlift : ∀ {Z : Type u} [AddCommGroup Z] [Module FT Z] (β : (L →₀ B) →ₗ[B] CT Z)
      (v : L →₀ B), liftCornerTwoFree β (eF.symm v).val = (β v).val := fun β v ↦ by
    have h := congrArg CornerTwo.val (mapCornerTwo_liftCornerTwoFree β (eF.symm v))
    rwa [show cornerTwoFreeEquiv L (eF.symm v) = v from eF.apply_symm_apply v] at h
  let pT : (L →₀ FT) →ₗ[FT] (L →₀ FT) := liftCornerTwoFree (eF.symm.toLinearMap ∘ₗ sB ∘ₗ rB)
  have hpT_s (i : L) : pT (Finsupp.single i 1) = (eF.symm (sB (rB (Finsupp.single i 1)))).val := by
    simp [pT, liftCornerTwoFree]
  have hpT_idem : pT ∘ₗ pT = pT := finsupp_free_ext fun i ↦ by
    change pT (pT (Finsupp.single i 1)) = pT (Finsupp.single i 1); rw [hpT_s]
    exact (hlift _ _).trans (by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsB'])
  let Q₂ := LinearMap.range pT
  have _ : Module.Projective FT Q₂ := projective_of_retract Q₂.subtype pT.rangeRestrict
    fun ⟨_, z, rfl⟩ ↦ Subtype.ext (LinearMap.congr_fun hpT_idem z)
  let rT : (L →₀ FT) →ₗ[FT] Y := liftCornerTwoFree rB
  have hpT_rT : rT ∘ₗ pT = rT := finsupp_free_ext fun i ↦ by
    change rT (pT (Finsupp.single i 1)) = rT (Finsupp.single i 1)
    rw [hpT_s, show rT (Finsupp.single i 1) = (rB (Finsupp.single i 1)).val by
      simp [rT, liftCornerTwoFree]]
    exact (hlift rB _).trans (congrArg CornerTwo.val (hsB' _))
  let q₁ : IL (Y →₀ A) →ₗ[FT] Y := Finsupp.linearCombination FT id ∘ₗ inflLeftFinsuppEmb Y
  let Φ : (Q₂ × IL (Y →₀ A)) →ₗ[FT] Y := (rT ∘ₗ Q₂.subtype).coprod q₁
  have hΦ : Function.Surjective Φ := fun y ↦ by
    let y₂ : L := ⟨e₂ • y, by rw [← mul_smul, FormalTriangular.idemLeft_mul_idemRight, zero_smul]⟩
    let w₀ := eF.symm (sB y₂)
    have hw₀ : pT w₀.val = w₀.val := (hlift _ (sB y₂)).trans
      (by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsB']; rfl)
    have hru : rT w₀.val = e₂ • y := (hlift rB (sB y₂)).trans (congrArg CornerTwo.val (hsB' y₂))
    let v₀ : IL (Y →₀ A) := (Finsupp.single y (1 : A) : Y →₀ A)
    refine ⟨(⟨w₀.val, ⟨w₀.val, hw₀⟩⟩, v₀), ?_⟩; change rT w₀.val + q₁ v₀ = y
    have hq₁ : q₁ v₀ = e₁ • y := by
      change Finsupp.linearCombination FT id
        (Finsupp.mapRange (fun a ↦ (⟨a, 0, 0⟩ : FT)) (by simp) (Finsupp.single y (1 : A))) = _
      rw [Finsupp.mapRange_single, Finsupp.linearCombination_single]; rfl
    rw [hru, hq₁, ← add_smul, add_comm, FormalTriangular.idemLeft_add_idemRight, one_smul]
  have hker_idemRight : ∀ z : LinearMap.ker Φ, e₂ • z = 0 := by
    rintro ⟨⟨u, v⟩, hz⟩; let vA : Y →₀ A := v
    have hv₂ : e₂ • v = 0 := by change (0 : A) • vA = (0 : Y →₀ A); exact zero_smul A vA
    refine Subtype.ext (Prod.ext ?_ hv₂)
    have hru_zero : e₂ • rT u.1 = 0 := by
      have hz' : e₂ • (rT u.1 + q₁ v) = 0 := by simpa [Φ] using congrArg (e₂ • ·) hz
      rwa [smul_add, ← map_smul q₁, hv₂, map_zero, add_zero] at hz'
    obtain ⟨w, hw⟩ := u.2
    let w₂ : CT (L →₀ FT) :=
      ⟨e₂ • w, by rw [← mul_smul, FormalTriangular.idemLeft_mul_idemRight, zero_smul]⟩
    have hrB_w₂ : rB (eF w₂) = 0 := CornerTwo.ext <| by
      have h := congrArg CornerTwo.val (mapCornerTwo_liftCornerTwoFree rB w₂)
      change rT (e₂ • w) = (rB (eF w₂)).val at h; rw [← h, ← hpT_rT]; simp [hw, hru_zero]
    refine Subtype.ext ?_; change e₂ • u.1 = 0; rw [← hw, ← map_smul pT]
    have hp := congrArg CornerTwo.val
      (mapCornerTwo_liftCornerTwoFree (eF.symm.toLinearMap ∘ₗ sB ∘ₗ rB) w₂)
    change pT (e₂ • w) = (eF.symm (sB (rB (eF w₂)))).val at hp
    rw [hp, hrB_w₂, map_zero, map_zero]; rfl
  rw [Nat.add_comm 1 a, Φ.hasProjectiveDimensionLE_succ_iff_ker hΦ a]
  exact hasProjectiveDimensionLE_of_idemRight_smul_zero hA hker_idemRight
    ((Φ.hasProjectiveDimensionLE_succ_iff_ker hΦ m).mp (hasProjectiveDimensionLE_succ hYm))

private theorem hasProjectiveDimensionLE_of_cornerTwo_le
    {a : ℕ} (hA : ∀ (N : ModuleCat.{u} A) (m : ℕ),
      HasProjectiveDimensionLE N m → HasProjectiveDimensionLE N a) (k : ℕ) :
    ∀ (Y : Type u) [AddCommGroup Y] [Module FT Y] (m : ℕ),
      HasProjectiveDimensionLE (ModuleCat.of FT Y) m →
      HasProjectiveDimensionLE (ModuleCat.of B (CT Y)) k →
      HasProjectiveDimensionLE (ModuleCat.of FT Y) (1 + a + k) := by
  induction k with
  | zero =>
    refine fun Y _ _ _ hYm hY0 ↦ hasProjectiveDimensionLE_of_projective_cornerTwo hA hYm ?_
    exact (IsProjective.iff_projective _).mpr
      ((projective_iff_hasProjectiveDimensionLE_zero _).mpr hY0)
  | succ k ih =>
    intro Y _ _ m hYm hYk1; let π : (Y →₀ FT) →ₗ[FT] Y := Finsupp.linearCombination FT id
    have hπ : Function.Surjective π := fun y ↦ ⟨Finsupp.single y 1, by simp [π]⟩
    have _ : Module.Projective B (CT (Y →₀ FT)) := projective_cornerTwo
    have hkerB := hasPdLE_of_equiv (kerMapCornerTwoEquiv π)
      (((mapCornerTwo π).hasProjectiveDimensionLE_succ_iff_ker (mapCornerTwo_surjective hπ) k).mp
        hYk1)
    rw [← Nat.add_assoc (1 + a) k 1, π.hasProjectiveDimensionLE_succ_iff_ker hπ (1 + a + k)]
    exact ih (LinearMap.ker π) m
      ((π.hasProjectiveDimensionLE_succ_iff_ker hπ m).mp (hasProjectiveDimensionLE_succ hYm)) hkerB

/-- Natural-number form of the **Fossum–Griffith–Reiten triangular finitistic dimension bound**. -/
theorem leftFinitisticProjectiveDimension_formalTriangular_le_natCast
    {a b : ℕ} (hA : leftFinitisticProjectiveDimension A ≤ a)
    (hB : leftFinitisticProjectiveDimension B ≤ b) :
    leftFinitisticProjectiveDimension FT ≤ (1 + a + b : ℕ) := by
  rw [leftFinitisticProjectiveDimension_le_natCast_iff] at hA hB ⊢
  exact fun X m hXm ↦ hasProjectiveDimensionLE_of_cornerTwo_le hA b X m hXm
    (hB (ModuleCat.of B (CT X)) m (hasProjectiveDimensionLE_cornerTwo m X hXm))

/-- **Fossum–Griffith–Reiten triangular finitistic dimension bound** (*Trivial Extensions of
Abelian Categories*, LNM **456** (1975), Corollary 4.21) for nontrivial rings `A, B : Type u`. -/
theorem leftFinitisticProjectiveDimension_formalTriangular_le [Nontrivial A] [Nontrivial B] :
    leftFinitisticProjectiveDimension FT ≤
      1 + leftFinitisticProjectiveDimension A + leftFinitisticProjectiveDimension B := by
  have hneA : leftFinitisticProjectiveDimension A ≠ ⊥ := by simp [not_subsingleton A]
  have hneB : leftFinitisticProjectiveDimension B ≠ ⊥ := by simp [not_subsingleton B]
  induction ha : leftFinitisticProjectiveDimension A using WithBot.recBotCoe with
  | bot => exact absurd ha hneA
  | coe da =>
    induction hb : leftFinitisticProjectiveDimension B using WithBot.recBotCoe with
    | bot => exact absurd hb hneB
    | coe db =>
      induction da using ENat.recTopCoe with
      | top =>
        change _ ≤ ((1 : ℕ∞) : WithBot ℕ∞) + (⊤ : ℕ∞) + (db : WithBot ℕ∞)
        rw [← WithBot.coe_add, add_top, ← WithBot.coe_add, top_add]; exact le_top
      | coe a =>
        induction db using ENat.recTopCoe with
        | top =>
          change _ ≤ ((1 : ℕ∞) : WithBot ℕ∞) + (a : ℕ∞) + (⊤ : ℕ∞)
          rw [← WithBot.coe_add, ← WithBot.coe_add, add_top]; exact le_top
        | coe b =>
          simpa [← WithBot.coe_add, ← ENat.natCast_add] using
            leftFinitisticProjectiveDimension_formalTriangular_le_natCast
              (M := M) (a := a) (b := b) (le_of_eq ha) (le_of_eq hb)

/-- Dual **Fossum–Griffith–Reiten triangular bound** for `rightFinitisticProjectiveDimension`. -/
theorem rightFinitisticProjectiveDimension_formalTriangular_le [Nontrivial A] [Nontrivial B] :
    rightFinitisticProjectiveDimension FT ≤
      1 + rightFinitisticProjectiveDimension B + rightFinitisticProjectiveDimension A := by
  rw [rightFinitisticProjectiveDimension_def,
    (FormalTriangular.opRingEquiv A B M).leftFinitisticProjectiveDimension_eq]
  exact leftFinitisticProjectiveDimension_formalTriangular_le
end FormalTriangularBound

/-! ### 4. Sharpness on `2 × 2` upper-triangular matrices over a field -/

section Sharpness
variable (K : Type u) [Field K]
local notation "TK" => FormalTriangular K K K

/-- For any field `K : Type u`, `leftFinitisticProjectiveDimension (FormalTriangular K K K) = 1`. -/
theorem leftFinitisticProjectiveDimension_formalTriangular_field :
    leftFinitisticProjectiveDimension TK = 1 := by
  refine le_antisymm (leftFinitisticProjectiveDimension_formalTriangular_le.trans_eq
    (by simp [leftFinitisticProjectiveDimension_divisionRing]))
    (one_le_leftFinitisticProjectiveDimension_of_projectiveDimension_eq_one ?_)
  let S₂ := InflMod TK (FormalTriangular.sndHom K K K) K
  let π : TK →ₗ[TK] S₂ :=
    { toFun := FormalTriangular.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hπ : Function.Surjective π := fun (x : K) ↦ ⟨⟨0, 0, x⟩, rfl⟩
  have hnot_proj : ¬ Module.Projective TK S₂ := fun _ ↦ by
    obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
    let oneS : S₂ := (1 : K); have hv_snd : (s oneS).snd = 1 := LinearMap.congr_fun hs oneS
    let e₁₂ : TK := ⟨0, 1, 0⟩
    have he₁₂ : e₁₂ • s oneS = 0 := by
      rw [← map_smul, show e₁₂ • oneS = 0 from zero_mul (1 : K), map_zero]
    have hoff : (e₁₂ * s oneS).offDiag = 0 := congrArg FormalTriangular.offDiag he₁₂
    simp [e₁₂, hv_snd] at hoff
  let eKer : LinearMap.ker π ≃ₗ[TK] InflLeft K K K (K × K) :=
    { toFun := fun p ↦ (p.1.fst, p.1.offDiag), invFun := fun (x : K × K) ↦ ⟨⟨x.1, x.2, 0⟩, rfl⟩
      left_inv := fun ⟨⟨_, _, b⟩, (hb : b = 0)⟩ ↦ Subtype.ext (by subst hb; rfl)
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_smul' := fun t p ↦ by
        have hb : p.1.snd = 0 := p.2
        change ((t * p.1).fst, (t * p.1).offDiag) = (t.fst * p.1.fst, t.fst * p.1.offDiag)
        simp [hb, smul_eq_mul] }
  have _ : Module.Projective TK (InflLeft K K K (K × K)) :=
    projective_inflLeft_iff.mpr inferInstance
  have _ : Projective (ModuleCat.of TK (LinearMap.ker π)) :=
    (IsProjective.iff_projective _).mp (Module.Projective.of_equiv eKer.symm)
  have _ : Nontrivial (InflLeft K K K (K × K)) := inferInstanceAs (Nontrivial (K × K))
  have _ : Nontrivial (LinearMap.ker π) := eKer.toEquiv.nontrivial
  refine ⟨ModuleCat.of TK S₂, ?_⟩
  have hadd := π.projectiveDimension_ker_add_one hπ hnot_proj
  rwa [ModuleCat.projectiveDimension_eq_zero_of_projective _, zero_add, eq_comm] at hadd
end Sharpness
end Ring
