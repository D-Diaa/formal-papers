module

public import PaperLib.RingTheory.FinitisticDimension.Perfect
public import PaperLib.RingTheory.QuasiFrobenius.Nakayama
public import PaperLib.RingTheory.Semisimple.Homological

import PaperLib.RingTheory.Artinian.GorensteinSocle
import PaperLib.RingTheory.Nilpotent.Levitzki
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.RingTheory.Idempotents.Semiperfect
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Faith's One-Sided Noetherian Theorems and Osofsky's Commutative Perfect Theorem

This module develops Utumi--Faith's right singular ideal characterization of the Jacobson radical of
a right self-injective ring, Faith's one-sided Noetherian characterizations of quasi-Frobenius
rings, and Osofsky's theorem that every commutative perfect self-injective ring is quasi-Frobenius:

* **Right singular ideal and Utumi--Faith**: `Ring.rightSingularIdeal R` is two-sided, equals
  `Ring.jacobson R` when `[IsRightSelfInjective R]`, and makes `R ⧸ Ring.jacobson R` von Neumann
  regular (hence semisimple Artinian under left or right Noetherianity).
* **Faith's one-sided Noetherian theorems**: `IsQuasiFrobenius` follows from
  `[IsNoetherianRing Rᵐᵒᵖ] [IsRightSelfInjective R]` (via ascending `rightAnnihilator {x ^ k}`,
  Levitzki, and Hopkins--Levitzki), from `[IsNoetherianRing R] [IsRightSelfInjective R]` (via
  stabilizing `rightAnnihilator (J ^ k)`, Nakayama, semiprimary simple-module embedding, and a
  Hom-quotient of `leftAnnihilator (J ^ (k + 1))`), and from left self-injective counterparts.
* **Osofsky's commutative perfect theorem**: decomposing `R` via `Ring.isLeftPerfect_tfae` into
  local self-injective factors `(S, 𝔪)` with `𝔪.IsTNilpotent`, the pairing between `𝔪 / 𝔪²` and
  `Ideal.socle (𝔪 ^ 2) S / TauCeti.socle S S` with `rank_lt_rank_dual` forces
  `FiniteDimensional (S ⧸ 𝔪) (𝔪 / 𝔪²)`, hence `𝔪.FG`, nilpotence of `𝔪`, and QF.

## Main declarations

* `Ring.rightSingularIdeal`, `Ring.rightSingularIdeal_def`, `Ring.mem_rightSingularIdeal_iff`,
  `Ring.instIsTwoSidedRightSingularIdeal`, `Ring.jacobson_eq_rightSingularIdeal`,
  `Ring.isVonNeumannRegular_quotient_jacobson_of_isRightSelfInjective`,
  `Ring.isSemisimpleRing_of_isVonNeumannRegular_of_isNoetherianRing`,
  `Ring.isSemisimpleRing_of_isVonNeumannRegular_of_isNoetherianRing_op`,
  `Ring.exists_injective_linearMap_of_isSimpleModule_of_isSemiprimaryRing`.
* `Ring.IsQuasiFrobenius.of_isNoetherianRing_op_of_isRightSelfInjective`,
  `Ring.IsQuasiFrobenius.of_isNoetherianRing_of_isRightSelfInjective`,
  `Ring.IsQuasiFrobenius.of_isNoetherianRing_of_isLeftSelfInjective`,
  `Ring.IsQuasiFrobenius.of_isNoetherianRing_op_of_isLeftSelfInjective`,
  `Ring.isQuasiFrobenius_faith_tfae`.
* `CommRing.isQuasiFrobenius_of_isLocalRing_of_isTNilpotent_of_isLeftSelfInjective`,
  `CommRing.isQuasiFrobenius_of_isLeftPerfect_of_isLeftSelfInjective`,
  `CommRing.isQuasiFrobenius_iff_isLeftPerfect_and_isLeftSelfInjective`.
* `Ring.rightSingularIdeal_zmod_four`, `Ring.rightSingularIdeal_int`,
  `Ring.isQuasiFrobenius_zmod_four_of_faith`, `Ring.isQuasiFrobenius_zmod_four_of_osofsky`,
  `Ring.not_isRightSelfInjective_int`.
-/

public section

universe u v

namespace Ring

/-! ### Right singular ideal and Utumi--Faith lemmas -/

private def opMulLeft {R : Type*} [Ring R] (a : R) : R →ₗ[Rᵐᵒᵖ] R where
  toFun y := a * y
  map_add' := mul_add a
  map_smul' c y := by
    change a * (c • y) = c • (a * y); simp [MulOpposite.smul_eq_mul_unop, mul_assoc]

section RightSingularIdeal

variable (R : Type*) [Ring R]

/-- The **right singular ideal** of a ring `R`, consisting of all `x : R` whose right annihilator
`Ring.rightAnnihilator ({x} : Set R)` is an essential right ideal of `R`. -/
def rightSingularIdeal : Ideal R where
  carrier := {x : R | TauCeti.IsEssential (rightAnnihilator ({x} : Set R))}
  zero_mem' := (rightAnnihilator_singleton_zero (R := R) ▸ TauCeti.isEssential_top :
    TauCeti.IsEssential (rightAnnihilator ({(0 : R)} : Set R)))
  add_mem' {x y} hx hy := (hx.inf hy).mono fun z hz ↦ mem_rightAnnihilator.mpr fun s hs ↦ by
    rw [Set.mem_singleton_iff.mp hs, add_mul,
      mem_rightAnnihilator.mp hz.1 x rfl, mem_rightAnnihilator.mp hz.2 y rfl, add_zero]
  smul_mem' r {x} hx := hx.mono fun z hz ↦ mem_rightAnnihilator.mpr fun s hs ↦ by
    rw [Set.mem_singleton_iff.mp hs, smul_eq_mul, mul_assoc,
      mem_rightAnnihilator.mp hz x rfl, mul_zero]

/-- Definitional expansion of `Ring.rightSingularIdeal`. -/
theorem rightSingularIdeal_def :
    rightSingularIdeal R =
      { carrier := {x : R | TauCeti.IsEssential (rightAnnihilator ({x} : Set R))}
        zero_mem' := (rightAnnihilator_singleton_zero (R := R) ▸ TauCeti.isEssential_top :
          TauCeti.IsEssential (rightAnnihilator ({(0 : R)} : Set R)))
        add_mem' := fun {x y} hx hy ↦ (hx.inf hy).mono fun z hz ↦
          mem_rightAnnihilator.mpr fun s hs ↦ by
            rw [Set.mem_singleton_iff.mp hs, add_mul,
              mem_rightAnnihilator.mp hz.1 x rfl, mem_rightAnnihilator.mp hz.2 y rfl, add_zero]
        smul_mem' := fun r {x} hx ↦ hx.mono fun z hz ↦ mem_rightAnnihilator.mpr fun s hs ↦ by
          rw [Set.mem_singleton_iff.mp hs, smul_eq_mul, mul_assoc,
            mem_rightAnnihilator.mp hz x rfl, mul_zero] } := by rfl

variable {R}

/-- Membership in `Ring.rightSingularIdeal R` holds if and only if `rightAnnihilator {x}` is
essential as a right ideal of `R`. -/
@[simp, grind =]
theorem mem_rightSingularIdeal_iff {x : R} :
    x ∈ rightSingularIdeal R ↔ TauCeti.IsEssential (rightAnnihilator ({x} : Set R)) := by
  rfl

/-- `Ring.rightSingularIdeal R` is a two-sided ideal of `R`. -/
instance instIsTwoSidedRightSingularIdeal : (rightSingularIdeal R).IsTwoSided where
  mul_mem_of_left {x} r hx := by
    rw [mem_rightSingularIdeal_iff] at hx ⊢
    have hcomap : (rightAnnihilator ({x} : Set R)).comap (opMulLeft r) =
        rightAnnihilator ({x * r} : Set R) := by
      ext y; rw [Submodule.mem_comap, mem_rightAnnihilator, mem_rightAnnihilator]
      simp [opMulLeft, mul_assoc]
    rw [← hcomap]; exact hx.comap (opMulLeft r)

end RightSingularIdeal

section UtumiFaith

private lemma op_linearMap_extend {R : Type*} [Ring R] [IsRightSelfInjective R]
    (K : Submodule Rᵐᵒᵖ R) (f : K →ₗ[Rᵐᵒᵖ] R) :
    ∃ c : R, ∀ (x : R) (hx : x ∈ K), c * x = f ⟨x, hx⟩ := by
  obtain ⟨g, hg⟩ := Module.Injective.out K.subtype K.injective_subtype f
  have hmul : ∀ y : R, g y = g 1 * y := fun y ↦ by
    simpa [MulOpposite.smul_eq_mul_unop] using g.map_smul (MulOpposite.op y) (1 : R)
  exact ⟨g 1, fun x hx ↦ (hmul x).symm.trans (hg ⟨x, hx⟩)⟩

private theorem exists_mul_eq_one_sub_of_mem_rightSingularIdeal {R : Type*} [Ring R]
    [IsRightSelfInjective R] {z : R} (hz : z ∈ rightSingularIdeal R) :
    ∃ u : R, u * (1 - z) = 1 := by
  rw [mem_rightSingularIdeal_iff] at hz
  have hker : LinearMap.ker (opMulLeft (1 - z)) = ⊥ :=
    TauCeti.isEssential_iff.mp hz _ <| (Submodule.eq_bot_iff _).mpr fun a ⟨hza, hla⟩ ↦ by
      have h1z : (1 - z) * a = 0 := hla
      calc a = (1 - z) * a + z * a := by noncomm_ring
        _ = 0 := by rw [h1z, mem_rightAnnihilator.mp hza z rfl, add_zero]
  obtain ⟨g, hg⟩ := Module.Injective.out (opMulLeft (1 - z))
    (LinearMap.ker_eq_bot.mp hker) LinearMap.id
  have hmul : ∀ a : R, g a = g 1 * a := fun a ↦ by
    simpa [MulOpposite.smul_eq_mul_unop] using g.map_smul (MulOpposite.op a) (1 : R)
  exact ⟨g 1, by calc g 1 * (1 - z) = g (1 - z) := (hmul (1 - z)).symm
    _ = g (opMulLeft (1 - z) 1) := by simp [opMulLeft]
    _ = 1 := hg 1⟩

private theorem isUnit_one_sub_of_mem_rightSingularIdeal {R : Type*} [Ring R]
    [IsRightSelfInjective R] {z : R} (hz : z ∈ rightSingularIdeal R) : IsUnit (1 - z) := by
  obtain ⟨u, hu⟩ := exists_mul_eq_one_sub_of_mem_rightSingularIdeal hz
  obtain ⟨v, hv⟩ := exists_mul_eq_one_sub_of_mem_rightSingularIdeal
    (neg_mem ((rightSingularIdeal R).mul_mem_left u hz))
  have hu_eq : 1 - -(u * z) = u := by rw [sub_neg_eq_add, ← hu]; noncomm_ring
  rw [hu_eq] at hv
  have hvu : v = 1 - z := by calc v = v * (u * (1 - z)) := by rw [hu, mul_one]
    _ = (v * u) * (1 - z) := (mul_assoc _ _ _).symm
    _ = 1 - z := by rw [hv, one_mul]
  exact ⟨⟨1 - z, u, hvu ▸ hv, hu⟩, rfl⟩

/-- **Utumi--Faith radical equality**: over any right self-injective ring `R`, the Jacobson
radical coincides with the right singular ideal (`Ring.jacobson R = Ring.rightSingularIdeal R`). -/
theorem jacobson_eq_rightSingularIdeal {R : Type*} [Ring R] [IsRightSelfInjective R] :
    Ring.jacobson R = rightSingularIdeal R := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_rightSingularIdeal_iff, TauCeti.isEssential_iff]; intro K hK
    let φ : K →ₗ[Rᵐᵒᵖ] R := (opMulLeft x).comp K.subtype
    have hφ_inj : Function.Injective φ := LinearMap.ker_eq_bot.mp <|
      (Submodule.eq_bot_iff _).mpr fun k hk ↦ Subtype.ext <| (Submodule.mem_bot Rᵐᵒᵖ).mp <|
        hK ▸ Submodule.mem_inf.mpr ⟨mem_rightAnnihilator.mpr fun _ h ↦ h ▸ (hk : x * k.1 = 0), k.2⟩
    let e : K ≃ₗ[Rᵐᵒᵖ] LinearMap.range φ := LinearEquiv.ofInjective φ hφ_inj
    obtain ⟨c, hc⟩ := op_linearMap_extend (LinearMap.range φ) (K.subtype ∘ₗ e.symm.toLinearMap)
    have hunit : IsUnit (1 - c * x) := by
      simpa [sub_eq_add_neg, neg_mul] using
        TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx (-c)
    refine (Submodule.eq_bot_iff K).mpr fun k hk ↦ hunit.mul_right_eq_zero.mp ?_
    have hcxk : c * (x * k) = k := by
      have heq : e ⟨k, hk⟩ = ⟨x * k, ⟨⟨k, hk⟩, rfl⟩⟩ := rfl
      simpa [← heq] using hc (x * k) ⟨⟨k, hk⟩, rfl⟩
    calc (1 - c * x) * k = k - c * (x * k) := by noncomm_ring
      _ = 0 := by rw [hcxk, sub_self]
  · refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ ?_
    simpa [sub_eq_add_neg] using
      isUnit_one_sub_of_mem_rightSingularIdeal (neg_mem ((rightSingularIdeal R).mul_mem_left y hx))

/-- **Utumi--Faith von Neumann regularity**: for any right self-injective ring `R`, the quotient
`R ⧸ Ring.jacobson R` is von Neumann regular. -/
theorem isVonNeumannRegular_quotient_jacobson_of_isRightSelfInjective {R : Type*} [Ring R]
    [IsRightSelfInjective R] : IsVonNeumannRegular (R ⧸ Ring.jacobson R) := by
  refine isVonNeumannRegular_iff.mpr fun ā ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ā
  let K₀ : Submodule Rᵐᵒᵖ R := rightAnnihilator ({a} : Set R)
  obtain ⟨B, -, hBmax⟩ := zorn_le_nonempty₀ {B : Submodule Rᵐᵒᵖ R | Disjoint K₀ B}
    (fun c hcS hc _ _ ↦
      ⟨sSup c, hc.directedOn.disjoint_sSup_right.mpr fun _ hL ↦ hcS hL, fun _ hz ↦ le_sSup hz⟩)
    ⊥ disjoint_bot_right
  have hBK : Disjoint K₀ B := hBmax.prop
  have hKB_ess : TauCeti.IsEssential (K₀ ⊔ B) := TauCeti.isEssential_iff.mpr fun L hL ↦ by
    have hdisj : Disjoint K₀ (B ⊔ L) := Submodule.disjoint_def.mpr fun x hxK hxBL ↦ by
      obtain ⟨b, hb, l, hl, rfl⟩ := Submodule.mem_sup.mp hxBL
      have hl_mem : b + l - b ∈ (K₀ ⊔ B) ⊓ L :=
        ⟨sub_mem (Submodule.mem_sup_left hxK) (Submodule.mem_sup_right hb), by simpa using hl⟩
      rw [hL, Submodule.mem_bot, add_sub_cancel_left] at hl_mem; rw [hl_mem, add_zero]
      exact Submodule.disjoint_def.mp hBK b (by simpa [hl_mem] using hxK) hb
    exact le_bot_iff.mp (hL ▸ le_inf ((hBmax.eq_of_le hdisj le_sup_left ▸ le_sup_right).trans
      le_sup_right) le_rfl)
  let φ : B →ₗ[Rᵐᵒᵖ] R := (opMulLeft a).comp B.subtype
  have hφ_inj : Function.Injective φ := LinearMap.ker_eq_bot.mp <|
    (Submodule.eq_bot_iff _).mpr fun b hb ↦ Subtype.ext <| Submodule.disjoint_def.mp hBK b.1
      (mem_rightAnnihilator.mpr fun _ h ↦ h ▸ (hb : a * b.1 = 0)) b.2
  let e : B ≃ₗ[Rᵐᵒᵖ] LinearMap.range φ := LinearEquiv.ofInjective φ hφ_inj
  obtain ⟨c, hc⟩ := op_linearMap_extend (LinearMap.range φ) (B.subtype ∘ₗ e.symm.toLinearMap)
  have hmem_Z : a - a * c * a ∈ rightSingularIdeal R := by
    rw [mem_rightSingularIdeal_iff]
    refine hKB_ess.mono (sup_le (fun k hk ↦ mem_rightAnnihilator.mpr ?_)
      (fun b hb ↦ mem_rightAnnihilator.mpr ?_))
    · rintro _ rfl
      calc (a - a * c * a) * k = a * k - a * c * (a * k) := by noncomm_ring
        _ = 0 := by rw [mem_rightAnnihilator.mp hk a rfl, mul_zero, sub_self]
    · rintro _ rfl; have heq : e ⟨b, hb⟩ = ⟨a * b, ⟨⟨b, hb⟩, rfl⟩⟩ := rfl
      have hcab : c * (a * b) = b := by simpa [← heq] using hc (a * b) ⟨⟨b, hb⟩, rfl⟩
      calc (a - a * c * a) * b = a * b - a * (c * (a * b)) := by noncomm_ring
        _ = 0 := by rw [hcab, sub_self]
  rw [← jacobson_eq_rightSingularIdeal] at hmem_Z; refine ⟨Ideal.Quotient.mk _ c, ?_⟩
  rw [← map_mul, ← map_mul]; exact (sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr hmem_Z)).symm

/-- Every left Noetherian von Neumann regular ring is semisimple Artinian. -/
theorem isSemisimpleRing_of_isVonNeumannRegular_of_isNoetherianRing {R : Type*} [Ring R]
    [IsNoetherianRing R] [IsVonNeumannRegular R] : IsSemisimpleRing R :=
  (isSemisimpleRing_iff_isVonNeumannRegular_and_isNoetherianRing R).mpr
    ⟨inferInstance, inferInstance⟩

/-- Every right Noetherian von Neumann regular ring (`IsNoetherianRing Rᵐᵒᵖ`) is semisimple
Artinian. -/
theorem isSemisimpleRing_of_isVonNeumannRegular_of_isNoetherianRing_op {R : Type*} [Ring R]
    [IsNoetherianRing Rᵐᵒᵖ] [IsVonNeumannRegular R] : IsSemisimpleRing R := by
  have : IsVonNeumannRegular Rᵐᵒᵖ := isVonNeumannRegular_iff.mpr fun a ↦ by
    obtain ⟨x, hx⟩ := IsVonNeumannRegular.exists_mul_self a.unop
    exact ⟨MulOpposite.op x, MulOpposite.unop_injective (by simpa [mul_assoc] using hx)⟩
  exact isSemisimpleRing_mulOpposite_iff.mp
    isSemisimpleRing_of_isVonNeumannRegular_of_isNoetherianRing

end UtumiFaith

/-! ### Simple-module embeddings over semiprimary left self-injective rings -/

section SemiprimaryCogenerator

private theorem exists_isSimpleModule_submodule_of_isSemiprimaryRing
    (A : Type u) [Ring A] [IsSemiprimaryRing A]
    (Q : Type v) [AddCommGroup Q] [Module A Q] [Nontrivial Q] :
    ∃ T : Submodule A Q, IsSimpleModule A T := by
  classical
  set J := Ring.jacobson A
  have hex : ∃ m : ℕ, J ^ m • (⊤ : Submodule A Q) = ⊥ :=
    let ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := A)
    ⟨N, by rw [hN, Ideal.zero_eq_bot, Submodule.bot_smul]⟩
  have hm0 : Nat.find hex ≠ 0 := fun h0 ↦ top_ne_bot <| by
    have hbot := h0 ▸ Nat.find_spec hex
    rwa [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hbot
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  let P : Submodule A Q := J ^ k • (⊤ : Submodule A Q)
  have hP_ne : P ≠ ⊥ := Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self k)
  have hJP_bot : J ^ (k + 1) • (⊤ : Submodule A Q) = ⊥ := by
    change J ^ k.succ • ⊤ = ⊥; rw [← hk]; exact Nat.find_spec hex
  have hP_tor : Module.IsTorsionBySet A P J := fun p r ↦ Subtype.ext <| by
    have hmem : r.1 • p.1 ∈ J ^ (k + 1) • (⊤ : Submodule A Q) := by
      rw [Ideal.IsTwoSided.pow_succ, Submodule.mul_smul]; exact Submodule.smul_mem_smul r.2 p.2
    rwa [hJP_bot, Submodule.mem_bot] at hmem
  have : IsSemisimpleModule A P :=
    let _ := hP_tor.module; hP_tor.isSemisimpleModule_iff.mp inferInstance
  have : Nontrivial P := P.nontrivial_iff_ne_bot.mpr hP_ne
  obtain ⟨T₀, hT₀, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule A P)).resolve_left top_ne_bot
  have := isSimpleModule_iff_isAtom.mpr hT₀
  exact ⟨T₀.map P.subtype,
    IsSimpleModule.congr (T₀.equivMapOfInjective P.subtype P.injective_subtype).symm⟩

private theorem isSimpleModule_and_isEssential_socle_of_isSemiprimaryRing
    {A : Type u} [Ring A] [IsSemiprimaryRing A] {Q : Type v} [AddCommGroup Q] [Module A Q]
    [Module.Injective A Q] (hQ : TauCeti.IsIndecomposableModule A Q) :
    IsSimpleModule A (TauCeti.socle A Q) ∧ TauCeti.IsEssential (TauCeti.socle A Q) := by
  have := hQ.nontrivial
  obtain ⟨S, hS⟩ := exists_isSimpleModule_submodule_of_isSemiprimaryRing A Q
  have hsoc_eq : TauCeti.socle A Q = S := le_antisymm (TauCeti.socle_le fun T hT ↦ le_of_eq
    (@TauCeti.IsIndecomposableModule.eq_of_isSimpleModule A Q _ _ _ _ hQ T S hT hS))
    (TauCeti.le_socle hS)
  have hSimp : IsSimpleModule A (TauCeti.socle A Q) := hsoc_eq ▸ hS
  have : Nontrivial (TauCeti.socle A Q) := IsSimpleModule.nontrivial A _
  exact ⟨hSimp,
    hQ.isEssential_of_ne_bot ((TauCeti.socle A Q).nontrivial_iff_ne_bot.mp inferInstance)⟩

private theorem nonempty_linearEquiv_iff_socle_of_isSemiprimaryRing
    {A : Type u} [Ring A] [IsSemiprimaryRing A] {Q₁ Q₂ : Type v} [AddCommGroup Q₁] [Module A Q₁]
    [AddCommGroup Q₂] [Module A Q₂] [Module.Injective A Q₁] [Module.Injective A Q₂]
    (hQ₁ : TauCeti.IsIndecomposableModule A Q₁) (hQ₂ : TauCeti.IsIndecomposableModule A Q₂) :
    Nonempty (Q₁ ≃ₗ[A] Q₂) ↔ Nonempty (TauCeti.socle A Q₁ ≃ₗ[A] TauCeti.socle A Q₂) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨TauCeti.socleEquiv e⟩, fun ⟨α⟩ ↦ ?_⟩
  have hEss₁ := (isSimpleModule_and_isEssential_socle_of_isSemiprimaryRing hQ₁).2
  have hEss₂ := (isSimpleModule_and_isEssential_socle_of_isSemiprimaryRing hQ₂).2
  have hs₁ : TauCeti.IsEssential (LinearMap.range (TauCeti.socle A Q₁).subtype) := by
    rw [Submodule.range_subtype]; exact hEss₁
  let g : TauCeti.socle A Q₁ →ₗ[A] Q₂ := (TauCeti.socle A Q₂).subtype ∘ₗ α.toLinearMap
  obtain ⟨h, hh⟩ := Module.Injective.out (TauCeti.socle A Q₁).subtype
    (TauCeti.socle A Q₁).injective_subtype g
  have h_inj : Function.Injective h := hs₁.injective_of_injective_comp
    ((LinearMap.ext hh : h ∘ₗ (TauCeti.socle A Q₁).subtype = g) ▸
      (TauCeti.socle A Q₂).injective_subtype.comp α.injective)
  obtain ⟨σ, hσ⟩ := Module.Injective.out h h_inj LinearMap.id
  have hrange : TauCeti.IsEssential (LinearMap.range h) := hEss₂.mono fun y hy ↦
    ⟨(TauCeti.socle A Q₁).subtype (α.symm ⟨y, hy⟩), by simpa [g] using hh (α.symm ⟨y, hy⟩)⟩
  have hσ_inj : Function.Injective σ := hrange.injective_of_injective_comp
    (by rw [show σ ∘ₗ h = LinearMap.id from LinearMap.ext hσ]; exact Function.injective_id)
  exact ⟨LinearEquiv.ofBijective h ⟨h_inj, fun y ↦ ⟨σ y, hσ_inj (by simpa using hσ (σ y))⟩⟩⟩

private theorem isPrimitiveIdempotent_of_isLocalRing_corner {A : Type*} [Ring A] {e : A}
    (he : IsIdempotentElem e) [IsLocalRing he.Corner] : TauCeti.IsPrimitiveIdempotent e := by
  have hne : e ≠ 0 := fun h0 ↦ one_ne_zero (α := he.Corner) (Subtype.ext (by simp [h0]))
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq he hne fun f hf hef hfe ↦ ?_
  let fc : he.Corner := ⟨f, (Subsemigroup.mem_corner_iff he).mpr ⟨hef, hfe⟩⟩
  have hfc : IsIdempotentElem fc := Subtype.ext hf.eq
  exact (IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hfc).imp
    (congrArg Subtype.val) (congrArg Subtype.val)

private theorem nonempty_linearEquiv_span_singleton_iff_top_of_isSemiprimaryRing
    {A : Type u} [Ring A] [IsSemiprimaryRing A] {e₁ e₂ : A}
    (h₁ : TauCeti.IsPrimitiveIdempotent e₁) (h₂ : TauCeti.IsPrimitiveIdempotent e₂) :
    Nonempty ((Ideal.span {e₁} : Ideal A) ≃ₗ[A] (Ideal.span {e₂} : Ideal A)) ↔
      Nonempty (((Ideal.span {e₁} : Ideal A) ⧸
          Ring.jacobson A • (⊤ : Submodule A (Ideal.span {e₁} : Ideal A))) ≃ₗ[A]
        ((Ideal.span {e₂} : Ideal A) ⧸
          Ring.jacobson A • (⊤ : Submodule A (Ideal.span {e₂} : Ideal A)))) := by
  have := h₁.isIdempotentElem.projective_span_singleton
  have := h₂.isIdempotentElem.projective_span_singleton
  have hS₁ := TauCeti.isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp
    h₁.isIndecomposableModule
  have hS₂ := TauCeti.isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp
    h₂.isIndecomposableModule
  have : Nontrivial ((Ideal.span {e₂} : Ideal A) ⧸
      Ring.jacobson A • (⊤ : Submodule A (Ideal.span {e₂} : Ideal A))) :=
    IsSimpleModule.nontrivial A _
  refine ⟨fun ⟨φ⟩ ↦ ⟨h₁.isIndecomposableModule.quotientJacobsonEquivOfSurjective _
    ((Ring.jacobson A • (⊤ : Submodule A (Ideal.span {e₂} : Ideal A))).mkQ ∘ₗ φ.toLinearMap)
    ((Submodule.mkQ_surjective _).comp φ.surjective)⟩, fun ⟨ψ⟩ ↦ ?_⟩
  obtain ⟨φ, -⟩ := (h₁.isIndecomposableModule.isProjectiveCover_of_surjective _
    (ψ.toLinearMap ∘ₗ (Ring.jacobson A • (⊤ : Submodule A (Ideal.span {e₁} : Ideal A))).mkQ)
    (ψ.surjective.comp (Submodule.mkQ_surjective _))).exists_linearEquiv
    (h₂.isIndecomposableModule.isProjectiveCover_of_surjective _ _ (Submodule.mkQ_surjective _))
  exact ⟨φ⟩

/-- **Semiprimary Nakayama embedding theorem**: over any semiprimary left self-injective ring
`A`, every simple left `A`-module embeds `A`-linearly into `A`. -/
theorem exists_injective_linearMap_of_isSimpleModule_of_isSemiprimaryRing
    (A : Type u) [Ring A] [IsSemiprimaryRing A] [IsLeftSelfInjective A]
    (S : Type v) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃ f : S →ₗ[A] A, Function.Injective f := by
  classical
  obtain ⟨n, e, he, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := A)
  have hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i) := fun i ↦
    have := hloc i; isPrimitiveIdempotent_of_isLocalRing_corner (he.idem i)
  let I (i : Fin n) : Ideal A := Ideal.span {e i}
  have : ∀ i, Module.Injective A (I i) := fun i ↦ (he.idem i).moduleInjective_span_singleton
  have : ∀ i, Module.Projective A (I i) := fun i ↦ (he.idem i).projective_span_singleton
  have : ∀ i, IsSimpleModule A (TauCeti.socle A (I i)) := fun i ↦
    (isSimpleModule_and_isEssential_socle_of_isSemiprimaryRing (hprim i).isIndecomposableModule).1
  let s : Setoid (Fin n) :=
    { r := fun i j ↦ Nonempty (I i ≃ₗ[A] I j)
      iseqv := ⟨fun _ ↦ ⟨LinearEquiv.refl A _⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩ }
  have hex : ∀ i : Fin n, ∃ k : Fin n, Nonempty (TauCeti.socle A (I i) ≃ₗ[A]
      (I k ⧸ Ring.jacobson A • (⊤ : Submodule A (I k)))) := fun i ↦
    let ⟨k, f, hf⟩ := he.exists_surjective_of_isSimpleModule (TauCeti.socle A (I i))
    have : Nontrivial (TauCeti.socle A (I i)) := IsSimpleModule.nontrivial A _
    ⟨k, ⟨((hprim k).isIndecomposableModule.quotientJacobsonEquivOfSurjective _ f hf).symm⟩⟩
  choose idx hidx using hex
  let φ : Quotient s → Quotient s := Quotient.map' idx fun i j hij ↦ by
    obtain ⟨α⟩ := (nonempty_linearEquiv_iff_socle_of_isSemiprimaryRing
      (hprim i).isIndecomposableModule (hprim j).isIndecomposableModule).mp hij
    obtain ⟨β₁⟩ := hidx i; obtain ⟨β₂⟩ := hidx j
    exact (nonempty_linearEquiv_span_singleton_iff_top_of_isSemiprimaryRing
      (hprim (idx i)) (hprim (idx j))).mpr ⟨β₁.symm.trans (α.trans β₂)⟩
  have hφ_inj : Function.Injective φ := Quotient.ind₂ fun i j hij ↦ Quotient.sound <| by
    obtain ⟨γ⟩ := (nonempty_linearEquiv_span_singleton_iff_top_of_isSemiprimaryRing
      (hprim (idx i)) (hprim (idx j))).mp (Quotient.exact hij)
    obtain ⟨β₁⟩ := hidx i; obtain ⟨β₂⟩ := hidx j
    exact (nonempty_linearEquiv_iff_socle_of_isSemiprimaryRing (hprim i).isIndecomposableModule
      (hprim j).isIndecomposableModule).mpr ⟨β₁.trans (γ.trans β₂.symm)⟩
  have : Finite (Quotient s) := Finite.of_surjective Quotient.mk'' Quotient.mk''_surjective
  obtain ⟨k, f, hf⟩ := he.exists_surjective_of_isSimpleModule S
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.mp hφ_inj) (Quotient.mk'' k)
  obtain ⟨i, rfl⟩ := Quotient.mk''_surjective q
  obtain ⟨γ⟩ := (nonempty_linearEquiv_span_singleton_iff_top_of_isSemiprimaryRing
    (hprim (idx i)) (hprim k)).mp (Quotient.exact hq)
  obtain ⟨β⟩ := hidx i
  let α := ((hprim k).isIndecomposableModule.quotientJacobsonEquivOfSurjective S f hf).symm.trans
    (γ.symm.trans β.symm)
  exact ⟨(I i).subtype ∘ₗ (TauCeti.socle A (I i)).subtype ∘ₗ α.toLinearMap,
    Subtype.val_injective.comp (Subtype.val_injective.comp α.injective)⟩

end SemiprimaryCogenerator

/-! ### Faith's one-sided Noetherian + one-sided self-injective theorems -/

section FaithTheorems

/-- **Faith's right Noetherian theorem**: every right Noetherian (`IsNoetherianRing Rᵐᵒᵖ`),
right self-injective ring `R` is quasi-Frobenius. -/
theorem IsQuasiFrobenius.of_isNoetherianRing_op_of_isRightSelfInjective {R : Type u} [Ring R]
    [IsNoetherianRing Rᵐᵒᵖ] [IsRightSelfInjective R] : IsQuasiFrobenius R := by
  have : IsNoetherian Rᵐᵒᵖ R := isNoetherian_of_linearEquiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
  have := isVonNeumannRegular_quotient_jacobson_of_isRightSelfInjective (R := R)
  have : IsNoetherianRing (R ⧸ Ring.jacobson R)ᵐᵒᵖ :=
    have : IsNoetherianRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) := isNoetherianRing_of_surjective Rᵐᵒᵖ _
      (Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ)) Ideal.Quotient.mk_surjective
    isNoetherianRing_of_ringEquiv _ (TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv R)
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_of_isVonNeumannRegular_of_isNoetherianRing_op
  have hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := fun x hx ↦ by
    rw [jacobson_eq_rightSingularIdeal, mem_rightSingularIdeal_iff] at hx
    let A : ℕ →o Submodule Rᵐᵒᵖ R :=
      { toFun := fun k ↦ rightAnnihilator ({x ^ k} : Set R)
        monotone' := fun m n hmn y hy ↦ mem_rightAnnihilator.mpr fun s hs ↦ by
          rw [Set.mem_singleton_iff.mp hs]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
          rw [add_comm, pow_add, mul_assoc, mem_rightAnnihilator.mp hy (x ^ m) rfl, mul_zero] }
    obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition A
    have hdisj : rightAnnihilator ({x} : Set R) ⊓ Submodule.span Rᵐᵒᵖ ({x ^ n} : Set R) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun y ⟨hyx, hyn⟩ ↦ by
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hyn; obtain ⟨r, rfl⟩ := hyn
        rw [MulOpposite.smul_eq_mul_unop]
        have hr_mem : r.unop ∈ A (n + 1) := mem_rightAnnihilator.mpr fun _ h ↦ h ▸ by
          rw [pow_succ', mul_assoc]; exact mem_rightAnnihilator.mp hyx x rfl
        rw [← hn (n + 1) (Nat.le_succ n)] at hr_mem; exact mem_rightAnnihilator.mp hr_mem _ rfl
    exact ⟨n, (Submodule.mem_bot Rᵐᵒᵖ).mp ((TauCeti.isEssential_iff.mp hx _ hdisj) ▸
      Submodule.mem_span_singleton_self (x ^ n))⟩
  have hJop_le : Ring.jacobson Rᵐᵒᵖ ≤ Ring.upperNilradical Rᵐᵒᵖ :=
    Ring.le_upperNilradical_of_forall_isNilpotent fun X hX ↦
      let ⟨n, hn⟩ := hnil X.unop (TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hX)
      ⟨n, MulOpposite.unop_injective (by simpa using hn)⟩
  have hJop_nil : IsNilpotent (Ring.jacobson Rᵐᵒᵖ) :=
    let ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_upperNilradical Rᵐᵒᵖ
    ⟨n, eq_bot_iff.mpr ((Ideal.pow_right_mono hJop_le n).trans (by rw [hn, Ideal.zero_eq_bot]))⟩
  have : IsSemiprimaryRing Rᵐᵒᵖ :=
    ⟨(TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff R).mpr hss, hJop_nil⟩
  have : IsArtinianRing Rᵐᵒᵖ :=
    isArtinianRing_iff.mpr (IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance)
  exact of_isArtinianRing_op_of_isRightSelfInjective

private lemma not_isNoetherian_pi_nat {R : Type u} [Ring R] {H : ℕ → Type*}
    [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)] [∀ n, Nontrivial (H n)] :
    ¬ IsNoetherian R (∀ n : ℕ, H n) := by
  classical
  intro _
  let U : ℕ →o Submodule R (∀ n : ℕ, H n) :=
    { toFun := fun m ↦ { carrier := {f | ∀ n ≥ m, f n = 0}
                         add_mem' := fun ha hb n hn ↦ by simp [ha n hn, hb n hn]
                         zero_mem' := fun _ _ ↦ rfl
                         smul_mem' := fun r f hf n hn ↦ by simp [hf n hn] }
      monotone' := fun _ _ hm f hf n hn ↦ hf n (le_trans hm hn) }
  obtain ⟨m, hm⟩ := WellFoundedGT.monotone_chain_condition U
  obtain ⟨h₀, hh₀⟩ := exists_ne (0 : H m)
  have hmem : (Pi.single m h₀ : ∀ n, H n) ∈ U (m + 1) := fun n hn ↦
    Pi.single_eq_of_ne (by omega) h₀
  rw [← hm (m + 1) (Nat.le_succ m)] at hmem; exact hh₀ (by simpa using hmem m le_rfl)

private lemma isTwoSided_pow {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    ∀ k : ℕ, (I ^ k).IsTwoSided
  | 0 => by rw [Submodule.pow_zero, Ideal.one_eq_top]; infer_instance
  | k + 1 => by have := isTwoSided_pow I k; rw [Submodule.pow_succ]; infer_instance

private def jacobsonPowRightSubmodule (R : Type u) [Ring R] (m : ℕ) : Submodule Rᵐᵒᵖ R where
  carrier := ((Ring.jacobson R ^ m : Ideal R) : Set R)
  add_mem' := (Ring.jacobson R ^ m).add_mem
  zero_mem' := (Ring.jacobson R ^ m).zero_mem
  smul_mem' c {_} hx := have := isTwoSided_pow (Ring.jacobson R) m
    (Ring.jacobson R ^ m).mul_mem_right c.unop hx

private lemma dfinsupp_smul_single {A : Type*} [Semiring A] {ι : Type*} [DecidableEq ι]
    {F : ι → Type*} [∀ i, AddCommMonoid (F i)] [∀ i, Module A (F i)] (r : A) (i : ι) (v : F i) :
    r • (DFinsupp.single i v : Π₀ j, F j) = DFinsupp.single i (r • v) := by
  ext j; obtain rfl | hj := eq_or_ne j i <;> [simp; simp [DFinsupp.single_eq_of_ne hj]]

private noncomputable def dfinsuppSumLinearMap {A : Type*} [Ring A] {ι : Type*} [DecidableEq ι]
    {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)]
    {N : Type*} [AddCommGroup N] [Module A N] (g : ∀ i, F i →ₗ[A] N) : (Π₀ i, F i) →ₗ[A] N where
  toFun := DFinsupp.lsum ℕ g
  map_add' x y := map_add _ x y
  map_smul' r x := by
    classical
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha i v f _ _ ih => rw [smul_add, dfinsupp_smul_single, map_add, map_add, smul_add, ih]; simp

private def dfinsuppSingleMap {A : Type*} [Ring A] {ι : Type*} [DecidableEq ι]
    {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)] (i : ι) :
    F i →ₗ[A] (Π₀ j, F j) where
  toFun v := DFinsupp.single i v
  map_add' _ _ := DFinsupp.single_add i _ _
  map_smul' r v := (dfinsupp_smul_single r i v).symm

private lemma finite_of_isSemisimpleModule_of_noetherian_hom {R : Type u} [Ring R]
    [IsSemiprimaryRing R] [IsRightSelfInjective R] {M : Type u} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [IsSemisimpleModule Rᵐᵒᵖ M]
    (hNoeth : IsNoetherian R (M →ₗ[Rᵐᵒᵖ] R)) : Module.Finite Rᵐᵒᵖ M := by
  classical
  have : IsSemiprimaryRing Rᵐᵒᵖ := inferInstance
  have : SMulCommClass Rᵐᵒᵖ R R := ⟨fun a r x ↦ by
    simp only [MulOpposite.smul_eq_mul_unop, smul_eq_mul, mul_assoc]⟩
  by_contra hnot_fin
  obtain ⟨s, eqv, -, hsimple⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp Rᵐᵒᵖ M
  have hs_inf : Infinite s := not_finite_iff_infinite.mp fun _ ↦ hnot_fin <| by
    let _ := Fintype.ofFinite s
    have : ∀ m : s, Module.Finite Rᵐᵒᵖ m.1 := fun m ↦ have := hsimple m; inferInstance
    have : Module.Finite Rᵐᵒᵖ (Π₀ m : s, m.1) :=
      Module.Finite.equiv (DirectSum.linearEquivFunOnFintype Rᵐᵒᵖ s fun m ↦ m.1).symm
    exact Module.Finite.equiv eqv.symm
  let emb : ℕ ↪ s := Infinite.natEmbedding s
  let e_op : Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] R := (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
  have hS_nontriv : ∀ n, Nontrivial ((emb n).1 →ₗ[Rᵐᵒᵖ] R) := fun n ↦ by
    have := hsimple (emb n); have : Nontrivial (emb n).1 := IsSimpleModule.nontrivial Rᵐᵒᵖ _
    obtain ⟨j, hj⟩ :=
      exists_injective_linearMap_of_isSimpleModule_of_isSemiprimaryRing Rᵐᵒᵖ (emb n).1
    obtain ⟨x, hx⟩ := exists_ne (0 : (emb n).1)
    exact ⟨⟨e_op.toLinearMap ∘ₗ j, 0, fun h0 ↦ hx <| (e_op.injective.comp hj)
      ((LinearMap.congr_fun h0 x).trans (map_zero (e_op.toLinearMap ∘ₗ j)).symm)⟩⟩
  let ls (n : ℕ) : (emb n).1 →ₗ[Rᵐᵒᵖ] (Π₀ m : s, m.1) :=
    dfinsuppSingleMap (A := Rᵐᵒᵖ) (F := fun m : s ↦ m.1) (emb n)
  let sumMap := dfinsuppSumLinearMap ls
  have hsum_apply : ∀ (x : Π₀ k : ℕ, (emb k).1) (n : ℕ), sumMap x (emb n) = x n := fun x n ↦ by
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha k v f _ _ ih =>
      rw [map_add, DFinsupp.add_apply, ih,
        show sumMap (DFinsupp.single k v) = ls k v from DFinsupp.lsum_single ℕ ls k v,
        DFinsupp.add_apply]
      obtain rfl | hkn := eq_or_ne k n
      · simp [ls, dfinsuppSingleMap]
      · simp [ls, dfinsuppSingleMap, hkn]
  have hsum_inj : Function.Injective sumMap := (injective_iff_map_eq_zero sumMap).mpr fun x hx ↦
    DFinsupp.ext fun n ↦ (hsum_apply x n).symm.trans (by rw [hx]; rfl)
  let ι : (Π₀ n : ℕ, (emb n).1) →ₗ[Rᵐᵒᵖ] M := eqv.symm.toLinearMap ∘ₗ sumMap
  have hι_inj : Function.Injective ι := eqv.symm.injective.comp hsum_inj
  let Ψ : (M →ₗ[Rᵐᵒᵖ] R) →ₗ[R] (∀ n : ℕ, ((emb n).1 →ₗ[Rᵐᵒᵖ] R)) :=
    { toFun := fun f n ↦ f ∘ₗ ι ∘ₗ dfinsuppSingleMap (A := Rᵐᵒᵖ) (F := fun k ↦ (emb k).1) n
      map_add' := fun _ _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  have hΨ_surj : Function.Surjective Ψ := fun g ↦ by
    obtain ⟨f, hf⟩ := Module.Injective.out ι hι_inj (dfinsuppSumLinearMap g)
    refine ⟨f, funext fun n ↦ LinearMap.ext fun v ↦ ?_⟩
    change f (ι (DFinsupp.single n v)) = g n v; rw [hf]; exact DFinsupp.lsum_single ℕ g n v
  exact not_isNoetherian_pi_nat (R := R) (H := fun n ↦ (emb n).1 →ₗ[Rᵐᵒᵖ] R)
    (isNoetherian_of_surjective Ψ (LinearMap.range_eq_top.mpr hΨ_surj))

private lemma isSemisimpleModule_quot_jacobson_pow (R : Type u) [Ring R] [IsSemiprimaryRing R]
    (k : ℕ) : IsSemisimpleModule Rᵐᵒᵖ (jacobsonPowRightSubmodule R k ⧸
      (jacobsonPowRightSubmodule R (k + 1)).comap (jacobsonPowRightSubmodule R k).subtype) := by
  have : IsSemiprimaryRing Rᵐᵒᵖ := inferInstance
  have hQ_tor : Module.IsTorsionBySet Rᵐᵒᵖ (jacobsonPowRightSubmodule R k ⧸
      (jacobsonPowRightSubmodule R (k + 1)).comap (jacobsonPowRightSubmodule R k).subtype)
      (Ring.jacobson Rᵐᵒᵖ) := (Module.isTorsionBySet_quotient_iff _ _).mpr fun x X hX ↦ by
    change (X • x).1 ∈ (Ring.jacobson R ^ (k + 1) : Ideal R)
    rw [Submodule.pow_succ, Submodule.coe_smul_of_tower, MulOpposite.smul_eq_mul_unop]
    exact Ideal.mul_mem_mul x.2 (TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hX)
  let _ := hQ_tor.module; exact hQ_tor.isSemisimpleModule_iff.mp inferInstance

private lemma finite_jacobson_pow_quot_of_isNoetherianRing_of_isRightSelfInjective
    {R : Type u} [Ring R] [IsNoetherianRing R] [IsRightSelfInjective R] [IsSemiprimaryRing R]
    (k : ℕ) : Module.Finite Rᵐᵒᵖ (jacobsonPowRightSubmodule R k ⧸
      (jacobsonPowRightSubmodule R (k + 1)).comap (jacobsonPowRightSubmodule R k).subtype) := by
  let P := jacobsonPowRightSubmodule R; let Q := P k ⧸ (P (k + 1)).comap (P k).subtype
  have hQ_ss : IsSemisimpleModule Rᵐᵒᵖ Q := isSemisimpleModule_quot_jacobson_pow R k
  let L : Ideal R := leftAnnihilator ((Ring.jacobson R ^ (k + 1) : Ideal R) : Set R)
  have : SMulCommClass Rᵐᵒᵖ R R := ⟨fun a r x ↦ by
    simp only [MulOpposite.smul_eq_mul_unop, smul_eq_mul, mul_assoc]⟩
  let Φ : L →ₗ[R] (Q →ₗ[Rᵐᵒᵖ] R) :=
    { toFun := fun r ↦ ((P (k + 1)).comap (P k).subtype).liftQ
        { toFun := fun x ↦ r.1 * x.1, map_add' := fun _ _ ↦ mul_add r.1 _ _
          map_smul' := fun c x ↦ by
            change r.1 * (c • x).1 = c • (r.1 * x.1)
            simp only [Submodule.coe_smul_of_tower, MulOpposite.smul_eq_mul_unop, mul_assoc] }
        fun x hx ↦ mem_leftAnnihilator.mp r.2 x.1 hx
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact add_mul _ _ x.1
      map_smul' := fun s _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact mul_assoc s _ x.1 }
  have hΦ_surj : Function.Surjective Φ := fun f ↦ by
    obtain ⟨r, hr⟩ := op_linearMap_extend (P k) (f.comp ((P (k + 1)).comap (P k).subtype).mkQ)
    have hle : Ring.jacobson R ^ (k + 1) ≤ Ring.jacobson R ^ k := by
      rw [Submodule.pow_succ]; exact Ideal.mul_le_left
    have hr_mem : r ∈ L := mem_leftAnnihilator.mpr fun y hy ↦ by
      have hyk : y ∈ P k := hle hy
      have hq0 : ((P (k + 1)).comap (P k).subtype).mkQ ⟨y, hyk⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hy
      exact (hr y hyk).trans (by change f _ = 0; rw [hq0, f.map_zero])
    refine ⟨⟨r, hr_mem⟩, LinearMap.ext fun q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact hr x.1 x.2
  exact finite_of_isSemisimpleModule_of_noetherian_hom
    (isNoetherian_of_surjective Φ (LinearMap.range_eq_top.mpr hΦ_surj))

/-- **Faith's left Noetherian right self-injective theorem**: every left Noetherian, right
self-injective ring `R` is quasi-Frobenius. -/
theorem IsQuasiFrobenius.of_isNoetherianRing_of_isRightSelfInjective {R : Type u} [Ring R]
    [IsNoetherianRing R] [IsRightSelfInjective R] : IsQuasiFrobenius R := by
  have := isVonNeumannRegular_quotient_jacobson_of_isRightSelfInjective (R := R)
  have : IsNoetherianRing (R ⧸ Ring.jacobson R) := isNoetherianRing_of_surjective R _
    (Ideal.Quotient.mk (Ring.jacobson R)) Ideal.Quotient.mk_surjective
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_of_isVonNeumannRegular_of_isNoetherianRing
  set J := Ring.jacobson R; have hJ_two : ∀ m : ℕ, (J ^ m).IsTwoSided := isTwoSided_pow J
  let L : ℕ →o Ideal R :=
    { toFun := fun k ↦ { carrier := (rightAnnihilator ((J ^ k : Ideal R) : Set R) : Set R)
                         add_mem' := (rightAnnihilator ((J ^ k : Ideal R) : Set R)).add_mem
                         zero_mem' := (rightAnnihilator ((J ^ k : Ideal R) : Set R)).zero_mem
                         smul_mem' := fun r {x} hx ↦ mem_rightAnnihilator.mpr fun s hs ↦ by
                           have := hJ_two k; rw [smul_eq_mul, ← mul_assoc]
                           exact mem_rightAnnihilator.mp hx (s * r) ((J ^ k).mul_mem_right r hs) }
      monotone' := fun _ _ hk _ hx ↦ mem_rightAnnihilator.mpr fun s hs ↦
        mem_rightAnnihilator.mp hx s (Ideal.pow_le_pow_right hk hs) }
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition L
  have hJ_pow : J ^ n = J ^ (n + 1) := by
    have hr_eq : rightAnnihilator ((J ^ n : Ideal R) : Set R) =
        rightAnnihilator ((J ^ (n + 1) : Ideal R) : Set R) := by
      ext x; exact Set.ext_iff.mp (congrArg SetLike.coe (hn (n + 1) (Nat.le_succ n))) x
    rw [← leftAnnihilator_rightAnnihilator_eq_of_fg (IsNoetherian.noetherian (J ^ n)),
      ← leftAnnihilator_rightAnnihilator_eq_of_fg (IsNoetherian.noetherian (J ^ (n + 1))), hr_eq]
  have hJn_bot : J ^ n = ⊥ :=
    Submodule.FG.eq_bot_of_le_jacobson_smul (IsNoetherian.noetherian (J ^ n)) <| by
      rw [Ideal.smul_eq_mul, ← Ideal.IsTwoSided.pow_succ, ← hJ_pow]
  have : IsSemiprimaryRing R := ⟨hss, ⟨n, by rwa [Ideal.zero_eq_bot]⟩⟩
  have : IsArtinianRing R :=
    isArtinianRing_iff.mpr (IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance)
  let P := jacobsonPowRightSubmodule R
  have hP_antitone : ∀ m, P (m + 1) ≤ P m := fun m _ hx ↦
    (by rw [Submodule.pow_succ]; exact Ideal.mul_le_left : J ^ (m + 1) ≤ J ^ m) hx
  have hArt_down : ∀ d k : ℕ, k + d = n → IsArtinian Rᵐᵒᵖ (P k) := fun d ↦ by
    induction d with
    | zero =>
      intro k hk
      have hPk : P k = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
        change x ∈ J ^ k at hx; rw [show k = n from hk, hJn_bot] at hx; exact Ideal.mem_bot.mp hx
      have : Subsingleton (P k) := by rw [hPk]; infer_instance
      infer_instance
    | succ d ih =>
      intro k hk
      have := isSemisimpleModule_quot_jacobson_pow R k
      have hQ_art : IsArtinian Rᵐᵒᵖ (P k ⧸ (P (k + 1)).comap (P k).subtype) :=
        (IsSemisimpleModule.finite_tfae.out 1 3).mp
          (finite_jacobson_pow_quot_of_isNoetherianRing_of_isRightSelfInjective (R := R) k)
      have hPk1_art : IsArtinian Rᵐᵒᵖ (P (k + 1)) := ih (k + 1) (by omega)
      have hSub_art : IsArtinian Rᵐᵒᵖ ((P (k + 1)).comap (P k).subtype) :=
        isArtinian_of_linearEquiv ((((P (k + 1)).comap (P k).subtype).equivMapOfInjective
          (P k).subtype (P k).injective_subtype).trans (LinearEquiv.ofEq _ _ (by
            rw [Submodule.map_comap_subtype, inf_of_le_right (hP_antitone k)]))).symm
      exact (isArtinian_iff_submodule_quotient ((P (k + 1)).comap (P k).subtype)).mpr
        ⟨hSub_art, hQ_art⟩
  have : IsArtinian Rᵐᵒᵖ (P 0) := hArt_down n 0 (zero_add n)
  have : IsArtinian Rᵐᵒᵖ R := isArtinian_of_linearEquiv ((LinearEquiv.ofEq _ _ (eq_top_iff.mpr
    fun _ _ ↦ by change _ ∈ J ^ 0; rw [Submodule.pow_zero, Ideal.one_eq_top]
                 exact Submodule.mem_top : P 0 = ⊤)).trans Submodule.topEquiv)
  have : IsArtinianRing Rᵐᵒᵖ := isArtinian_of_linearEquiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ)
  exact of_isArtinianRing_op_of_isRightSelfInjective

/-- **Faith's left Noetherian left self-injective theorem**: every left Noetherian, left
self-injective ring `R` is quasi-Frobenius. -/
theorem IsQuasiFrobenius.of_isNoetherianRing_of_isLeftSelfInjective {R : Type u} [Ring R]
    [IsNoetherianRing R] [IsLeftSelfInjective R] : IsQuasiFrobenius R := by
  have : IsNoetherianRing (Rᵐᵒᵖ)ᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)
  have : IsRightSelfInjective Rᵐᵒᵖ := isRightSelfInjective_mulOpposite_iff.mpr inferInstance
  exact isQuasiFrobenius_mulOpposite_iff.mp
    (of_isNoetherianRing_op_of_isRightSelfInjective (R := Rᵐᵒᵖ))

/-- **Faith's right Noetherian left self-injective theorem**: every right Noetherian
(`IsNoetherianRing Rᵐᵒᵖ`), left self-injective ring `R` is quasi-Frobenius. -/
theorem IsQuasiFrobenius.of_isNoetherianRing_op_of_isLeftSelfInjective {R : Type u} [Ring R]
    [IsNoetherianRing Rᵐᵒᵖ] [IsLeftSelfInjective R] : IsQuasiFrobenius R := by
  have : IsRightSelfInjective Rᵐᵒᵖ := isRightSelfInjective_mulOpposite_iff.mpr inferInstance
  exact isQuasiFrobenius_mulOpposite_iff.mp
    (of_isNoetherianRing_of_isRightSelfInjective (R := Rᵐᵒᵖ))

/-- **Faith's five-way equivalence**: a ring `R` is quasi-Frobenius if and only if it is one-sided
Noetherian and one-sided self-injective on either pair of sides. -/
theorem isQuasiFrobenius_faith_tfae (R : Type u) [Ring R] :
    List.TFAE
      [IsQuasiFrobenius R, IsNoetherianRing R ∧ IsLeftSelfInjective R,
       IsNoetherianRing Rᵐᵒᵖ ∧ IsRightSelfInjective R, IsNoetherianRing R ∧ IsRightSelfInjective R,
       IsNoetherianRing Rᵐᵒᵖ ∧ IsLeftSelfInjective R] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨IsQuasiFrobenius.isNoetherianRing R, inferInstance⟩
  tfae_have 2 → 1 := fun ⟨_, _⟩ ↦ IsQuasiFrobenius.of_isNoetherianRing_of_isLeftSelfInjective
  tfae_have 1 → 3 := fun _ ↦ ⟨IsQuasiFrobenius.isNoetherianRing_op R, inferInstance⟩
  tfae_have 3 → 1 := fun ⟨_, _⟩ ↦ IsQuasiFrobenius.of_isNoetherianRing_op_of_isRightSelfInjective
  tfae_have 1 → 4 := fun _ ↦ ⟨IsQuasiFrobenius.isNoetherianRing R, inferInstance⟩
  tfae_have 4 → 1 := fun ⟨_, _⟩ ↦ IsQuasiFrobenius.of_isNoetherianRing_of_isRightSelfInjective
  tfae_have 1 → 5 := fun _ ↦ ⟨IsQuasiFrobenius.isNoetherianRing_op R, inferInstance⟩
  tfae_have 5 → 1 := fun ⟨_, _⟩ ↦ IsQuasiFrobenius.of_isNoetherianRing_op_of_isLeftSelfInjective
  tfae_finish

end FaithTheorems

end Ring

/-! ### Osofsky's commutative perfect self-injective theorem -/

namespace CommRing

section OsofskyLocal

private lemma isEssential_and_isSimpleModule_socle_of_isTNilpotent_of_isLeftSelfInjective
    {S : Type u} [CommRing S] [IsLocalRing S] [Ring.IsLeftSelfInjective S]
    (hm : (IsLocalRing.maximalIdeal S).IsTNilpotent) :
    TauCeti.IsEssential (TauCeti.socle S S) ∧ IsSimpleModule S (TauCeti.socle S S) := by
  let m := IsLocalRing.maximalIdeal S
  have hsoc_eq : m.socle S = TauCeti.socle S S := IsLocalRing.socle_maximalIdeal_eq_socle S S
  have hEss : TauCeti.IsEssential (m.socle S) := TauCeti.isEssential_iff.mpr fun K hK ↦ by
    by_contra hK_ne
    have : Nontrivial K := K.nontrivial_iff_ne_bot.mpr hK_ne
    obtain ⟨x, hx0, hxann⟩ := hm.exists_annihilator_ne_zero (M := K)
    have hx_mem : x.1 ∈ m.socle S ⊓ K := ⟨fun a ha ↦ congrArg Subtype.val (hxann a ha), x.2⟩
    rw [hK, Submodule.mem_bot] at hx_mem; exact hx0 (Subtype.ext hx_mem)
  have hInd : TauCeti.IsIndecomposableModule S S :=
    (TauCeti.isIndecomposableModule_self_iff S).mpr
      ⟨inferInstance, fun e he ↦ IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he⟩
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEss.ne_bot
  have hspan_simple : ∀ {y : S}, y ∈ m.socle S → y ≠ 0 →
      IsSimpleModule S (Submodule.span S ({y} : Set S)) := fun {y} hy hy0 ↦ by
    let p := LinearMap.toSpanSingleton S S y
    have hker : LinearMap.ker p = m :=
      ((Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal S)).le_iff_eq fun htop ↦
        hy0 (by simpa [p] using (htop ▸ Submodule.mem_top : (1 : S) ∈ LinearMap.ker p))).mp
        fun a ha ↦ LinearMap.mem_ker.mpr (by simpa [p] using hy a ha)
    have : IsSimpleModule S (S ⧸ m) := isSimpleModule_iff_isCoatom.mpr
      (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal S))
    exact IsSimpleModule.congr (((Submodule.quotEquivOfEq _ _ hker.symm).trans
      p.quotKerEquivRange).trans (LinearEquiv.ofEq _ _
        (LinearMap.span_singleton_eq_range S S y).symm)).symm
  have hs₀_simple := hspan_simple hs₀ hs₀_ne
  have hsoc_span : m.socle S = Submodule.span S ({s₀} : Set S) := le_antisymm (fun y hy ↦ by
    by_cases hy0 : y = 0; · exact hy0 ▸ Submodule.zero_mem _
    exact (@TauCeti.IsIndecomposableModule.eq_of_isSimpleModule S S _ _ _ _ hInd
      (Submodule.span S {y}) (Submodule.span S {s₀}) (hspan_simple hy hy0) hs₀_simple) ▸
      Submodule.mem_span_singleton_self y) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs₀))
  rw [← hsoc_eq]; exact ⟨hEss, hsoc_span ▸ hs₀_simple⟩

private lemma left_linearMap_extend {S : Type*} [CommRing S] [Ring.IsLeftSelfInjective S]
    (I : Ideal S) (f : I →ₗ[S] S) :
    ∃ w : S, ∀ (x : S) (hx : x ∈ I), x * w = f ⟨x, hx⟩ := by
  obtain ⟨g, hg⟩ := Ring.IsLeftSelfInjective.baer_self I f
  exact ⟨g 1, fun x hx ↦ (by simpa [smul_eq_mul] using g.map_smul x (1 : S) :
    g x = x * g 1).symm.trans (hg x hx)⟩

private lemma finiteDimensional_quot_maximalIdeal_smul_top {S : Type u} [CommRing S] [IsLocalRing S]
    [Ring.IsLeftSelfInjective S] (hm : (IsLocalRing.maximalIdeal S).IsTNilpotent) :
    let m := IsLocalRing.maximalIdeal S
    let _ : Field (S ⧸ m) := Ideal.Quotient.field m
    FiniteDimensional (S ⧸ m) (m ⧸ (m • (⊤ : Submodule S m))) := by
  intro m instField; let k := S ⧸ m
  obtain ⟨_, hSoc_simple⟩ :=
    isEssential_and_isSimpleModule_socle_of_isTNilpotent_of_isLeftSelfInjective hm
  have : IsSimpleModule S (m.socle S) := (IsLocalRing.socle_maximalIdeal_eq_socle S S) ▸ hSoc_simple
  have := IsSimpleModule.nontrivial S (m.socle S); obtain ⟨s₀, hs₀⟩ := exists_ne (0 : m.socle S)
  let πSoc : S →ₗ[S] m.socle S := LinearMap.toSpanSingleton S (m.socle S) s₀
  have hπSoc_ker : LinearMap.ker πSoc = m :=
    ((Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal S)).le_iff_eq fun htop ↦
      hs₀ (by simpa [πSoc] using (htop ▸ Submodule.mem_top : (1 : S) ∈ LinearMap.ker πSoc))).mp
      fun a ha ↦ LinearMap.mem_ker.mpr (Subtype.ext (Ideal.mem_socle_iff.mp s₀.2 a ha))
  let eSoc : k ≃ₗ[S] m.socle S := (Submodule.quotEquivOfEq _ _ hπSoc_ker.symm).trans
    (πSoc.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective S hs₀))
  let V := m ⧸ (m • (⊤ : Submodule S m))
  let W := (m ^ 2).socle S ⧸ ((m.socle S).comap ((m ^ 2).socle S).subtype)
  have hW_tor : Module.IsTorsionBySet S W m := (Module.isTorsionBySet_quotient_iff _ _).mpr
    fun w a ha b hb ↦ by
      change b * (a * w.1) = 0; rw [← mul_assoc]; exact w.2 (b * a) (sq m ▸ Ideal.mul_mem_mul hb ha)
  let _ : Module k W := hW_tor.module
  let mulSoc : m →ₗ[S] (m ^ 2).socle S →ₗ[S] m.socle S :=
    { toFun := fun x ↦
        { toFun := fun w ↦ ⟨x.1 * w.1, fun a ha ↦ by
            change a * (x.1 * w.1) = 0; rw [← mul_assoc]
            exact w.2 (a * x.1) (sq m ▸ Ideal.mul_mem_mul ha x.2)⟩
          map_add' := fun _ _ ↦ Subtype.ext (mul_add x.1 _ _)
          map_smul' := fun r w ↦ Subtype.ext (by change x.1 * (r * w.1) = r * (x.1 * w.1); ring) }
      map_add' := fun _ _ ↦ LinearMap.ext fun w ↦ Subtype.ext (add_mul _ _ w.1)
      map_smul' := fun r x ↦ LinearMap.ext fun w ↦ Subtype.ext
        (by change (r * x.1) * w.1 = r * (x.1 * w.1); ring) }
  let pairS_pt (x : m) : W →ₗ[S] k := ((m.socle S).comap ((m ^ 2).socle S).subtype).liftQ
    (eSoc.symm.toLinearMap ∘ₗ mulSoc x) fun w hw ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, eSoc.symm.map_eq_zero_iff]
      refine Subtype.ext ?_; change x.1 * w.1 = 0
      simpa [smul_eq_mul] using Ideal.mem_socle_iff.mp hw x.1 x.2
  have hpairS_pt (x : m) (w : (m ^ 2).socle S) :
      pairS_pt x (Submodule.Quotient.mk w) = eSoc.symm (mulSoc x w) := rfl
  let pairS : V →ₗ[S] W →ₗ[S] k := (m • (⊤ : Submodule S m)).liftQ
    { toFun := pairS_pt
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [hpairS_pt, LinearMap.add_apply, hpairS_pt, hpairS_pt, mulSoc.map_add,
          LinearMap.add_apply, eSoc.symm.map_add]
      map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [LinearMap.smul_apply, hpairS_pt, hpairS_pt, mulSoc.map_smul, LinearMap.smul_apply,
          eSoc.symm.map_smul]; rfl }
    (Submodule.smul_le.mpr fun a ha x _ ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun q ↦ by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change pairS_pt (a • x) (Submodule.Quotient.mk w) = 0
      rw [hpairS_pt, eSoc.symm.map_eq_zero_iff]
      refine Subtype.ext ?_; change (a * x.1) * w.1 = 0
      exact w.2 (a * x.1) (sq m ▸ Ideal.mul_mem_mul ha x.2))
  let pairK : V →ₗ[k] W →ₗ[k] k :=
    { toFun := fun v ↦ { toFun := fun w ↦ pairS v w, map_add' := (pairS v).map_add
                         map_smul' := fun c w ↦ by
                           obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
                           change pairS v (Ideal.Quotient.mk m r • w) = _
                           rw [hW_tor.mk_smul r w, (pairS v).map_smul]; rfl }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ by
        change pairS (v₁ + v₂) w = pairS v₁ w + pairS v₂ w
        rw [pairS.map_add, LinearMap.add_apply]
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        change pairS (Ideal.Quotient.mk m r • v) w = _; rw [show (Ideal.Quotient.mk m r • v : V) =
          r • v from rfl, pairS.map_smul]; rfl }
  let α : W →ₗ[k] Module.Dual k V := pairK.flip; let β : V →ₗ[k] Module.Dual k W := pairK
  let liftDual {U : Submodule S S} {Q : Type u} [AddCommGroup Q] [Module S Q] [Module k Q]
      (q : U →ₗ[S] Q) (hq : ∀ (r : S) (u : U), Ideal.Quotient.mk m r • q u = q (r • u))
      (ψ : Module.Dual k Q) : U →ₗ[S] S :=
    { toFun := fun u ↦ (eSoc (ψ (q u))).1
      map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add, Submodule.coe_add]
      map_smul' := fun r u ↦ by
        rw [← hq r u, ψ.map_smul, show (Ideal.Quotient.mk m r • ψ (q u) : k) = r • ψ (q u) from
          rfl, eSoc.map_smul]; rfl }
  have hα_surj : Function.Surjective α := fun φ ↦ by
    obtain ⟨w, hw⟩ := left_linearMap_extend m
      (liftDual (m • (⊤ : Submodule S m)).mkQ (fun _ _ ↦ rfl) φ)
    have hw_soc : w ∈ (m ^ 2).socle S := Ideal.mem_socle_iff.mpr fun a ha ↦ by
      rw [sq] at ha; refine Submodule.mul_induction_on ha (fun a₁ ha₁ a₂ ha₂ ↦ ?_)
        (fun _ _ hu hv ↦ by rw [smul_eq_mul, add_mul, ← smul_eq_mul, ← smul_eq_mul, hu, hv,
          add_zero])
      rw [smul_eq_mul, mul_assoc]
      exact Ideal.mem_socle_iff.mp (by rw [hw a₂ ha₂]; exact (eSoc _).2 : a₂ * w ∈ m.socle S)
        a₁ ha₁
    refine ⟨Submodule.Quotient.mk ⟨w, hw_soc⟩, LinearMap.ext fun v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change pairS (Submodule.Quotient.mk x) (Submodule.Quotient.mk ⟨w, hw_soc⟩) = _
    rw [show pairS (Submodule.Quotient.mk x) (Submodule.Quotient.mk ⟨w, hw_soc⟩) =
      eSoc.symm (mulSoc x ⟨w, hw_soc⟩) from rfl, show mulSoc x ⟨w, hw_soc⟩ =
      eSoc (φ (Submodule.Quotient.mk x)) from Subtype.ext (hw x.1 x.2), eSoc.symm_apply_apply]
  have hβ_surj : Function.Surjective β := fun ψ ↦ by
    let g₀ := liftDual ((m.socle S).comap ((m ^ 2).socle S).subtype).mkQ
      (fun r _ ↦ hW_tor.mk_smul r _) ψ
    obtain ⟨x, hx⟩ := left_linearMap_extend ((m ^ 2).socle S) g₀
    have hx_mem : x ∈ m := by
      by_contra hxnot
      have hs₀_m2 := Ideal.socle_antitone S (sq m ▸ Ideal.mul_le_left) s₀.2
      have hq0 : (Submodule.Quotient.mk ⟨s₀.1, hs₀_m2⟩ : W) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr s₀.2
      exact hs₀ (Subtype.ext ((IsLocalRing.notMem_maximalIdeal.mp hxnot).mul_left_eq_zero.mp
        ((hx s₀.1 hs₀_m2).trans (by simp [g₀, liftDual, hq0]))))
    refine ⟨Submodule.Quotient.mk ⟨x, hx_mem⟩, LinearMap.ext fun w ↦ ?_⟩
    obtain ⟨w', rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have hmul : mulSoc ⟨x, hx_mem⟩ w' = eSoc (ψ (Submodule.Quotient.mk w')) := Subtype.ext <| by
      change x * w'.1 = _; rw [mul_comm, hx w'.1 w'.2]; rfl
    change pairS (Submodule.Quotient.mk ⟨x, hx_mem⟩) (Submodule.Quotient.mk w') = _
    rw [show pairS (Submodule.Quotient.mk ⟨x, hx_mem⟩) (Submodule.Quotient.mk w') =
      eSoc.symm (mulSoc ⟨x, hx_mem⟩ w') from rfl, hmul, eSoc.symm_apply_apply]
  by_contra hnot
  have hV_inf : Cardinal.aleph0 ≤ Module.rank k V := by
    rwa [FiniteDimensional, ← Module.rank_lt_aleph0_iff, not_lt] at hnot
  have h1 : Module.rank k V < Module.rank k (Module.Dual k V) := rank_lt_rank_dual hV_inf
  have h2 := α.rank_le_of_surjective hα_surj
  have h3 : Module.rank k W < Module.rank k (Module.Dual k W) :=
    rank_lt_rank_dual (hV_inf.trans (h1.le.trans h2))
  exact lt_irrefl _ (h1.trans (h2.trans_lt (h3.trans_le (β.rank_le_of_surjective hβ_surj))))

/-- **Osofsky's local theorem**: a commutative local self-injective ring with T-nilpotent maximal
ideal is Artinian and quasi-Frobenius. -/
theorem isQuasiFrobenius_of_isLocalRing_of_isTNilpotent_of_isLeftSelfInjective
    {S : Type u} [CommRing S] [IsLocalRing S] [Ring.IsLeftSelfInjective S]
    (hm : (IsLocalRing.maximalIdeal S).IsTNilpotent) : Ring.IsQuasiFrobenius S := by
  classical
  let m := IsLocalRing.maximalIdeal S; let _ : Field (S ⧸ m) := Ideal.Quotient.field m
  have := finiteDimensional_quot_maximalIdeal_smul_top hm
  have hm_fg : m.FG := by
    obtain ⟨t, ht⟩ := Module.finite_def.mp (inferInstance :
      Module.Finite (S ⧸ m) (m ⧸ (m • (⊤ : Submodule S m))))
    choose lift hlift using fun v : t ↦
      Submodule.Quotient.mk_surjective (m • (⊤ : Submodule S m)) v.1
    let I₀ : Submodule S m := Submodule.span S (Set.range lift)
    have htop_q : m • (⊤ : Submodule S (m ⧸ I₀)) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I₀ z
      obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (ht ▸ Submodule.mem_top :
        (Submodule.Quotient.mk y : m ⧸ (m • (⊤ : Submodule S m))) ∈
          Submodule.span (S ⧸ m) (t : Set (m ⧸ (m • (⊤ : Submodule S m)))))
      choose r hr using fun v : t ↦ Ideal.Quotient.mk_surjective (c v.1)
      let y₀ : m := ∑ v : t, r v • lift v
      have hdiff_V : (Submodule.Quotient.mk (y - y₀) : m ⧸ (m • (⊤ : Submodule S m))) = 0 := by
        rw [Submodule.Quotient.mk_sub, sub_eq_zero, ← hc, show (Submodule.Quotient.mk y₀ :
            m ⧸ (m • (⊤ : Submodule S m))) = ∑ v : t, c v.1 • v.1 from by
          simp only [y₀, ← Submodule.mkQ_apply, map_sum, map_smul]
          exact Finset.sum_congr rfl fun v _ ↦ by
            rw [Submodule.mkQ_apply, show r v • Submodule.Quotient.mk (lift v) =
              Ideal.Quotient.mk m (r v) • (Submodule.Quotient.mk (lift v) :
                m ⧸ (m • (⊤ : Submodule S m))) from rfl, hr v, hlift v],
          Finset.sum_coe_sort t (fun a ↦ c a • a)]
      have hmap : Submodule.map I₀.mkQ (m • (⊤ : Submodule S m)) ≤ m • (⊤ : Submodule S (m ⧸ I₀)) :=
        by rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      rw [show (Submodule.Quotient.mk y : m ⧸ I₀) = Submodule.Quotient.mk (y - y₀) from by
        rw [Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero I₀).mpr
          (Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ (r v)
            (Submodule.subset_span ⟨v, rfl⟩)), sub_zero]]
      exact hmap (Submodule.mem_map_of_mem ((Submodule.Quotient.mk_eq_zero _).mp hdiff_V))
    have : Subsingleton (m ⧸ I₀) := hm.nakayama htop_q
    have hI₀_top : I₀ = ⊤ := eq_top_iff.mpr fun _ _ ↦
      (Submodule.Quotient.mk_eq_zero I₀).mp (Subsingleton.elim _ 0)
    exact Submodule.map_subtype_top m ▸ Submodule.FG.map m.subtype
      ⟨Finset.univ.image lift, by simp [← hI₀_top, I₀, Finset.coe_image]⟩
  have hm_nil : IsNilpotent m := (Ideal.FG.isNilpotent_iff_le_nilradical hm_fg).mpr fun x hx ↦
    mem_nilradical.mpr (hm.isNil x hx)
  have hjac_eq : Ring.jacobson S = m := by
    rw [← Ideal.jacobson_bot]; exact IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top
  have : IsSemiprimaryRing S :=
    ⟨(Ideal.quotEquivOfEq hjac_eq).symm.isSemisimpleRing, hjac_eq ▸ hm_nil⟩
  have : IsNoetherianRing S :=
    IsSemiprimaryRing.isNoetherianRing_iff_jacobson_fg.mpr (hjac_eq ▸ hm_fg)
  have : IsArtinianRing S := isArtinianRing_iff.mpr
    (IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp (inferInstance : IsNoetherian S S))
  exact isQuasiFrobenius_iff.mpr ⟨inferInstance, inferInstance⟩

end OsofskyLocal

/-- **Osofsky's commutative perfect self-injective theorem**: every commutative left perfect,
left self-injective ring is quasi-Frobenius (hence Artinian and Noetherian). -/
theorem isQuasiFrobenius_of_isLeftPerfect_of_isLeftSelfInjective {R : Type u} [CommRing R]
    [Ring.IsLeftPerfect R] [Ring.IsLeftSelfInjective R] : Ring.IsQuasiFrobenius R := by
  obtain ⟨n, S, hComm, hLoc, hTNil, ⟨e⟩⟩ :=
    ((Ring.isLeftPerfect_tfae R).out 1 6).mp ‹Ring.IsLeftPerfect R›
  let _ := hComm; let _ := hLoc; have hS := Ring.isLeftSelfInjective_pi_iff.mp e.isLeftSelfInjective
  have : Ring.IsQuasiFrobenius (∀ i, S i) := Ring.isQuasiFrobenius_pi_iff.mpr fun i ↦ have := hS i
    isQuasiFrobenius_of_isLocalRing_of_isTNilpotent_of_isLeftSelfInjective (hTNil i)
  exact e.symm.isQuasiFrobenius

/-- A commutative ring is quasi-Frobenius if and only if it is left perfect and left
self-injective. -/
theorem isQuasiFrobenius_iff_isLeftPerfect_and_isLeftSelfInjective {R : Type u} [CommRing R] :
    Ring.IsQuasiFrobenius R ↔ Ring.IsLeftPerfect R ∧ Ring.IsLeftSelfInjective R :=
  ⟨fun _ ↦ have := Ring.IsQuasiFrobenius.isSemiprimaryRing R; ⟨inferInstance, inferInstance⟩,
   fun ⟨_, _⟩ ↦ isQuasiFrobenius_of_isLeftPerfect_of_isLeftSelfInjective⟩

end CommRing

/-! ### Concrete nontrivial witnesses -/

namespace Ring

/-- Over `ZMod 4`, the right singular ideal equals `Ideal.span {(2 : ZMod 4)}`. -/
theorem rightSingularIdeal_zmod_four :
    rightSingularIdeal (ZMod 4) = Ideal.span {(2 : ZMod 4)} := by
  rw [← jacobson_eq_rightSingularIdeal]
  refine le_antisymm (by rw [← Ideal.jacobson_bot]; exact sInf_le ⟨bot_le,
    isAtom_span_two_zmod_four.2⟩) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨2, by
        calc (y * (2 : ZMod 4)) ^ 2 = y ^ 2 * (4 : ZMod 4) := by ring
          _ = 0 := by rw [(by decide : (4 : ZMod 4) = 0), mul_zero]⟩)))

/-- Over `ℤ`, the right singular ideal vanishes (`Ring.rightSingularIdeal ℤ = ⊥`). -/
theorem rightSingularIdeal_int : rightSingularIdeal ℤ = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun x hx ↦ by_contra fun hx0 ↦ TauCeti.not_isEssential_bot <|
    (show rightAnnihilator ({x} : Set ℤ) = ⊥ from (Submodule.eq_bot_iff _).mpr fun _ hy ↦
      (mul_eq_zero.mp (mem_rightAnnihilator.mp hy x rfl)).resolve_left hx0) ▸
      mem_rightSingularIdeal_iff.mp hx

/-- **Faith witness (`ZMod 4`)**: `ZMod 4` is nontrivial and not semisimple, and satisfies
`Ring.IsQuasiFrobenius (ZMod 4)` via Faith's theorem
`Ring.IsQuasiFrobenius.of_isNoetherianRing_of_isRightSelfInjective`. -/
theorem isQuasiFrobenius_zmod_four_of_faith : IsQuasiFrobenius (ZMod 4) :=
  have : IsRightSelfInjective (ZMod 4) := CommRing.isLeftSelfInjective_iff_isRightSelfInjective.mp
    (.of_injective moduleInjective_zmod_four)
  IsQuasiFrobenius.of_isNoetherianRing_of_isRightSelfInjective

/-- **Osofsky witness (`ZMod 4`)**: `ZMod 4` satisfies `Ring.IsQuasiFrobenius (ZMod 4)` via
Osofsky's theorem `CommRing.isQuasiFrobenius_of_isLeftPerfect_of_isLeftSelfInjective`. -/
theorem isQuasiFrobenius_zmod_four_of_osofsky : IsQuasiFrobenius (ZMod 4) :=
  have : IsLeftPerfect (ZMod 4) := isLeftPerfect_zmod_four
  have : IsLeftSelfInjective (ZMod 4) := .of_injective moduleInjective_zmod_four
  CommRing.isQuasiFrobenius_of_isLeftPerfect_of_isLeftSelfInjective

/-- **Negative Faith/Utumi witness (`ℤ`)**: the Noetherian ring `ℤ` is not right self-injective
(`¬ Ring.IsRightSelfInjective ℤ`), since Faith's theorem would otherwise force `ℤ` to be
Artinian. -/
theorem not_isRightSelfInjective_int : ¬ IsRightSelfInjective ℤ := fun _ ↦
  have := IsQuasiFrobenius.of_isNoetherianRing_of_isRightSelfInjective (R := ℤ)
  not_isArtinianRing_int inferInstance

end Ring

end
