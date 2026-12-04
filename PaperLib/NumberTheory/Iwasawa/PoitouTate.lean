module

public import PaperLib.RingTheory.DiscreteValuationRing.TorsionHeight
public import PaperLib.RingTheory.Iwasawa.ElementaryUniqueness
public import PaperLib.RingTheory.Iwasawa.MaximalPseudoNull

import PaperLib.RingTheory.Iwasawa.FittingCharacteristic
import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.UFD
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Poitou–Tate Characteristic-Ideal Equivalences, Involution Splitting, and Euler Characteristic

Reusable Iwasawa-theoretic infrastructure connecting four- and five-term global duality exact
sequences, $\pm$-eigenspace decompositions under involutions when $2$ is invertible, and the
$\mathcal{O}$-length Euler characteristic at $X = 0$ over $\mathcal{O}\llbracket X \rrbracket$.

## Main declarations

* `Iwasawa.charDivisor_add_eq_add_of_exact₄`, `Iwasawa.charIdeal_mul_eq_mul_of_exact₄`,
  `Iwasawa.charIdeal_le_iff_of_exact₄`, `Iwasawa.charIdeal_ge_iff_of_exact₄`,
  `Iwasawa.charIdeal_eq_iff_of_exact₄`, `Iwasawa.exact₄_quotient_span_of_exact₅`.
* `Iwasawa.poitouTate_rank_and_torsion_iff`, `Iwasawa.charIdeal_quotient_span_eq_span_coleman`,
  `Iwasawa.poitouTate_mainConjecture_equiv_le`, `Iwasawa.poitouTate_mainConjecture_equiv_ge`,
  `Iwasawa.poitouTate_mainConjecture_equiv_eq`, `Iwasawa.poitouTate_mainConjecture_away_equiv_le`,
  `Iwasawa.poitouTate_mainConjecture_away_equiv_ge`,
  `Iwasawa.poitouTate_mainConjecture_away_equiv_eq`.
* `Iwasawa.involutionPlusSubmodule`, `Iwasawa.involutionMinusSubmodule`,
  `Iwasawa.involutionEigenspaceEquiv`, `Iwasawa.isTorsion_iff_involutionEigenspaces`,
  `Iwasawa.charDivisor_eq_add_involutionEigenspaces`,
  `Iwasawa.charIdeal_eq_mul_involutionEigenspaces`, `Iwasawa.pExponent_eq_max_involution_add_sub`.
* `Iwasawa.isPseudoNull_torsionBy_X_of_charIdeal_eq_span`,
  `Iwasawa.eulerChar_length_enat_eq_addVal_constantCoeff`,
  `Iwasawa.eulerChar_length_eq_addVal_constantCoeff`,
  `Iwasawa.length_quotSMulTop_X_eq_addVal_constantCoeff`,
  `Iwasawa.subsingleton_torsionBy_X_of_isPseudoNullFree`,
  `Iwasawa.length_quotSMulTop_X_eq_addVal_constantCoeff_of_isPseudoNullFree`.
* `Iwasawa.padicInt_poitouTate_mainConjecture_witness`,
  `Iwasawa.padicInt_involutionEigenspaces_witness`, `Iwasawa.padicInt_eulerChar_length_witness`.
-/

public section

open IsLocalRing PowerSeries Submodule
open scoped Pointwise Polynomial PowerSeries

namespace Iwasawa

/-! ### 1. Four-Term Exact Sequence Characteristic Divisor and Ideal Identities -/

section ExactFour

section Noetherian

variable {A M₁ M₂ M₃ M₄ : Type*} [CommRing A] [IsNoetherianRing A]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂] [Module.Finite A M₂]
  [AddCommGroup M₃] [Module A M₃] [Module.Finite A M₃] [AddCommGroup M₄] [Module A M₄]
  {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃} {h : M₃ →ₗ[A] M₄}

/-- **Alternating additivity of characteristic divisors in a four-term exact sequence.** -/
theorem charDivisor_add_eq_add_of_exact₄ (hM₂ : Module.IsTorsion A M₂)
    (hM₃ : Module.IsTorsion A M₃) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    TauCeti.Iwasawa.charDivisor A M₁ + TauCeti.Iwasawa.charDivisor A M₃ =
      TauCeti.Iwasawa.charDivisor A M₂ + TauCeti.Iwasawa.charDivisor A M₄ := by
  have hex₁ : Function.Exact f g.rangeRestrict := fun x ↦ Subtype.ext_iff.trans (hfg x)
  have hex₂ : Function.Exact (LinearMap.range g).subtype h :=
    LinearMap.exact_iff.mpr (hgh.linearMap_ker_eq.trans (Submodule.range_subtype _).symm)
  rw [TauCeti.Iwasawa.charDivisor_eq_add_of_exact hM₂ hex₁ hf g.surjective_rangeRestrict,
    TauCeti.Iwasawa.charDivisor_eq_add_of_exact hM₃ hex₂
      (LinearMap.range g).injective_subtype hh]
  ac_rfl

/-- **Alternating multiplicativity of characteristic ideals in a four-term exact sequence.** -/
theorem charIdeal_mul_eq_mul_of_exact₄ (hM₂ : Module.IsTorsion A M₂)
    (hM₃ : Module.IsTorsion A M₃) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    TauCeti.Iwasawa.charIdeal A M₁ * TauCeti.Iwasawa.charIdeal A M₃ =
      TauCeti.Iwasawa.charIdeal A M₂ * TauCeti.Iwasawa.charIdeal A M₄ := by
  simp only [TauCeti.Iwasawa.charIdeal_def]
  rw [← Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    charDivisor_add_eq_add_of_exact₄ hM₂ hM₃ hf hfg hgh hh,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]

end Noetherian

private lemma principal_ideal_le_iff_of_mul_eq_mul {R : Type*} [CommRing R] [IsDomain R]
    {I₁ I₂ I₃ I₄ : Ideal R} [I₁.IsPrincipal] [I₂.IsPrincipal] [I₃.IsPrincipal] [I₄.IsPrincipal]
    (hI₁ : I₁ ≠ ⊥) (hI₄ : I₄ ≠ ⊥) (hmul : I₁ * I₃ = I₂ * I₄) : I₃ ≤ I₄ ↔ I₂ ≤ I₁ := by
  have hs (J : Ideal R) [J.IsPrincipal] : ∃ a, Ideal.span {a} = J :=
    ⟨_, Submodule.IsPrincipal.span_singleton_generator J⟩
  obtain ⟨a₁, rfl⟩ := hs I₁; obtain ⟨a₂, rfl⟩ := hs I₂
  obtain ⟨a₃, rfl⟩ := hs I₃; obtain ⟨a₄, rfl⟩ := hs I₄
  have ha₁ : a₁ ≠ 0 := fun h0 ↦ hI₁ (by rw [h0, Ideal.span_singleton_eq_bot])
  have ha₄ : a₄ ≠ 0 := fun h0 ↦ hI₄ (by rw [h0, Ideal.span_singleton_eq_bot])
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_span_singleton] at hmul
  obtain ⟨u, hu⟩ := hmul
  rw [Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q * (u : R), mul_right_cancel₀ ha₄ ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  · calc a₂ * a₄ = a₁ * a₃ * (u : R) := hu.symm
      _ = a₁ * (q * (u : R)) * a₄ := by rw [hq]; ring
  · have hc : a₃ * (u : R) = q * a₄ := mul_left_cancel₀ ha₁ (by linear_combination hu + hq * a₄)
    refine ⟨q * (↑u⁻¹ : R), ?_⟩
    calc a₃ = a₃ * (u : R) * (↑u⁻¹ : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = a₄ * (q * (↑u⁻¹ : R)) := by rw [hc]; ring

section Factorial

variable {A M₁ M₂ M₃ M₄ : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [UniqueFactorizationMonoid A]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂] [Module.Finite A M₂]
  [AddCommGroup M₃] [Module A M₃] [Module.Finite A M₃] [AddCommGroup M₄] [Module A M₄]
  {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃} {h : M₃ →ₗ[A] M₄}

/-- Over a Noetherian UFD $A$, in exact $0 \to M_1 \to M_2 \to M_3 \to M_4 \to 0$ of torsion
modules, $\mathrm{char}_A(M_3) \le \mathrm{char}_A(M_4) \iff \mathrm{char}_A(M_2) \le
\mathrm{char}_A(M_1)$. -/
theorem charIdeal_le_iff_of_exact₄ (hM₂ : Module.IsTorsion A M₂)
    (hM₃ : Module.IsTorsion A M₃) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    TauCeti.Iwasawa.charIdeal A M₃ ≤ TauCeti.Iwasawa.charIdeal A M₄ ↔
      TauCeti.Iwasawa.charIdeal A M₂ ≤ TauCeti.Iwasawa.charIdeal A M₁ :=
  principal_ideal_le_iff_of_mul_eq_mul TauCeti.Iwasawa.charIdeal_ne_bot
    TauCeti.Iwasawa.charIdeal_ne_bot (charIdeal_mul_eq_mul_of_exact₄ hM₂ hM₃ hf hfg hgh hh)

/-- Reversed characteristic-ideal containment equivalence in a four-term exact sequence. -/
theorem charIdeal_ge_iff_of_exact₄ (hM₂ : Module.IsTorsion A M₂)
    (hM₃ : Module.IsTorsion A M₃) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    TauCeti.Iwasawa.charIdeal A M₄ ≤ TauCeti.Iwasawa.charIdeal A M₃ ↔
      TauCeti.Iwasawa.charIdeal A M₁ ≤ TauCeti.Iwasawa.charIdeal A M₂ :=
  principal_ideal_le_iff_of_mul_eq_mul TauCeti.Iwasawa.charIdeal_ne_bot
    TauCeti.Iwasawa.charIdeal_ne_bot
    (charIdeal_mul_eq_mul_of_exact₄ hM₂ hM₃ hf hfg hgh hh).symm

/-- Characteristic-ideal equality equivalence in a four-term exact sequence. -/
theorem charIdeal_eq_iff_of_exact₄ (hM₂ : Module.IsTorsion A M₂)
    (hM₃ : Module.IsTorsion A M₃) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    TauCeti.Iwasawa.charIdeal A M₃ = TauCeti.Iwasawa.charIdeal A M₄ ↔
      TauCeti.Iwasawa.charIdeal A M₂ = TauCeti.Iwasawa.charIdeal A M₁ := by
  rw [le_antisymm_iff, le_antisymm_iff, charIdeal_le_iff_of_exact₄ hM₂ hM₃ hf hfg hgh hh,
    charIdeal_ge_iff_of_exact₄ hM₂ hM₃ hf hfg hgh hh]

end Factorial
section QuotientSpanOfExactFive

variable {A S_str S_rel H_loc X₁ X₂ : Type*} [CommRing A] [AddCommGroup S_str] [Module A S_str]
  [AddCommGroup S_rel] [Module A S_rel] [AddCommGroup H_loc] [Module A H_loc]
  [AddCommGroup X₁] [Module A X₁] [AddCommGroup X₂] [Module A X₂]

/-- Induced map $(S_{\mathrm{rel}} / A c) \to (H_{\mathrm{loc}} / A \, \mathrm{loc}(c))$. -/
def quotientSpanMap (loc : S_rel →ₗ[A] H_loc) (c : S_rel) :
    (S_rel ⧸ (A ∙ c)) →ₗ[A] (H_loc ⧸ (A ∙ loc c)) :=
  mapQ (A ∙ c) (A ∙ loc c) loc ((span_singleton_le_iff_mem c _).mpr (mem_span_singleton_self _))

/-- Definitional expansion of `Iwasawa.quotientSpanMap`. -/
theorem quotientSpanMap_def (loc : S_rel →ₗ[A] H_loc) (c : S_rel) :
    quotientSpanMap loc c = mapQ (A ∙ c) (A ∙ loc c) loc
      ((span_singleton_le_iff_mem c _).mpr (mem_span_singleton_self (loc c))) := (rfl)

@[simp, grind =]
theorem quotientSpanMap_mk (loc : S_rel →ₗ[A] H_loc) (c s : S_rel) :
    quotientSpanMap loc c (Submodule.Quotient.mk s) = Submodule.Quotient.mk (loc s) := (rfl)

/-- Descended $A$-linear map $(H_{\mathrm{loc}} / A \, \mathrm{loc}(c)) \to X_1$. -/
def quotientSpanLift {loc : S_rel →ₗ[A] H_loc} {δ : H_loc →ₗ[A] X₁}
    (h_loc_δ : Function.Exact loc δ) (c : S_rel) : (H_loc ⧸ (A ∙ loc c)) →ₗ[A] X₁ :=
  liftQ (A ∙ loc c) δ ((span_singleton_le_iff_mem (loc c) _).mpr (h_loc_δ.apply_apply_eq_zero c))

/-- Definitional expansion of `Iwasawa.quotientSpanLift`. -/
theorem quotientSpanLift_def {loc : S_rel →ₗ[A] H_loc} {δ : H_loc →ₗ[A] X₁}
    (h_loc_δ : Function.Exact loc δ) (c : S_rel) :
    quotientSpanLift h_loc_δ c = liftQ (A ∙ loc c) δ
      ((span_singleton_le_iff_mem (loc c) _).mpr (h_loc_δ.apply_apply_eq_zero c)) := (rfl)

@[simp, grind =]
theorem quotientSpanLift_mk {loc : S_rel →ₗ[A] H_loc} {δ : H_loc →ₗ[A] X₁}
    (h_loc_δ : Function.Exact loc δ) (c : S_rel) (y : H_loc) :
    quotientSpanLift h_loc_δ c (Submodule.Quotient.mk y) = δ y := (rfl)

/-- **Induced four-term exact sequence modulo cyclic spans from a five-term exact sequence.** -/
theorem exact₄_quotient_span_of_exact₅ [Subsingleton S_str]
    {i : S_str →ₗ[A] S_rel} {loc : S_rel →ₗ[A] H_loc} {δ : H_loc →ₗ[A] X₁} {π : X₁ →ₗ[A] X₂}
    (h_i_loc : Function.Exact i loc) (h_loc_δ : Function.Exact loc δ)
    (h_δ_π : Function.Exact δ π) (hπ : Function.Surjective π) (c : S_rel) :
    Function.Injective (quotientSpanMap loc c) ∧
      Function.Exact (quotientSpanMap loc c) (quotientSpanLift h_loc_δ c) ∧
      Function.Exact (quotientSpanLift h_loc_δ c) π ∧ Function.Surjective π := by
  have hloc_inj : Function.Injective loc := by
    rw [← LinearMap.ker_eq_bot, h_i_loc.linearMap_ker_eq, Submodule.eq_bot_iff]
    rintro _ ⟨z, rfl⟩; rw [Subsingleton.elim z 0, map_zero]
  refine ⟨?_, ?_, ?_, hπ⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a, ha⟩ := mem_span_singleton.mp
      ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hq))
    rw [← map_smul] at ha
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_span_singleton.mpr ⟨a, hloc_inj ha⟩)
  · intro q; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [quotientSpanLift_mk]; refine ⟨fun hy ↦ ?_, ?_⟩
    · obtain ⟨s, hs⟩ := (h_loc_δ y).mp hy; exact ⟨Submodule.Quotient.mk s, hs ▸ rfl⟩
    · rintro ⟨q₀, hq₀⟩; obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
      obtain ⟨a, ha⟩ := mem_span_singleton.mp ((Submodule.Quotient.eq _).mp hq₀)
      have hy : y = loc (s - a • c) := by rw [map_sub, map_smul, ha, sub_sub_cancel]
      exact hy ▸ h_loc_δ.apply_apply_eq_zero _
  · intro x; refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := (h_δ_π x).mp hx; exact ⟨Submodule.Quotient.mk y, hy ▸ rfl⟩
    · rintro ⟨q, rfl⟩; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact h_δ_π.apply_apply_eq_zero y

end QuotientSpanOfExactFive
end ExactFour

/-! ### 2. Five-Term Poitou–Tate Main-Conjecture Equivalence -/

section PoitouTate

/-- Over an integral domain $A$, any torsion-free $A$-module that is also $A$-torsion is a
subsingleton. -/
theorem subsingleton_of_isTorsion_of_isTorsionFree {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [Module.IsTorsionFree A M] (hM : Module.IsTorsion A M) :
    Subsingleton M := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨⟨r, hr⟩, hrx⟩ := @hM x
  change r • x = 0 at hrx
  have h0 := (Module.isTorsionFree_iff_smul_eq_zero (R := A) (M := M)).mp inferInstance r x hrx
  exact h0.resolve_left (nonZeroDivisors.ne_zero hr)

/-- **Coleman quotient pseudo-isomorphism.**
Over a Noetherian commutative ring $A$, for an injective $A$-linear map
$\mathrm{col} : H_{\mathrm{loc}} \to A$ with pseudo-null cokernel and $y \in H_{\mathrm{loc}}$,
$(H_{\mathrm{loc}} / A y) \to A / (\mathrm{col}(y))$ is injective and a pseudo-isomorphism. -/
theorem isPseudoIsomorphism_colemanQuotient
    {A H_loc : Type*} [CommRing A] [IsNoetherianRing A] [AddCommGroup H_loc] [Module A H_loc]
    {col : H_loc →ₗ[A] A} (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col)) (y : H_loc) :
    Function.Injective (quotientSpanMap col y) ∧
      TauCeti.Iwasawa.IsPseudoIsomorphism (quotientSpanMap col y) := by
  have hinj : Function.Injective (quotientSpanMap col y) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hq))
    rw [← map_smul] at ha
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton.mpr ⟨a, hcol_inj ha⟩)
  refine ⟨hinj, ?_, ?_⟩
  · have : Subsingleton (LinearMap.ker (quotientSpanMap col y)) :=
      Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hinj)
    exact .of_subsingleton
  · let J : Ideal A := A ∙ col y; let R_col := LinearMap.range (quotientSpanMap col y)
    have hJ_le : J ≤ LinearMap.range col := (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨y, rfl⟩
    let ψ : ((A ⧸ J) ⧸ R_col) →ₗ[A] A ⧸ LinearMap.range col :=
      Submodule.liftQ R_col (Submodule.factor hJ_le) <| by
        rintro _ ⟨q, rfl⟩; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]; intro q hq
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective J q
      obtain ⟨z, rfl⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range col)).mp hq
      exact ⟨Submodule.Quotient.mk z, rfl⟩
    exact hcol_coker.of_injective ψ hψ_inj

section RankEquivalence

variable {A S_str S_rel H_loc X₁ X₂ : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [AddCommGroup S_str] [Module A S_str] [AddCommGroup S_rel] [Module A S_rel]
  [Module.Finite A S_rel] [AddCommGroup H_loc] [Module A H_loc]
  [AddCommGroup X₁] [Module A X₁] [AddCommGroup X₂] [Module A X₂]

private lemma torsionFreeRank_range_loc_and_isTorsion_range_δ
    {loc : S_rel →ₗ[A] H_loc} {δ : H_loc →ₗ[A] X₁} (h_loc_δ : Function.Exact loc δ)
    {c : S_rel} {col : H_loc →ₗ[A] A} (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col))
    (hL : col (loc c) ≠ 0) :
    TauCeti.Iwasawa.torsionFreeRank A (LinearMap.range loc) = 1 ∧
      Module.IsTorsion A (LinearMap.range δ) := by
  have : Module.Finite A H_loc := .of_injective col hcol_inj
  have : Subsingleton (LinearMap.ker col) :=
    Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hcol_inj)
  have hcol_pi : TauCeti.Iwasawa.IsPseudoIsomorphism col := ⟨.of_subsingleton, hcol_coker⟩
  have hrank_H : TauCeti.Iwasawa.torsionFreeRank A H_loc = 1 :=
    hcol_pi.torsionFreeRank_eq.trans TauCeti.Iwasawa.torsionFreeRank_self
  have hnot_tors : ¬ Module.IsTorsion A (LinearMap.range loc) := fun htors ↦ by
    obtain ⟨⟨a, ha⟩, hax⟩ := @htors ⟨loc c, ⟨c, rfl⟩⟩
    have hax' : a • loc c = 0 := congrArg Subtype.val hax
    have h0 : a * col (loc c) = 0 := by rw [← smul_eq_mul, ← map_smul, hax', map_zero]
    exact mul_ne_zero (nonZeroDivisors.ne_zero ha) hL h0
  have hrank_pos : TauCeti.Iwasawa.torsionFreeRank A (LinearMap.range loc) ≠ 0 :=
    mt TauCeti.Iwasawa.torsionFreeRank_eq_zero_iff.mp hnot_tors
  have hex_δ : Function.Exact (LinearMap.range loc).subtype δ.rangeRestrict := fun y ↦
    Subtype.ext_iff.trans ((h_loc_δ y).trans ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.2⟩)
  have hsum := TauCeti.Iwasawa.torsionFreeRank_eq_add_of_exact
    (LinearMap.range loc).injective_subtype hex_δ δ.surjective_rangeRestrict
  rw [hrank_H] at hsum
  exact ⟨by omega, TauCeti.Iwasawa.torsionFreeRank_eq_zero_iff.mp (by omega)⟩

/-- **Left rank-torsion equivalence in a five-term Poitou–Tate sequence.** -/
theorem torsionFreeRank_eq_one_iff_isTorsion_of_exact₅
    {i : S_str →ₗ[A] S_rel} {loc : S_rel →ₗ[A] H_loc} {δ : H_loc →ₗ[A] X₁}
    (hi : Function.Injective i) (h_i_loc : Function.Exact i loc)
    (h_loc_δ : Function.Exact loc δ) {c : S_rel} {col : H_loc →ₗ[A] A}
    (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col))
    (hL : col (loc c) ≠ 0) :
    TauCeti.Iwasawa.torsionFreeRank A S_rel = 1 ↔ Module.IsTorsion A S_str := by
  have : Module.Finite A S_str := .of_injective i hi
  obtain ⟨hrank_loc, -⟩ :=
    torsionFreeRank_range_loc_and_isTorsion_range_δ h_loc_δ hcol_inj hcol_coker hL
  have hex : Function.Exact i loc.rangeRestrict := fun s ↦ Subtype.ext_iff.trans (h_i_loc s)
  have hsum := TauCeti.Iwasawa.torsionFreeRank_eq_add_of_exact hi hex loc.surjective_rangeRestrict
  rw [hsum, hrank_loc, ← TauCeti.Iwasawa.torsionFreeRank_eq_zero_iff]; omega

variable [Module.Finite A X₁]

/-- **Right torsion equivalence in a five-term Poitou–Tate sequence.** -/
theorem isTorsion_right_iff_of_exact₅
    {loc : S_rel →ₗ[A] H_loc} {δ : H_loc →ₗ[A] X₁} {π : X₁ →ₗ[A] X₂}
    (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π)
    (hπ : Function.Surjective π) {c : S_rel} {col : H_loc →ₗ[A] A}
    (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col))
    (hL : col (loc c) ≠ 0) :
    Module.IsTorsion A X₂ ↔ Module.IsTorsion A X₁ := by
  have : Module.Finite A X₂ := .of_surjective π hπ
  obtain ⟨-, htors_δ⟩ :=
    torsionFreeRank_range_loc_and_isTorsion_range_δ h_loc_δ hcol_inj hcol_coker hL
  have hex : Function.Exact (LinearMap.range δ).subtype π :=
    LinearMap.exact_iff.mpr (h_δ_π.linearMap_ker_eq.trans (Submodule.range_subtype _).symm)
  have hsum := TauCeti.Iwasawa.torsionFreeRank_eq_add_of_exact
    (LinearMap.range δ).injective_subtype hex hπ
  rw [← TauCeti.Iwasawa.torsionFreeRank_eq_zero_iff,
    ← TauCeti.Iwasawa.torsionFreeRank_eq_zero_iff, hsum,
    htors_δ.torsionFreeRank_eq_zero, zero_add]

/-- **Combined Poitou–Tate rank and torsion equivalence.** -/
theorem poitouTate_rank_and_torsion_iff
    {i : S_str →ₗ[A] S_rel} {loc : S_rel →ₗ[A] H_loc} {δ : H_loc →ₗ[A] X₁}
    {π : X₁ →ₗ[A] X₂} (hi : Function.Injective i) (h_i_loc : Function.Exact i loc)
    (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π)
    (hπ : Function.Surjective π) {c : S_rel} {col : H_loc →ₗ[A] A}
    (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col))
    (hL : col (loc c) ≠ 0) :
    (TauCeti.Iwasawa.torsionFreeRank A S_rel = 1 ∧ Module.IsTorsion A X₂) ↔
      (Module.IsTorsion A S_str ∧ Module.IsTorsion A X₁) :=
  and_congr
    (torsionFreeRank_eq_one_iff_isTorsion_of_exact₅ hi h_i_loc h_loc_δ hcol_inj hcol_coker hL)
    (isTorsion_right_iff_of_exact₅ h_loc_δ h_δ_π hπ hcol_inj hcol_coker hL)

end RankEquivalence

/-- **Characteristic-ideal Coleman bridge.**
Over a Noetherian UFD $A$, if $\mathrm{col} : H_{\mathrm{loc}} \to A$ is injective with
pseudo-null cokernel and $L := \mathrm{col}(\mathrm{loc}(c)) \neq 0$, then
$\mathrm{char}_A(H_{\mathrm{loc}} / A \, \mathrm{loc}(c)) = (L)$. -/
theorem charIdeal_quotient_span_eq_span_coleman
    {A S_rel H_loc : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] [AddCommGroup S_rel] [Module A S_rel]
    [AddCommGroup H_loc] [Module A H_loc] {loc : S_rel →ₗ[A] H_loc} {c : S_rel}
    {col : H_loc →ₗ[A] A} (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col))
    (hL : col (loc c) ≠ 0) :
    TauCeti.Iwasawa.charIdeal A (H_loc ⧸ (A ∙ loc c)) = Ideal.span {col (loc c)} := by
  obtain ⟨-, hpi⟩ := isPseudoIsomorphism_colemanQuotient hcol_inj hcol_coker (loc c)
  exact hpi.charIdeal_eq.trans (TauCeti.Iwasawa.charIdeal_quotient_span_singleton hL)

private lemma map_away_isPrincipal_and_ne_bot {A : Type*} [CommRing A] [IsDomain A]
    {p : A} (hp : p ≠ 0) {I : Ideal A} [I.IsPrincipal] (hI : I ≠ ⊥) :
    (I.map (algebraMap A (Localization.Away p))).IsPrincipal ∧
      I.map (algebraMap A (Localization.Away p)) ≠ ⊥ := by
  have hinj : Function.Injective (algebraMap A (Localization.Away p)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp))
  obtain ⟨g, rfl⟩ : ∃ g, Ideal.span {g} = I := ⟨_, Submodule.IsPrincipal.span_singleton_generator _⟩
  have hg : g ≠ 0 := fun h0 ↦ hI (by rw [h0, Ideal.span_singleton_eq_bot])
  rw [Ideal.map_span, Set.image_singleton]
  refine ⟨⟨algebraMap A (Localization.Away p) g, rfl⟩, ?_⟩
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact fun h0 ↦ hg (hinj (h0.trans (map_zero _).symm))

private lemma poitouTate_iff_of_rel {Q₁ Q₂ R₁ R₂ P₁ P₂ : Prop}
    (hrt : (Q₁ ∧ Q₂) ↔ (R₁ ∧ R₂)) (hrel : R₁ → R₂ → (P₁ ↔ P₂)) :
    (Q₁ ∧ Q₂ ∧ P₁) ↔ (R₁ ∧ R₂ ∧ P₂) :=
  ⟨fun ⟨hq₁, hq₂, hp₁⟩ ↦ let ⟨hr₁, hr₂⟩ := hrt.mp ⟨hq₁, hq₂⟩; ⟨hr₁, hr₂, (hrel hr₁ hr₂).mp hp₁⟩,
    fun ⟨hr₁, hr₂, hp₂⟩ ↦ let ⟨hq₁, hq₂⟩ := hrt.mpr ⟨hr₁, hr₂⟩; ⟨hq₁, hq₂, (hrel hr₁ hr₂).mpr hp₂⟩⟩

section MainConjectureEquivalence

variable {A S_str S_rel H_loc X₁ X₂ : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [UniqueFactorizationMonoid A] [AddCommGroup S_str] [Module A S_str]
  [AddCommGroup S_rel] [Module A S_rel] [AddCommGroup H_loc] [Module A H_loc]
  [AddCommGroup X₁] [Module A X₁] [Module.Finite A X₁] [AddCommGroup X₂] [Module A X₂]
  {i : S_str →ₗ[A] S_rel} {loc : S_rel →ₗ[A] H_loc} {δ : H_loc →ₗ[A] X₁} {π : X₁ →ₗ[A] X₂}
  {c : S_rel} {col : H_loc →ₗ[A] A}

private lemma poitouTate_charIdeal_mul_eq_mul (h_i_loc : Function.Exact i loc)
    (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π) (hπ : Function.Surjective π)
    (hS_sub : Subsingleton S_str) (hX₁ : Module.IsTorsion A X₁) (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col)) (hL : col (loc c) ≠ 0) :
    TauCeti.Iwasawa.charIdeal A (S_rel ⧸ (A ∙ c)) * TauCeti.Iwasawa.charIdeal A X₁ =
      Ideal.span {col (loc c)} * TauCeti.Iwasawa.charIdeal A X₂ := by
  have : Module.Finite A H_loc := .of_injective col hcol_inj
  have : Module.Finite A (H_loc ⧸ (A ∙ loc c)) := .of_surjective _ (Submodule.mkQ_surjective _)
  obtain ⟨hinj_col, -⟩ := isPseudoIsomorphism_colemanQuotient hcol_inj hcol_coker (loc c)
  have hH_tors : Module.IsTorsion A (H_loc ⧸ (A ∙ loc c)) :=
    (Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hL)).of_injective hinj_col
  obtain ⟨hf₄, hfg₄, hgh₄, hh₄⟩ :=
    @exact₄_quotient_span_of_exact₅ A S_str S_rel H_loc X₁ X₂ _ _ _ _ _ _ _ _ _ _ _
      hS_sub i loc δ π h_i_loc h_loc_δ h_δ_π hπ c
  rw [charIdeal_mul_eq_mul_of_exact₄ hH_tors hX₁ hf₄ hfg₄ hgh₄ hh₄,
    charIdeal_quotient_span_eq_span_coleman hcol_inj hcol_coker hL]

private lemma poitouTate_le_and_ge_iff (h_i_loc : Function.Exact i loc)
    (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π) (hπ : Function.Surjective π)
    (hS_sub : Subsingleton S_str) (hX₁ : Module.IsTorsion A X₁) (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col)) (hL : col (loc c) ≠ 0) :
    (TauCeti.Iwasawa.charIdeal A X₂ ≤ TauCeti.Iwasawa.charIdeal A (S_rel ⧸ (A ∙ c)) ↔
      TauCeti.Iwasawa.charIdeal A X₁ ≤ Ideal.span {col (loc c)}) ∧
    (TauCeti.Iwasawa.charIdeal A (S_rel ⧸ (A ∙ c)) ≤ TauCeti.Iwasawa.charIdeal A X₂ ↔
      Ideal.span {col (loc c)} ≤ TauCeti.Iwasawa.charIdeal A X₁) := by
  have hmul := poitouTate_charIdeal_mul_eq_mul
    h_i_loc h_loc_δ h_δ_π hπ hS_sub hX₁ hcol_inj hcol_coker hL
  have hspan_ne : Ideal.span {col (loc c)} ≠ (⊥ : Ideal A) := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  exact ⟨principal_ideal_le_iff_of_mul_eq_mul hspan_ne TauCeti.Iwasawa.charIdeal_ne_bot
      (hmul.symm.trans (mul_comm _ _)),
    principal_ideal_le_iff_of_mul_eq_mul TauCeti.Iwasawa.charIdeal_ne_bot
      TauCeti.Iwasawa.charIdeal_ne_bot ((mul_comm _ _).trans hmul)⟩

private lemma poitouTate_away_le_and_ge_iff (h_i_loc : Function.Exact i loc)
    (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π) (hπ : Function.Surjective π)
    (hS_sub : Subsingleton S_str) (hX₁ : Module.IsTorsion A X₁) (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col))
    (hL : col (loc c) ≠ 0) {p : A} (hp : p ≠ 0) :
    ((TauCeti.Iwasawa.charIdeal A X₂).map (algebraMap A (Localization.Away p)) ≤
        (TauCeti.Iwasawa.charIdeal A (S_rel ⧸ (A ∙ c))).map (algebraMap A (Localization.Away p)) ↔
      (TauCeti.Iwasawa.charIdeal A X₁).map (algebraMap A (Localization.Away p)) ≤
        Ideal.span {algebraMap A (Localization.Away p) (col (loc c))}) ∧
    ((TauCeti.Iwasawa.charIdeal A (S_rel ⧸ (A ∙ c))).map (algebraMap A (Localization.Away p)) ≤
        (TauCeti.Iwasawa.charIdeal A X₂).map (algebraMap A (Localization.Away p)) ↔
      Ideal.span {algebraMap A (Localization.Away p) (col (loc c))} ≤
        (TauCeti.Iwasawa.charIdeal A X₁).map (algebraMap A (Localization.Away p))) := by
  have : IsDomain (Localization.Away p) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp))
  have hspan_ne : Ideal.span {col (loc c)} ≠ (⊥ : Ideal A) := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨_, hne_L⟩ := map_away_isPrincipal_and_ne_bot hp hspan_ne
  obtain ⟨_, hne_S⟩ := map_away_isPrincipal_and_ne_bot hp
    (TauCeti.Iwasawa.charIdeal_ne_bot (A := A) (M := S_rel ⧸ (A ∙ c)))
  obtain ⟨_, hne_X₁⟩ := map_away_isPrincipal_and_ne_bot hp
    (TauCeti.Iwasawa.charIdeal_ne_bot (A := A) (M := X₁))
  obtain ⟨_, hne_X₂⟩ := map_away_isPrincipal_and_ne_bot hp
    (TauCeti.Iwasawa.charIdeal_ne_bot (A := A) (M := X₂))
  have hmul := congrArg (Ideal.map (algebraMap A (Localization.Away p)))
    (poitouTate_charIdeal_mul_eq_mul h_i_loc h_loc_δ h_δ_π hπ hS_sub hX₁ hcol_inj hcol_coker hL)
  rw [Ideal.map_mul, Ideal.map_mul] at hmul
  have hspan_map : (Ideal.span {col (loc c)}).map (algebraMap A (Localization.Away p)) =
      Ideal.span {algebraMap A (Localization.Away p) (col (loc c))} := by
    rw [Ideal.map_span, Set.image_singleton]
  have h₁ := principal_ideal_le_iff_of_mul_eq_mul hne_L hne_S (hmul.symm.trans (mul_comm _ _))
  have h₂ := principal_ideal_le_iff_of_mul_eq_mul hne_X₁ hne_X₂ ((mul_comm _ _).trans hmul)
  rw [hspan_map] at h₁ h₂; exact ⟨h₁, h₂⟩

variable [Module.Finite A S_rel]

/-- **Five-term Poitou–Tate main-conjecture equivalence (`≤` divisibility).** -/
theorem poitouTate_mainConjecture_equiv_le (hi : Function.Injective i)
    (h_i_loc : Function.Exact i loc) (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π)
    (hπ : Function.Surjective π) (hS_str : Module.IsTorsion A S_str → Subsingleton S_str)
    (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col)) (hL : col (loc c) ≠ 0) :
    (TauCeti.Iwasawa.torsionFreeRank A S_rel = 1 ∧ Module.IsTorsion A X₂ ∧
        TauCeti.Iwasawa.charIdeal A X₂ ≤ TauCeti.Iwasawa.charIdeal A (S_rel ⧸ (A ∙ c))) ↔
      (Module.IsTorsion A S_str ∧ Module.IsTorsion A X₁ ∧
        TauCeti.Iwasawa.charIdeal A X₁ ≤ Ideal.span {col (loc c)}) :=
  poitouTate_iff_of_rel
    (poitouTate_rank_and_torsion_iff hi h_i_loc h_loc_δ h_δ_π hπ hcol_inj hcol_coker hL)
    fun hS hX₁ ↦ (poitouTate_le_and_ge_iff h_i_loc h_loc_δ h_δ_π hπ (hS_str hS) hX₁
      hcol_inj hcol_coker hL).1

/-- **Five-term Poitou–Tate main-conjecture equivalence (`≥` divisibility).** -/
theorem poitouTate_mainConjecture_equiv_ge (hi : Function.Injective i)
    (h_i_loc : Function.Exact i loc) (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π)
    (hπ : Function.Surjective π) (hS_str : Module.IsTorsion A S_str → Subsingleton S_str)
    (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col)) (hL : col (loc c) ≠ 0) :
    (TauCeti.Iwasawa.torsionFreeRank A S_rel = 1 ∧ Module.IsTorsion A X₂ ∧
        TauCeti.Iwasawa.charIdeal A (S_rel ⧸ (A ∙ c)) ≤ TauCeti.Iwasawa.charIdeal A X₂) ↔
      (Module.IsTorsion A S_str ∧ Module.IsTorsion A X₁ ∧
        Ideal.span {col (loc c)} ≤ TauCeti.Iwasawa.charIdeal A X₁) :=
  poitouTate_iff_of_rel
    (poitouTate_rank_and_torsion_iff hi h_i_loc h_loc_δ h_δ_π hπ hcol_inj hcol_coker hL)
    fun hS hX₁ ↦ (poitouTate_le_and_ge_iff h_i_loc h_loc_δ h_δ_π hπ (hS_str hS) hX₁
      hcol_inj hcol_coker hL).2

/-- **Five-term Poitou–Tate main-conjecture equivalence (full equality).** -/
theorem poitouTate_mainConjecture_equiv_eq (hi : Function.Injective i)
    (h_i_loc : Function.Exact i loc) (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π)
    (hπ : Function.Surjective π) (hS_str : Module.IsTorsion A S_str → Subsingleton S_str)
    (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col)) (hL : col (loc c) ≠ 0) :
    (TauCeti.Iwasawa.torsionFreeRank A S_rel = 1 ∧ Module.IsTorsion A X₂ ∧
        TauCeti.Iwasawa.charIdeal A X₂ = TauCeti.Iwasawa.charIdeal A (S_rel ⧸ (A ∙ c))) ↔
      (Module.IsTorsion A S_str ∧ Module.IsTorsion A X₁ ∧
        TauCeti.Iwasawa.charIdeal A X₁ = Ideal.span {col (loc c)}) :=
  poitouTate_iff_of_rel
    (poitouTate_rank_and_torsion_iff hi h_i_loc h_loc_δ h_δ_π hπ hcol_inj hcol_coker hL)
    fun hS hX₁ ↦ by
      obtain ⟨h₁, h₂⟩ := poitouTate_le_and_ge_iff h_i_loc h_loc_δ h_δ_π hπ (hS_str hS) hX₁
        hcol_inj hcol_coker hL
      rw [le_antisymm_iff, le_antisymm_iff, h₁, h₂]

/-- **Localized five-term Poitou–Tate equivalence (`≤` after inverting `p ≠ 0`).** -/
theorem poitouTate_mainConjecture_away_equiv_le (hi : Function.Injective i)
    (h_i_loc : Function.Exact i loc) (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π)
    (hπ : Function.Surjective π) (hS_str : Module.IsTorsion A S_str → Subsingleton S_str)
    (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col))
    (hL : col (loc c) ≠ 0) {p : A} (hp : p ≠ 0) :
    (TauCeti.Iwasawa.torsionFreeRank A S_rel = 1 ∧ Module.IsTorsion A X₂ ∧
        (TauCeti.Iwasawa.charIdeal A X₂).map (algebraMap A (Localization.Away p)) ≤
          (TauCeti.Iwasawa.charIdeal A (S_rel ⧸ (A ∙ c))).map
            (algebraMap A (Localization.Away p))) ↔
      (Module.IsTorsion A S_str ∧ Module.IsTorsion A X₁ ∧
        (TauCeti.Iwasawa.charIdeal A X₁).map (algebraMap A (Localization.Away p)) ≤
          Ideal.span {algebraMap A (Localization.Away p) (col (loc c))}) :=
  poitouTate_iff_of_rel
    (poitouTate_rank_and_torsion_iff hi h_i_loc h_loc_δ h_δ_π hπ hcol_inj hcol_coker hL)
    fun hS hX₁ ↦ (poitouTate_away_le_and_ge_iff h_i_loc h_loc_δ h_δ_π hπ (hS_str hS) hX₁
      hcol_inj hcol_coker hL hp).1

/-- **Localized five-term Poitou–Tate equivalence (`≥` after inverting `p ≠ 0`).** -/
theorem poitouTate_mainConjecture_away_equiv_ge (hi : Function.Injective i)
    (h_i_loc : Function.Exact i loc) (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π)
    (hπ : Function.Surjective π) (hS_str : Module.IsTorsion A S_str → Subsingleton S_str)
    (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col))
    (hL : col (loc c) ≠ 0) {p : A} (hp : p ≠ 0) :
    (TauCeti.Iwasawa.torsionFreeRank A S_rel = 1 ∧ Module.IsTorsion A X₂ ∧
        (TauCeti.Iwasawa.charIdeal A (S_rel ⧸ (A ∙ c))).map (algebraMap A (Localization.Away p)) ≤
          (TauCeti.Iwasawa.charIdeal A X₂).map (algebraMap A (Localization.Away p))) ↔
      (Module.IsTorsion A S_str ∧ Module.IsTorsion A X₁ ∧
        Ideal.span {algebraMap A (Localization.Away p) (col (loc c))} ≤
          (TauCeti.Iwasawa.charIdeal A X₁).map (algebraMap A (Localization.Away p))) :=
  poitouTate_iff_of_rel
    (poitouTate_rank_and_torsion_iff hi h_i_loc h_loc_δ h_δ_π hπ hcol_inj hcol_coker hL)
    fun hS hX₁ ↦ (poitouTate_away_le_and_ge_iff h_i_loc h_loc_δ h_δ_π hπ (hS_str hS) hX₁
      hcol_inj hcol_coker hL hp).2

/-- **Localized five-term Poitou–Tate equivalence (`=` after inverting `p ≠ 0`).** -/
theorem poitouTate_mainConjecture_away_equiv_eq (hi : Function.Injective i)
    (h_i_loc : Function.Exact i loc) (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π)
    (hπ : Function.Surjective π) (hS_str : Module.IsTorsion A S_str → Subsingleton S_str)
    (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col))
    (hL : col (loc c) ≠ 0) {p : A} (hp : p ≠ 0) :
    (TauCeti.Iwasawa.torsionFreeRank A S_rel = 1 ∧ Module.IsTorsion A X₂ ∧
        (TauCeti.Iwasawa.charIdeal A X₂).map (algebraMap A (Localization.Away p)) =
          (TauCeti.Iwasawa.charIdeal A (S_rel ⧸ (A ∙ c))).map
            (algebraMap A (Localization.Away p))) ↔
      (Module.IsTorsion A S_str ∧ Module.IsTorsion A X₁ ∧
        (TauCeti.Iwasawa.charIdeal A X₁).map (algebraMap A (Localization.Away p)) =
          Ideal.span {algebraMap A (Localization.Away p) (col (loc c))}) :=
  poitouTate_iff_of_rel
    (poitouTate_rank_and_torsion_iff hi h_i_loc h_loc_δ h_δ_π hπ hcol_inj hcol_coker hL)
    fun hS hX₁ ↦ by
      obtain ⟨h₁, h₂⟩ := poitouTate_away_le_and_ge_iff h_i_loc h_loc_δ h_δ_π hπ (hS_str hS) hX₁
        hcol_inj hcol_coker hL hp
      rw [le_antisymm_iff, le_antisymm_iff, h₁, h₂]

end MainConjectureEquivalence
end PoitouTate

/-! ### 3. Involution `±`-Eigenspace Splitting and Characteristic Ideal Factorization -/

section InvolutionEigenspaces
section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The $+1$-eigenspace $M^+ = \{x \in M \mid \tau(x) = x\}$ of $\tau : M \simeq_R M$. -/
def involutionPlusSubmodule (τ : M ≃ₗ[R] M) : Submodule R M where
  carrier := {x : M | τ x = x}
  add_mem' {x y} hx hy := by change τ (x + y) = x + y; rw [map_add, hx, hy]
  zero_mem' := map_zero τ
  smul_mem' r {x} hx := by change τ (r • x) = r • x; rw [map_smul, hx]

/-- Definitional carrier equation for `Iwasawa.involutionPlusSubmodule`. -/
theorem involutionPlusSubmodule_def (τ : M ≃ₗ[R] M) :
    (involutionPlusSubmodule τ : Set M) = {x : M | τ x = x} := (rfl)

@[simp, grind =]
theorem mem_involutionPlusSubmodule_iff (τ : M ≃ₗ[R] M) {x : M} :
    x ∈ involutionPlusSubmodule τ ↔ τ x = x := Iff.rfl

/-- The $-1$-eigenspace $M^- = \{x \in M \mid \tau(x) = -x\}$ of $\tau : M \simeq_R M$. -/
def involutionMinusSubmodule (τ : M ≃ₗ[R] M) : Submodule R M where
  carrier := {x : M | τ x = -x}
  add_mem' {x y} hx hy := by
    change τ (x + y) = -(x + y); rw [map_add, hx, hy, neg_add_rev, add_comm]
  zero_mem' := by simp
  smul_mem' r {x} hx := by change τ (r • x) = -(r • x); rw [map_smul, hx, smul_neg]

/-- Definitional carrier equation for `Iwasawa.involutionMinusSubmodule`. -/
theorem involutionMinusSubmodule_def (τ : M ≃ₗ[R] M) :
    (involutionMinusSubmodule τ : Set M) = {x : M | τ x = -x} := (rfl)

@[simp, grind =]
theorem mem_involutionMinusSubmodule_iff (τ : M ≃ₗ[R] M) {x : M} :
    x ∈ involutionMinusSubmodule τ ↔ τ x = -x := Iff.rfl

@[simp, grind =]
theorem apply_coe_involutionPlusSubmodule (τ : M ≃ₗ[R] M) (y : involutionPlusSubmodule τ) :
    τ y = y := y.2

@[simp, grind =]
theorem apply_coe_involutionMinusSubmodule (τ : M ≃ₗ[R] M) (z : involutionMinusSubmodule τ) :
    τ z = -(z : M) := z.2

/-- For an $R$-linear involution $\tau$ ($\tau(\tau(x)) = x$), $x + \tau(x) \in M^+$. -/
theorem add_apply_mem_involutionPlusSubmodule {τ : M ≃ₗ[R] M} (hτ : ∀ x, τ (τ x) = x) (x : M) :
    x + τ x ∈ involutionPlusSubmodule τ := by
  rw [mem_involutionPlusSubmodule_iff, map_add, hτ, add_comm]

/-- For an $R$-linear involution $\tau$ ($\tau(\tau(x)) = x$), $x - \tau(x) \in M^-$. -/
theorem sub_apply_mem_involutionMinusSubmodule {τ : M ≃ₗ[R] M} (hτ : ∀ x, τ (τ x) = x) (x : M) :
    x - τ x ∈ involutionMinusSubmodule τ := by
  rw [mem_involutionMinusSubmodule_iff, map_sub, hτ, neg_sub]

/-- **Involution $\pm$-eigenspace linear equivalence** $M \simeq_R M^+ \times M^-$. -/
noncomputable def involutionEigenspaceEquiv (τ : M ≃ₗ[R] M) (hτ : ∀ x, τ (τ x) = x)
    (h2 : IsUnit (2 : R)) : M ≃ₗ[R] involutionPlusSubmodule τ × involutionMinusSubmodule τ where
  toFun x :=
    (⟨Ring.inverse (2 : R) • (x + τ x),
        (involutionPlusSubmodule τ).smul_mem _ (add_apply_mem_involutionPlusSubmodule hτ x)⟩,
     ⟨Ring.inverse (2 : R) • (x - τ x),
        (involutionMinusSubmodule τ).smul_mem _ (sub_apply_mem_involutionMinusSubmodule hτ x)⟩)
  map_add' x₁ x₂ := by
    ext : 2 <;> simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
    · rw [add_add_add_comm, smul_add]
    · rw [← smul_add, show x₁ + x₂ - (τ x₁ + τ x₂) = x₁ - τ x₁ + (x₂ - τ x₂) by abel]
  map_smul' r x := by
    ext : 2 <;>
      simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, map_smul]
    · rw [← smul_add, smul_comm]
    · rw [← smul_sub, smul_comm]
  invFun yz := (yz.1 : M) + (yz.2 : M)
  left_inv x := by
    dsimp only; rw [← smul_add, add_add_sub_cancel, ← two_smul R x, smul_smul,
      Ring.inverse_mul_cancel (2 : R) h2, one_smul]
  right_inv := fun ⟨y, z⟩ ↦ by
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only
    · rw [map_add, y.2, z.2, show (y : M) + z + (y + -z) = (2 : R) • (y : M) by rw [two_smul]; abel,
        smul_smul, Ring.inverse_mul_cancel (2 : R) h2, one_smul]
    · rw [map_add, y.2, z.2, show (y : M) + z - (y + -z) = (2 : R) • (z : M) by rw [two_smul]; abel,
        smul_smul, Ring.inverse_mul_cancel (2 : R) h2, one_smul]

@[simp, grind =]
theorem coe_involutionEigenspaceEquiv_fst (τ : M ≃ₗ[R] M) (hτ : ∀ x, τ (τ x) = x)
    (h2 : IsUnit (2 : R)) (x : M) :
    ((involutionEigenspaceEquiv τ hτ h2 x).1 : M) = Ring.inverse (2 : R) • (x + τ x) := (rfl)

@[simp, grind =]
theorem coe_involutionEigenspaceEquiv_snd (τ : M ≃ₗ[R] M) (hτ : ∀ x, τ (τ x) = x)
    (h2 : IsUnit (2 : R)) (x : M) :
    ((involutionEigenspaceEquiv τ hτ h2 x).2 : M) = Ring.inverse (2 : R) • (x - τ x) := (rfl)

@[simp, grind =]
theorem involutionEigenspaceEquiv_symm_apply (τ : M ≃ₗ[R] M) (hτ : ∀ x, τ (τ x) = x)
    (h2 : IsUnit (2 : R)) (yz : involutionPlusSubmodule τ × involutionMinusSubmodule τ) :
    (involutionEigenspaceEquiv τ hτ h2).symm yz = (yz.1 : M) + (yz.2 : M) := (rfl)

/-- When `IsUnit (2 : R)`, $M^+$ and $M^-$ are complementary submodules of $M$. -/
theorem isCompl_involutionSubmodules (τ : M ≃ₗ[R] M) (hτ : ∀ x, τ (τ x) = x) (h2 : IsUnit (2 : R)) :
    IsCompl (involutionPlusSubmodule τ) (involutionMinusSubmodule τ) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.eq_bot_iff]; rintro x ⟨hx₁, hx₂⟩
    have h2x : (2 : R) • x = 0 :=
      (two_smul R x).trans (add_eq_zero_iff_eq_neg.mpr (hx₁.symm.trans hx₂))
    have h0 := congrArg (Ring.inverse (2 : R) • ·) h2x
    rwa [smul_zero, smul_smul, Ring.inverse_mul_cancel (2 : R) h2, one_smul] at h0
  · rw [eq_top_iff]; intro x _
    rw [← (involutionEigenspaceEquiv τ hτ h2).symm_apply_apply x,
      involutionEigenspaceEquiv_symm_apply]
    exact Submodule.add_mem_sup ((involutionEigenspaceEquiv τ hτ h2 x).1).2
      ((involutionEigenspaceEquiv τ hτ h2 x).2).2

/-- **Torsion equivalence under involution $\pm$-eigenspace splitting.** -/
theorem isTorsion_iff_involutionEigenspaces (τ : M ≃ₗ[R] M) (hτ : ∀ x, τ (τ x) = x)
    (h2 : IsUnit (2 : R)) :
    Module.IsTorsion R M ↔
      Module.IsTorsion R (involutionPlusSubmodule τ) ∧
        Module.IsTorsion R (involutionMinusSubmodule τ) :=
  ⟨fun hM ↦ ⟨hM.of_injective (involutionPlusSubmodule τ).injective_subtype,
      hM.of_injective (involutionMinusSubmodule τ).injective_subtype⟩,
    fun ⟨hP, hMin⟩ ↦ (hP.prod hMin).of_injective (involutionEigenspaceEquiv τ hτ h2).injective⟩

end CommRing
section Noetherian

variable {R M : Type*} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- **Characteristic-divisor decomposition into involution $\pm$-eigenspaces.** -/
theorem charDivisor_eq_add_involutionEigenspaces (hM : Module.IsTorsion R M)
    (τ : M ≃ₗ[R] M) (hτ : ∀ x, τ (τ x) = x) (h2 : IsUnit (2 : R)) :
    TauCeti.Iwasawa.charDivisor R M =
      TauCeti.Iwasawa.charDivisor R (involutionPlusSubmodule τ) +
        TauCeti.Iwasawa.charDivisor R (involutionMinusSubmodule τ) := by
  have : Module.Finite R (involutionPlusSubmodule τ) := .of_injective _ (subtype_injective _)
  have : Module.Finite R (involutionMinusSubmodule τ) := .of_injective _ (subtype_injective _)
  obtain ⟨hP, hMin⟩ := (isTorsion_iff_involutionEigenspaces τ hτ h2).mp hM
  rw [(involutionEigenspaceEquiv τ hτ h2).charDivisor_eq, TauCeti.Iwasawa.charDivisor_prod hP hMin]

/-- **Torsion-submodule characteristic-divisor decomposition into involution $\pm$-eigenspaces.** -/
theorem charDivisor_torsion_eq_add_involutionEigenspaces
    (τ : M ≃ₗ[R] M) (hτ : ∀ x, τ (τ x) = x) (h2 : IsUnit (2 : R)) :
    TauCeti.Iwasawa.charDivisor R (Submodule.torsion R M) =
      TauCeti.Iwasawa.charDivisor R (Submodule.torsion R (involutionPlusSubmodule τ)) +
        TauCeti.Iwasawa.charDivisor R (Submodule.torsion R (involutionMinusSubmodule τ)) := by
  have : Module.Finite R (involutionPlusSubmodule τ) := .of_injective _ (subtype_injective _)
  have : Module.Finite R (involutionMinusSubmodule τ) := .of_injective _ (subtype_injective _)
  rw [(involutionEigenspaceEquiv τ hτ h2).charDivisor_torsion_eq,
    TauCeti.Iwasawa.charDivisor_torsion_prod]

/-- **Characteristic-ideal factorization into involution $\pm$-eigenspaces.** -/
theorem charIdeal_eq_mul_involutionEigenspaces (hM : Module.IsTorsion R M)
    (τ : M ≃ₗ[R] M) (hτ : ∀ x, τ (τ x) = x) (h2 : IsUnit (2 : R)) :
    TauCeti.Iwasawa.charIdeal R M =
      TauCeti.Iwasawa.charIdeal R (involutionPlusSubmodule τ) *
        TauCeti.Iwasawa.charIdeal R (involutionMinusSubmodule τ) := by
  rw [TauCeti.Iwasawa.charIdeal_def, charDivisor_eq_add_involutionEigenspaces hM τ hτ h2,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    ← TauCeti.Iwasawa.charIdeal_def, ← TauCeti.Iwasawa.charIdeal_def]

end Noetherian
section PExponent

/-- In a $p$-power torsion module $M$ over $R$ with `IsUnit (2 : R)`,
`Module.pExponent p x = max (Module.pExponent p (x + τ x)) (Module.pExponent p (x - τ x))`. -/
theorem pExponent_eq_max_add_sub_of_isTorsion'_powers {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {p : R} (h2 : IsUnit (2 : R))
    (hM : Module.IsTorsion' M (Submonoid.powers p)) (τ : M →ₗ[R] M) (x : M) :
    Module.pExponent p x =
      max (Module.pExponent p (x + τ x)) (Module.pExponent p (x - τ x)) := by
  have hiff : ∀ k : ℕ, Module.pExponent p x ≤ k ↔
      max (Module.pExponent p (x + τ x)) (Module.pExponent p (x - τ x)) ≤ k := fun k ↦ by
    rw [max_le_iff, Module.pExponent_le_iff hM, Module.pExponent_le_iff hM,
      Module.pExponent_le_iff hM]
    refine ⟨fun hx ↦ ?_, fun ⟨hadd, hsub⟩ ↦ ?_⟩
    · rw [smul_add, smul_sub, ← map_smul, hx, map_zero, add_zero, sub_zero]; exact ⟨rfl, rfl⟩
    · have hsum : (p ^ k) • (x + τ x) + (p ^ k) • (x - τ x) = (2 : R) • (p ^ k) • x := by
        rw [← smul_add, add_add_sub_cancel, ← two_smul R x, smul_comm]
      have h2x : (2 : R) • (p ^ k) • x = 0 := by rw [← hsum, hadd, hsub, add_zero]
      have h0 := congrArg (Ring.inverse (2 : R) • ·) h2x
      rwa [smul_zero, smul_smul, Ring.inverse_mul_cancel (2 : R) h2, one_smul] at h0
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- **Uniformizer exponent formula for an involution over a discrete valuation ring.** -/
theorem pExponent_eq_max_involution_add_sub {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) {ϖ : R} (hϖ : Irreducible ϖ) (hM : Module.IsTorsion R M)
    (τ : M ≃ₗ[R] M) (x : M) :
    Module.pExponent ϖ x = max (Module.pExponent ϖ (x + τ x)) (Module.pExponent ϖ (x - τ x)) :=
  pExponent_eq_max_add_sub_of_isTorsion'_powers h2
    ((Module.isTorsion_iff_isTorsion'_powers hϖ).mp hM) τ.toLinearMap x

end PExponent
end InvolutionEigenspaces

/-! ### 4. Iwasawa Euler Characteristic Formula at $X = 0$ (Greenberg's Lemma) -/

section EulerCharAtZero

private lemma enat_add_right_cancel {a b c : ℕ∞} (hc : c ≠ ⊤) (h : a + c = b + c) : a = b :=
  le_antisymm ((WithTop.add_le_add_iff_right hc).mp h.le)
    ((WithTop.add_le_add_iff_right hc).mp h.ge)

section GeneralAlgebraLength

private lemma length_range_add_range_of_exact {O A B C : Type*} [CommRing O]
    [AddCommGroup A] [Module O A] [AddCommGroup B] [Module O B] [AddCommGroup C] [Module O C]
    {f : A →ₗ[O] B} {g : B →ₗ[O] C} (hfg : Function.Exact f g) :
    Module.length O (LinearMap.range f) + Module.length O (LinearMap.range g) =
      Module.length O B :=
  (Module.length_eq_add_of_exact (LinearMap.range f).subtype g.rangeRestrict
    (LinearMap.range f).injective_subtype g.surjective_rangeRestrict fun x ↦
      Subtype.ext_iff.trans
        ((hfg x).trans ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.2⟩)).symm

private lemma length_quotSMulTop_eq_length_torsionBy_of_length_ne_top
    {O R N : Type*} [CommRing O] [CommRing R] [Algebra O R]
    [AddCommGroup N] [Module O N] [Module R N] [IsScalarTower O R N]
    (r : R) (hfin : Module.length O N ≠ ⊤) :
    Module.length O (QuotSMulTop r N) = Module.length O (Submodule.torsionBy R N r) ∧
      Module.length O (QuotSMulTop r N) ≠ ⊤ := by
  let μ : N →ₗ[O] N := (DistribSMul.toLinearMap R N r).restrictScalars O
  let S : Submodule R N := r • ⊤
  let ιT := (Submodule.torsionBy R N r).subtype.restrictScalars O
  have hran (x : N) : x ∈ LinearMap.range μ ↔ x ∈ S := by
    simp [μ, S, Submodule.mem_smul_pointwise_iff_exists]
  have hex₁ : Function.Exact ιT μ.rangeRestrict := fun x ↦ Subtype.ext_iff.trans
    ⟨fun hx ↦ ⟨⟨x, (Submodule.mem_torsionBy_iff r x).mpr hx⟩, rfl⟩,
      fun ⟨z, hz⟩ ↦ hz ▸ (Submodule.mem_torsionBy_iff r z.1).mp z.2⟩
  have hlen₁ := Module.length_eq_add_of_exact ιT μ.rangeRestrict
    (Submodule.torsionBy R N r).injective_subtype μ.surjective_rangeRestrict hex₁
  have hlen₂ := Module.length_eq_add_of_exact (S.subtype.restrictScalars O)
    (S.mkQ.restrictScalars O) S.injective_subtype S.mkQ_surjective (LinearMap.exact_subtype_mkQ S)
  let eS : LinearMap.range μ ≃ₗ[O] S :=
    { toFun := fun x ↦ ⟨x.1, (hran x.1).mp x.2⟩, invFun := fun x ↦ ⟨x.1, (hran x.1).mpr x.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hran_ne_top : Module.length O S ≠ ⊤ := fun htop ↦ hfin (by rw [hlen₂, htop, top_add])
  have heq_sum : Module.length O (QuotSMulTop r N) + Module.length O S =
      Module.length O (Submodule.torsionBy R N r) + Module.length O S := by
    change Module.length O (N ⧸ S) + _ = _; rw [add_comm, ← hlen₂, hlen₁, eS.length_eq]
  refine ⟨enat_add_right_cancel hran_ne_top heq_sum, fun htop ↦ hfin ?_⟩
  rw [hlen₂, add_comm]; change Module.length O (QuotSMulTop r N) + _ = ⊤; rw [htop, top_add]

private lemma length_snake_exact
    {O R M₁ M₂ M₃ : Type*} [CommRing O] [CommRing R] [Algebra O R]
    [AddCommGroup M₁] [Module O M₁] [Module R M₁] [IsScalarTower O R M₁]
    [AddCommGroup M₂] [Module O M₂] [Module R M₂] [IsScalarTower O R M₂]
    [AddCommGroup M₃] [Module O M₃] [Module R M₃] [IsScalarTower O R M₃]
    (r : R) {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Module.length O (Submodule.torsionBy R M₁ r) +
        Module.length O (Submodule.torsionBy R M₃ r) + Module.length O (QuotSMulTop r M₂) =
      Module.length O (Submodule.torsionBy R M₂ r) +
        Module.length O (QuotSMulTop r M₁) + Module.length O (QuotSMulTop r M₃) := by
  let d₁ := (TauCeti.torsionByMap r f).restrictScalars O
  let d₂ := (TauCeti.torsionByMap r g).restrictScalars O
  let d₃ := (TauCeti.torsionByδ r hfg hf hg).restrictScalars O
  let d₄ := (QuotSMulTop.map r f).restrictScalars O
  let d₅ := (QuotSMulTop.map r g).restrictScalars O
  have s₁ := Module.length_eq_add_of_exact d₁ d₂.rangeRestrict
    (TauCeti.injective_torsionByMap hf) d₂.surjective_rangeRestrict
    (fun x ↦ Subtype.ext_iff.trans (TauCeti.exact_torsionByMap hfg hf x))
  have s₂ := (length_range_add_range_of_exact (f := d₂) (g := d₃)
    (TauCeti.exact_torsionByMap_torsionByδ hfg hf hg)).symm
  have s₃ := (length_range_add_range_of_exact (f := d₃) (g := d₄)
    (TauCeti.exact_torsionByδ_quotSMulTop_map hfg hf hg)).symm
  have hd₄₅ : Function.Exact d₄ d₅ := QuotSMulTop.map_exact r hfg hg
  have s₄ := Module.length_eq_add_of_exact (LinearMap.range d₄).subtype d₅
    (LinearMap.range d₄).injective_subtype (QuotSMulTop.map_surjective r hg)
    (LinearMap.exact_iff.mpr (hd₄₅.linearMap_ker_eq.trans (Submodule.range_subtype _).symm))
  calc Module.length O (Submodule.torsionBy R M₁ r) +
        Module.length O (Submodule.torsionBy R M₃ r) + Module.length O (QuotSMulTop r M₂)
      = (Module.length O (Submodule.torsionBy R M₁ r) + Module.length O (LinearMap.range d₂)) +
          (Module.length O (LinearMap.range d₃) + Module.length O (LinearMap.range d₄)) +
          Module.length O (QuotSMulTop r M₃) := by rw [s₂, s₄]; ac_rfl
    _ = Module.length O (Submodule.torsionBy R M₂ r) +
          Module.length O (QuotSMulTop r M₁) + Module.length O (QuotSMulTop r M₃) := by
        rw [← s₁, ← s₃]

private lemma length_quotSMulTop_eq_add_of_finite_ker_coker_of_torsionBy_eq_bot
    {O R M E : Type*} [CommRing O] [CommRing R] [Algebra O R]
    [AddCommGroup M] [Module O M] [Module R M] [IsScalarTower O R M]
    [AddCommGroup E] [Module O E] [Module R E] [IsScalarTower O R E]
    (r : R) (φ : M →ₗ[R] E) (hker : Module.length O (LinearMap.ker φ) ≠ ⊤)
    (hcoker : Module.length O (E ⧸ LinearMap.range φ) ≠ ⊤)
    (htorsE : Submodule.torsionBy R E r = ⊥) :
    Module.length O (QuotSMulTop r M) =
        Module.length O (Submodule.torsionBy R M r) + Module.length O (QuotSMulTop r E) ∧
      Module.length O (Submodule.torsionBy R M r) ≠ ⊤ := by
  have htors_ran : Submodule.torsionBy R (LinearMap.range φ) r = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun y hy ↦ Subtype.ext <| (Submodule.mem_bot R).mp <|
      htorsE ▸ (Submodule.mem_torsionBy_iff r y.1).mpr
        (congrArg Subtype.val ((Submodule.mem_torsionBy_iff r y).mp hy))
  have hlen_ran0 : Module.length O (Submodule.torsionBy R (LinearMap.range φ) r) = 0 :=
    Module.length_eq_zero_iff.mpr (Submodule.subsingleton_iff_eq_bot.mpr htors_ran)
  have hlen_E0 : Module.length O (Submodule.torsionBy R E r) = 0 :=
    Module.length_eq_zero_iff.mpr (Submodule.subsingleton_iff_eq_bot.mpr htorsE)
  obtain ⟨hker_eq, hker_qfin⟩ := length_quotSMulTop_eq_length_torsionBy_of_length_ne_top r hker
  obtain ⟨hcoker_eq, hcoker_qfin⟩ :=
    length_quotSMulTop_eq_length_torsionBy_of_length_ne_top r hcoker
  have h₁ := length_snake_exact (O := O) r (LinearMap.ker φ).injective_subtype
    φ.exact_subtype_rangeRestrict φ.surjective_rangeRestrict
  rw [hlen_ran0, add_zero, ← hker_eq] at h₁
  have h₁_cancel : Module.length O (QuotSMulTop r M) =
      Module.length O (Submodule.torsionBy R M r) +
        Module.length O (QuotSMulTop r (LinearMap.range φ)) :=
    enat_add_right_cancel hker_qfin <| by rw [add_comm, h₁]; ac_rfl
  have h₂ := length_snake_exact (O := O) r (LinearMap.range φ).injective_subtype
    (LinearMap.exact_subtype_mkQ (LinearMap.range φ)) (LinearMap.range φ).mkQ_surjective
  rw [hlen_ran0, hlen_E0, zero_add, zero_add, ← hcoker_eq] at h₂
  have h₂_cancel : Module.length O (QuotSMulTop r E) =
      Module.length O (QuotSMulTop r (LinearMap.range φ)) :=
    enat_add_right_cancel hcoker_qfin (by rw [add_comm, h₂, add_comm])
  have hsub : Submodule.torsionBy R M r ≤ LinearMap.ker φ := fun x hx ↦ by
    have hfx : φ x ∈ Submodule.torsionBy R E r := by
      rw [Submodule.mem_torsionBy_iff, ← map_smul, (Submodule.mem_torsionBy_iff r x).mp hx,
        map_zero]
    exact LinearMap.mem_ker.mpr ((Submodule.mem_bot R).mp (htorsE ▸ hfx))
  have htors_fin : Module.length O (Submodule.torsionBy R M r) ≠ ⊤ := fun htop ↦
    hker <| top_le_iff.mp <| htop ▸ Module.length_le_of_injective
      ((Submodule.inclusion hsub).restrictScalars O) (Submodule.inclusion_injective hsub)
  exact ⟨h₁_cancel.trans (h₂_cancel ▸ rfl), htors_fin⟩

end GeneralAlgebraLength

section DVRPowerSeries

private lemma length_ne_top_of_isPseudoNull {O N : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup N] [Module O N] [Module O⟦X⟧ N]
    [IsScalarTower O O⟦X⟧ N] (hN : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N) :
    Module.length O N ≠ ⊤ := by
  classical
  have := hN.finite
  have hdim : ringKrullDim O⟦X⟧ = (1 : ℕ) + 1 := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using
      (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O))
  have hrad : maximalIdeal O⟦X⟧ ≤ (Module.annihilator O⟦X⟧ N).radical := by
    rw [Ideal.radical_eq_sInf]; refine le_sInf fun P ⟨hP_le, hP_prime⟩ ↦ ?_
    have := hP_prime
    have hht : 1 < P.height :=
      (TauCeti.Iwasawa.isPseudoNull_iff_annihilator.mp hN) ⟨P, hP_prime⟩ hP_le
    rw [(Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim).mp hht]
  obtain ⟨t, ht⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hX_mem : (X : O⟦X⟧) ^ t ∈ Module.annihilator O⟦X⟧ N :=
    ht (Ideal.pow_mem_pow (by rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff,
      Ideal.mem_comap, constantCoeff_X]; exact (maximalIdeal O).zero_mem) t)
  have hϖ_mem : (C (ϖ ^ t) : O⟦X⟧) ∈ Module.annihilator O⟦X⟧ N := by
    rw [map_pow]; exact ht (Ideal.pow_mem_pow
      (by rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
            constantCoeff_C]; exact (mem_maximalIdeal ϖ).mpr hϖ.not_isUnit) t)
  let IX : Ideal O⟦X⟧ := Ideal.span {(X : O⟦X⟧) ^ t}
  have : Module.Finite O (O⟦X⟧ ⧸ IX) := by
    refine ⟨(Finset.range t).image fun i ↦ Ideal.Quotient.mk IX ((X : O⟦X⟧) ^ i),
      eq_top_iff.mpr fun q _ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    let p : O⟦X⟧ := ∑ i ∈ Finset.range t, C (coeff i g) * (X : O⟦X⟧) ^ i
    have hmk : Ideal.Quotient.mk IX g = Ideal.Quotient.mk IX p := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
      intro d hd; simp [p, coeff_C_mul, coeff_X_pow, hd]
    rw [hmk]; simp only [p, map_sum, map_mul]; refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hsmul : Ideal.Quotient.mk IX (C (coeff i g)) * Ideal.Quotient.mk IX ((X : O⟦X⟧) ^ i) =
        coeff i g • Ideal.Quotient.mk IX ((X : O⟦X⟧) ^ i) := by
      rw [← algebraMap_eq, ← map_mul, Algebra.smul_def]; rfl
    exact hsmul ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hi))
  have : Module.Finite (O⟦X⟧ ⧸ IX) (QuotSMulTop ((X : O⟦X⟧) ^ t) N) :=
    Module.Finite.of_restrictScalars_finite O⟦X⟧ _ _
  have : Module.Finite O (QuotSMulTop ((X : O⟦X⟧) ^ t) N) := Module.Finite.trans (O⟦X⟧ ⧸ IX) _
  have hbot : ((X : O⟦X⟧) ^ t) • (⊤ : Submodule O⟦X⟧ N) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨y, -, rfl⟩; exact Module.mem_annihilator.mp hX_mem y
  have : Module.Finite O N :=
    Module.Finite.equiv ((Submodule.quotEquivOfEqBot _ hbot).restrictScalars O)
  have hN_tors : Module.IsTorsion O N := fun x ↦
    ⟨⟨ϖ ^ t, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero t hϖ.ne_zero)⟩, by
      change (ϖ ^ t) • x = 0
      rw [← algebraMap_smul O⟦X⟧ (ϖ ^ t) x, algebraMap_eq, Module.mem_annihilator.mp hϖ_mem x]⟩
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hN_tors
  have hI (i : ι) : O ∙ q i ^ k i = maximalIdeal O ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  rw [e.length_eq, (DirectSum.linearEquivFunOnFintype O ι _).length_eq,
    Module.length_pi_of_fintype, show (∑ i : ι, Module.length O (O ⧸ (O ∙ q i ^ k i))) =
      ((∑ i : ι, k i : ℕ) : ℕ∞) by
        rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
          IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]]
  exact ENat.natCast_ne_top _

private lemma torsionBy_X_quotient_span_eq_bot {O : Type*} [CommRing O] [IsDomain O]
    {g : O⟦X⟧} (hg0 : g.constantCoeff ≠ 0) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g}) (X : O⟦X⟧) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro q hq; obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Submodule.mem_torsionBy_iff] at hq
  change Ideal.Quotient.mk (Ideal.span {g}) ((X : O⟦X⟧) * h) = 0 at hq
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have hc0 : g.constantCoeff * k.constantCoeff = 0 := by
    have hc := congrArg (constantCoeff (R := O)) hk.symm
    rwa [map_mul, map_mul, constantCoeff_X, zero_mul] at hc
  obtain ⟨k', rfl⟩ : (X : O⟦X⟧) ∣ k := by
    rw [← Ideal.mem_span_singleton, ← PowerSeries.ker_constantCoeff, RingHom.mem_ker]
    exact (mul_eq_zero.mp hc0).resolve_left hg0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨k', mul_left_cancel₀ X_ne_zero (by linear_combination hk)⟩

private noncomputable def quotSMulTopXQuotientSpanEquiv {O : Type*} [CommRing O] (g : O⟦X⟧) :
    QuotSMulTop (X : O⟦X⟧) (O⟦X⟧ ⧸ Ideal.span {g}) ≃ₗ[O] O ⧸ Ideal.span {g.constantCoeff} := by
  let I₀ : Ideal O := Ideal.span {g.constantCoeff}; let Ig : Ideal O⟦X⟧ := Ideal.span {g}
  let ev : O⟦X⟧ →ₗ[O] O ⧸ I₀ :=
    I₀.mkQ ∘ₗ { toFun := constantCoeff (R := O), map_add' := map_add _, map_smul' := by simp }
  have hg_le : Ig.restrictScalars O ≤ LinearMap.ker ev := fun h hh ↦ by
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hh
    change Ideal.Quotient.mk I₀ (constantCoeff (g * k)) = 0
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  let ev₁ : (O⟦X⟧ ⧸ Ig) →ₗ[O] O ⧸ I₀ := Submodule.liftQ (Ig.restrictScalars O) ev hg_le ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv O Ig).symm.toLinearMap
  have hev₁_mk (h : O⟦X⟧) : ev₁ (Ideal.Quotient.mk Ig h) = Ideal.Quotient.mk I₀ h.constantCoeff :=
    rfl
  let pX : Submodule O⟦X⟧ (O⟦X⟧ ⧸ Ig) := (X : O⟦X⟧) • ⊤
  have hX_le : pX.restrictScalars O ≤ LinearMap.ker ev₁ := by
    rintro _ ⟨y, -, rfl⟩; obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
    change ev₁ (Ideal.Quotient.mk Ig ((X : O⟦X⟧) * h)) = 0
    rw [hev₁_mk, map_mul, constantCoeff_X, zero_mul, map_zero]
  let ev₂ : (O⟦X⟧ ⧸ Ig) ⧸ pX.restrictScalars O →ₗ[O] O ⧸ I₀ :=
    Submodule.liftQ (pX.restrictScalars O) ev₁ hX_le
  have hbi : Function.Bijective ev₂ := by
    refine ⟨?_, fun z ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]; intro y hy
      obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [LinearMap.mem_ker, hev₁_mk, Ideal.Quotient.eq_zero_iff_mem] at hy
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hy
      obtain ⟨k, hk⟩ : (X : O⟦X⟧) ∣ h - C c * g := by
        rw [← Ideal.mem_span_singleton, ← PowerSeries.ker_constantCoeff,
          RingHom.mem_ker, map_sub, map_mul, constantCoeff_C, hc, mul_comm, sub_self]
      refine ⟨Ideal.Quotient.mk Ig k, Submodule.mem_top, ?_⟩
      change Ideal.Quotient.mk Ig ((X : O⟦X⟧) * k) = Ideal.Quotient.mk Ig h
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-C c, by linear_combination -hk⟩)
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Submodule.Quotient.mk (Ideal.Quotient.mk Ig (C a)), by
        change ev₁ (Ideal.Quotient.mk _ (C a)) = Ideal.Quotient.mk _ a
        rw [hev₁_mk, constantCoeff_C]⟩
  exact (Submodule.Quotient.restrictScalarsEquiv O pX).symm.trans (LinearEquiv.ofBijective ev₂ hbi)

private lemma length_quotient_span_eq_addVal {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {δ : O} (hδ : δ ≠ 0) :
    Module.length O (O ⧸ Ideal.span {δ}) = IsDiscreteValuationRing.addVal O δ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨c, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hδ hϖ
  have hI : Ideal.span {(u : O) * ϖ ^ c} = maximalIdeal O ^ c := by
    rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
      ← hϖ.maximalIdeal_eq]
  rw [IsDiscreteValuationRing.addVal_def' u hϖ c, (Submodule.quotEquivOfEq _ _ hI).length_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

section DVRModules
universe u v
variable {O : Type u} {M : Type v} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]

private lemma exists_pseudoIso_pi_quotient_span_of_charIdeal_eq_span
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0) :
    ∃ (ι : Type u) (_ : Fintype ι) (g : ι → O⟦X⟧), (∀ i, (g i).constantCoeff ≠ 0) ∧
      Associated f.constantCoeff (∏ i : ι, (g i).constantCoeff) ∧
      ∃ ψ : M →ₗ[O⟦X⟧] (∀ i : ι, O⟦X⟧ ⧸ Ideal.span {g i}), TauCeti.Iwasawa.IsPseudoIsomorphism ψ ∧
        Submodule.torsionBy O⟦X⟧ (∀ i : ι, O⟦X⟧ ⧸ Ideal.span {g i}) (X : O⟦X⟧) = ⊥ := by
  classical
  have : UniqueFactorizationMonoid O⟦X⟧ := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (R := O⟦X⟧) TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨ι, _, 𝔭, n, h𝔭n, φ, hφ⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_pi_quotient_pow (A := O⟦X⟧) hM
  have hprinc (i : ι) : ((𝔭 i).asIdeal ^ n i).IsPrincipal := Ideal.mem_isPrincipalSubmonoid_iff.mp
    (pow_mem (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (h𝔭n i).1) (n i))
  let g (i : ι) : O⟦X⟧ :=
    @Submodule.IsPrincipal.generator _ _ _ _ _ ((𝔭 i).asIdeal ^ n i) (hprinc i)
  have hg_span (i : ι) : Ideal.span {g i} = (𝔭 i).asIdeal ^ n i :=
    @Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ ((𝔭 i).asIdeal ^ n i) (hprinc i)
  have hg_ne (i : ι) : g i ≠ 0 := fun h0 ↦
    (𝔭 i).asIdeal.ne_bot_of_height_eq_one (h𝔭n i).1 <| by
      by_contra hne; obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hpow : x ^ n i ∈ (⊥ : Ideal O⟦X⟧) := by
        rw [← Ideal.span_singleton_eq_bot.mpr h0, hg_span i]; exact Ideal.pow_mem_pow hx_mem (n i)
      exact pow_ne_zero (n i) hx_ne ((Submodule.mem_bot _).mp hpow)
  let E := ∀ i : ι, O⟦X⟧ ⧸ Ideal.span {g i}
  have hcharE : TauCeti.Iwasawa.charIdeal O⟦X⟧ E = Ideal.span {∏ i : ι, g i} := by
    have hpg : ∏ i : ι, g i ∈ nonZeroDivisors O⟦X⟧ :=
      mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg_ne i)
    have hE_tors : Module.IsTorsion O⟦X⟧ E := fun x ↦ ⟨⟨∏ i, g i, hpg⟩, funext fun i ↦ by
      change (∏ j, g j) • x i = 0; obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x i)
      rw [← hr, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ⟨(∏ j ∈ Finset.univ.erase i, g j) * r, by ring⟩)⟩
    have heqv := LinearEquiv.ofTop (Submodule.torsion O⟦X⟧ E)
      (eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsion_iff x).mpr (@hE_tors x))
    let D (i : ι) :=
      TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g i}))
    have hsum_prod (s : Finset ι) : ((∑ i ∈ s, D i).prod fun 𝔮 m ↦ 𝔮.asIdeal ^ m) =
        ∏ i ∈ s, ((D i).prod fun 𝔮 m ↦ 𝔮.asIdeal ^ m) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
          (fun _ _ _ ↦ pow_add _ _ _), ih, Finset.prod_insert hi]
    rw [TauCeti.Iwasawa.charIdeal_def, ← heqv.charDivisor_eq,
      TauCeti.Iwasawa.charDivisor_torsion_pi, hsum_prod Finset.univ]
    have hfac (i : ι) : ((D i).prod fun 𝔮 m ↦ 𝔮.asIdeal ^ m) = Ideal.span {g i} := by
      have hi_tors : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g i}) :=
        Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
          (mem_nonZeroDivisors_of_ne_zero (hg_ne i))
      have heq_i := LinearEquiv.ofTop (Submodule.torsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g i}))
        (eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsion_iff x).mpr (@hi_tors x))
      dsimp only [D]; rw [heq_i.charDivisor_eq, ← TauCeti.Iwasawa.charIdeal_def,
        TauCeti.Iwasawa.charIdeal_quotient_span_singleton (hg_ne i)]
    simp only [hfac, Ideal.prod_span_singleton]
  let eG : (∀ i : ι, O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i) ≃ₗ[O⟦X⟧] E :=
    LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hg_span i).symm
  let ψ : M →ₗ[O⟦X⟧] E := eG.toLinearMap ∘ₗ φ
  have hψ : TauCeti.Iwasawa.IsPseudoIsomorphism ψ :=
    (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective eG.bijective).comp hφ
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (hchar.symm.trans (hψ.charIdeal_eq.trans hcharE))
  have hgi0 (i : ι) : (g i).constantCoeff ≠ 0 := fun hi0 ↦ hf0 <| by
    have hc := congrArg (constantCoeff (R := O)) hu
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi0] at hc
    exact (mul_eq_zero.mp hc).resolve_right (isUnit_iff_constantCoeff.mp u.isUnit).ne_zero
  have hval_assoc : Associated f.constantCoeff (∏ i : ι, (g i).constantCoeff) :=
    ⟨Units.map (constantCoeff (R := O)).toMonoidHom u, by
      simpa [map_mul, map_prod] using congrArg (constantCoeff (R := O)) hu⟩
  have htorsE : Submodule.torsionBy O⟦X⟧ E (X : O⟦X⟧) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro y hy; funext i
    have hi : y i ∈ Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g i}) (X : O⟦X⟧) :=
      (Submodule.mem_torsionBy_iff (X : O⟦X⟧) (y i)).mpr
        (congrFun ((Submodule.mem_torsionBy_iff (X : O⟦X⟧) y).mp hy) i)
    exact (Submodule.mem_bot O⟦X⟧).mp (torsionBy_X_quotient_span_eq_bot (hgi0 i) ▸ hi)
  exact ⟨ι, inferInstance, g, hgi0, hval_assoc, ψ, hψ, htorsE⟩

/-- **Pseudo-nullity of $X$-torsion when $f(0) \neq 0$.** -/
theorem isPseudoNull_torsionBy_X_of_charIdeal_eq_span (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0) :
    TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧)) := by
  obtain ⟨ι, _, g, -, -, ψ, hψ, htorsE⟩ :=
    exists_pseudoIso_pi_quotient_span_of_charIdeal_eq_span hM hchar hf0
  have hsub : Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧) ≤ LinearMap.ker ψ := fun x hx ↦ by
    have hψx : ψ x ∈ Submodule.torsionBy O⟦X⟧ _ (X : O⟦X⟧) := by
      rw [mem_torsionBy_iff, ← map_smul, (mem_torsionBy_iff _ x).mp hx, map_zero]
    exact LinearMap.mem_ker.mpr ((Submodule.mem_bot O⟦X⟧).mp (htorsE ▸ hψx))
  exact hψ.isPseudoNull_ker.of_injective (Submodule.inclusion hsub) (inclusion_injective hsub)

/-- For pseudo-null-free $M$ with $\mathrm{char}(M) = (f)$ and $f(0) \neq 0$, $M[X] = 0$. -/
theorem subsingleton_torsionBy_X_of_isPseudoNullFree [TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0) :
    Subsingleton (Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧)) :=
  TauCeti.Iwasawa.subsingleton_of_isPseudoNull_of_isPseudoNullFree
    (isPseudoNull_torsionBy_X_of_charIdeal_eq_span hM hchar hf0)

variable [Module O M] [IsScalarTower O O⟦X⟧ M]

/-- **`ℕ∞`-valued Euler characteristic formula at $X = 0$ (Greenberg's Lemma).** -/
theorem eulerChar_length_enat_eq_addVal_constantCoeff (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0) :
    Module.length O (M ⧸ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M)) =
        Module.length O (Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧)) +
          IsDiscreteValuationRing.addVal O f.constantCoeff ∧
      Module.length O (Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧)) ≠ ⊤ ∧
      Module.length O (M ⧸ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M)) ≠ ⊤ := by
  classical
  obtain ⟨ι, _, g, hgi0, hval_assoc, ψ, hψ, htorsE⟩ :=
    exists_pseudoIso_pi_quotient_span_of_charIdeal_eq_span hM hchar hf0
  let Q (i : ι) := O⟦X⟧ ⧸ Ideal.span {g i}; let E := ∀ i : ι, Q i
  let ePi : QuotSMulTop (X : O⟦X⟧) E ≃ₗ[O] ∀ i : ι, O ⧸ Ideal.span {(g i).constantCoeff} := by
    let pMap : E →ₗ[O⟦X⟧] ∀ i : ι, QuotSMulTop (X : O⟦X⟧) (Q i) :=
      LinearMap.pi fun i ↦ ((X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ (Q i))).mkQ ∘ₗ LinearMap.proj i
    have hp_ker : LinearMap.ker pMap = (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ E) := by
      ext y; simp only [pMap, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply,
        LinearMap.comp_apply, Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨fun h ↦ ?_, fun ⟨z, _, hz⟩ i ↦ ⟨z i, trivial, congrFun hz i⟩⟩
      choose z _ hz using h; exact ⟨z, trivial, funext hz⟩
    have hp_surj : Function.Surjective pMap := fun q ↦ by
      choose z hz using fun i ↦ Submodule.Quotient.mk_surjective _ (q i); exact ⟨z, funext hz⟩
    exact (((Submodule.quotEquivOfEq _ _ hp_ker).symm.trans
      (LinearMap.quotKerEquivOfSurjective pMap hp_surj)).restrictScalars O).trans
      (LinearEquiv.piCongrRight fun i ↦ quotSMulTopXQuotientSpanEquiv (g i))
  have hlenE : Module.length O (QuotSMulTop (X : O⟦X⟧) E) =
      IsDiscreteValuationRing.addVal O f.constantCoeff := by
    rw [ePi.length_eq, Module.length_pi_of_fintype,
      (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hval_assoc]
    have hprod_val (s : Finset ι) :
        IsDiscreteValuationRing.addVal O (∏ i ∈ s, (g i).constantCoeff) =
          ∑ i ∈ s, IsDiscreteValuationRing.addVal O (g i).constantCoeff := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, IsDiscreteValuationRing.addVal_mul, ih, Finset.sum_insert hi]
    rw [hprod_val Finset.univ]
    exact Finset.sum_congr rfl fun i _ ↦ length_quotient_span_eq_addVal (hgi0 i)
  obtain ⟨heq, htors_fin⟩ := length_quotSMulTop_eq_add_of_finite_ker_coker_of_torsionBy_eq_bot
    (O := O) (X : O⟦X⟧) ψ (length_ne_top_of_isPseudoNull hψ.isPseudoNull_ker)
    (length_ne_top_of_isPseudoNull hψ.isPseudoNull_coker) htorsE
  rw [hlenE] at heq; refine ⟨heq, htors_fin, fun htop ↦ ?_⟩
  rw [heq, ENat.add_eq_top] at htop
  exact htop.elim htors_fin (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hf0)

/-- **Iwasawa Euler characteristic formula at $X = 0$ (Greenberg's Lemma 4.2).** -/
theorem eulerChar_length_eq_addVal_constantCoeff (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0) :
    (Module.length O (M ⧸ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M))).toNat =
      (Module.length O (Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧))).toNat +
        (IsDiscreteValuationRing.addVal O f.constantCoeff).toNat := by
  obtain ⟨heq, htors_fin, -⟩ := eulerChar_length_enat_eq_addVal_constantCoeff hM hchar hf0
  rw [heq, ENat.toNat_add htors_fin (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hf0)]

/-- **Coinvariant length formula when $M[X] = 0$.** -/
theorem length_quotSMulTop_X_eq_addVal_constantCoeff (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0)
    [Subsingleton (Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧))] :
    (Module.length O (M ⧸ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M))).toNat =
      (IsDiscreteValuationRing.addVal O f.constantCoeff).toNat := by
  rw [eulerChar_length_eq_addVal_constantCoeff hM hchar hf0,
    Module.length_eq_zero_iff.mpr inferInstance, ENat.toNat_zero, zero_add]

/-- **Coinvariant length formula for pseudo-null-free Iwasawa modules.** -/
theorem length_quotSMulTop_X_eq_addVal_constantCoeff_of_isPseudoNullFree
    [TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0) :
    (Module.length O (M ⧸ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M))).toNat =
      (IsDiscreteValuationRing.addVal O f.constantCoeff).toNat := by
  have := subsingleton_torsionBy_X_of_isPseudoNullFree hM hchar hf0
  exact length_quotSMulTop_X_eq_addVal_constantCoeff hM hchar hf0

end DVRModules
end DVRPowerSeries
end EulerCharAtZero

/-! ### 5. Concrete `[Nontrivial]` Witnesses over $\mathbb{Z}_p\llbracket X \rrbracket$ -/

section PadicWitnesses

private lemma ufd_padicPowerSeries (p : ℕ) [Fact p.Prime] : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
  TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le

private lemma isUnit_two_padicPowerSeries {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    IsUnit (2 : ℤ_[p]⟦X⟧) := by
  have h2 : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, show (2 : ℤ_[p]) = ((2 : ℕ) : ℤ_[p]) by norm_num,
      PadicInt.norm_natCast_eq_one_iff]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr fun hdvd ↦
      hp (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) (Fact.out : p.Prime).two_le)
  have hC := h2.map (C (R := ℤ_[p])); rwa [map_ofNat] at hC

private lemma X_sub_C_p_ne_zero (p : ℕ) [Fact p.Prime] :
    (X - C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 := fun h ↦ by
  have hc : coeff (R := ℤ_[p]) 1 (X - C (p : ℤ_[p])) = coeff (R := ℤ_[p]) 1 0 := congrArg _ h
  have hC : coeff (R := ℤ_[p]) 1 (C (p : ℤ_[p])) = 0 := by rw [coeff_C]; rfl
  rw [map_sub, coeff_one_X, hC, sub_zero, map_zero] at hc; exact one_ne_zero hc

private lemma C_p_ne_zero (p : ℕ) [Fact p.Prime] : (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 :=
  (map_ne_zero_iff _ C_injective).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

private lemma nontrivial_quotient_X_sub_C_p (p : ℕ) [Fact p.Prime] :
    Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X - C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)}) := by
  rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top,
    PowerSeries.isUnit_iff_constantCoeff]; simp [PadicInt.irreducible_p.not_isUnit]

private lemma nontrivial_quotient_C_p (p : ℕ) [Fact p.Prime] :
    Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)}) := by
  rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top,
    PowerSeries.isUnit_iff_constantCoeff]; simp [PadicInt.irreducible_p.not_isUnit]

/-- **Concrete `[Nontrivial]` Poitou–Tate witness over $\mathbb{Z}_p\llbracket X \rrbracket$.** -/
theorem padicInt_poitouTate_mainConjecture_witness (p : ℕ) [Fact p.Prime] :
    let Λ := ℤ_[p]⟦X⟧; let u : Λ := X - C (p : ℤ_[p]); let v : Λ := C (p : ℤ_[p])
    Nontrivial (Λ ⧸ Ideal.span {v}) ∧ Nontrivial (Λ ⧸ Ideal.span {u * v}) ∧
      TauCeti.Iwasawa.torsionFreeRank Λ Λ = 1 ∧ Module.IsTorsion Λ (Λ ⧸ Ideal.span {u * v}) ∧
      TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {v}) =
        TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ (Λ ∙ v)) ∧
      TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {u * v}) = Ideal.span {u * v} := by
  dsimp only; let Λ := ℤ_[p]⟦X⟧; have := ufd_padicPowerSeries p
  let u : Λ := X - C (p : ℤ_[p]); let v : Λ := C (p : ℤ_[p])
  have hu : u ≠ 0 := X_sub_C_p_ne_zero p; have hv : v ≠ 0 := C_p_ne_zero p
  let i : (⊥ : Submodule Λ Λ) →ₗ[Λ] Λ := (⊥ : Submodule Λ Λ).subtype
  let loc : Λ →ₗ[Λ] Λ := LinearMap.mulLeft Λ u
  let δ : Λ →ₗ[Λ] Λ ⧸ Ideal.span {u * v} := (Ideal.span {u * v}).mkQ ∘ₗ LinearMap.mulLeft Λ v
  let π : (Λ ⧸ Ideal.span {u * v}) →ₗ[Λ] Λ ⧸ Ideal.span {v} :=
    Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr ⟨u, mul_comm u v⟩)
  have h_i_loc : Function.Exact i loc := fun s ↦ by
    change u * s = 0 ↔ s ∈ Set.range i; rw [mul_eq_zero, or_iff_right hu]
    refine ⟨fun hs ↦ ⟨0, hs.symm⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    rw [Subsingleton.elim z 0, map_zero] at hz; exact hz.symm
  have h_loc_δ : Function.Exact loc δ := fun y ↦ by
    change Ideal.Quotient.mk (Ideal.span {u * v}) (v * y) = 0 ↔ ∃ s : Λ, u * s = y
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, mul_left_cancel₀ hv (by linear_combination -hq)⟩,
      fun ⟨s, hs⟩ ↦ ⟨s, by linear_combination -v * hs⟩⟩
  have h_δ_π : Function.Exact δ π := fun q ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk (Ideal.span {v}) z = 0 ↔
      ∃ y : Λ, Ideal.Quotient.mk (Ideal.span {u * v}) (v * y) = Ideal.Quotient.mk _ z
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg (Ideal.Quotient.mk _) hy.symm⟩, fun ⟨y, hy⟩ ↦
      let ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy)
      ⟨y - u * k, by linear_combination -hk⟩⟩
  have hπ : Function.Surjective π := fun q ↦
    let ⟨z, hz⟩ := Ideal.Quotient.mk_surjective q; ⟨Ideal.Quotient.mk _ z, hz⟩
  have hcoker_pn : TauCeti.Iwasawa.IsPseudoNull Λ
      (Λ ⧸ LinearMap.range (LinearMap.id : Λ →ₗ[Λ] Λ)) := by
    rw [LinearMap.range_id]; exact .of_subsingleton
  have hequiv := poitouTate_mainConjecture_equiv_eq (A := Λ) (S_str := (⊥ : Submodule Λ Λ))
    (S_rel := Λ) (H_loc := Λ) (X₁ := Λ ⧸ Ideal.span {u * v}) (X₂ := Λ ⧸ Ideal.span {v})
    (c := v) (col := LinearMap.id) (⊥ : Submodule Λ Λ).injective_subtype h_i_loc h_loc_δ h_δ_π hπ
    subsingleton_of_isTorsion_of_isTorsionFree Function.injective_id hcoker_pn (mul_ne_zero hu hv)
  have hX₂_tors : Module.IsTorsion Λ (Λ ⧸ Ideal.span {v}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hv)
  obtain ⟨-, hX₁_tors, hchar_X₁⟩ :=
    hequiv.mp ⟨TauCeti.Iwasawa.torsionFreeRank_self, hX₂_tors, rfl⟩
  have hnt_uv : Nontrivial (Λ ⧸ Ideal.span {u * v}) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (Ideal.Quotient.nontrivial_iff.mp (nontrivial_quotient_C_p p))
      (top_le_iff.mp (htop ▸ Ideal.span_singleton_le_span_singleton.mpr ⟨u, mul_comm u v⟩))
  exact ⟨nontrivial_quotient_C_p p, hnt_uv, TauCeti.Iwasawa.torsionFreeRank_self, hX₁_tors, rfl,
    hchar_X₁⟩

/-- **Concrete `[Nontrivial]` involution $\pm$-eigenspace witness over $\Lambda$.** -/
theorem padicInt_involutionEigenspaces_witness {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    let Λ := ℤ_[p]⟦X⟧; let u : Λ := X - C (p : ℤ_[p]); let N := Λ ⧸ Ideal.span {u}
    let τ : (N × N) ≃ₗ[Λ] (N × N) := LinearEquiv.prodComm Λ N N
    Nontrivial (involutionPlusSubmodule τ) ∧ Nontrivial (involutionMinusSubmodule τ) ∧
      TauCeti.Iwasawa.charIdeal Λ (involutionPlusSubmodule τ) = Ideal.span {u} ∧
      TauCeti.Iwasawa.charIdeal Λ (involutionMinusSubmodule τ) = Ideal.span {u} ∧
      TauCeti.Iwasawa.charIdeal Λ (N × N) = Ideal.span {u ^ 2} := by
  dsimp only; let Λ := ℤ_[p]⟦X⟧; have := ufd_padicPowerSeries p
  let u : Λ := X - C (p : ℤ_[p]); let N := Λ ⧸ Ideal.span {u}
  let τ : (N × N) ≃ₗ[Λ] (N × N) := LinearEquiv.prodComm Λ N N
  have : Nontrivial N := nontrivial_quotient_X_sub_C_p p
  have hN_tors : Module.IsTorsion Λ N :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero (X_sub_C_p_ne_zero p))
  let ePlus : N ≃ₗ[Λ] involutionPlusSubmodule τ :=
    { toFun := fun a ↦ ⟨(a, a), rfl⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun y ↦ y.1.1, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by cases congrArg Prod.fst hab; rfl }
  let eMinus : N ≃ₗ[Λ] involutionMinusSubmodule τ :=
    { toFun := fun a ↦ ⟨(a, -a), by change (-a, a) = -(a, -a); simp⟩,
      map_add' := fun a b ↦ Subtype.ext (Prod.ext rfl (neg_add a b)),
      map_smul' := fun r a ↦ Subtype.ext (Prod.ext rfl (smul_neg r a).symm),
      invFun := fun z ↦ z.1.1, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
        have hEq : b = -a := congrArg Prod.fst hab; subst hEq; rfl }
  have hcharN := TauCeti.Iwasawa.charIdeal_quotient_span_singleton (X_sub_C_p_ne_zero p)
  have hcharPlus := ePlus.symm.charIdeal_eq.trans hcharN
  have hcharMinus := eMinus.symm.charIdeal_eq.trans hcharN
  have hcharProd : TauCeti.Iwasawa.charIdeal Λ (N × N) = Ideal.span {u ^ 2} := by
    rw [charIdeal_eq_mul_involutionEigenspaces (hN_tors.prod hN_tors) τ (fun ⟨_, _⟩ ↦ rfl)
      (isUnit_two_padicPowerSeries hp), hcharPlus, hcharMinus,
      Ideal.span_singleton_mul_span_singleton, sq]
  exact ⟨ePlus.symm.toEquiv.nontrivial, eMinus.symm.toEquiv.nontrivial,
    hcharPlus, hcharMinus, hcharProd⟩

/-- **Concrete `[Nontrivial]` Greenberg Euler-characteristic witness over $\Lambda$.** -/
theorem padicInt_eulerChar_length_witness (p : ℕ) [Fact p.Prime] :
    let Λ := ℤ_[p]⟦X⟧; let f : Λ := X - C (p : ℤ_[p])
    let M := (Λ ⧸ Ideal.span {f}) × (Λ ⧸ Ideal.span {C (p : ℤ_[p]), X})
    Nontrivial M ∧ Nontrivial (Submodule.torsionBy Λ M (X : Λ)) ∧
      TauCeti.Iwasawa.charIdeal Λ M = Ideal.span {f} ∧
      (IsDiscreteValuationRing.addVal ℤ_[p] f.constantCoeff).toNat = 1 ∧
      (Module.length ℤ_[p] (Submodule.torsionBy Λ M (X : Λ))).toNat = 1 ∧
      (Module.length ℤ_[p] (M ⧸ (X : Λ) • (⊤ : Submodule Λ M))).toNat = 2 := by
  dsimp only; let Λ := ℤ_[p]⟦X⟧; have := ufd_padicPowerSeries p
  let f : Λ := X - C (p : ℤ_[p])
  let M₁ := Λ ⧸ Ideal.span {f}; let M₂ := Λ ⧸ Ideal.span {C (p : ℤ_[p]), X}; let M := M₁ × M₂
  have hf0 : f.constantCoeff ≠ 0 := by simp [f, Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]
  have hM₁_tors : Module.IsTorsion Λ M₁ :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero (X_sub_C_p_ne_zero p))
  have hM₂_pn : TauCeti.Iwasawa.IsPseudoNull Λ M₂ :=
    (TauCeti.Iwasawa.isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem (h𝔮 (Ideal.subset_span (by simp)))
        (h𝔮 (Ideal.subset_span (by simp)))
  have hM_tors : Module.IsTorsion Λ M := hM₁_tors.prod hM₂_pn.isTorsion
  have hcharM : TauCeti.Iwasawa.charIdeal Λ M = Ideal.span {f} := by
    rw [TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hM_tors .inl_snd LinearMap.inl_injective
      LinearMap.snd_surjective,
      TauCeti.Iwasawa.charIdeal_quotient_span_singleton (X_sub_C_p_ne_zero p),
      hM₂_pn.charIdeal_eq_top, Ideal.mul_top]
  have hval : (IsDiscreteValuationRing.addVal ℤ_[p] f.constantCoeff).toNat = 1 := by
    have hc : Associated f.constantCoeff (p : ℤ_[p]) :=
      (show f.constantCoeff = -(p : ℤ_[p]) by simp [f]) ▸ Associated.neg_left (Associated.refl _)
    rw [(IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hc,
      IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p, ENat.toNat_one]
  have htorsM₁ : Submodule.torsionBy Λ M₁ (X : Λ) = ⊥ := torsionBy_X_quotient_span_eq_bot hf0
  have htorsM₂_top : Submodule.torsionBy Λ M₂ (X : Λ) = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (Submodule.mem_torsionBy_iff (X : Λ) _).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
  let eM₂ : M₂ ≃ₗ[ℤ_[p]] ℤ_[p] ⧸ maximalIdeal ℤ_[p] := by
    have hsup : Ideal.span {C (p : ℤ_[p]), (X : Λ)} = Ideal.span {C (p : ℤ_[p])} ⊔ Ideal.span {X} :=
      by rw [← Ideal.span_union, Set.singleton_union]
    have hX_eq : Submodule.map (Ideal.span {C (p : ℤ_[p])}).mkQ (Ideal.span {(X : Λ)}) =
        (X : Λ) • (⊤ : Submodule Λ (Λ ⧸ Ideal.span {C (p : ℤ_[p])})) := by
      ext q; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        Submodule.mem_map]
      refine ⟨fun ⟨_, hh, hgh⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hh; exact ⟨Ideal.Quotient.mk _ k, hgh⟩
      · obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨X * k, Ideal.mem_span_singleton.mpr ⟨k, rfl⟩, hy⟩
    have hp_max : Ideal.span {(constantCoeff (R := ℤ_[p]) (C (p : ℤ_[p])))} = maximalIdeal ℤ_[p] :=
      by rw [constantCoeff_C, PadicInt.maximalIdeal_eq_span_p]
    exact (((Submodule.quotEquivOfEq _ _ hsup).trans
      ((Submodule.quotientQuotientEquivQuotientSup _ _).symm.trans
        (Submodule.quotEquivOfEq _ _ hX_eq))).restrictScalars ℤ_[p]).trans
      ((quotSMulTopXQuotientSpanEquiv (C (p : ℤ_[p]))).trans (Submodule.quotEquivOfEq _ _ hp_max))
  let eTors : Submodule.torsionBy Λ M (X : Λ) ≃ₗ[ℤ_[p]] M₂ :=
    { toFun := fun z ↦ z.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun y ↦ ⟨(0, y), by
        rw [Submodule.mem_torsionBy_iff, Prod.smul_mk, smul_zero, Prod.mk_eq_zero]
        exact ⟨rfl, (Submodule.mem_torsionBy_iff (X : Λ) y).mp (htorsM₂_top.symm ▸ mem_top)⟩⟩,
      left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
        rw [Submodule.mem_torsionBy_iff, Prod.smul_mk, Prod.mk_eq_zero] at hab
        cases (Submodule.mem_bot Λ).mp (htorsM₁ ▸ (Submodule.mem_torsionBy_iff (X : Λ) a).mpr hab.1)
        rfl,
      right_inv := fun _ ↦ rfl }
  have hlen_tors : (Module.length ℤ_[p] (Submodule.torsionBy Λ M (X : Λ))).toNat = 1 := by
    have h1 : maximalIdeal ℤ_[p] = maximalIdeal ℤ_[p] ^ 1 := (pow_one _).symm
    rw [eTors.length_eq, eM₂.length_eq, (Submodule.quotEquivOfEq _ _ h1).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, Nat.cast_one, ENat.toNat_one]
  have hlen_quot : (Module.length ℤ_[p] (M ⧸ (X : Λ) • (⊤ : Submodule Λ M))).toNat = 2 := by
    rw [eulerChar_length_eq_addVal_constantCoeff hM_tors hcharM hf0, hlen_tors, hval]
  have : Nontrivial M₁ := nontrivial_quotient_X_sub_C_p p
  have : Nontrivial (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) :=
    Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal ℤ_[p]).ne_top
  exact ⟨inferInstance, (eTors.trans eM₂).toEquiv.nontrivial, hcharM, hval, hlen_tors, hlen_quot⟩

end PadicWitnesses

end Iwasawa
