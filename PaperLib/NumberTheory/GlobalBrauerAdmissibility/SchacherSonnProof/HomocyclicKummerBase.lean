module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.HomocyclicHelpers

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Frobenius.Kummer.LocalUnit
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.NumberField.Kummer.Unramified
import TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Kummer–Chebotarev Base Lemmas for Homocyclic Rank-Two Realization

This module provides the global Kummer–Chebotarev prime-selection and `S`-idele uniformizer
decomposition lemmas used in `HomocyclicLayer`:

1. **`S`-idele decomposition of local uniformizers**:
   `exists_uniformizer_sIdele_decomposition` writes the idele class of a local uniformizer `ϖ` at a
   place `w₀` outside `S` as `(x : IdeleClassGroup (𝓞 K) K)` for an `S`-idele `x` whose coordinates
   outside `S ∪ {w₀}` equal `a` for a global element `a ∈ Kˣ` of valuation `exp 1` at `w₀` and `1`
   outside `S ∪ {w₀}`.
2. **Single-prime Kummer–Chebotarev adjustment prime**:
   `exists_single_prime_kummer_adjustment` constructs an unramified rational prime `q ≡ 1 (mod p^k)`
   outside `S_avoid ∪ {v₁, v₂}` splitting completely in `K` such that all `S_unit`-units, all
   nontrivial `Gal(K/ℚ)`-conjugates of `a`, and all `Gal(K/ℚ)`-conjugates of `b` are local `p^k`-th
   powers at `w_q`, while `a` itself is not a local `p`-th power at `w_q`.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.exists_uniformizer_sIdele_decomposition`
- `TauCeti.Algebra.SchacherSonnProof.exists_single_prime_kummer_adjustment`
-/

public section
noncomputable section

open CategoryTheory IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Module NumberField Polynomial
open scoped NumberField AdeleGaloisAction AdicCompletionExtension Pointwise ValuativeRel

namespace TauCeti.Algebra.SchacherSonnProof

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

/-! ### 1. Radical roots in `SeparableClosure ℚ` and `S`-idele decomposition of uniformizers -/

private lemma exists_nth_root_in_sepClosure
    {F : Type*} [Field F] [CharZero F] [Algebra F (SeparableClosure ℚ)]
    {n : ℕ} (hn : 0 < n) (a : F) :
    ∃ r : SeparableClosure ℚ, r ^ n = algebraMap F (SeparableClosure ℚ) a := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero, zero_pow hn.ne']⟩
  · have _ : IsSepClosure F (SeparableClosure ℚ) :=
      TauCeti.isSepClosure_tower_top ℚ F (SeparableClosure ℚ)
    have hsep := separable_X_pow_sub_C a (Nat.cast_ne_zero.mpr hn.ne') ha
    have hdeg : ((X : F[X]) ^ n - C a).degree ≠ 0 := by
      rw [degree_X_pow_sub_C hn a]; exact (Nat.cast_pos.mpr hn).ne'
    obtain ⟨r, hr⟩ := IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ) _ hdeg hsep
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hr
    exact ⟨r, hr⟩

private lemma hasEnoughRootsOfUnity_of_mem_subfield
    (E₀ : IntermediateField ℚ (SeparableClosure ℚ))
    {m : ℕ} [NeZero m] {ζ₀ : SeparableClosure ℚ}
    (hζ₀ : IsPrimitiveRoot ζ₀ m) (hζ₀_E₀ : ζ₀ ∈ E₀) :
    IsPrimitiveRoot (⟨ζ₀, hζ₀_E₀⟩ : E₀) m ∧ HasEnoughRootsOfUnity E₀ m := by
  have hζE₀ : IsPrimitiveRoot (⟨ζ₀, hζ₀_E₀⟩ : E₀) m := by
    rw [← IsPrimitiveRoot.map_iff_of_injective (f := E₀.val.toRingHom) Subtype.val_injective]
    exact hζ₀
  exact ⟨hζE₀, ⟨⟨⟨ζ₀, hζ₀_E₀⟩, hζE₀⟩, rootsOfUnity.isCyclic E₀ m⟩⟩

/-- Decompose the idele class of a local uniformizer `ϖ` at `w₀` (with `w₀.under (𝓞 ℚ) ∉ S`) as an
`S`-idele `x = ϖ_{w₀} · a` whose coordinates outside `S ∪ {w₀}` come from a global unit `a ∈ Kˣ`
having `w₀`-adic valuation `exp 1` and valuation `1` outside `S ∪ {w₀}`. -/
theorem exists_uniformizer_sIdele_decomposition
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hS_gen : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤)
    (w₀ : HeightOneSpectrum (𝓞 K)) (hw₀_notS : w₀.under (𝓞 ℚ) ∉ S) :
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    ∃ (ϖ : (w₀.adicCompletion K)ˣ) (a : Kˣ) (x : IdeleGroup (𝓞 K) K),
      Valued.v (ϖ : w₀.adicCompletion K) = WithZero.exp (-1) ∧
      x ∈ sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ))) ∧
      (IdeleGroup.ofAdicCompletion (𝓞 K) K w₀ ϖ : IdeleClassGroup (𝓞 K) K) =
        (x : IdeleClassGroup (𝓞 K) K) ∧
      w₀.valuation K (a : K) = WithZero.exp 1 ∧
      (∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∉ S → w ≠ w₀ →
        w.valuation K (a : K) = 1 ∧
          w.ideleFiniteCoord x =
            Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom a) := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  have _ : Finite (𝓞 K ⧸ w₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w₀.ne_bot
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (w₀.adicCompletion K)
  have hϖ_val : Valued.v (ϖ : w₀.adicCompletion K) = WithZero.exp (-1) :=
    (w₀.isUniformizer_iff_valued_eq_exp_neg_one (K := K)).mp hϖ
  obtain ⟨a, ha⟩ := IdeleGroup.exists_valued_ideleFiniteCoord_mul_unitEmbedding_eq_one hS_gen
    (IdeleGroup.ofAdicCompletion (𝓞 K) K w₀ ϖ)
  let x : IdeleGroup (𝓞 K) K :=
    IdeleGroup.ofAdicCompletion (𝓞 K) K w₀ ϖ * IdeleGroup.unitEmbedding (𝓞 K) K a
  have hx_mem : x ∈ sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ))) :=
    mem_sIdeles_iff.mpr fun w hw ↦ ha w (by simpa [mem_primesAbove_iff] using hw)
  have hx_mk : (IdeleGroup.ofAdicCompletion (𝓞 K) K w₀ ϖ : IdeleClassGroup (𝓞 K) K) =
      (x : IdeleClassGroup (𝓞 K) K) :=
    (QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.mpr ⟨a, rfl⟩)).symm
  have hw₀_not_above : w₀ ∉ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))) := by
    rw [mem_primesAbove_iff]; exact fun h ↦ hw₀_notS h
  have ha_w₀ : w₀.valuation K (a : K) = WithZero.exp 1 := by
    have h1 := ha w₀ hw₀_not_above
    rw [map_mul, Units.val_mul, map_mul, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self,
      hϖ_val, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding, Units.coe_map] at h1
    change WithZero.exp (-1 : ℤ) * Valued.v (((a : K) : w₀.adicCompletion K)) = 1 at h1
    rw [w₀.valuedAdicCompletion_eq_valuation'] at h1
    have hexp : WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) = 1 := by
      rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    exact mul_left_cancel₀ WithZero.exp_ne_zero (h1.trans hexp.symm)
  refine ⟨ϖ, a, x, hϖ_val, hx_mem, hx_mk, ha_w₀, fun w hw_notS hw_ne ↦ ?_⟩
  have hw_not_above : w ∉ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))) := by
    rw [mem_primesAbove_iff]; exact fun h ↦ hw_notS h
  have hcoord : w.ideleFiniteCoord x =
      Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom a := by
    dsimp only [x]
    rw [map_mul, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w hw_ne,
      one_mul, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding]
  have hval1 : w.valuation K (a : K) = 1 := by
    have h1 := ha w hw_not_above
    change Valued.v (w.ideleFiniteCoord x : w.adicCompletion K) = 1 at h1
    rw [hcoord, Units.coe_map] at h1
    change Valued.v (((a : K) : w.adicCompletion K)) = 1 at h1
    rwa [w.valuedAdicCompletion_eq_valuation'] at h1
  exact ⟨hval1, hcoord⟩

/-! ### 2. Unramified Kummer towers and Chebotarev prime selection -/

private lemma valuation_map_eq_of_isUnramifiedAt
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [_root_.Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (W : HeightOneSpectrum (𝓞 E)) [W.asIdeal.LiesOver v.asIdeal]
    [Algebra.IsUnramifiedAt (𝓞 F) W.asIdeal] (x : F) :
    W.valuation E (algebraMap F E x) = v.valuation F x := by
  have h := HeightOneSpectrum.valuation_liesOver (K := F) (L := E) v W x
  rw [Ideal.ramificationIdx_eq_one W.asIdeal (𝓞 F), pow_one] at h
  exact h.symm

private lemma not_exists_pow_eq_of_valuation_exp_one
    {E : Type*} [Field E] [NumberField E] (W : HeightOneSpectrum (𝓞 E))
    {p : ℕ} (hp : p.Prime) {x : E} (hx : W.valuation E x = WithZero.exp 1) :
    ∀ y : E, y ^ p ≠ x := by
  intro y hy
  have hval : W.valuation E (y ^ p) = WithZero.exp 1 := hy ▸ hx
  rw [map_pow] at hval
  have hy_ne : W.valuation E y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hp.ne_zero] at hval; exact WithZero.exp_ne_zero hval.symm
  obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp hy_ne
  let m : ℤ := Multiplicative.toAdd z
  have hz' : WithZero.exp m = W.valuation E y := hz
  rw [← hz', ← WithZero.exp_nsmul, WithZero.exp_inj] at hval
  exact hp.not_dvd_one <| Int.natCast_dvd_natCast.mp
    ⟨m, by rw [nsmul_eq_mul] at hval; exact hval.symm⟩

private lemma isUnramifiedAt_cyclotomic_sup
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    {m : ℕ} [NeZero m]
    (w₀ : HeightOneSpectrum (𝓞 K)) (hm : (m : 𝓞 K) ∉ w₀.asIdeal) :
    let Z : IntermediateField ℚ (SeparableClosure ℚ) :=
      IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ m = 1}
    let E₀ : IntermediateField ℚ (SeparableClosure ℚ) := K ⊔ Z
    let _ : _root_.Algebra K E₀ := (IntermediateField.inclusion (le_sup_left : K ≤ E₀)).toAlgebra
    ∀ (Q : Ideal (𝓞 E₀)) [Q.IsPrime] [Q.LiesOver w₀.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q := by
  intro Z E₀ _ Q _ _
  have _ : NeZero ((m : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) m
  have _ : IsCyclotomicExtension {m} ℚ Z := hζ₀.isCyclotomicExtension_adjoin_nth_roots
  have _ : FiniteDimensional ℚ Z := IsCyclotomicExtension.finiteDimensional {m} ℚ Z
  have _ : FiniteDimensional ℚ E₀ := finiteDimensional_sup K Z
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField E₀ := NumberField.of_module_finite ℚ E₀
  have _ : IsScalarTower ℚ K E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hζ₀_E₀ : ζ₀ ∈ E₀ :=
    (le_sup_right : Z ≤ E₀) (IntermediateField.subset_adjoin ℚ _ hζ₀.pow_eq_one)
  let ζE : E₀ := ⟨ζ₀, hζ₀_E₀⟩
  have hζE : IsPrimitiveRoot ζE m := (hasEnoughRootsOfUnity_of_mem_subfield E₀ hζ₀ hζ₀_E₀).1
  have hadj_E : IntermediateField.adjoin K {ζE} = (⊤ : IntermediateField K E₀) := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx_sup : x ∈ K ⊔ IntermediateField.adjoin ℚ {ζ₀} := by
      rwa [hζ₀.adjoin_singleton_eq_adjoin_nth_roots]
    let subQ : IntermediateField ℚ E₀ := (IntermediateField.adjoin K {ζE}).restrictScalars ℚ
    let subE : IntermediateField ℚ (SeparableClosure ℚ) := IntermediateField.lift subQ
    have hK_sub : K ≤ subE := fun y hy ↦ by
      have hy_subQ : (algebraMap K E₀ ⟨y, hy⟩ : E₀) ∈ subQ :=
        (IntermediateField.adjoin K {ζE}).algebraMap_mem ⟨y, hy⟩
      exact (IntermediateField.mem_lift (algebraMap K E₀ ⟨y, hy⟩)).mpr hy_subQ
    have hZ_sub : IntermediateField.adjoin ℚ {ζ₀} ≤ subE := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact (IntermediateField.mem_lift ζE).mpr (IntermediateField.mem_adjoin_simple_self K ζE)
    exact (IntermediateField.mem_lift (⟨x, hx⟩ : E₀)).mp (sup_le hK_sub hZ_sub hx_sup)
  have _ : IsCyclotomicExtension {m} K (IntermediateField.adjoin K {ζE}) :=
    hζE.isCyclotomicExtension_adjoin_singleton
  have _ : IsCyclotomicExtension {m} K E₀ :=
    IsCyclotomicExtension.equiv {m} K _
      ((IntermediateField.equivOfEq hadj_E).trans IntermediateField.topEquiv)
  exact IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem E₀ m hm Q

private def smulSpec {K : Type*} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (w : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K) where
  asIdeal := σ • w.asIdeal
  isPrime := inferInstance
  ne_bot := fun h ↦ w.ne_bot (by
    have h1 := congrArg (σ⁻¹ • ·) h; simpa [inv_smul_smul] using h1)

private lemma under_smulSpec {K : Type*} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (w : HeightOneSpectrum (𝓞 K)) :
    (smulSpec σ w).under (𝓞 ℚ) = w.under (𝓞 ℚ) := by
  apply HeightOneSpectrum.ext
  rw [under_asIdeal, under_asIdeal, Ideal.under_def, Ideal.under_def]
  change Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) (σ • w.asIdeal) =
    Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) w.asIdeal
  ext q
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hq : σ⁻¹ • algebraMap (𝓞 ℚ) (𝓞 K) q = algebraMap (𝓞 ℚ) (𝓞 K) q :=
    NumberField.RingOfIntegers.ext (σ⁻¹.commutes _)
  rw [hq]

private lemma valuation_smul_eq_one_of_ne_one
    {K : IntermediateField ℚ (SeparableClosure ℚ)}
    [NumberField K] {S_unit : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (w₀ : HeightOneSpectrum (𝓞 K)) (hw₀_notSu : w₀.under (𝓞 ℚ) ∉ S_unit)
    (hstab₀ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal = ⊥) {a : Kˣ}
    (ha_out : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∉ S_unit → w ≠ w₀ →
      w.valuation K (a : K) = 1)
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) :
    w₀.valuation K (σ (a : K)) = 1 := by
  let w' : HeightOneSpectrum (𝓞 K) := smulSpec σ⁻¹ w₀
  have hw'_smul : w₀.asIdeal = σ • w'.asIdeal := by
    change w₀.asIdeal = σ • (σ⁻¹ • w₀.asIdeal); rw [smul_inv_smul]
  have hw'_ne : w' ≠ w₀ := fun heq ↦ hσ <| inv_eq_one.mp <| Subgroup.mem_bot.mp <|
    hstab₀ ▸ MulAction.mem_stabilizer_iff.mpr (congrArg HeightOneSpectrum.asIdeal heq)
  rw [valuation_apply_eq_of_asIdeal_eq_smul σ hw'_smul (a : K)]
  exact ha_out w' (under_smulSpec σ⁻¹ w₀ ▸ hw₀_notSu) hw'_ne

private lemma valuation_smul_eq_one_outside_orbit
    {K : IntermediateField ℚ (SeparableClosure ℚ)}
    [NumberField K] {S_unit : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (w₀ : HeightOneSpectrum (𝓞 K)) {a : Kˣ}
    (ha_out : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∉ S_unit → w ≠ w₀ →
      w.valuation K (a : K) = 1)
    (w : HeightOneSpectrum (𝓞 K)) (hw_notSu : w.under (𝓞 ℚ) ∉ S_unit)
    (hw_under_ne : w.under (𝓞 ℚ) ≠ w₀.under (𝓞 ℚ)) (σ : K ≃ₐ[ℚ] K) :
    w.valuation K (σ (a : K)) = 1 := by
  let w' : HeightOneSpectrum (𝓞 K) := smulSpec σ⁻¹ w
  have hw'_smul : w.asIdeal = σ • w'.asIdeal := by
    change w.asIdeal = σ • (σ⁻¹ • w.asIdeal); rw [smul_inv_smul]
  have hw'_under := under_smulSpec σ⁻¹ w
  rw [valuation_apply_eq_of_asIdeal_eq_smul σ hw'_smul (a : K)]
  exact ha_out w' (hw'_under ▸ hw_notSu)
    fun heq ↦ hw_under_ne (hw'_under.symm.trans (congrArg _ heq))

private lemma exists_galois_closure_aut_fixing_subfield_moving_root
    (M : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ M]
    {p : ℕ} (hp : p.Prime)
    {ζp : SeparableClosure ℚ} (hζp : IsPrimitiveRoot ζp p) (hζp_M : ζp ∈ M)
    {a_val : SeparableClosure ℚ} (ha_M : a_val ∈ M)
    {α : SeparableClosure ℚ} (hα : α ^ p = a_val)
    (hnot_pow_M : ∀ y : M, y ^ p ≠ (⟨a_val, ha_M⟩ : M)) :
    ∃ (L_big : IntermediateField ℚ (SeparableClosure ℚ))
      (_ : FiniteDimensional ℚ L_big) (_ : IsGalois ℚ L_big)
      (_ : M ≤ L_big) (hα_L : α ∈ L_big) (τ_L : L_big ≃ₐ[ℚ] L_big),
      (∀ x : L_big, x.1 ∈ M → τ_L x = x) ∧
      τ_L ⟨α, hα_L⟩ ≠ ⟨α, hα_L⟩ := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : IsScalarTower ℚ M (SeparableClosure ℚ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let a_M : M := ⟨a_val, ha_M⟩
  have hα_M : α ^ p = algebraMap M (SeparableClosure ℚ) a_M := hα
  let N_rel : IntermediateField M (SeparableClosure ℚ) := IntermediateField.adjoin M {α}
  let α_N : N_rel := IntermediateField.AdjoinSimple.gen M α
  have hα_N : α_N ^ p = algebraMap M N_rel a_M := by
    apply Subtype.val_injective; simpa [α_N] using hα_M
  have hirr : Irreducible ((X : M[X]) ^ p - C a_M) :=
    irreducible_X_pow_sub_C_of_prime hp hnot_pow_M
  have hα_int : IsIntegral M α := IsIntegral.of_pow hp.pos (by
    rw [hα_M]; exact isIntegral_algebraMap)
  have hfin_N_rel : Module.finrank M N_rel = p := by
    have hmin : minpoly M α = (X : M[X]) ^ p - C a_M := by
      refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ hp.ne_zero)).symm
      rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; exact hα_M
    rw [IntermediateField.adjoin.finrank hα_int, hmin, natDegree_X_pow_sub_C]
  have hζp_M' : IsPrimitiveRoot (⟨ζp, hζp_M⟩ : M) p :=
    (hasEnoughRootsOfUnity_of_mem_subfield M hζp hζp_M).1
  have _ : FiniteDimensional M N_rel := Module.finite_of_finrank_pos (hfin_N_rel ▸ hp.pos)
  have hgen_N : IntermediateField.adjoin M {α_N} = (⊤ : IntermediateField M N_rel) := by
    apply IntermediateField.map_injective N_rel.val
    rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  have _ : IsGalois M N_rel :=
    TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζp_M' hα_N hgen_N
  have hcard_gal : Nat.card (N_rel ≃ₐ[M] N_rel) = p := by
    rw [IsGalois.card_aut_eq_finrank, hfin_N_rel]
  have _ : Nontrivial (N_rel ≃ₐ[M] N_rel) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcard_gal ▸ hp.one_lt)
  obtain ⟨τ_N, hτ_N_ne⟩ := exists_ne (1 : N_rel ≃ₐ[M] N_rel)
  have hτ_N_move : τ_N α_N ≠ α_N := by
    intro hfix; apply hτ_N_ne
    have htop : Algebra.adjoin M {α_N} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsIntegral.of_pow hp.pos (hα_N ▸ isIntegral_algebraMap)).isAlgebraic, hgen_N,
        IntermediateField.top_toSubalgebra]
    exact AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top htop
      (Set.eqOn_singleton.mpr hfix))
  let N_Q : IntermediateField ℚ (SeparableClosure ℚ) := N_rel.restrictScalars ℚ
  have hM_le_N : M ≤ N_Q := fun x hx ↦ N_rel.algebraMap_mem ⟨x, hx⟩
  let _ : _root_.Algebra M N_Q := (IntermediateField.inclusion hM_le_N).toAlgebra
  have _ : IsScalarTower ℚ M N_Q := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let τ_NQ : N_Q ≃ₐ[M] N_Q :=
    { toFun := fun x ↦ ⟨(τ_N ⟨x.1, x.2⟩).1, (τ_N ⟨x.1, x.2⟩).2⟩
      invFun := fun x ↦ ⟨(τ_N.symm ⟨x.1, x.2⟩).1, (τ_N.symm ⟨x.1, x.2⟩).2⟩
      left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (τ_N.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (τ_N.apply_symm_apply ⟨x.1, x.2⟩))
      map_mul' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_mul τ_N ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_add τ_N ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      commutes' := fun m ↦ Subtype.ext (congrArg Subtype.val (τ_N.commutes m)) }
  have _ : FiniteDimensional M N_Q := by
    let eN : N_rel ≃ₐ[M] N_Q := AlgEquiv.ofRingEquiv
      (f := { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
              map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }) (fun _ ↦ rfl)
    exact Module.Finite.equiv eN.toLinearEquiv
  have _ : FiniteDimensional ℚ N_Q := Module.Finite.trans M N_Q
  let L_big : IntermediateField ℚ (SeparableClosure ℚ) :=
    normalClosure ℚ N_Q (SeparableClosure ℚ)
  have hN_le_L : N_Q ≤ L_big := IntermediateField.le_normalClosure N_Q
  have hM_le_L : M ≤ L_big := hM_le_N.trans hN_le_L
  have _ : FiniteDimensional ℚ L_big :=
    normalClosure.is_finiteDimensional ℚ N_Q (SeparableClosure ℚ)
  have _ : Normal ℚ L_big := normalClosure.normal ℚ N_Q (SeparableClosure ℚ)
  have _ : Algebra.IsSeparable ℚ L_big :=
    Algebra.isSeparable_tower_bot_of_isSeparable ℚ L_big (SeparableClosure ℚ)
  have _ : IsGalois ℚ L_big := ⟨⟩
  let _ : _root_.Algebra M L_big := (IntermediateField.inclusion hM_le_L).toAlgebra
  have _ : IsScalarTower ℚ M L_big := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : _root_.Algebra N_Q L_big := (IntermediateField.inclusion hN_le_L).toAlgebra
  have _ : IsScalarTower M N_Q L_big := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Normal M L_big := Normal.tower_top_of_normal ℚ M L_big
  let τ_L_M : L_big ≃ₐ[M] L_big := τ_NQ.liftNormal L_big
  let τ_L : L_big ≃ₐ[ℚ] L_big := τ_L_M.restrictScalars ℚ
  have hα_L : α ∈ L_big := hN_le_L (IntermediateField.mem_adjoin_simple_self M α)
  refine ⟨L_big, ‹_›, ‹_›, hM_le_L, hα_L, τ_L, fun x hx ↦ τ_L_M.commutes ⟨x.1, hx⟩, ?_⟩
  intro hfix
  have hlift := τ_NQ.liftNormal_commutes L_big ⟨α, IntermediateField.mem_adjoin_simple_self M α⟩
  have hval : (τ_L ⟨α, hα_L⟩).1 = (τ_N α_N).1 := congrArg Subtype.val hlift
  exact hτ_N_move (Subtype.ext (hval.symm.trans (congrArg Subtype.val hfix)))

private lemma frob_kummer_adicCompletion_transfer
    {E₀ M L_big : IntermediateField ℚ (SeparableClosure ℚ)}
    [IsGalois ℚ L_big]
    [NumberField E₀] [NumberField L_big]
    (hE₀_M : E₀ ≤ M) (hM_le_L : M ≤ L_big)
    {p k : ℕ} [NeZero (p ^ k)] [NeZero p]
    {ζE₀ ζp_E₀ : E₀} (hζE₀ : IsPrimitiveRoot ζE₀ (p ^ k)) (hζp_E₀ : IsPrimitiveRoot ζp_E₀ p)
    {a_E₀ : E₀} {α : SeparableClosure ℚ} (hα : α ^ p = (a_E₀ : SeparableClosure ℚ))
    (hα_L : α ∈ L_big)
    (τ_L : L_big ≃ₐ[ℚ] L_big)
    (hτ_L_fix_M : ∀ x : L_big, x.1 ∈ M → τ_L x = x)
    (hτ_L_move_α : τ_L ⟨α, hα_L⟩ ≠ ⟨α, hα_L⟩)
    {Q : Ideal (𝓞 L_big)} [Q.IsPrime] [Algebra.IsUnramifiedAt (𝓞 ℚ) Q]
    (hτ_frob : IsArithFrobAt (𝓞 ℚ) τ_L Q)
    (W_q : HeightOneSpectrum (𝓞 E₀))
    (hWq_def : let _ : _root_.Algebra E₀ L_big :=
      (IntermediateField.inclusion (hE₀_M.trans hM_le_L)).toAlgebra
      W_q.asIdeal = Q.under (𝓞 E₀))
    (hWq_inert : W_q.asIdeal.inertiaDeg (𝓞 ℚ) = 1)
    (hp_not_Wq : (p : 𝓞 E₀) ∉ W_q.asIdeal) :
    (∀ (x : E₀) {r : SeparableClosure ℚ}, r ∈ M → r ^ (p ^ k) = (x : SeparableClosure ℚ) →
      W_q.valuation E₀ x = 1 →
      ∃ c : W_q.adicCompletion E₀, c ^ (p ^ k) = algebraMap E₀ (W_q.adicCompletion E₀) x) ∧
    (W_q.valuation E₀ a_E₀ = 1 →
      ∀ c : W_q.adicCompletion E₀,
        c ^ p ≠ algebraMap E₀ (W_q.adicCompletion E₀) a_E₀) := by
  have hE₀_le_L : E₀ ≤ L_big := hE₀_M.trans hM_le_L
  let _ : _root_.Algebra E₀ L_big := (IntermediateField.inclusion hE₀_le_L).toAlgebra
  have _ : IsScalarTower ℚ E₀ L_big := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 E₀) (𝓞 L_big) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsGalois E₀ L_big := IsGalois.tower_top_of_isGalois ℚ E₀ L_big
  have _ : Q.LiesOver W_q.asIdeal := ⟨hWq_def⟩
  let τ_L_E₀ : L_big ≃ₐ[E₀] L_big :=
    AlgEquiv.ofRingEquiv (f := τ_L.toRingEquiv)
      (fun x ↦ hτ_L_fix_M (algebraMap E₀ L_big x) (hE₀_M x.2))
  obtain ⟨τ₀, hτ₀_frob⟩ := exists_isArithFrobAt E₀ Q hτ_frob.ne_bot
  have hτ_eq : τ_L_E₀ = τ₀ := by
    apply AlgEquiv.restrictScalars_injective ℚ
    rw [NumberField.restrictScalars_eq_pow_inertiaDeg (K := ℚ) (M := E₀) hτ_frob hτ₀_frob,
      ← hWq_def, hWq_inert, pow_one]
    rfl
  have hτ_E₀_frob : IsArithFrobAt (𝓞 E₀) τ_L_E₀ Q := hτ_eq ▸ hτ₀_frob
  have hpk_not_Wq : ((p ^ k : ℕ) : 𝓞 E₀) ∉ W_q.asIdeal := by
    rw [Nat.cast_pow]; exact fun h ↦ hp_not_Wq (W_q.isPrime.mem_of_pow_mem k h)
  constructor
  · intro x r hr_M hr_pow hx_val
    let r_L : L_big := ⟨r, hM_le_L hr_M⟩
    have hr_pow_L : r_L ^ (p ^ k) = algebraMap E₀ L_big x := Subtype.ext hr_pow
    have hfix_r : τ_L_E₀ r_L = r_L := hτ_L_fix_M r_L hr_M
    exact (hτ_E₀_frob.apply_eq_self_iff_exists_pow_eq_adicCompletion (v := W_q)
      hζE₀.toInteger_isPrimitiveRoot hpk_not_Wq hx_val hr_pow_L).mp hfix_r
  · intro ha_val_Wq c hc
    let α_L : L_big := ⟨α, hα_L⟩
    have hα_pow_L : α_L ^ p = algebraMap E₀ L_big a_E₀ := Subtype.ext hα
    have hfix := (hτ_E₀_frob.apply_eq_self_iff_exists_pow_eq_adicCompletion (v := W_q)
      hζp_E₀.toInteger_isPrimitiveRoot hp_not_Wq ha_val_Wq hα_pow_L).mpr ⟨c, hc⟩
    exact hτ_L_move_α hfix

private lemma split_completion_finrank_one_of_chebotarev_frob
    {K E₀ L_big : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [IsGalois ℚ E₀]
    [IsGalois ℚ L_big]
    [NumberField K] [NumberField E₀] [NumberField L_big]
    (hK_E₀ : K ≤ E₀) (hE₀_L : E₀ ≤ L_big)
    {q : ℕ} (hq : q.Prime) (v_q : HeightOneSpectrum (𝓞 ℚ))
    (hv_eq : ratPrimePlace q hq = v_q)
    (τ_L : L_big ≃ₐ[ℚ] L_big)
    (hv_frob : v_q ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L_big (ConjClasses.mk τ_L))
    (Q : Ideal (𝓞 L_big)) [Q.IsPrime] [Q.LiesOver v_q.asIdeal] (hQ_ne_bot : Q ≠ ⊥)
    (hτ_frob : IsArithFrobAt (𝓞 ℚ) τ_L Q)
    (hτ_fix_E₀ : let _ : _root_.Algebra E₀ L_big := (IntermediateField.inclusion hE₀_L).toAlgebra
      ∀ x : E₀, τ_L (algebraMap E₀ L_big x) = algebraMap E₀ L_big x) :
    let _ : _root_.Algebra K E₀ := (IntermediateField.inclusion hK_E₀).toAlgebra
    let _ : _root_.Algebra E₀ L_big := (IntermediateField.inclusion hE₀_L).toAlgebra
    IsUnramifiedAtPrime K q ∧
    Algebra.IsUnramifiedAt (𝓞 ℚ) Q ∧
    ∃ (w_q : HeightOneSpectrum (𝓞 K)) (W_q : HeightOneSpectrum (𝓞 E₀))
      (_ : W_q.asIdeal.LiesOver w_q.asIdeal),
      W_q.asIdeal = Q.under (𝓞 E₀) ∧
      W_q.under (𝓞 ℚ) = v_q ∧
      w_q.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal ∧
      Algebra.IsUnramifiedAt (𝓞 K) W_q.asIdeal ∧
      W_q.asIdeal.inertiaDeg (𝓞 ℚ) = 1 ∧
      Module.finrank (w_q.adicCompletion K) (W_q.adicCompletion E₀) = 1 ∧
      IsArithFrobAt (𝓞 ℚ) (1 : K ≃ₐ[ℚ] K) w_q.asIdeal := by
  let _ : _root_.Algebra K E₀ := (IntermediateField.inclusion hK_E₀).toAlgebra
  let _ : _root_.Algebra E₀ L_big := (IntermediateField.inclusion hE₀_L).toAlgebra
  let _ : _root_.Algebra K L_big := (IntermediateField.inclusion (hK_E₀.trans hE₀_L)).toAlgebra
  have _ : IsScalarTower ℚ K E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℚ K L_big := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℚ E₀ L_big := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K E₀ L_big := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 L_big) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 E₀) (𝓞 L_big) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower (𝓞 K) (𝓞 E₀) (𝓞 L_big) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower ℤ (𝓞 K) (𝓞 L_big) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 E₀) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have hQ_over : Q.LiesOver v_q.asIdeal := inferInstance
  have hq_unr_K : IsUnramifiedAtPrime K q := by
    rw [isUnramifiedAtPrime_iff]; dsimp only
    intro P hPp hPover
    have _ : P.LiesOver v_q.asIdeal :=
      hv_eq ▸ (liesOver_span_iff_liesOver_ratPrimePlace hq P).mp hPover
    have _ : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
      (Ideal.ne_bot_of_liesOver_of_ne_bot v_q.ne_bot P) hPp
    obtain ⟨Q', hQ'max, hQ'_over_P⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L_big) P
    have _ : Q'.IsPrime := hQ'max.isPrime
    have _ : Q'.LiesOver P := hQ'_over_P
    have _ : Q'.LiesOver v_q.asIdeal := Ideal.LiesOver.trans Q' P v_q.asIdeal
    have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) Q' :=
      NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv_frob Q'
    have _ : Algebra.IsUnramifiedAt ℤ Q' := by
      rw [← Ideal.ramificationIdx_eq_one_iff (R := ℤ) (q := Q'),
        ← Ideal.ramificationIdx_ringOfIntegers_rat_eq_int Q',
        Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := Q')]
      infer_instance
    exact Algebra.IsUnramifiedAt.of_liesOver ℤ P Q'
  let w_q : HeightOneSpectrum (𝓞 K) :=
    ⟨Q.under (𝓞 K), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 K) hQ_ne_bot⟩
  have hwq_over : w_q.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal := by
    rw [hv_eq]
    exact ⟨by
      change v_q.asIdeal = (Q.under (𝓞 K)).under (𝓞 ℚ)
      rw [Ideal.under_under]; exact hQ_over.over⟩
  have hτ_K : τ_L.restrictNormal K = 1 := AlgEquiv.ext fun x ↦ by
    have h1 := AlgEquiv.restrictNormal_commutes τ_L K x
    have hkx : algebraMap K L_big x = algebraMap E₀ L_big (algebraMap K E₀ x) := rfl
    rw [hkx, hτ_fix_E₀ (algebraMap K E₀ x), ← hkx] at h1
    exact (algebraMap K L_big).injective h1
  have hwq_frob : IsArithFrobAt (𝓞 ℚ) (1 : K ≃ₐ[ℚ] K) w_q.asIdeal :=
    hτ_K ▸ hτ_frob.restrictNormal (M := K)
  let W_q : HeightOneSpectrum (𝓞 E₀) :=
    ⟨Q.under (𝓞 E₀), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 E₀) hQ_ne_bot⟩
  have hWq_over_vq : W_q.asIdeal.LiesOver v_q.asIdeal :=
    ⟨by
      change v_q.asIdeal = (Q.under (𝓞 E₀)).under (𝓞 ℚ)
      rw [Ideal.under_under]; exact hQ_over.over⟩
  have hWq_over_wq : W_q.asIdeal.LiesOver w_q.asIdeal :=
    ⟨by change Q.under (𝓞 K) = (Q.under (𝓞 E₀)).under (𝓞 K); rw [Ideal.under_under]⟩
  have _ : Q.LiesOver W_q.asIdeal := ⟨rfl⟩
  have hτ_E₀ : τ_L.restrictNormal E₀ = 1 := AlgEquiv.ext fun x ↦ by
    have h1 := AlgEquiv.restrictNormal_commutes τ_L E₀ x
    rw [hτ_fix_E₀ x] at h1
    exact (algebraMap E₀ L_big).injective h1
  have hWq_frob : IsArithFrobAt (𝓞 ℚ) (1 : E₀ ≃ₐ[ℚ] E₀) W_q.asIdeal :=
    hτ_E₀ ▸ hτ_frob.restrictNormal (M := E₀)
  have hQ_unr_Q : Algebra.IsUnramifiedAt (𝓞 ℚ) Q :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv_frob Q
  have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) W_q.asIdeal :=
    Algebra.IsUnramifiedAt.of_liesOver (𝓞 ℚ) W_q.asIdeal Q
  have hWq_ram : W_q.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    Ideal.ramificationIdx_eq_one W_q.asIdeal (𝓞 ℚ)
  have hWq_unr_K : Algebra.IsUnramifiedAt (𝓞 K) W_q.asIdeal := by
    have _ : w_q.asIdeal.LiesOver v_q.asIdeal := hv_eq ▸ hwq_over
    have hmul : w_q.asIdeal.ramificationIdx (𝓞 ℚ) * W_q.asIdeal.ramificationIdx (𝓞 K) = 1 := by
      rw [← Ideal.ramificationIdx_tower (R := 𝓞 ℚ) w_q.asIdeal W_q.asIdeal, hWq_ram]
    exact (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 K) (q := W_q.asIdeal)).mp
      (Nat.eq_one_of_mul_eq_one_left hmul)
  have hWq_inert : W_q.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
    rw [← Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt W_q.asIdeal hWq_frob, orderOf_one]
  have hfin_Wq_vq : Module.finrank (v_q.adicCompletion ℚ) (W_q.adicCompletion E₀) = 1 := by
    rw [← v_q.card_stabilizer_eq_finrank_adicCompletion W_q,
      Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) W_q.asIdeal,
      hWq_ram, hWq_inert, mul_one]
  have hfin_Wq_wq : Module.finrank (w_q.adicCompletion K) (W_q.adicCompletion E₀) = 1 := by
    have _ : w_q.asIdeal.LiesOver v_q.asIdeal := hv_eq ▸ hwq_over
    have _ : IsScalarTower (v_q.adicCompletion ℚ) (w_q.adicCompletion K) (W_q.adicCompletion E₀) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ by
        rw [v_q.algebraMap_eq_completionAlgHom w_q, w_q.algebraMap_eq_completionAlgHom W_q,
          v_q.algebraMap_eq_completionAlgHom W_q, ← v_q.completionAlgHom_comp w_q W_q]
        rfl
    have _ : Module.Free (v_q.adicCompletion ℚ) (w_q.adicCompletion K) :=
      Module.Free.of_divisionRing _ _
    have _ : Module.Free (w_q.adicCompletion K) (W_q.adicCompletion E₀) :=
      Module.Free.of_divisionRing _ _
    have hmul := @Module.finrank_mul_finrank (v_q.adicCompletion ℚ)
      (w_q.adicCompletion K) (W_q.adicCompletion E₀) _ _ _ _ _ _ _ _ _
    rw [hfin_Wq_vq] at hmul
    exact Nat.eq_one_of_mul_eq_one_left hmul
  exact ⟨hq_unr_K, hQ_unr_Q, w_q, W_q, hWq_over_wq, rfl, under_eq_iff_liesOver.mpr hWq_over_vq,
    hwq_over, hWq_unr_K, hWq_inert, hfin_Wq_wq, hwq_frob⟩

private lemma chebotarev_prime_local_properties
    (K E₀ M L_big : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [FiniteDimensional ℚ E₀] [IsGalois ℚ E₀]
    [FiniteDimensional ℚ L_big] [IsGalois ℚ L_big]
    (hK_E₀ : K ≤ E₀) (hE₀_M : E₀ ≤ M) (hM_le_L : M ≤ L_big)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {ζ₀ : SeparableClosure ℚ} (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ k)) (hζ₀_E₀ : ζ₀ ∈ E₀)
    {a : K} {α : SeparableClosure ℚ} (hα : α ^ p = (a : SeparableClosure ℚ)) (hα_L : α ∈ L_big)
    (τ_L : L_big ≃ₐ[ℚ] L_big)
    (hτ_L_fix_M : ∀ x : L_big, x.1 ∈ M → τ_L x = x)
    (hτ_L_move_α : τ_L ⟨α, hα_L⟩ ≠ ⟨α, hα_L⟩)
    (S_all : Finset (HeightOneSpectrum (𝓞 ℚ))) (hp_all : ratPrimePlace p hp ∈ S_all) :
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    let _ : NumberField E₀ := NumberField.of_module_finite ℚ E₀
    let _ : _root_.Algebra K E₀ := (IntermediateField.inclusion hK_E₀).toAlgebra
    ∃ (q : ℕ) (hq : q.Prime) (w_q : HeightOneSpectrum (𝓞 K)) (W_q : HeightOneSpectrum (𝓞 E₀))
      (_ : W_q.asIdeal.LiesOver w_q.asIdeal),
      ratPrimePlace q hq ∉ S_all ∧
      ((q : ℕ) : ZMod (p ^ k)) = 1 ∧
      IsUnramifiedAtPrime K q ∧
      w_q.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal ∧
      Algebra.IsUnramifiedAt (𝓞 K) W_q.asIdeal ∧
      Module.finrank (w_q.adicCompletion K) (W_q.adicCompletion E₀) = 1 ∧
      IsArithFrobAt (𝓞 ℚ) (1 : K ≃ₐ[ℚ] K) w_q.asIdeal ∧
      (∀ (x : E₀) {r : SeparableClosure ℚ}, r ∈ M → r ^ (p ^ k) = (x : SeparableClosure ℚ) →
        W_q.valuation E₀ x = 1 →
        ∃ c : W_q.adicCompletion E₀, c ^ (p ^ k) = algebraMap E₀ (W_q.adicCompletion E₀) x) ∧
      (W_q.valuation E₀ ⟨(a : SeparableClosure ℚ), hK_E₀ a.2⟩ = 1 →
        ∀ c : W_q.adicCompletion E₀,
          c ^ p ≠ algebraMap E₀ (W_q.adicCompletion E₀) ⟨(a : SeparableClosure ℚ), hK_E₀ a.2⟩) := by
  classical
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField E₀ := NumberField.of_module_finite ℚ E₀
  let _ : NumberField L_big := NumberField.of_module_finite ℚ L_big
  let _ : _root_.Algebra K E₀ := (IntermediateField.inclusion hK_E₀).toAlgebra
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have _ : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hζE₀, hEnough_pk⟩ := hasEnoughRootsOfUnity_of_mem_subfield E₀ hζ₀ hζ₀_E₀
  have _ := hEnough_pk
  have _ : HasEnoughRootsOfUnity E₀ p :=
    HasEnoughRootsOfUnity.of_dvd E₀ (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk))
  obtain ⟨ζp_E₀, hζp_E₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E₀ p
  have hE₀_le_L : E₀ ≤ L_big := hE₀_M.trans hM_le_L
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L_big (ConjClasses.mk τ_L)
  obtain ⟨v_q, hv_frob, hv_not_all⟩ := (hinf.sdiff S_all.finite_toSet).nonempty
  have hv_not_all' : v_q ∉ S_all := fun h ↦ hv_not_all (Finset.mem_coe.mpr h)
  have hv_not_p : v_q ≠ ratPrimePlace p hp := fun h ↦ hv_not_all' (h ▸ hp_all)
  let q : ℕ := Rat.HeightOneSpectrum.natGenerator v_q
  have hq : q.Prime := Rat.HeightOneSpectrum.prime_natGenerator v_q
  have hv_eq : ratPrimePlace q hq = v_q :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply v_q
  obtain ⟨⟨Q, hQp, hQover⟩, hτ_frob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_frob
  have _ : Q.IsPrime := hQp
  have _ : Q.LiesOver v_q.asIdeal := hQover
  have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v_q.ne_bot Q
  let ζL : L_big := ⟨ζ₀, hE₀_le_L hζ₀_E₀⟩
  have hζL : IsPrimitiveRoot ζL (p ^ k) :=
    (hasEnoughRootsOfUnity_of_mem_subfield L_big hζ₀ (hE₀_le_L hζ₀_E₀)).1
  have hpk_not_vq : ((p ^ k : ℕ) : 𝓞 ℚ) ∉ v_q.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
      Rat.HeightOneSpectrum.absNorm_asIdeal]
    intro hdvd
    have hqp := (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hdvd)).resolve_left hq.ne_one
    exact hv_not_p (hv_eq.symm.trans (by simp [hqp]))
  have hpow_q := hτ_frob.apply_eq_pow_absNorm_of_pow_eq_one hζL.pow_eq_one v_q hpk_not_vq Q
  rw [hτ_L_fix_M ζL (hE₀_M hζ₀_E₀), Rat.HeightOneSpectrum.absNorm_asIdeal] at hpow_q
  have hq_mod : ((q : ℕ) : ZMod (p ^ k)) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    have hqm1 : ζL ^ (q - 1) = 1 := by
      have hmul : ζL ^ (q - 1) * ζL = 1 * ζL := by
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq.one_le]
        exact hpow_q.symm
      exact mul_right_cancel₀ (hζL.ne_zero hpk_pos.ne') hmul
    exact ((Nat.modEq_iff_dvd' hq.one_le).mpr (hζL.dvd_of_pow_eq_one (q - 1) hqm1)).symm
  obtain ⟨hq_unr_K, hQ_unr_Q, w_q, W_q, hWq_over_wq, hWq_def, hWq_under_Q, hwq_over, hWq_unr_K,
      hWq_inert, hfin_Wq_wq, hwq_frob⟩ :=
    split_completion_finrank_one_of_chebotarev_frob hK_E₀ hE₀_le_L hq v_q hv_eq τ_L hv_frob Q
      hQ_ne_bot hτ_frob (fun x ↦ hτ_L_fix_M ⟨x.1, hE₀_le_L x.2⟩ (hE₀_M x.2))
  have _ := hQ_unr_Q
  have hp_not_Wq : (p : 𝓞 E₀) ∉ W_q.asIdeal :=
    natPrime_notMem_of_under_ne W_q hp (hWq_under_Q ▸ hv_not_p)
  obtain ⟨hM_pow, ha_not_pow_Wq⟩ :=
    frob_kummer_adicCompletion_transfer hE₀_M hM_le_L hζE₀ hζp_E₀
      (a_E₀ := ⟨(a : SeparableClosure ℚ), hK_E₀ a.2⟩) hα hα_L τ_L hτ_L_fix_M hτ_L_move_α
      hτ_frob W_q hWq_def hWq_inert hp_not_Wq
  exact ⟨q, hq, w_q, W_q, hWq_over_wq, hv_eq.symm ▸ hv_not_all', hq_mod, hq_unr_K, hwq_over,
    hWq_unr_K, hfin_Wq_wq, hwq_frob, hM_pow, ha_not_pow_Wq⟩

private lemma exists_kummer_subfield_over_cyclotomic
    (K E₀ : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ E₀]
    (hK_E₀ : K ≤ E₀)
    {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    {ζ₀ : SeparableClosure ℚ} (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ k)) (hζ₀_E₀ : ζ₀ ∈ E₀)
    (S_avoid S_unit S_base : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hS_sub : S_unit ⊆ S_avoid) (hp_Sav : ratPrimePlace p hp ∈ S_avoid)
    (w₀ w_other : HeightOneSpectrum (𝓞 K))
    (hS_base_iff : ∀ v, v ∈ S_base ↔ v = w_other.under (𝓞 ℚ) ∨ v ∈ S_avoid)
    (hw₀_notS : w₀.under (𝓞 ℚ) ∉ S_avoid)
    (hv_ne : w₀.under (𝓞 ℚ) ≠ w_other.under (𝓞 ℚ))
    (hstab₀ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal = ⊥)
    (hW₀_unr_all : let _ : _root_.Algebra K E₀ := (IntermediateField.inclusion hK_E₀).toAlgebra
      ∀ (Q : Ideal (𝓞 E₀)) [Q.IsPrime] [Q.LiesOver w₀.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q)
    (a : Kˣ)
    (ha_w₀ : let _ : NumberField K := NumberField.of_module_finite ℚ K
      w₀.valuation K (a : K) = WithZero.exp 1)
    (ha_out : let _ : NumberField K := NumberField.of_module_finite ℚ K
      ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∉ S_unit → w ≠ w₀ →
        w.valuation K (a : K) = 1) :
    let _ : NumberField E₀ := NumberField.of_module_finite ℚ E₀
    let _ : _root_.Algebra K E₀ := (IntermediateField.inclusion hK_E₀).toAlgebra
    ∃ (M : IntermediateField ℚ (SeparableClosure ℚ)) (_ : FiniteDimensional ℚ M) (hE₀_M : E₀ ≤ M),
      (∀ y : M, y ^ p ≠ (⟨((a : K) : SeparableClosure ℚ), hE₀_M (hK_E₀ (a : K).2)⟩ : M)) ∧
      (∀ x : Kˣ,
        (Units.map (algebraMap K E₀).toMonoidHom x ∈
          (primesAbove (𝓞 ℚ) (𝓞 E₀) (S_base : Set (HeightOneSpectrum (𝓞 ℚ)))).unit E₀ ∨
         ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 ∧ x = Units.map σ.toAlgHom.toMonoidHom a) →
        ∃ r : SeparableClosure ℚ, r ∈ M ∧
          r ^ (p ^ k) = ((algebraMap K E₀ (x : K) : E₀) : SeparableClosure ℚ)) := by
  classical
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField E₀ := NumberField.of_module_finite ℚ E₀
  let _ : _root_.Algebra K E₀ := (IntermediateField.inclusion hK_E₀).toAlgebra
  have _ : IsScalarTower ℚ K E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K E₀ (SeparableClosure ℚ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℚ E₀ (SeparableClosure ℚ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 E₀) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hw₀_notP : w₀.under (𝓞 ℚ) ≠ ratPrimePlace p hp := fun h ↦ hw₀_notS (h ▸ hp_Sav)
  have hw₀_notSu : w₀.under (𝓞 ℚ) ∉ S_unit := fun h ↦ hw₀_notS (hS_sub h)
  have _ : HasEnoughRootsOfUnity E₀ (p ^ k) :=
    (hasEnoughRootsOfUnity_of_mem_subfield E₀ hζ₀ hζ₀_E₀).2
  let S_E₀_set : Set (HeightOneSpectrum (𝓞 E₀)) :=
    primesAbove (𝓞 ℚ) (𝓞 E₀) (S_base : Set (HeightOneSpectrum (𝓞 ℚ)))
  let U_E₀ : Subgroup E₀ˣ := S_E₀_set.unit E₀
  let mapK : Kˣ →* E₀ˣ := Units.map (algebraMap K E₀).toMonoidHom
  let galUnit (σ : K ≃ₐ[ℚ] K) (u : Kˣ) : Kˣ := Units.map σ.toAlgHom.toMonoidHom u
  let gen_a : Set E₀ˣ := {u | ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 ∧ u = mapK (galUnit σ a)}
  let Δ : Subgroup E₀ˣ := U_E₀ ⊔ Subgroup.closure gen_a
  let S_all : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert (w₀.under (𝓞 ℚ)) S_base
  let S_all_E₀ : Set (HeightOneSpectrum (𝓞 E₀)) :=
    primesAbove (𝓞 ℚ) (𝓞 E₀) (S_all : Set (HeightOneSpectrum (𝓞 ℚ)))
  have _ : Finite S_all_E₀ := (primesAbove_finite (𝓞 ℚ) (𝓞 E₀) S_all.finite_toSet).to_subtype
  have hΔ_le_all : Δ ≤ S_all_E₀.unit E₀ := by
    refine sup_le ?_ (Subgroup.closure_le _ |>.mpr ?_)
    · refine Set.unit_mono E₀ fun v hv ↦ ?_
      rw [mem_primesAbove_iff] at hv ⊢
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hv)
    · rintro u ⟨σ, -, rfl⟩
      refine (Set.mem_unit_iff S_all_E₀ E₀).mpr fun W hW ↦ ?_
      let w : HeightOneSpectrum (𝓞 K) := W.under (𝓞 K)
      have _ : W.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
      have hw_underQ : w.under (𝓞 ℚ) = W.under (𝓞 ℚ) :=
        HeightOneSpectrum.ext (Ideal.under_under W.asIdeal)
      have hW_not_all : W.under (𝓞 ℚ) ∉ S_all := by simpa [S_all_E₀, mem_primesAbove_iff] using hW
      have hw_ne_w₀_under : w.under (𝓞 ℚ) ≠ w₀.under (𝓞 ℚ) :=
        fun h ↦ hW_not_all (hw_underQ ▸ h ▸ Finset.mem_insert_self _ _)
      have hw_not_Su : w.under (𝓞 ℚ) ∉ S_unit := fun h ↦
        hW_not_all (hw_underQ ▸ Finset.mem_insert_of_mem ((hS_base_iff _).mpr (Or.inr (hS_sub h))))
      have hw_val1 := valuation_smul_eq_one_outside_orbit w₀ ha_out w hw_not_Su hw_ne_w₀_under σ
      have hval_coe : ((mapK (galUnit σ a) : E₀ˣ) : E₀) = algebraMap K E₀ (σ (a : K)) := rfl
      rw [hval_coe, ← HeightOneSpectrum.valuation_liesOver (K := K) (L := E₀) w W (σ (a : K)),
        hw_val1, one_pow]
  have _ : (powMonoidHom (p ^ k) : E₀ˣ →* E₀ˣ).range.IsFiniteRelIndex Δ :=
    Subgroup.isFiniteRelIndex_of_le_right (powMonoidHom (p ^ k) : E₀ˣ →* E₀ˣ).range hΔ_le_all
  let M_rel : IntermediateField E₀ (SeparableClosure ℚ) :=
    TauCeti.kummerField (SeparableClosure ℚ) (p ^ k) Δ
  have _ : FiniteDimensional E₀ M_rel := inferInstance
  let M : IntermediateField ℚ (SeparableClosure ℚ) := M_rel.restrictScalars ℚ
  have hE₀_M : E₀ ≤ M := fun x hx ↦ M_rel.algebraMap_mem ⟨x, hx⟩
  have _ : FiniteDimensional ℚ M := by
    let _ : _root_.Algebra E₀ M := (IntermediateField.inclusion hE₀_M).toAlgebra
    have _ : IsScalarTower ℚ E₀ M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let eM : M_rel ≃ₐ[E₀] M :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have _ : FiniteDimensional E₀ M := Module.Finite.equiv eM.toLinearEquiv
    exact Module.Finite.trans E₀ M
  let _ : NumberField M_rel := by
    have _ : FiniteDimensional ℚ M_rel := Module.Finite.equiv
      { toFun := fun (x : M) ↦ (⟨x.1, x.2⟩ : M_rel)
        invFun := fun (x : M_rel) ↦ (⟨x.1, x.2⟩ : M)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [Algebra.smul_def]) }
    exact NumberField.of_module_finite ℚ M_rel
  obtain ⟨W₀, hW₀_under⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 E₀) w₀
  have _ : W₀.asIdeal.LiesOver w₀.asIdeal := under_eq_iff_liesOver.mp hW₀_under
  have _ : Algebra.IsUnramifiedAt (𝓞 K) W₀.asIdeal := hW₀_unr_all W₀.asIdeal
  have hW₀_underQ : W₀.under (𝓞 ℚ) = w₀.under (𝓞 ℚ) := by
    rw [← hW₀_under]
    exact HeightOneSpectrum.ext (Ideal.under_under (B := 𝓞 K) W₀.asIdeal).symm
  have hpk_not_W₀ : ((p ^ k : ℕ) : 𝓞 E₀) ∉ W₀.asIdeal := by
    rw [Nat.cast_pow]
    exact fun h ↦ natPrime_notMem_of_under_ne W₀ hp (hW₀_underQ ▸ hw₀_notP)
      (W₀.isPrime.mem_of_pow_mem k h)
  have hW₀_not_SE₀ : W₀ ∉ S_E₀_set := by
    rw [mem_primesAbove_iff, hW₀_underQ, Finset.mem_coe, hS_base_iff]
    rintro (h1 | h2)
    · exact hv_ne h1
    · exact hw₀_notS h2
  have hΔ_W₀_val : ∀ u ∈ Δ, W₀.valuation E₀ (u : E₀) = 1 := by
    let H_val : Subgroup E₀ˣ :=
      { carrier := {u : E₀ˣ | W₀.valuation E₀ (u : E₀) = 1}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy ↦ by
          rw [Set.mem_ofPred_eq] at hx hy ⊢; rw [Units.val_mul, map_mul, hx, hy, mul_one]
        inv_mem' := fun {x} hx ↦ by
          rw [Set.mem_ofPred_eq] at hx ⊢; rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one] }
    have hle : Δ ≤ H_val := by
      refine sup_le (fun u hu ↦ (Set.mem_unit_iff _ E₀).mp hu W₀ hW₀_not_SE₀)
        (Subgroup.closure_le _ |>.mpr ?_)
      rintro u ⟨σ, hσ_ne, rfl⟩
      change W₀.valuation E₀ (algebraMap K E₀ (σ (a : K))) = 1
      rw [valuation_map_eq_of_isUnramifiedAt w₀ W₀]
      exact valuation_smul_eq_one_of_ne_one w₀ hw₀_notSu hstab₀ ha_out hσ_ne
    exact fun u hu ↦ hle hu
  obtain ⟨W_M, hWM_under⟩ := HeightOneSpectrum.under_surjective (𝓞 E₀) (𝓞 M_rel) W₀
  have _ : W_M.asIdeal.LiesOver W₀.asIdeal := under_eq_iff_liesOver.mp hWM_under
  have _ : Algebra.IsUnramifiedAt (𝓞 E₀) W_M.asIdeal :=
    TauCeti.NumberField.isUnramifiedIn_kummerField_of_valuation_eq_one
      (E := SeparableClosure ℚ) (n := p ^ k) (Δ := Δ) hpk_not_W₀ hΔ_W₀_val
      W_M.asIdeal W_M.isPrime inferInstance
  have ha_val_M : W_M.valuation M_rel (algebraMap E₀ M_rel (algebraMap K E₀ (a : K))) =
      WithZero.exp 1 := by
    rw [valuation_map_eq_of_isUnramifiedAt W₀ W_M, valuation_map_eq_of_isUnramifiedAt w₀ W₀, ha_w₀]
  refine ⟨M, ‹_›, hE₀_M, fun y hy ↦
    not_exists_pow_eq_of_valuation_exp_one W_M hp ha_val_M ⟨y.1, y.2⟩
      (Subtype.ext (congrArg Subtype.val hy)), fun x hx ↦ ?_⟩
  have hx_Δ : mapK x ∈ Δ := by
    rcases hx with hxU | ⟨σ, hσ, rfl⟩
    · exact Subgroup.mem_sup_left hxU
    · exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨σ, hσ, rfl⟩)
  obtain ⟨r, hr⟩ := exists_nth_root_in_sepClosure hpk_pos (algebraMap K E₀ (x : K))
  exact ⟨r, TauCeti.mem_kummerField_of_pow_eq hx_Δ hr, hr⟩

/-- Select a single unramified rational prime `q ≡ 1 (mod p^k)` outside `S_avoid ∪ {v₀, v_other}`
splitting completely in `K` such that at `w_q | q`:
1. every `S_unit`-unit of `K` is a `p^k`-th power in `K_{w_q}`;
2. every nontrivial `Gal(K/ℚ)`-conjugate `σ a` (`σ ≠ 1`) is a `p^k`-th power in `K_{w_q}`;
3. every `Gal(K/ℚ)`-conjugate `σ b` is a `p^k`-th power in `K_{w_q}`;
4. `a` itself is not a `p`-th power in `K_{w_q}`. -/
theorem exists_single_prime_kummer_adjustment
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (S_avoid S_unit : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hS_sub : S_unit ⊆ S_avoid) (hp_Sav : ratPrimePlace p hp ∈ S_avoid)
    (w₀ w_other : HeightOneSpectrum (𝓞 K))
    (hw₀_notS : w₀.under (𝓞 ℚ) ∉ S_avoid)
    (hv_ne : w₀.under (𝓞 ℚ) ≠ w_other.under (𝓞 ℚ))
    (hstab₀ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal = ⊥)
    (a b : Kˣ)
    (ha_w₀ : w₀.valuation K (a : K) = WithZero.exp 1)
    (ha_out : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∉ S_unit → w ≠ w₀ →
      w.valuation K (a : K) = 1)
    (hb_out : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∉ S_unit → w ≠ w_other →
      w.valuation K (b : K) = 1) :
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    ∃ (q : ℕ) (hq : q.Prime) (w_q : HeightOneSpectrum (𝓞 K)),
      ratPrimePlace q hq ∉ S_avoid ∧
      ratPrimePlace q hq ≠ w₀.under (𝓞 ℚ) ∧
      ratPrimePlace q hq ≠ w_other.under (𝓞 ℚ) ∧
      ((q : ℕ) : ZMod (p ^ k)) = 1 ∧
      IsUnramifiedAtPrime K q ∧
      w_q.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal ∧
      IsArithFrobAt (𝓞 ℚ) (1 : K ≃ₐ[ℚ] K) w_q.asIdeal ∧
      (∀ u ∈ (primesAbove (𝓞 ℚ) (𝓞 K) (S_unit : Set (HeightOneSpectrum (𝓞 ℚ)))).unit K,
        ∃ c : w_q.adicCompletion K, c ^ (p ^ k) = algebraMap K (w_q.adicCompletion K) (u : K)) ∧
      (∀ σ : K ≃ₐ[ℚ] K, σ ≠ 1 →
        ∃ c : w_q.adicCompletion K,
          c ^ (p ^ k) = algebraMap K (w_q.adicCompletion K) (σ (a : K))) ∧
      (∀ σ : K ≃ₐ[ℚ] K,
        ∃ c : w_q.adicCompletion K,
          c ^ (p ^ k) = algebraMap K (w_q.adicCompletion K) (σ (b : K))) ∧
      (∀ c : w_q.adicCompletion K, c ^ p ≠ algebraMap K (w_q.adicCompletion K) (a : K)) := by
  classical
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have _ : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero ((p ^ k : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hpk_pos.ne'⟩
  have hw₀_notP : w₀.under (𝓞 ℚ) ≠ ratPrimePlace p hp := fun h ↦ hw₀_notS (h ▸ hp_Sav)
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) (p ^ k)
  set Z : IntermediateField ℚ (SeparableClosure ℚ) :=
    IntermediateField.adjoin ℚ {z : SeparableClosure ℚ | z ^ (p ^ k) = 1}
  have _ : IsCyclotomicExtension {p ^ k} ℚ Z := hζ₀.isCyclotomicExtension_adjoin_nth_roots
  have _ : FiniteDimensional ℚ Z := IsCyclotomicExtension.finiteDimensional {p ^ k} ℚ Z
  have _ : IsGalois ℚ Z := IsCyclotomicExtension.isGalois {p ^ k} ℚ Z
  set E₀ : IntermediateField ℚ (SeparableClosure ℚ) := K ⊔ Z
  have _ : FiniteDimensional ℚ E₀ := finiteDimensional_sup K Z
  have _ : IsGalois ℚ E₀ := isGalois_sup K Z
  let _ : NumberField E₀ := NumberField.of_module_finite ℚ E₀
  let _ : _root_.Algebra K E₀ := (IntermediateField.inclusion (le_sup_left : K ≤ E₀)).toAlgebra
  have _ : IsScalarTower ℚ K E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 E₀) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have hζ₀_E₀ : ζ₀ ∈ E₀ :=
    (le_sup_right : Z ≤ E₀) (IntermediateField.subset_adjoin ℚ _ hζ₀.pow_eq_one)
  have hpk_not_w₀ : ((p ^ k : ℕ) : 𝓞 K) ∉ w₀.asIdeal := by
    rw [Nat.cast_pow]
    exact fun h ↦ natPrime_notMem_of_under_ne w₀ hp hw₀_notP (w₀.isPrime.mem_of_pow_mem k h)
  set S_base : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert (w_other.under (𝓞 ℚ)) S_avoid
  obtain ⟨M, _, hE₀_M, hnot_pow_M, hM_root⟩ :=
    exists_kummer_subfield_over_cyclotomic K E₀ le_sup_left hp hζ₀ hζ₀_E₀
      S_avoid S_unit S_base hS_sub hp_Sav w₀ w_other (fun _ ↦ Finset.mem_insert)
      hw₀_notS hv_ne hstab₀ (isUnramifiedAt_cyclotomic_sup K w₀ hpk_not_w₀) a ha_w₀ ha_out
  set S_all : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert (w₀.under (𝓞 ℚ)) S_base
  obtain ⟨α, hα⟩ := exists_nth_root_in_sepClosure hp.pos (a : K)
  have hp_all : ratPrimePlace p hp ∈ S_all :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp_Sav)
  have _ : HasEnoughRootsOfUnity E₀ (p ^ k) :=
    (hasEnoughRootsOfUnity_of_mem_subfield E₀ hζ₀ hζ₀_E₀).2
  have _ : HasEnoughRootsOfUnity E₀ p :=
    HasEnoughRootsOfUnity.of_dvd E₀ (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk))
  obtain ⟨ζp_E₀, hζp_E₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E₀ p
  have hζp_sep : IsPrimitiveRoot (ζp_E₀ : SeparableClosure ℚ) p :=
    (IsPrimitiveRoot.map_iff_of_injective (f := E₀.val.toRingHom) Subtype.val_injective).mpr hζp_E₀
  obtain ⟨L_big, _, _, hM_le_L, hα_L, τ_L, hτ_L_fix_M, hτ_L_move_α⟩ :=
    exists_galois_closure_aut_fixing_subfield_moving_root M hp hζp_sep (hE₀_M ζp_E₀.2)
      (hE₀_M ((le_sup_left : K ≤ E₀) (a : K).2)) hα hnot_pow_M
  obtain ⟨q, hq, w_q, W_q, hWq_over_wq, hv_not_all, hq_mod, hq_unr_K, hwq_over,
      hWq_unr_K, hfin_Wq_wq, hwq_frob, hM_pow, ha_not_pow_Wq⟩ :=
    chebotarev_prime_local_properties K E₀ M L_big le_sup_left hE₀_M hM_le_L hp hk
      hζ₀ hζ₀_E₀ hα hα_L τ_L hτ_L_fix_M hτ_L_move_α S_all hp_all
  have _ : W_q.asIdeal.LiesOver w_q.asIdeal := hWq_over_wq
  have _ : Algebra.IsUnramifiedAt (𝓞 K) W_q.asIdeal := hWq_unr_K
  have hv_not_w₀ : ratPrimePlace q hq ≠ w₀.under (𝓞 ℚ) :=
    fun h ↦ hv_not_all (h ▸ Finset.mem_insert_self _ _)
  have hv_not_other : ratPrimePlace q hq ≠ w_other.under (𝓞 ℚ) :=
    fun h ↦ hv_not_all (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
  have hv_not_Sav : ratPrimePlace q hq ∉ S_avoid :=
    fun h ↦ hv_not_all (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hwq_under : w_q.under (𝓞 ℚ) = ratPrimePlace q hq := under_eq_iff_liesOver.mpr hwq_over
  have hwq_not_Su : w_q.under (𝓞 ℚ) ∉ S_unit := hwq_under ▸ fun h ↦ hv_not_Sav (hS_sub h)
  have hwq_ne_w₀ : w_q ≠ w₀ := fun h ↦ hv_not_w₀ (hwq_under.symm.trans (congrArg _ h))
  have hpow_from_cond (x : Kˣ)
      (hx : Units.map (algebraMap K E₀).toMonoidHom x ∈
          (primesAbove (𝓞 ℚ) (𝓞 E₀) (S_base : Set (HeightOneSpectrum (𝓞 ℚ)))).unit E₀ ∨
        ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 ∧ x = Units.map σ.toAlgHom.toMonoidHom a)
      (hx_val : w_q.valuation K (x : K) = 1) :
      ∃ c : w_q.adicCompletion K, c ^ (p ^ k) = algebraMap K (w_q.adicCompletion K) (x : K) := by
    obtain ⟨r, hr_M, hr⟩ := hM_root x hx
    have hx_val_Wq : W_q.valuation E₀ (algebraMap K E₀ (x : K)) = 1 := by
      rw [valuation_map_eq_of_isUnramifiedAt w_q W_q, hx_val]
    exact exists_pow_eq_in_adicCompletion_of_tower_finrank_one w_q W_q hfin_Wq_wq
      (hM_pow (algebraMap K E₀ (x : K)) hr_M hr hx_val_Wq)
  have hpow_sUnits :
      ∀ u ∈ (primesAbove (𝓞 ℚ) (𝓞 K) (S_unit : Set (HeightOneSpectrum (𝓞 ℚ)))).unit K,
        ∃ c : w_q.adicCompletion K,
          c ^ (p ^ k) = algebraMap K (w_q.adicCompletion K) (u : K) := by
    intro u hu
    have hu_U : Units.map (algebraMap K E₀).toMonoidHom u ∈
        (primesAbove (𝓞 ℚ) (𝓞 E₀) (S_base : Set (HeightOneSpectrum (𝓞 ℚ)))).unit E₀ :=
      (Set.mem_unit_iff _ E₀).mpr fun W hW ↦ by
        let w : HeightOneSpectrum (𝓞 K) := W.under (𝓞 K)
        have _ : W.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
        have hw_underQ : w.under (𝓞 ℚ) = W.under (𝓞 ℚ) :=
          HeightOneSpectrum.ext (Ideal.under_under W.asIdeal)
        have hw_not_Su : w ∉ primesAbove (𝓞 ℚ) (𝓞 K) (S_unit : Set _) := fun hw_mem ↦ hW <| by
          rw [mem_primesAbove_iff, ← hw_underQ]
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (hS_sub ((mem_primesAbove_iff _ _ _ _).mp hw_mem)))
        have hw_val1 : w.valuation K (u : K) = 1 := (Set.mem_unit_iff _ K).mp hu w hw_not_Su
        have hval_coe : ((Units.map (algebraMap K E₀).toMonoidHom u : E₀ˣ) : E₀) =
            algebraMap K E₀ (u : K) := rfl
        rw [hval_coe, ← HeightOneSpectrum.valuation_liesOver (K := K) (L := E₀) w W (u : K),
          hw_val1, one_pow]
    have hwq_not_Su_above : w_q ∉ primesAbove (𝓞 ℚ) (𝓞 K) (S_unit : Set _) := by
      rw [mem_primesAbove_iff]; exact hwq_not_Su
    exact hpow_from_cond u (Or.inl hu_U) ((Set.mem_unit_iff _ K).mp hu w_q hwq_not_Su_above)
  have hpow_conj_a : ∀ σ : K ≃ₐ[ℚ] K, σ ≠ 1 →
      ∃ c : w_q.adicCompletion K,
        c ^ (p ^ k) = algebraMap K (w_q.adicCompletion K) (σ (a : K)) := fun σ hσ ↦
    hpow_from_cond (Units.map σ.toAlgHom.toMonoidHom a) (Or.inr ⟨σ, hσ, rfl⟩)
      (valuation_smul_eq_one_outside_orbit w₀ ha_out w_q hwq_not_Su (hwq_under ▸ hv_not_w₀) σ)
  have hpow_conj_b : ∀ σ : K ≃ₐ[ℚ] K,
      ∃ c : w_q.adicCompletion K,
        c ^ (p ^ k) = algebraMap K (w_q.adicCompletion K) (σ (b : K)) := by
    intro σ
    let ub : Kˣ := Units.map σ.toAlgHom.toMonoidHom b
    have hb_U : Units.map (algebraMap K E₀).toMonoidHom ub ∈
        (primesAbove (𝓞 ℚ) (𝓞 E₀) (S_base : Set (HeightOneSpectrum (𝓞 ℚ)))).unit E₀ :=
      (Set.mem_unit_iff _ E₀).mpr fun W hW ↦ by
        let w : HeightOneSpectrum (𝓞 K) := W.under (𝓞 K)
        have _ : W.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
        have hw_underQ : w.under (𝓞 ℚ) = W.under (𝓞 ℚ) :=
          HeightOneSpectrum.ext (Ideal.under_under W.asIdeal)
        have hW_not_base : W.under (𝓞 ℚ) ∉ S_base := by simpa [mem_primesAbove_iff] using hW
        have hw_ne_other : w.under (𝓞 ℚ) ≠ w_other.under (𝓞 ℚ) :=
          fun h ↦ hW_not_base (hw_underQ ▸ h ▸ Finset.mem_insert_self _ _)
        have hw_not_Su : w.under (𝓞 ℚ) ∉ S_unit :=
          fun h ↦ hW_not_base (hw_underQ ▸ Finset.mem_insert_of_mem (hS_sub h))
        have hw_val1 := valuation_smul_eq_one_outside_orbit w_other hb_out w hw_not_Su hw_ne_other σ
        have hval_coe : ((Units.map (algebraMap K E₀).toMonoidHom ub : E₀ˣ) : E₀) =
            algebraMap K E₀ (σ (b : K)) := rfl
        rw [hval_coe, ← HeightOneSpectrum.valuation_liesOver (K := K) (L := E₀) w W (σ (b : K)),
          hw_val1, one_pow]
    exact hpow_from_cond ub (Or.inl hb_U)
      (valuation_smul_eq_one_outside_orbit w_other hb_out w_q hwq_not_Su
        (hwq_under ▸ hv_not_other) σ)
  have ha_val_Wq : W_q.valuation E₀ ⟨((a : K) : SeparableClosure ℚ),
      (le_sup_left : K ≤ E₀) (a : K).2⟩ = 1 := by
    change W_q.valuation E₀ (algebraMap K E₀ (a : K)) = 1
    rw [valuation_map_eq_of_isUnramifiedAt w_q W_q, ha_out w_q hwq_not_Su hwq_ne_w₀]
  have hnot_pow_wq : ∀ c : w_q.adicCompletion K,
      c ^ p ≠ algebraMap K (w_q.adicCompletion K) (a : K) := by
    intro c hc
    have hmap_eq : algebraMap (w_q.adicCompletion K) (W_q.adicCompletion E₀)
        (algebraMap K (w_q.adicCompletion K) (a : K)) =
        algebraMap E₀ (W_q.adicCompletion E₀)
          ⟨((a : K) : SeparableClosure ℚ), (le_sup_left : K ≤ E₀) (a : K).2⟩ := by
      rw [← IsScalarTower.algebraMap_apply K (w_q.adicCompletion K) (W_q.adicCompletion E₀),
        IsScalarTower.algebraMap_apply K E₀ (W_q.adicCompletion E₀)]
      rfl
    exact ha_not_pow_Wq ha_val_Wq
      (algebraMap (w_q.adicCompletion K) (W_q.adicCompletion E₀) c)
      (by rw [← map_pow, hc, hmap_eq])
  exact ⟨q, hq, w_q, hv_not_Sav, hv_not_w₀, hv_not_other, hq_mod, hq_unr_K, hwq_over,
    hwq_frob, hpow_sUnits, hpow_conj_a, hpow_conj_b, hnot_pow_wq⟩

end TauCeti.Algebra.SchacherSonnProof
