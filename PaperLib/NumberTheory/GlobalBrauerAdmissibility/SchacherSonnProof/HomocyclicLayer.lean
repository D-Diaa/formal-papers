module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.HomocyclicHelpers

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.HomocyclicKummerBase
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Homocyclic Rank-Two Realization over Coprime Totally Real Bases

This module proves `exists_homocyclic_rankTwo_realization`, the rank-two homocyclic abelian layer
realization step in J. Sonn's theorem (*$\mathbb{Q}$-admissibility of solvable groups*, Journal of
Algebra **84** (1983), 411–419):

Given a finite totally real Galois extension `K / ℚ` inside `SeparableClosure ℚ`, a prime `p`
coprime to `|Gal(K/ℚ)|` (`Nat.Coprime (Nat.card (K ≃ₐ[ℚ] K)) p`) with `IsUnramifiedAtPrime K p`,
an exponent `k ≥ 1`, an action
`ψ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))`, and a finite avoidance
set `B : Finset ℕ`, there exists a finite totally real Galois extension `L / ℚ` containing `K`
with `[L : K] = p ^ (2 * k)` and an isomorphism
`e : Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)) ⋊[ψ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)` compatible with
restriction to `K`, splitting completely over `K` above every prime `r ∈ B` (hence preserving
unramifiedness at `B`), and satisfying `HasDoubleSylowPlace L p`.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.exists_homocyclic_rankTwo_realization`
-/

public section
noncomputable section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
open scoped NumberField AdeleGaloisAction AdicCompletionExtension Pointwise ValuativeRel

namespace TauCeti.Algebra.SchacherSonnProof

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

/-! ### 1. Single-prime equivariant idele-class adjustment and local degree lemmas -/

private lemma local_pow_eq_one_of_exists_pow_adicCompletion
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] {N : ℕ} (hN : 0 < N) (hm_pow : ∀ m : M, m ^ N = 1)
    {w : HeightOneSpectrum (𝓞 K)} (φ : (w.adicCompletionIntegers K)ˣ →* M)
    {u : (w.adicCompletionIntegers K)ˣ}
    (hc : ∃ c : w.adicCompletion K,
      c ^ N = ((u : w.adicCompletionIntegers K) : w.adicCompletion K)) :
    φ u = 1 := by
  obtain ⟨c, hc⟩ := hc
  have hval_u : Valued.v ((u : w.adicCompletionIntegers K) : w.adicCompletion K) = 1 := by
    simpa only [coe_adicCompletionIntegersUnitToUnit] using
      valued_adicCompletionIntegersUnitToUnit w u
  have hc_ne : c ≠ 0 := by
    rintro rfl; rw [zero_pow hN.ne'] at hc; rw [← hc, map_zero] at hval_u
    exact zero_ne_one hval_u
  have hpow_c : Valued.v c ^ N = 1 := by rw [← map_pow, hc]; exact hval_u
  have hv_ne : Valued.v c ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hN.ne'] at hpow_c; exact zero_ne_one hpow_c
  obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp hv_ne
  let r : ℤ := Multiplicative.toAdd z
  have hz' : WithZero.exp r = Valued.v c := hz
  have hval_c : Valued.v c = 1 := by
    rw [← hz'] at hpow_c ⊢
    rw [← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_inj, nsmul_eq_mul] at hpow_c
    rw [(mul_eq_zero.mp hpow_c).resolve_left (Int.natCast_ne_zero.mpr hN.ne'), WithZero.exp_zero]
  let c_int : (w.adicCompletionIntegers K)ˣ := unitOfValuedEqOne (Units.mk0 c hc_ne) hval_c
  have hc_coe : ((c_int : w.adicCompletionIntegers K) : w.adicCompletion K) = c :=
    coe_unitOfValuedEqOne (Units.mk0 c hc_ne) hval_c
  have hu_eq : u = c_int ^ N := by
    apply Units.ext; apply Subtype.ext
    rw [Units.val_pow_eq_pow_val, Subring.coe_pow, hc_coe]
    exact hc.symm
  rw [hu_eq, map_pow, hm_pow]

private lemma exists_pow_adicCompletion_transport
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {N : ℕ} {w w' : HeightOneSpectrum (𝓞 K)} (σ : K ≃ₐ[ℚ] K)
    (hσ : w.asIdeal = σ • w'.asIdeal) {x : K}
    (hc : ∃ c : w'.adicCompletion K, c ^ N = algebraMap K (w'.adicCompletion K) (σ⁻¹ x)) :
    ∃ d : w.adicCompletion K, d ^ N = algebraMap K (w.adicCompletion K) x := by
  obtain ⟨c, hc⟩ := hc
  let f := adicCompletionCongr w' w σ.toRingEquiv (valuation_apply_eq_of_asIdeal_eq_smul σ hσ)
  refine ⟨f c, ?_⟩
  rw [← map_pow, hc, adicCompletionCongr_algebraMap, AlgEquiv.coe_toRingEquiv]
  have hcancel : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
  rw [hcancel]

private lemma pow_prod_zmod_eq_one {N : ℕ} (m : Multiplicative (ZMod N × ZMod N)) :
    m ^ N = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  exact Prod.ext (by simp) (by simp)

private lemma mul_apply_eq
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) (x : IdeleClassGroup (𝓞 K) K) :
    (Φ₁ * Φ₂).toMonoidHom x = Φ₁.toMonoidHom x * Φ₂.toMonoidHom x := rfl

private lemma isUnit_tame_char_of_not_isPow_adicCompletion
    {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hp_not : (p : 𝓞 E) ∉ w.asIdeal)
    {χ : 𝓀[w.adicCompletion E]ˣ →* Multiplicative (ZMod (p ^ k))}
    (hχ_surj : Function.Surjective (χ.comp (adicCompletionIntegersUnitsToResidueUnits w)))
    (u : (w.adicCompletionIntegers E)ˣ)
    (hu_not_pow : ∀ c : w.adicCompletion E, c ^ p ≠ (u : w.adicCompletion E)) :
    IsUnit (χ (adicCompletionIntegersUnitsToResidueUnits w u)).toAdd := by
  have _ : Finite (𝓞 E ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have _ : Finite 𝓀[w.adicCompletion E] :=
    Finite.of_equiv _ (w.residueFieldEquivAdicCompletion (K := E)).toEquiv
  have hχ_surj_res : Function.Surjective χ := fun z ↦ by
    obtain ⟨v, hv⟩ := hχ_surj z
    exact ⟨adicCompletionIntegersUnitsToResidueUnits w v, hv⟩
  exact isUnit_of_surjective_of_not_isPow_prime hp hk hχ_surj_res
    (not_isPow_residue_of_not_isPow_adicCompletion w hp_not u hu_not_pow)

private lemma smul_unit_mem_primesAbove_unit
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {S : Set (HeightOneSpectrum (𝓞 ℚ))} (σ : K ≃ₐ[ℚ] K) {u : Kˣ}
    (hu : u ∈ (primesAbove (𝓞 ℚ) (𝓞 K) S).unit K) :
    Units.map σ.toAlgHom.toMonoidHom u ∈ (primesAbove (𝓞 ℚ) (𝓞 K) S).unit K := by
  refine (Set.mem_unit_iff (primesAbove (𝓞 ℚ) (𝓞 K) S) K).mpr fun w hw ↦ ?_
  let w' : HeightOneSpectrum (𝓞 K) :=
    { asIdeal := σ⁻¹ • w.asIdeal
      isPrime := inferInstance
      ne_bot := fun h ↦ w.ne_bot (by
        have h1 := congrArg (σ • ·) h; simpa [smul_inv_smul] using h1) }
  have hw'_smul : w.asIdeal = σ • w'.asIdeal := by
    change w.asIdeal = σ • (σ⁻¹ • w.asIdeal); rw [smul_inv_smul]
  have hw'_under : w'.under (𝓞 ℚ) = w.under (𝓞 ℚ) := by
    apply HeightOneSpectrum.ext
    rw [under_asIdeal, under_asIdeal, Ideal.under_def, Ideal.under_def]
    change Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) (σ⁻¹ • w.asIdeal) =
      Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) w.asIdeal
    ext q
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    have hq : σ • algebraMap (𝓞 ℚ) (𝓞 K) q = algebraMap (𝓞 ℚ) (𝓞 K) q :=
      NumberField.RingOfIntegers.ext (σ.commutes _)
    rw [hq]
  have hw'_not : w' ∉ primesAbove (𝓞 ℚ) (𝓞 K) S := by
    rw [mem_primesAbove_iff, hw'_under]; rwa [mem_primesAbove_iff] at hw
  change w.valuation K (σ (u : K)) = 1
  rw [valuation_apply_eq_of_asIdeal_eq_smul σ hw'_smul (u : K)]
  exact (Set.mem_unit_iff (primesAbove (𝓞 ℚ) (𝓞 K) S) K).mp hu w' hw'_not

private lemma toSUnitHom_eq_one_of_sUnit_pow
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    {N : ℕ} (hN : 0 < N) (hm_pow : ∀ m : M, m ^ N = 1)
    {S_unit : Finset (HeightOneSpectrum (𝓞 ℚ))} {v_q : HeightOneSpectrum (𝓞 ℚ)}
    (hdisj : Disjoint S_unit {v_q})
    (w_q : HeightOneSpectrum (𝓞 K)) [w_q.asIdeal.LiesOver v_q.asIdeal]
    (ψ_loc : EquivariantLocalUnitsHom K {v_q} M)
    (hpow_sUnits : ∀ u ∈ (primesAbove (𝓞 ℚ) (𝓞 K)
        (S_unit : Set (HeightOneSpectrum (𝓞 ℚ)))).unit K,
      ∃ c : w_q.adicCompletion K, c ^ N = algebraMap K (w_q.adicCompletion K) (u : K)) :
    ψ_loc.toSUnitHom hdisj = 1 := by
  ext u
  rw [MonoidHom.one_apply, EquivariantLocalUnitsHom.toSUnitHom_apply]
  refine finprod_eq_one_of_forall_eq_one fun w ↦ ?_
  have hw_under : w.1.under (𝓞 ℚ) = v_q := by simpa [mem_primesAbove_iff] using w.2
  have _ : w.1.asIdeal.LiesOver v_q.asIdeal := under_eq_iff_liesOver.mp hw_under
  obtain ⟨σ, hσ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup v_q.asIdeal w_q.asIdeal w.1.asIdeal (K ≃ₐ[ℚ] K)
  have hc_w := exists_pow_adicCompletion_transport σ hσ.symm
    (hpow_sUnits (Units.map (σ⁻¹).toAlgHom.toMonoidHom u.1)
      (smul_unit_mem_primesAbove_unit σ⁻¹ u.2))
  have hcoe_eq := coe_sUnitToLocalUnits
    (Finset.disjoint_right.mp hdisj ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ _).mp w.2)) u
  exact local_pow_eq_one_of_exists_pow_adicCompletion hN hm_pow
    (ψ_loc.toLocalHom w.1 w.2) (hcoe_eq.symm ▸ hc_w)

private lemma ker_comp_of_injective_local {A B C : Type*} [Group A] [Group B] [Group C]
    (f : B →* C) (hf : Function.Injective f) (g : A →* B) :
    (f.comp g).ker = g.ker := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
  rw [← map_one f, hf.eq_iff]

private lemma exists_local_tame_emb_of_card_eq_q
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [NumberField K]
    {p k : ℕ} (hp : p.Prime) {M : Type} [CommGroup M]
    (emb : Multiplicative (ZMod (p ^ k)) →* M) (hemb_inj : Function.Injective emb)
    {q : ℕ} (hq : q.Prime) (hq_mod : ((q : ℕ) : ZMod (p ^ k)) = 1)
    (w_q : HeightOneSpectrum (𝓞 K)) (hcard_res : Nat.card 𝓀[w_q.adicCompletion K] = q) :
    ∃ (χ : 𝓀[w_q.adicCompletion K]ˣ →* Multiplicative (ZMod (p ^ k)))
      (φ_q : (w_q.adicCompletionIntegers K)ˣ →* M),
      Function.Surjective (χ.comp (adicCompletionIntegersUnitsToResidueUnits w_q)) ∧
      IsOpen (φ_q.ker : Set (w_q.adicCompletionIntegers K)ˣ) ∧
      ∀ u : (w_q.adicCompletionIntegers K)ˣ,
        φ_q u = emb (χ (adicCompletionIntegersUnitsToResidueUnits w_q u)) := by
  have _ : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hdvd_card : p ^ k ∣ Nat.card 𝓀[w_q.adicCompletion K] - 1 := by
    rw [hcard_res]
    have hcast : (((q - 1 : ℕ) : ZMod (p ^ k))) = 0 := by
      rw [Nat.cast_sub hq.one_le, hq_mod, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff (q - 1) (p ^ k)).mp hcast
  have hex_tame := exists_surjective_local_tame_character w_q (one_le_pow₀ hp.pos) hdvd_card
  rcases hex_tame with ⟨χ, hχ_surj, hχ_open⟩
  let φ_q : (w_q.adicCompletionIntegers K)ˣ →* M :=
    emb.comp (χ.comp (adicCompletionIntegersUnitsToResidueUnits w_q))
  have hφ_open : IsOpen (φ_q.ker : Set (w_q.adicCompletionIntegers K)ˣ) := by
    rw [ker_comp_of_injective_local emb hemb_inj]
    exact hχ_open
  exact ⟨χ, φ_q, hχ_surj, hφ_open, fun _ ↦ rfl⟩

private lemma coind_from_opaque_localHom
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    {v_q : HeightOneSpectrum (𝓞 ℚ)} (w_q : HeightOneSpectrum (𝓞 K))
    (hwq_under : w_q.under (𝓞 ℚ) = v_q)
    (hstab : MulAction.stabilizer (K ≃ₐ[ℚ] K) w_q.asIdeal = ⊥)
    (φ_q : (w_q.adicCompletionIntegers K)ˣ →* M)
    (hφ_open : IsOpen (φ_q.ker : Set (w_q.adicCompletionIntegers K)ˣ)) :
    ∃ ψ_loc : EquivariantLocalUnitsHom K {v_q} M,
      ∀ (hw_mem : w_q ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v_q} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
        (u : (w_q.adicCompletionIntegers K)ˣ),
        ψ_loc.toLocalHom w_q hw_mem u = φ_q u := by
  classical
  exact ⟨coindOfStabilizerBot w_q hwq_under hstab φ_q hφ_open, fun hw_mem u ↦
    coindOfStabilizerBot_apply_self w_q hwq_under hstab φ_q hφ_open hw_mem u⟩

private lemma build_single_prime_localUnitsHom
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p k : ℕ} (hp : p.Prime)
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (emb : Multiplicative (ZMod (p ^ k)) →* M) (hemb_inj : Function.Injective emb)
    {q : ℕ} (hq : q.Prime) (hq_mod : ((q : ℕ) : ZMod (p ^ k)) = 1)
    (hq_unr : IsUnramifiedAtPrime K q)
    (v_q : HeightOneSpectrum (𝓞 ℚ)) (hv_eq : v_q = ratPrimePlace q hq)
    (w_q : HeightOneSpectrum (𝓞 K)) (hwq_over : w_q.asIdeal.LiesOver v_q.asIdeal)
    (hwq_frob : IsArithFrobAt (𝓞 ℚ) (1 : K ≃ₐ[ℚ] K) w_q.asIdeal) :
    ∃ (χ : 𝓀[w_q.adicCompletion K]ˣ →* Multiplicative (ZMod (p ^ k)))
      (ψ_loc : EquivariantLocalUnitsHom K {v_q} M),
      Function.Surjective (χ.comp (adicCompletionIntegersUnitsToResidueUnits w_q)) ∧
      ∀ (hw_mem : w_q ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v_q} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
        (u : (w_q.adicCompletionIntegers K)ˣ),
        ψ_loc.toLocalHom w_q hw_mem u =
          emb (χ (adicCompletionIntegersUnitsToResidueUnits w_q u)) := by
  have _ : w_q.asIdeal.LiesOver v_q.asIdeal := hwq_over
  have hwq_under : w_q.under (𝓞 ℚ) = v_q := under_eq_iff_liesOver.mpr hwq_over
  have hstab_res : MulAction.stabilizer (K ≃ₐ[ℚ] K) w_q.asIdeal = ⊥ ∧
      Nat.card 𝓀[w_q.adicCompletion K] = q := by
    have _ : w_q.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal := hv_eq ▸ hwq_over
    have hsr := stabilizer_eq_bot_of_splitCompletely_rat K hq hq_unr w_q hwq_frob
    exact ⟨hsr.1, hsr.2.2.1⟩
  have hex_emb := exists_local_tame_emb_of_card_eq_q hp emb hemb_inj hq hq_mod w_q hstab_res.2
  rcases hex_emb with ⟨χ, φ_q, hχ_surj, hφ_open, hφ_eq⟩
  have hex_coind := coind_from_opaque_localHom w_q hwq_under hstab_res.1 φ_q hφ_open
  rcases hex_coind with ⟨ψ_loc, hψ_self⟩
  exact ⟨χ, ψ_loc, hχ_surj, fun hw_mem u ↦ (hψ_self hw_mem u).trans (hφ_eq u)⟩

private lemma descend_single_prime_ideleClassHom
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p k : ℕ} (hp : p.Prime)
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (emb : Multiplicative (ZMod (p ^ k)) →* M) (hemb_inj : Function.Injective emb)
    (hm_pow : ∀ m : M, m ^ (p ^ k) = 1)
    (S_unit : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hS_gen : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      primesAbove (𝓞 ℚ) (𝓞 K) (S_unit : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤)
    {q : ℕ} (hq : q.Prime) (hq_mod : ((q : ℕ) : ZMod (p ^ k)) = 1)
    (hq_unr : IsUnramifiedAtPrime K q)
    (v_q : HeightOneSpectrum (𝓞 ℚ)) (hv_eq : v_q = ratPrimePlace q hq)
    (w_q : HeightOneSpectrum (𝓞 K)) (hwq_over : w_q.asIdeal.LiesOver v_q.asIdeal)
    (hwq_frob : IsArithFrobAt (𝓞 ℚ) (1 : K ≃ₐ[ℚ] K) w_q.asIdeal)
    (hv_not_Su : v_q ∉ S_unit)
    (hpow_sUnits : ∀ u ∈ (primesAbove (𝓞 ℚ) (𝓞 K)
        (S_unit : Set (HeightOneSpectrum (𝓞 ℚ)))).unit K,
      ∃ c : w_q.adicCompletion K,
        c ^ (p ^ k) = algebraMap K (w_q.adicCompletion K) (u : K)) :
    ∃ (χ : 𝓀[w_q.adicCompletion K]ˣ →* Multiplicative (ZMod (p ^ k)))
      (ψ_loc : EquivariantLocalUnitsHom K {v_q} M)
      (Ψ : EquivariantIdeleClassHom K M),
      Function.Surjective (χ.comp (adicCompletionIntegersUnitsToResidueUnits w_q)) ∧
      (∀ z : (InfiniteAdeleRing K)ˣ,
        Ψ.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K z) = 1) ∧
      (∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S_unit : Set (HeightOneSpectrum (𝓞 ℚ))),
        ∀ u : (w.adicCompletion K)ˣ,
          Ψ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1) ∧
      (∀ w ∉ primesAbove (𝓞 ℚ) (𝓞 K) (S_unit : Set (HeightOneSpectrum (𝓞 ℚ))),
        w ∉ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v_q} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) →
        ∀ u : (w.adicCompletionIntegers K)ˣ,
          Ψ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = 1) ∧
      (∀ (w : HeightOneSpectrum (𝓞 K))
        (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v_q} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
        (u : (w.adicCompletionIntegers K)ˣ),
        Ψ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
          (adicCompletionIntegersUnitToUnit w u)) = ψ_loc.toLocalHom w hw u) ∧
      (∀ (hw_mem : w_q ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v_q} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
        (u : (w_q.adicCompletionIntegers K)ˣ),
        ψ_loc.toLocalHom w_q hw_mem u =
          emb (χ (adicCompletionIntegersUnitsToResidueUnits w_q u))) := by
  classical
  have _ : w_q.asIdeal.LiesOver v_q.asIdeal := hwq_over
  have hloc :=
    build_single_prime_localUnitsHom K hp emb hemb_inj hq hq_mod hq_unr v_q hv_eq w_q hwq_over
      hwq_frob
  rcases hloc with ⟨χ, ψ_loc, hχ_surj, hψ_self⟩
  have hdisj : Disjoint S_unit {v_q} := Finset.disjoint_singleton_right.mpr hv_not_Su
  have hSUnit_one :=
    toSUnitHom_eq_one_of_sUnit_pow (pow_pos hp.pos k) hm_pow hdisj w_q ψ_loc hpow_sUnits
  have hdesc := exists_equivariantIdeleClassHom_of_localUnits hS_gen hdisj ψ_loc hSUnit_one
  rcases hdesc with ⟨Ψ, hΨ_inf, hΨ_S, hΨ_out_raw, hΨ_loc⟩
  exact ⟨χ, ψ_loc, Ψ, hχ_surj, hΨ_inf, hΨ_S, hΨ_out_raw, hΨ_loc, hψ_self⟩

private lemma exists_adjustment_ideleClassHom
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    [MulDistribMulAction (K ≃ₐ[ℚ] K) (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))]
    (S_avoid S_unit : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hS_sub : S_unit ⊆ S_avoid)
    (hS_gen : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      primesAbove (𝓞 ℚ) (𝓞 K) (S_unit : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤)
    (hp_Sav : ratPrimePlace p hp ∈ S_avoid)
    (w₀ w_other : HeightOneSpectrum (𝓞 K))
    (hw₀_notS : w₀.under (𝓞 ℚ) ∉ S_avoid)
    (hv_ne : w₀.under (𝓞 ℚ) ≠ w_other.under (𝓞 ℚ))
    (hstab₀ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal = ⊥)
    (a b : Kˣ)
    (ha_w₀ : w₀.valuation K (a : K) = WithZero.exp 1)
    (ha_out : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∉ S_unit → w ≠ w₀ →
      w.valuation K (a : K) = 1)
    (hb_out : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∉ S_unit → w ≠ w_other →
      w.valuation K (b : K) = 1)
    (x₀ x_other : IdeleGroup (𝓞 K) K)
    (hx₀_mem : x₀ ∈ sIdeles K (S_unit : Set (HeightOneSpectrum (𝓞 ℚ))))
    (hx_other_mem : x_other ∈ sIdeles K (S_unit : Set (HeightOneSpectrum (𝓞 ℚ))))
    (hx₀_coord : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∉ S_unit → w ≠ w₀ →
      w.ideleFiniteCoord x₀ = Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom a)
    (hx_other_coord : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∉ S_unit → w ≠ w_other →
      w.ideleFiniteCoord x_other = Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom b) :
    ∃ (v_q : HeightOneSpectrum (𝓞 ℚ))
      (Ψ : EquivariantIdeleClassHom K (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))),
      v_q ∉ S_avoid ∧
      v_q ≠ w₀.under (𝓞 ℚ) ∧
      v_q ≠ w_other.under (𝓞 ℚ) ∧
      (∀ z : (InfiniteAdeleRing K)ˣ,
        Ψ.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K z) = 1) ∧
      (∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S_unit : Set (HeightOneSpectrum (𝓞 ℚ))),
        ∀ u : (w.adicCompletion K)ˣ,
          Ψ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1) ∧
      (∀ w : HeightOneSpectrum (𝓞 K),
        w.under (𝓞 ℚ) ∉ S_unit → w.under (𝓞 ℚ) ≠ v_q →
        ∀ u : (w.adicCompletionIntegers K)ˣ,
          Ψ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = 1) ∧
      IsUnit (Ψ.toMonoidHom (x₀ : IdeleClassGroup (𝓞 K) K)).toAdd.2 ∧
      Ψ.toMonoidHom (x_other : IdeleClassGroup (𝓞 K) K) = 1 := by
  classical
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hemb₂_inj : Function.Injective (homocyclicEmb₂ (p ^ k)) := fun x y h ↦ by
    apply Multiplicative.toAdd.injective
    exact congrArg (fun z : Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)) ↦ z.toAdd.2) h
  have hadj := exists_single_prime_kummer_adjustment K hp hk S_avoid S_unit hS_sub hp_Sav
    w₀ w_other hw₀_notS hv_ne hstab₀ a b ha_w₀ ha_out hb_out
  rcases hadj with ⟨q, hq, w_q, hv_not_Sav, hv_not_w₀, hv_not_other, hq_mod, hq_unr, hwq_over,
    hwq_frob, hpow_sUnits, hpow_conj_a, hpow_conj_b, hnot_pow_wq⟩
  let v_q : HeightOneSpectrum (𝓞 ℚ) := ratPrimePlace q hq
  have hv_eq : v_q = ratPrimePlace q hq := rfl
  have hv_not_Sav' : v_q ∉ S_avoid := hv_not_Sav
  have hv_not_w₀' : v_q ≠ w₀.under (𝓞 ℚ) := hv_not_w₀
  have hv_not_other' : v_q ≠ w_other.under (𝓞 ℚ) := hv_not_other
  have hwq_over' : w_q.asIdeal.LiesOver v_q.asIdeal := hwq_over
  have _ : w_q.asIdeal.LiesOver v_q.asIdeal := hwq_over'
  have hwq_under : w_q.under (𝓞 ℚ) = v_q := under_eq_iff_liesOver.mpr hwq_over'
  have hdesc := descend_single_prime_ideleClassHom K hp (homocyclicEmb₂ (p ^ k)) hemb₂_inj
    pow_prod_zmod_eq_one S_unit hS_gen hq hq_mod hq_unr v_q hv_eq w_q hwq_over'
    hwq_frob (fun h ↦ hv_not_Sav' (hS_sub h)) hpow_sUnits
  rcases hdesc with ⟨χ, ψ_loc, Ψ, hχ_surj, hΨ_inf, hΨ_S, hΨ_out_raw, hΨ_loc, hψ_self⟩
  have hΨ_out : ∀ w : HeightOneSpectrum (𝓞 K),
      w.under (𝓞 ℚ) ∉ S_unit → w.under (𝓞 ℚ) ≠ v_q →
      ∀ u : (w.adicCompletionIntegers K)ˣ,
        Ψ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
          (adicCompletionIntegersUnitToUnit w u)) = 1 := fun w hwS hwq u ↦
    hΨ_out_raw w (by simpa [mem_primesAbove_iff] using hwS)
      (by simpa [mem_primesAbove_iff] using hwq) u
  let T_fin : Finset (HeightOneSpectrum (𝓞 K)) :=
    (primesAbove_finite (𝓞 ℚ) (𝓞 K) ({v_q} : Finset _).finite_toSet).toFinset
  have hwq_mem_T : w_q ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v_q} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) := by
    rw [mem_primesAbove_iff, hwq_under]; exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
  have hwq_mem_Tfin : w_q ∈ T_fin := (Set.Finite.mem_toFinset _).mpr hwq_mem_T
  have hΨ_coord_one_of_pow (w : HeightOneSpectrum (𝓞 K)) (hw_T : w ∈ T_fin)
      (x : IdeleGroup (𝓞 K) K) (c : Kˣ)
      (hcoord : w.ideleFiniteCoord x = Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom c)
      (hval1 : w.valuation K (c : K) = 1)
      (hpow : ∃ d : w.adicCompletion K, d ^ (p ^ k) = algebraMap K (w.adicCompletion K) (c : K)) :
      Ψ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w (w.ideleFiniteCoord x)) = 1 := by
    have hw_mem : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
        (({v_q} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) :=
      (Set.Finite.mem_toFinset _).mp hw_T
    have hval_coord : Valued.v (w.ideleFiniteCoord x : w.adicCompletion K) = 1 := by
      rw [hcoord, Units.coe_map]
      change Valued.v (((c : K) : w.adicCompletion K)) = 1
      rwa [w.valuedAdicCompletion_eq_valuation']
    let u_w : (w.adicCompletionIntegers K)ˣ := unitOfValuedEqOne (w.ideleFiniteCoord x) hval_coord
    have hu_eq : w.ideleFiniteCoord x = adicCompletionIntegersUnitToUnit w u_w :=
      (adicCompletionIntegersUnitToUnit_unitOfValuedEqOne _ hval_coord).symm
    have hcoe_uw : ((u_w : w.adicCompletionIntegers K) : w.adicCompletion K) =
        algebraMap K (w.adicCompletion K) (c : K) := by
      rw [coe_unitOfValuedEqOne, hcoord, Units.coe_map]; rfl
    rw [hu_eq, hΨ_loc w hw_mem u_w]
    exact local_pow_eq_one_of_exists_pow_adicCompletion hpk_pos pow_prod_zmod_eq_one
      (ψ_loc.toLocalHom w hw_mem) (hcoe_uw.symm ▸ hpow)
  have hΨ_x₀_unit : IsUnit (Ψ.toMonoidHom (x₀ : IdeleClassGroup (𝓞 K) K)).toAdd.2 := by
    have heval := eval_sIdeles_eq_prod_primesAbove (T := {v_q}) Ψ hΨ_inf hΨ_S hΨ_out_raw hx₀_mem
    change Ψ.toMonoidHom (x₀ : IdeleClassGroup (𝓞 K) K) =
      ∏ w ∈ T_fin, Ψ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w (w.ideleFiniteCoord x₀))
      at heval
    have hsingle : (∏ w ∈ T_fin,
        Ψ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w (w.ideleFiniteCoord x₀))) =
        Ψ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w_q (w_q.ideleFiniteCoord x₀)) := by
      refine Finset.prod_eq_single w_q (fun w hw_T hw_ne ↦ ?_) (fun hna ↦ absurd hwq_mem_Tfin hna)
      have hw_mem : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v_q} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) :=
        (Set.Finite.mem_toFinset _).mp hw_T
      have hw_under : w.under (𝓞 ℚ) = v_q := by simpa [mem_primesAbove_iff] using hw_mem
      have _ : w.asIdeal.LiesOver v_q.asIdeal := under_eq_iff_liesOver.mp hw_under
      have hw_not_Su : w.under (𝓞 ℚ) ∉ S_unit := hw_under ▸ fun h ↦ hv_not_Sav' (hS_sub h)
      have hw_ne_w₀ : w ≠ w₀ := fun h ↦ hv_not_w₀' (hw_under.symm.trans (congrArg _ h))
      obtain ⟨σ, hσ⟩ :=
        Ideal.exists_smul_eq_of_isGaloisGroup v_q.asIdeal w_q.asIdeal w.asIdeal (K ≃ₐ[ℚ] K)
      have hσ_inv_ne : σ⁻¹ ≠ 1 := by
        intro h1; rw [inv_eq_one.mp h1, one_smul] at hσ
        exact hw_ne (HeightOneSpectrum.ext hσ.symm)
      exact hΨ_coord_one_of_pow w hw_T x₀ a (hx₀_coord w hw_not_Su hw_ne_w₀)
        (ha_out w hw_not_Su hw_ne_w₀)
        (exists_pow_adicCompletion_transport σ hσ.symm (hpow_conj_a σ⁻¹ hσ_inv_ne))
    rw [heval, hsingle]
    have hwq_not_Su : w_q.under (𝓞 ℚ) ∉ S_unit := hwq_under ▸ fun h ↦ hv_not_Sav' (hS_sub h)
    have hwq_ne_w₀ : w_q ≠ w₀ := fun h ↦ hv_not_w₀' (hwq_under.symm.trans (congrArg _ h))
    have hcoord_wq := hx₀_coord w_q hwq_not_Su hwq_ne_w₀
    have hval_wq : Valued.v (w_q.ideleFiniteCoord x₀ : w_q.adicCompletion K) = 1 := by
      rw [hcoord_wq, Units.coe_map]
      change Valued.v (((a : K) : w_q.adicCompletion K)) = 1
      rw [w_q.valuedAdicCompletion_eq_valuation']
      exact ha_out w_q hwq_not_Su hwq_ne_w₀
    let u_a : (w_q.adicCompletionIntegers K)ˣ := unitOfValuedEqOne (w_q.ideleFiniteCoord x₀) hval_wq
    have hu_eq : w_q.ideleFiniteCoord x₀ = adicCompletionIntegersUnitToUnit w_q u_a :=
      (adicCompletionIntegersUnitToUnit_unitOfValuedEqOne _ hval_wq).symm
    rw [hu_eq, hΨ_loc w_q hwq_mem_T u_a, hψ_self hwq_mem_T u_a, homocyclicEmb₂_apply, toAdd_ofAdd]
    have hp_not_wq : (p : 𝓞 K) ∉ w_q.asIdeal := by
      refine natPrime_notMem_of_under_ne w_q hp ?_
      rw [hwq_under]
      exact fun hp_eq ↦ hv_not_Sav' (hp_eq ▸ hp_Sav)
    have hcoe_ua : ((u_a : w_q.adicCompletionIntegers K) : w_q.adicCompletion K) =
        algebraMap K (w_q.adicCompletion K) (a : K) := by
      rw [coe_unitOfValuedEqOne, hcoord_wq, Units.coe_map]; rfl
    exact isUnit_tame_char_of_not_isPow_adicCompletion w_q hp hk hp_not_wq hχ_surj u_a
      (hcoe_ua.symm ▸ hnot_pow_wq)
  have hΨ_other_one : Ψ.toMonoidHom (x_other : IdeleClassGroup (𝓞 K) K) = 1 := by
    have heval :=
      eval_sIdeles_eq_prod_primesAbove (T := {v_q}) Ψ hΨ_inf hΨ_S hΨ_out_raw hx_other_mem
    change Ψ.toMonoidHom (x_other : IdeleClassGroup (𝓞 K) K) =
      ∏ w ∈ T_fin, Ψ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
        (w.ideleFiniteCoord x_other)) at heval
    rw [heval]
    refine Finset.prod_eq_one fun w hw_T ↦ ?_
    have hw_mem : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
        (({v_q} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) :=
      (Set.Finite.mem_toFinset _).mp hw_T
    have hw_under : w.under (𝓞 ℚ) = v_q := by simpa [mem_primesAbove_iff] using hw_mem
    have _ : w.asIdeal.LiesOver v_q.asIdeal := under_eq_iff_liesOver.mp hw_under
    have hw_not_Su : w.under (𝓞 ℚ) ∉ S_unit := hw_under ▸ fun h ↦ hv_not_Sav' (hS_sub h)
    have hw_ne_other : w ≠ w_other := fun h ↦ hv_not_other' (hw_under.symm.trans (congrArg _ h))
    obtain ⟨σ, hσ⟩ :=
      Ideal.exists_smul_eq_of_isGaloisGroup v_q.asIdeal w_q.asIdeal w.asIdeal (K ≃ₐ[ℚ] K)
    exact hΨ_coord_one_of_pow w hw_T x_other b (hx_other_coord w hw_not_Su hw_ne_other)
      (hb_out w hw_not_Su hw_ne_other)
      (exists_pow_adicCompletion_transport σ hσ.symm (hpow_conj_b σ⁻¹))
  exact ⟨v_q, Ψ, hv_not_Sav', hv_not_w₀', hv_not_other', hΨ_inf, hΨ_S, hΨ_out,
    hΨ_x₀_unit, hΨ_other_one⟩

/-! ### 2. Main homocyclic rank-two realization theorem -/

private lemma adicCompletion_finrank_eq_index_normGroup_local
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L] (hKL : K ≤ L)
    (hKL_ab : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      IsAbelianGalois K L)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
    [let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
     w'.asIdeal.LiesOver w.asIdeal] :
    let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    let _ : NumberField L := NumberField.of_module_finite ℚ L
    Module.finrank (w.adicCompletion K) (w'.adicCompletion L) =
      (TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L)).index ∧
    w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) =
      Module.finrank (w.adicCompletion K) (w'.adicCompletion L) := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsAbelianGalois K L := hKL_ab
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 K) (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  have _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have _ : Finite (𝓞 L ⧸ w'.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w'.ne_bot
  have _ : IsAbelianGalois (w.adicCompletion K) (w'.adicCompletion L) :=
    HeightOneSpectrum.isAbelianGalois_adicCompletion w w'
  open scoped IsMulCommutative in
  have hidx := (index_normGroup_of_isMulCommutative (w.adicCompletion K) (w'.adicCompletion L)).symm
  have hmul : w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) =
      Module.finrank (w.adicCompletion K) (w'.adicCompletion L) := by
    have h := TauCeti.ramificationIndex_mul_inertiaDegree (w.adicCompletion K) (w'.adicCompletion L)
    rw [HeightOneSpectrum.ramificationIndex_adicCompletion w w',
      TauCeti.inertiaDegree_def, HeightOneSpectrum.finrank_residueField_adicCompletion w w'] at h
    exact h
  exact ⟨hidx, hmul⟩

private lemma local_finrank_eq_card_of_surjective_local_units_full
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hKL : K ≤ L) {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M)
    (hloc_norm : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
        [w'.asIdeal.LiesOver w.asIdeal] (u : (w.adicCompletion K)ˣ),
        u ∈ TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L) ↔
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1)
    (hKL_ab : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      IsAbelianGalois K L)
    (v : HeightOneSpectrum (𝓞 ℚ)) (w₀ : HeightOneSpectrum (𝓞 K)) (hw₀_under : w₀.under (𝓞 ℚ) = v)
    (hsurj_loc : Function.Surjective (fun u : (w₀.adicCompletion K)ˣ ↦
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₀ u)))
    (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver v.asIdeal] :
    let _ : NumberField L := NumberField.of_module_finite ℚ L
    Nat.card M ∣ Module.finrank (v.adicCompletion ℚ) (w'.adicCompletion L) := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsAbelianGalois K L := hKL_ab
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : w₀.asIdeal.LiesOver v.asIdeal := under_eq_iff_liesOver.mp hw₀_under
  obtain ⟨w'₀, hw'₀⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) w₀
  have _ : w'₀.asIdeal.LiesOver w₀.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw'₀.symm⟩
  have _ : w'₀.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans w'₀.asIdeal w₀.asIdeal v.asIdeal
  have _ : IsScalarTower (v.adicCompletion ℚ) (w₀.adicCompletion K) (w'₀.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [v.algebraMap_eq_completionAlgHom w₀, w₀.algebraMap_eq_completionAlgHom w'₀,
        v.algebraMap_eq_completionAlgHom w'₀, ← v.completionAlgHom_comp w₀ w'₀]
      rfl
  have _ : Module.Free (v.adicCompletion ℚ) (w₀.adicCompletion K) :=
    Module.Free.of_divisionRing _ _
  have _ : Module.Free (w₀.adicCompletion K) (w'₀.adicCompletion L) :=
    Module.Free.of_divisionRing _ _
  obtain ⟨hidx_eq, -⟩ := adicCompletion_finrank_eq_index_normGroup_local hKL hKL_ab w₀ w'₀
  let f_loc : (w₀.adicCompletion K)ˣ →* M :=
    Φ.toMonoidHom.comp ((QuotientGroup.mk' _).comp (IdeleGroup.ofAdicCompletion (𝓞 K) K w₀))
  have hf_ker : f_loc.ker = TauCeti.normGroup (w₀.adicCompletion K) (w'₀.adicCompletion L) := by
    ext u; rw [MonoidHom.mem_ker]; exact (hloc_norm w₀ w'₀ u).symm
  have htop_deg : Module.finrank (w₀.adicCompletion K) (w'₀.adicCompletion L) = Nat.card M := by
    rw [hidx_eq, ← hf_ker, Subgroup.index,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f_loc hsurj_loc).toEquiv]
  have hdvd_w'₀ : Nat.card M ∣ Module.finrank (v.adicCompletion ℚ) (w'₀.adicCompletion L) := by
    rw [← @Module.finrank_mul_finrank (v.adicCompletion ℚ)
      (w₀.adicCompletion K) (w'₀.adicCompletion L) _ _ _ _ _ _ _ _ _, htop_deg]
    exact dvd_mul_left _ _
  have heq_deg : Module.finrank (v.adicCompletion ℚ) (w'.adicCompletion L) =
      Module.finrank (v.adicCompletion ℚ) (w'₀.adicCompletion L) := by
    rw [← v.card_stabilizer_eq_finrank_adicCompletion w',
      ← v.card_stabilizer_eq_finrank_adicCompletion w'₀,
      Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (G := L ≃ₐ[ℚ] L) (R := 𝓞 ℚ)
        w'.asIdeal,
      Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (G := L ≃ₐ[ℚ] L) (R := 𝓞 ℚ)
        w'₀.asIdeal]
    obtain ⟨τ, hτ⟩ :=
      Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w'₀.asIdeal w'.asIdeal (L ≃ₐ[ℚ] L)
    rw [← hτ, Ideal.ramificationIdx_smul, Ideal.inertiaDeg_smul]
  dsimp only; rwa [heq_deg]

private lemma exists_adjusted_surjective_hom
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hK_unr_p : IsUnramifiedAtPrime K p)
    [MulDistribMulAction (K ≃ₐ[ℚ] K) (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))]
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (hp_S : ratPrimePlace p hp ∈ S)
    (hS_gen : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤) :
    ∃ (v₁ v₂ : HeightOneSpectrum (𝓞 ℚ)) (w₁ w₂ : HeightOneSpectrum (𝓞 K))
      (Φ : EquivariantIdeleClassHom K (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))),
      v₁ ≠ v₂ ∧ w₁.under (𝓞 ℚ) = v₁ ∧ w₂.under (𝓞 ℚ) = v₂ ∧
      Function.Surjective Φ.toMonoidHom ∧
      (∀ z : (InfiniteAdeleRing K)ˣ,
        Φ.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K z) = 1) ∧
      (∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))),
        ∀ u : (w.adicCompletion K)ˣ,
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1) ∧
      Function.Surjective (fun u : (w₁.adicCompletion K)ˣ ↦
        Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₁ u)) ∧
      Function.Surjective (fun u : (w₂.adicCompletion K)ˣ ↦
        Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₂ u)) := by
  classical
  have _ : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  let M_grp := Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))
  have hexW₀ := exists_base_surjective_hom (k := k) K hp hK_unr_p S hS_gen
  rcases hexW₀ with ⟨W₀⟩
  have hdec₁ := exists_uniformizer_sIdele_decomposition K S hS_gen W₀.w₁ (W₀.hw₁ ▸ W₀.hv₁S)
  rcases hdec₁ with ⟨ϖ₁, a₁, x₁, -, hx₁_mem, hx₁_mk, ha₁_w₁, ha₁_out⟩
  have hdec₂ := exists_uniformizer_sIdele_decomposition K S hS_gen W₀.w₂ (W₀.hw₂ ▸ W₀.hv₂S)
  rcases hdec₂ with ⟨ϖ₂, a₂, x₂, -, hx₂_mem, hx₂_mk, ha₂_w₂, ha₂_out⟩
  let S_supp₀ : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert W₀.v₃ (insert W₀.v₄ S)
  have hS_sub_supp₀ : S ⊆ S_supp₀ :=
    fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  have hw₁_not_supp₀ : W₀.w₁.under (𝓞 ℚ) ∉ S_supp₀ := by
    rw [W₀.hw₁]; simp [S_supp₀, W₀.hv₁₃, W₀.hv₁₄, W₀.hv₁S]
  have hw₂_not_supp₀ : W₀.w₂.under (𝓞 ℚ) ∉ S_supp₀ := by
    rw [W₀.hw₂]; simp [S_supp₀, W₀.hv₂₃, W₀.hv₂₄, W₀.hv₂S]
  have hv₁₂_under : W₀.w₁.under (𝓞 ℚ) ≠ W₀.w₂.under (𝓞 ℚ) := by
    rw [W₀.hw₁, W₀.hw₂]; exact W₀.hv₁₂
  have hstep₁ : ∃ (S_supp₁ : Finset (HeightOneSpectrum (𝓞 ℚ)))
      (Φ₁ : EquivariantIdeleClassHom K M_grp),
      S_supp₀ ⊆ S_supp₁ ∧ W₀.w₁.under (𝓞 ℚ) ∉ S_supp₁ ∧ W₀.w₂.under (𝓞 ℚ) ∉ S_supp₁ ∧
      (∀ z : (InfiniteAdeleRing K)ˣ,
        Φ₁.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K z) = 1) ∧
      (∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))),
        ∀ u : (w.adicCompletion K)ˣ,
          Φ₁.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1) ∧
      (∀ a : Multiplicative (ZMod (p ^ k)),
        ∃ u : (W₀.w₁.adicCompletionIntegers K)ˣ,
          Φ₁.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K W₀.w₁
            (adicCompletionIntegersUnitToUnit W₀.w₁ u)) = homocyclicEmb₁ (p ^ k) a) ∧
      (∀ a : Multiplicative (ZMod (p ^ k)),
        ∃ u : (W₀.w₂.adicCompletionIntegers K)ˣ,
          Φ₁.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K W₀.w₂
            (adicCompletionIntegersUnitToUnit W₀.w₂ u)) = homocyclicEmb₁ (p ^ k) a) ∧
      IsUnit (Φ₁.toMonoidHom (x₁ : IdeleClassGroup (𝓞 K) K)).toAdd.2 := by
    by_cases hu₁ : IsUnit (W₀.Φ₀.toMonoidHom (x₁ : IdeleClassGroup (𝓞 K) K)).toAdd.2
    · exact ⟨S_supp₀, W₀.Φ₀, Finset.Subset.refl _, hw₁_not_supp₀, hw₂_not_supp₀,
        W₀.hinf, W₀.hS, W₀.hw₁_surj, W₀.hw₂_surj, hu₁⟩
    · have hadj₁ := exists_adjustment_ideleClassHom K hp hk S_supp₀ S hS_sub_supp₀ hS_gen
        (hS_sub_supp₀ hp_S) W₀.w₁ W₀.w₂ hw₁_not_supp₀ hv₁₂_under W₀.hstab₁
        a₁ a₂ ha₁_w₁ (fun w hw hne ↦ (ha₁_out w hw hne).1)
        (fun w hw hne ↦ (ha₂_out w hw hne).1)
        x₁ x₂ hx₁_mem hx₂_mem (fun w hw hne ↦ (ha₁_out w hw hne).2)
        (fun w hw hne ↦ (ha₂_out w hw hne).2)
      rcases hadj₁ with ⟨v_q₁, Ψ₁, -, hvq₁_ne₁, hvq₁_ne₂, hΨ₁_inf, hΨ₁_S, hΨ₁_out, hΨ₁_x₁_unit, _⟩
      refine ⟨insert v_q₁ S_supp₀, W₀.Φ₀ * Ψ₁, Finset.subset_insert _ _,
        by simp [hvq₁_ne₁.symm, hw₁_not_supp₀], by simp [hvq₁_ne₂.symm, hw₂_not_supp₀],
        fun z ↦ by rw [mul_apply_eq, W₀.hinf z, hΨ₁_inf z, mul_one],
        fun w hw u ↦ by rw [mul_apply_eq, W₀.hS w hw u, hΨ₁_S w hw u, mul_one],
        fun a ↦ (W₀.hw₁_surj a).imp fun u hu ↦ by
          rw [mul_apply_eq, hu, hΨ₁_out W₀.w₁ (W₀.hw₁ ▸ W₀.hv₁S) hvq₁_ne₁.symm u, mul_one],
        fun a ↦ (W₀.hw₂_surj a).imp fun u hu ↦ by
          rw [mul_apply_eq, hu, hΨ₁_out W₀.w₂ (W₀.hw₂ ▸ W₀.hv₂S) hvq₁_ne₂.symm u, mul_one],
        ?_⟩
      rw [mul_apply_eq, toAdd_mul, Prod.snd_add]
      exact isUnit_add_of_not_isUnit_left hp hk hu₁ hΨ₁_x₁_unit
  rcases hstep₁ with ⟨S_supp₁, Φ₁, hsupp₀_sub₁, hw₁_not_supp₁, hw₂_not_supp₁, hΦ₁_inf, hΦ₁_S,
    hΦ₁_w₁_surj, hΦ₁_w₂_surj, hΦ₁_x₁_unit⟩
  have hstep₂ : ∃ (Φ : EquivariantIdeleClassHom K M_grp),
      (∀ z : (InfiniteAdeleRing K)ˣ,
        Φ.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K z) = 1) ∧
      (∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))),
        ∀ u : (w.adicCompletion K)ˣ,
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1) ∧
      (∀ a : Multiplicative (ZMod (p ^ k)),
        ∃ u : (W₀.w₁.adicCompletionIntegers K)ˣ,
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K W₀.w₁
            (adicCompletionIntegersUnitToUnit W₀.w₁ u)) = homocyclicEmb₁ (p ^ k) a) ∧
      (∀ a : Multiplicative (ZMod (p ^ k)),
        ∃ u : (W₀.w₂.adicCompletionIntegers K)ˣ,
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K W₀.w₂
            (adicCompletionIntegersUnitToUnit W₀.w₂ u)) = homocyclicEmb₁ (p ^ k) a) ∧
      IsUnit (Φ.toMonoidHom (x₁ : IdeleClassGroup (𝓞 K) K)).toAdd.2 ∧
      IsUnit (Φ.toMonoidHom (x₂ : IdeleClassGroup (𝓞 K) K)).toAdd.2 := by
    by_cases hu₂ : IsUnit (Φ₁.toMonoidHom (x₂ : IdeleClassGroup (𝓞 K) K)).toAdd.2
    · exact ⟨Φ₁, hΦ₁_inf, hΦ₁_S, hΦ₁_w₁_surj, hΦ₁_w₂_surj, hΦ₁_x₁_unit, hu₂⟩
    · have hS_sub_supp₁ : S ⊆ S_supp₁ := hS_sub_supp₀.trans hsupp₀_sub₁
      have hadj₂ := exists_adjustment_ideleClassHom K hp hk S_supp₁ S hS_sub_supp₁ hS_gen
        (hS_sub_supp₁ hp_S) W₀.w₂ W₀.w₁ hw₂_not_supp₁ hv₁₂_under.symm W₀.hstab₂
        a₂ a₁ ha₂_w₂ (fun w hw hne ↦ (ha₂_out w hw hne).1)
        (fun w hw hne ↦ (ha₁_out w hw hne).1)
        x₂ x₁ hx₂_mem hx₁_mem (fun w hw hne ↦ (ha₂_out w hw hne).2)
        (fun w hw hne ↦ (ha₁_out w hw hne).2)
      rcases hadj₂ with ⟨v_q₂, Ψ₂, -, hvq₂_ne₂, hvq₂_ne₁, hΨ₂_inf, hΨ₂_S, hΨ₂_out,
        hΨ₂_x₂_unit, hΨ₂_x₁_one⟩
      refine ⟨Φ₁ * Ψ₂,
        fun z ↦ by rw [mul_apply_eq, hΦ₁_inf z, hΨ₂_inf z, mul_one],
        fun w hw u ↦ by rw [mul_apply_eq, hΦ₁_S w hw u, hΨ₂_S w hw u, mul_one],
        fun a ↦ (hΦ₁_w₁_surj a).imp fun u hu ↦ by
          rw [mul_apply_eq, hu, hΨ₂_out W₀.w₁ (W₀.hw₁ ▸ W₀.hv₁S) hvq₂_ne₁.symm u, mul_one],
        fun a ↦ (hΦ₁_w₂_surj a).imp fun u hu ↦ by
          rw [mul_apply_eq, hu, hΨ₂_out W₀.w₂ (W₀.hw₂ ▸ W₀.hv₂S) hvq₂_ne₂.symm u, mul_one],
        ?_, ?_⟩
      · rw [mul_apply_eq, hΨ₂_x₁_one, mul_one]; exact hΦ₁_x₁_unit
      · rw [mul_apply_eq, toAdd_mul, Prod.snd_add]
        exact isUnit_add_of_not_isUnit_left hp hk hu₂ hΨ₂_x₂_unit
  rcases hstep₂ with ⟨Φ, hΦ_inf, hΦ_S, hΦ_w₁_surj, hΦ_w₂_surj, hΦ_x₁_unit, hΦ_x₂_unit⟩
  let f_loc₁ : (W₀.w₁.adicCompletion K)ˣ →* M_grp :=
    Φ.toMonoidHom.comp ((QuotientGroup.mk' _).comp (IdeleGroup.ofAdicCompletion (𝓞 K) K W₀.w₁))
  have hf_loc₁_surj : Function.Surjective f_loc₁ := by
    refine surjective_of_homocyclicEmb₁_and_isUnit_snd hp f_loc₁ (fun a ↦ ?_) (g₀ := ϖ₁) ?_
    · rcases hΦ_w₁_surj a with ⟨u, hu⟩; exact ⟨adicCompletionIntegersUnitToUnit W₀.w₁ u, hu⟩
    · change IsUnit (Φ.toMonoidHom
        (IdeleGroup.ofAdicCompletion (𝓞 K) K W₀.w₁ ϖ₁ : IdeleClassGroup (𝓞 K) K)).toAdd.2
      rwa [hx₁_mk]
  let f_loc₂ : (W₀.w₂.adicCompletion K)ˣ →* M_grp :=
    Φ.toMonoidHom.comp ((QuotientGroup.mk' _).comp (IdeleGroup.ofAdicCompletion (𝓞 K) K W₀.w₂))
  have hf_loc₂_surj : Function.Surjective f_loc₂ := by
    refine surjective_of_homocyclicEmb₁_and_isUnit_snd hp f_loc₂ (fun a ↦ ?_) (g₀ := ϖ₂) ?_
    · rcases hΦ_w₂_surj a with ⟨u, hu⟩; exact ⟨adicCompletionIntegersUnitToUnit W₀.w₂ u, hu⟩
    · change IsUnit (Φ.toMonoidHom
        (IdeleGroup.ofAdicCompletion (𝓞 K) K W₀.w₂ ϖ₂ : IdeleClassGroup (𝓞 K) K)).toAdd.2
      rwa [hx₂_mk]
  have hΦ_surj : Function.Surjective Φ.toMonoidHom := fun m ↦ by
    rcases hf_loc₁_surj m with ⟨u, hu⟩; exact ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K W₀.w₁ u, hu⟩
  exact ⟨W₀.v₁, W₀.v₂, W₀.w₁, W₀.w₂, Φ, W₀.hv₁₂, W₀.hw₁, W₀.hw₂, hΦ_surj, hΦ_inf, hΦ_S,
    hf_loc₁_surj, hf_loc₂_surj⟩

private lemma verify_realization_properties
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [IsGalois ℚ K] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hKL : K ≤ L) (hK_real : IsTotallyReal K)
    {p k : ℕ} (hp : p.Prime) (hcop : Nat.Coprime (Nat.card (K ≃ₐ[ℚ] K)) p)
    {ψ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))}
    (e : Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)) ⋊[ψ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L))
    {M_grp : Type} [CommGroup M_grp] [MulDistribMulAction (K ≃ₐ[ℚ] K) M_grp]
    (hcard_M : Nat.card M_grp = p ^ (2 * k))
    (Φ : EquivariantIdeleClassHom K M_grp)
    (hKL_ab : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      IsAbelianGalois K L)
    (hloc_norm : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
        [w'.asIdeal.LiesOver w.asIdeal] (u : (w.adicCompletion K)ˣ),
        u ∈ TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L) ↔
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1)
    (hunr_inf : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : NumberField L := NumberField.of_module_finite ℚ L
      IsUnramifiedAtInfinitePlaces K L)
    {B : Finset ℕ} {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hB_S : ∀ (r : ℕ) (hr : r.Prime), r ∈ B → ratPrimePlace r hr ∈ S)
    (hΦ_S : ∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))),
      ∀ u : (w.adicCompletion K)ˣ,
        Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1)
    {v₁ v₂ : HeightOneSpectrum (𝓞 ℚ)} {w₁ w₂ : HeightOneSpectrum (𝓞 K)}
    (hv₁₂ : v₁ ≠ v₂) (hw₁ : w₁.under (𝓞 ℚ) = v₁) (hw₂ : w₂.under (𝓞 ℚ) = v₂)
    (hf_loc₁ : Function.Surjective (fun u : (w₁.adicCompletion K)ˣ ↦
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₁ u)))
    (hf_loc₂ : Function.Surjective (fun u : (w₂.adicCompletion K)ˣ ↦
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₂ u))) :
    let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    let _ : NumberField L := NumberField.of_module_finite ℚ L
    Module.finrank K L = p ^ (2 * k) ∧
    IsTotallyReal L ∧
    (∀ (r : ℕ) (hr : r.Prime), r ∈ B →
      ∀ (w' : HeightOneSpectrum (𝓞 L))
        [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
        w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
    (∀ r ∈ B, IsUnramifiedAtPrime K r → IsUnramifiedAtPrime L r) ∧
    HasDoubleSylowPlace L p := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free ℚ K := Module.Free.of_divisionRing ℚ K
  have _ : Module.Free K L := Module.Free.of_divisionRing K L
  have _ : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower ℤ (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hmul_deg : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have hdeg_KL : Module.finrank K L = p ^ (2 * k) := by
    let eProd : Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)) ⋊[ψ] (K ≃ₐ[ℚ] K) ≃
        Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)) × (K ≃ₐ[ℚ] K) :=
      ⟨fun g ↦ (g.left, g.right), fun g ↦ ⟨g.1, g.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcard_prod : Nat.card (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))) = p ^ (2 * k) := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, ← pow_add, two_mul]
    have hgal_eq : Module.finrank ℚ L = Module.finrank ℚ K * p ^ (2 * k) := by
      rw [← IsGalois.card_aut_eq_finrank ℚ L, ← Nat.card_congr e.toEquiv,
        Nat.card_congr eProd, Nat.card_prod, hcard_prod,
        IsGalois.card_aut_eq_finrank ℚ K, mul_comm]
    exact Nat.mul_left_cancel Module.finrank_pos (hmul_deg.trans hgal_eq)
  have hL_real : IsTotallyReal L := by
    rw [isTotallyReal_iff] at hK_real ⊢
    intro w
    have hw : w.IsUnramified K := hunr_inf.isUnramified w
    have hmult : NumberField.InfinitePlace.mult w = 1 := by
      rw [← hw.eq]
      have hrealK : (w.comap (algebraMap K L)).IsReal := hK_real (w.comap (algebraMap K L))
      simp [NumberField.InfinitePlace.mult, hrealK]
    by_contra hnr
    have h2 : NumberField.InfinitePlace.mult w = 2 := by simp [NumberField.InfinitePlace.mult, hnr]
    omega
  have hsplit_B : ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
      ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
        w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    intro r hr hrB w' hw'_over
    let w : HeightOneSpectrum (𝓞 K) := w'.under (𝓞 K)
    have _ : w'.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
    have hw_over : w.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal :=
      ⟨by change (ratPrimePlace r hr).asIdeal = (w'.asIdeal.under (𝓞 K)).under (𝓞 ℚ)
          rw [Ideal.under_under]; exact hw'_over.over⟩
    have hw_S : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))) := by
      rw [mem_primesAbove_iff, under_eq_iff_liesOver.mpr hw_over]
      exact Finset.mem_coe.mpr (hB_S r hr hrB)
    have hidx_mul := adicCompletion_finrank_eq_index_normGroup_local hKL hKL_ab w w'
    have hnorm_top : TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L) = ⊤ :=
      eq_top_iff.mpr fun u _ ↦ (hloc_norm w w' u).mpr (hΦ_S w hw_S u)
    have hprod : w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) = 1 := by
      rw [hidx_mul.2, hidx_mul.1, hnorm_top, Subgroup.index_top]
    exact ⟨Nat.eq_one_of_mul_eq_one_right hprod, Nat.eq_one_of_mul_eq_one_left hprod⟩
  have hunr_B : ∀ r ∈ B, IsUnramifiedAtPrime K r → IsUnramifiedAtPrime L r := by
    intro r hrB hKr
    rw [isUnramifiedAtPrime_iff] at hKr ⊢; dsimp only at hKr ⊢
    by_cases hr : r.Prime
    · intro Q hQ hQ_over
      have _ : Q.IsPrime := hQ
      have _ : Q.LiesOver (Ideal.span {(r : ℤ)}) := hQ_over
      let P : Ideal (𝓞 K) := Q.under (𝓞 K)
      have _ : Q.LiesOver P := ⟨rfl⟩
      have _ : P.IsPrime := hQ.under (𝓞 K)
      have _ : P.LiesOver (Ideal.span {(r : ℤ)}) :=
        ⟨by change Ideal.span {(r : ℤ)} = (Q.under (𝓞 K)).under ℤ
            rw [Ideal.under_under]; exact hQ_over.over⟩
      have heK := _root_.Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ) hKr ‹_›
      have _ : Q.LiesOver (ratPrimePlace r hr).asIdeal :=
        (liesOver_span_iff_liesOver_ratPrimePlace hr Q).mp hQ_over
      let w' : HeightOneSpectrum (𝓞 L) :=
        ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimePlace r hr).ne_bot Q⟩
      have he1 : Q.ramificationIdx (𝓞 K) = 1 := (hsplit_B r hr hrB w').1
      exact Ideal.ramificationIdx_eq_one_iff.mp
        (by rw [Ideal.ramificationIdx_tower (R := ℤ) P Q, heK, he1, one_mul])
    · rcases eq_or_ne r 0 with rfl | hr0
      · simpa using _root_.Algebra.isUnramifiedIn_bot (R := ℤ) (S := 𝓞 L)
      · rcases eq_or_ne r 1 with rfl | hr1
        · intro P hP hPover
          have hover := hPover.over
          rw [show Ideal.span {((1 : ℕ) : ℤ)} = ⊤ by simp] at hover
          exact absurd hover.symm (hP.under ℤ).ne_top
        · intro P hP hPover
          have hpr : (Ideal.span {(r : ℤ)}).IsPrime := hPover.over ▸ hP.under ℤ
          exact absurd (Nat.prime_iff_prime_int.mpr
            ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hr0)).mp hpr)) hr
  have hsylow_p : HasDoubleSylowPlace L p := by
    have hfac : (Module.finrank ℚ L).factorization p = 2 * k := by
      have hmul : Module.finrank ℚ L = Module.finrank ℚ K * p ^ (2 * k) := by
        rw [← hmul_deg, hdeg_KL]
      have hcop_K : Nat.Coprime (Module.finrank ℚ K) p := by
        rwa [← IsGalois.card_aut_eq_finrank ℚ K]
      have hnot_dvd : ¬ p ∣ Module.finrank ℚ K := fun hdvd ↦
        hp.not_dvd_one (hcop_K ▸ Nat.dvd_gcd hdvd dvd_rfl)
      rw [hmul, Nat.factorization_mul Module.finrank_pos.ne' (pow_pos hp.pos _).ne',
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot_dvd,
        hp.factorization_pow, Finsupp.single_eq_same, zero_add]
    rw [hasDoubleSylowPlace_iff]; dsimp only
    refine ⟨v₁, v₂, hv₁₂, fun w' _ ↦ ?_, fun w' _ ↦ ?_⟩
    · rw [hfac, ← hcard_M]
      exact local_finrank_eq_card_of_surjective_local_units_full hKL Φ hloc_norm hKL_ab
        v₁ w₁ hw₁ hf_loc₁ w'
    · rw [hfac, ← hcard_M]
      exact local_finrank_eq_card_of_surjective_local_units_full hKL Φ hloc_norm hKL_ab
        v₂ w₂ hw₂ hf_loc₂ w'
  exact ⟨hdeg_KL, hL_real, hsplit_B, hunr_B, hsylow_p⟩

/-- **Homocyclic rank-two realization over a coprime totally real Galois base**:
given a finite totally real Galois extension `K / ℚ` inside `SeparableClosure ℚ`, a prime `p`
coprime to `|Gal(K/ℚ)|` (`Nat.Coprime (Nat.card (K ≃ₐ[ℚ] K)) p`) with `IsUnramifiedAtPrime K p`,
an exponent `k ≥ 1`, an action
`ψ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))`, and a finite avoidance
set `B : Finset ℕ`, there exist a finite totally real Galois extension `L / ℚ` with `K ≤ L` and
`[L : K] = p ^ (2 * k)` and an isomorphism
`e : Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)) ⋊[ψ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)` compatible with
restriction to `K` such that:
1. every prime `r ∈ B` splits completely in `L / K` (`e = 1, f = 1`), so unramifiedness at `B`
   persists from `K` to `L`;
2. `HasDoubleSylowPlace L p` holds (realized at two distinct rational primes where `L / K` has
   full local degree `p ^ (2 * k)`). -/
theorem exists_homocyclic_rankTwo_realization
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hK_real : IsTotallyReal K)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hcop : Nat.Coprime (Nat.card (K ≃ₐ[ℚ] K)) p)
    (hK_unr_p : IsUnramifiedAtPrime K p)
    (ψ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))))
    (B : Finset ℕ) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L)
      (hfinL : FiniteDimensional ℚ L) (_ : IsGalois ℚ L),
      let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
      ∃ (e : Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)) ⋊[ψ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)),
        Module.finrank K L = p ^ (2 * k) ∧
        IsTotallyReal L ∧
        (∀ (m : Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))) (σ : K ≃ₐ[ℚ] K),
          (e ⟨m, σ⟩).restrictNormal K = σ) ∧
        (∀ (r : ℕ) (hr : r.Prime), r ∈ B →
          ∀ (w' : HeightOneSpectrum (𝓞 L))
            [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
            w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
        (∀ r ∈ B, IsUnramifiedAtPrime K r → IsUnramifiedAtPrime L r) ∧
        HasDoubleSylowPlace L p := by
  classical
  have _ : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  let M_grp := Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))
  let _ : MulDistribMulAction (K ≃ₐ[ℚ] K) M_grp := homocyclicActionOfMulAut ψ
  let B_places : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
    insert (ratPrimePlace p hp) ((B.subtype Nat.Prime).image fun r ↦ ratPrimePlace r.1 r.2)
  have hexS := exists_finset_primes_generate_classGroup K B_places
  rcases hexS with ⟨S, hB_sub_S, hS_gen⟩
  have hp_S : ratPrimePlace p hp ∈ S := hB_sub_S (Finset.mem_insert_self _ _)
  have hex_adj := exists_adjusted_surjective_hom K hp hk hK_unr_p S hp_S hS_gen
  rcases hex_adj with ⟨v₁, v₂, w₁, w₂, Φ, hv₁₂, hw₁, hw₂, hΦ_surj, hΦ_inf, hΦ_S,
    hf_loc₁, hf_loc₂⟩
  have hpush0 : fundamentalClassPushforward Φ = 0 :=
    fundamentalClassPushforward_eq_zero_of_coprime hcop pow_prod_zmod_eq_one Φ
  have hex_split := exists_split_extension_of_fundamentalClassPushforward_eq_zero Φ hΦ_surj hpush0
  rcases hex_split with ⟨L, hKL, hfinL, hgalL, habKL, e₀, -, hloc_norm, -, hinf_unr, he₀_res, -⟩
  have hact_eq : MulDistribMulAction.toMulAut (K ≃ₐ[ℚ] K) M_grp = ψ :=
    toMulAut_homocyclicActionOfMulAut ψ
  let e : M_grp ⋊[ψ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L) :=
    (SemidirectProduct.congr (MulEquiv.refl M_grp) (MulEquiv.refl (K ≃ₐ[ℚ] K))
      (fun σ ↦ by rw [hact_eq]; rfl)).symm.trans e₀
  have hcard_M : Nat.card M_grp = p ^ (2 * k) := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, ← pow_add, two_mul]
  have hB_S (r : ℕ) (hr : r.Prime) (hrB : r ∈ B) : ratPrimePlace r hr ∈ S :=
    hB_sub_S (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_subtype.mpr hrB, rfl⟩))
  have hprops :=
    verify_realization_properties hKL hK_real hp hcop e hcard_M Φ habKL hloc_norm
      (hinf_unr hΦ_inf) hB_S hΦ_S hv₁₂ hw₁ hw₂ hf_loc₁ hf_loc₂
  rcases hprops with ⟨hdeg_KL, hL_real, hsplit_B, hunr_B, hsylow_p⟩
  exact ⟨L, hKL, hfinL, hgalL, e, hdeg_KL, hL_real, fun m σ ↦ he₀_res m σ, hsplit_B, hunr_B,
    hsylow_p⟩

end TauCeti.Algebra.SchacherSonnProof
