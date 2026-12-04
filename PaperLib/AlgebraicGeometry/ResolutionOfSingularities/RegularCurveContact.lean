module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePointBlowup

import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.Intersection
import TauCeti.RingTheory.RegularLocalRing.Intersection

/-!
# Regular Curves and Pairwise Contact Multiplicity on 2-Dimensional Regular Local Rings

This module defines regular curve germs (`RegularCurve`) and pairwise intersection multiplicities
(`curveContact`) in a 2-dimensional regular local ring `(A, 𝔪)`, and establishes the exact
characterization of locally regular normal crossings ideals via their minimal primes:

1. `RegularCurve p`: `p = Ideal.span {t}` for some `t ∈ 𝔪 \ 𝔪²`.
2. `curveContact p q`: `(Module.length A (A ⧸ (p ⊔ q))).toNat`. For distinct regular curves
   `p ≠ q`, `1 ≤ curveContact p q` and `curveContact p q = 1 ↔ p ⊔ q = 𝔪`.
3. `minimalPrimes_of_localRNC` & `exists_localRNC_of_minimalPrimes`: a radical ideal `I : Ideal A`
   is locally RNC iff it has at most `2` minimal primes, all regular curves and pairwise
   transverse (`curveContact p q = 1`).
-/

public section

universe u

open IsLocalRing TauCeti

namespace AlgebraicGeometry

section RegularCurveBasics

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- A regular curve germ through the closed point of a local ring `A`: a principal ideal generated
by an element of `𝔪 \ 𝔪²`. -/
def RegularCurve (p : Ideal A) : Prop :=
  ∃ t ∈ maximalIdeal A, t ∉ maximalIdeal A ^ 2 ∧ p = Ideal.span {t}

/-- Definitional unfolding of `RegularCurve`. -/
@[simp]
theorem regularCurve_iff (p : Ideal A) :
    RegularCurve p ↔ ∃ t ∈ maximalIdeal A, t ∉ maximalIdeal A ^ 2 ∧ p = Ideal.span {t} :=
  Iff.rfl

/-- Pairwise intersection multiplicity of two ideals in a ring `A`, defined as the finite length of
`A ⧸ (p ⊔ q)`. -/
noncomputable def curveContact {R : Type u} [CommRing R] (p q : Ideal R) : ℕ :=
  (Module.length R (R ⧸ (p ⊔ q))).toNat

omit [IsLocalRing A] in
/-- `curveContact` is symmetric in its two arguments. -/
theorem curveContact_comm (p q : Ideal A) : curveContact p q = curveContact q p := by
  dsimp only [curveContact]
  rw [sup_comm]

omit [IsLocalRing A] in
/-- `curveContact ⊤ q = 0`. -/
@[simp]
theorem curveContact_top_left (q : Ideal A) : curveContact (⊤ : Ideal A) q = 0 := by
  have _ : Subsingleton (A ⧸ (⊤ : Ideal A)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  simp [curveContact]

omit [IsLocalRing A] in
/-- `curveContact p ⊤ = 0`. -/
@[simp]
theorem curveContact_top_right (p : Ideal A) : curveContact p (⊤ : Ideal A) = 0 := by
  rw [curveContact_comm, curveContact_top_left]

/-- A ring isomorphism of local rings maps `maximalIdeal A` to `maximalIdeal B`. -/
private lemma map_maximalIdeal_ringEquiv {B : Type u} [CommRing B] [IsLocalRing B]
    (e : A ≃+* B) : (maximalIdeal A).map e.toRingHom = maximalIdeal B := by
  have hmax : ((maximalIdeal A).map e.toRingHom).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    let eqv := Ideal.quotientEquiv (maximalIdeal A) ((maximalIdeal A).map e.toRingHom) e rfl
    exact eqv.symm.toMulEquiv.isField (Ideal.Quotient.field (maximalIdeal A)).toIsField
  exact IsLocalRing.eq_maximalIdeal hmax

/-- `RegularCurve` is preserved under ring isomorphisms of local rings. -/
theorem RegularCurve.map_ringEquiv {B : Type u} [CommRing B] [IsLocalRing B]
    (e : A ≃+* B) {p : Ideal A} (hp : RegularCurve p) : RegularCurve (p.map e.toRingHom) := by
  obtain ⟨t, htm, ht2, rfl⟩ := hp
  have hmax : (maximalIdeal A).map e.toRingHom = maximalIdeal B := map_maximalIdeal_ringEquiv e
  refine ⟨e t, hmax ▸ Ideal.mem_map_of_mem _ htm, ?_, by
    rw [Ideal.map_span, Set.image_singleton]; rfl⟩
  intro hsq
  have hsq' : e t ∈ ((maximalIdeal A) ^ 2).map e.toRingHom := by
    rw [Ideal.map_pow, hmax]; exact hsq
  have hback : t ∈ maximalIdeal A ^ 2 := by
    have hpre := Ideal.mem_map_of_mem e.symm.toRingHom hsq'
    rw [Ideal.map_map] at hpre
    have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := by
      ext a; exact e.symm_apply_apply a
    rw [hid, Ideal.map_id] at hpre
    simpa using hpre
  exact ht2 hback

omit [IsLocalRing A] in
/-- A ring equivalence `e : A ≃+* B` preserves module length of `A ⧸ I` vs `B ⧸ I.map e`. -/
theorem length_quotient_map_ringEquiv {B : Type u} [CommRing B] (e : A ≃+* B) (I : Ideal A) :
    Module.length A (A ⧸ I) = Module.length B (B ⧸ I.map e.toRingHom) := by
  let _ : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let eqvRing := Ideal.quotientEquiv I (I.map e.toRingHom) e rfl
  let f : (A ⧸ I) →ₛₗ[e.toRingHom] (B ⧸ I.map e.toRingHom) :=
    { toFun := eqvRing
      map_add' := eqvRing.map_add
      map_smul' := fun r x ↦ by
        induction x using Submodule.Quotient.induction_on
        change Ideal.Quotient.mk _ (e (r * _)) = e r • Ideal.Quotient.mk _ (e _)
        rw [map_mul]; rfl }
  exact LinearMap.length_eq_of_bijective f eqvRing.bijective

omit [IsLocalRing A] in
/-- `curveContact` is invariant under ring isomorphisms. -/
theorem curveContact_map_ringEquiv {B : Type u} [CommRing B]
    (e : A ≃+* B) (p q : Ideal A) :
    curveContact (p.map e.toRingHom) (q.map e.toRingHom) = curveContact p q := by
  dsimp only [curveContact]
  rw [← Ideal.map_sup, ← length_quotient_map_ringEquiv e (p ⊔ q)]

end RegularCurveBasics

section DimTwoLocal

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- Every regular curve germ in a regular local ring is a prime ideal. -/
theorem RegularCurve.isPrime {p : Ideal A} (hp : RegularCurve p) : p.IsPrime := by
  obtain ⟨t, htm, ht2, rfl⟩ := hp
  exact TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq htm ht2

/-- Every regular curve germ is nonzero. -/
theorem RegularCurve.ne_bot {p : Ideal A} (hp : RegularCurve p) : p ≠ ⊥ := by
  obtain ⟨t, -, ht2, rfl⟩ := hp
  intro hbot
  have ht0 : t = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton t))
  exact ht2 (ht0 ▸ zero_mem _)

/-- Every regular curve germ is contained in the maximal ideal. -/
theorem RegularCurve.le_maximalIdeal {p : Ideal A} (hp : RegularCurve p) :
    p ≤ maximalIdeal A := by
  obtain ⟨t, htm, -, rfl⟩ := hp
  exact (Ideal.span_singleton_le_iff_mem _).mpr htm

/-- In a 2-dimensional regular local ring, a regular curve germ is strictly smaller than `𝔪`. -/
theorem RegularCurve.ne_maximalIdeal (hdim : ringKrullDim A = 2) {p : Ideal A}
    (hp : RegularCurve p) : p ≠ maximalIdeal A := by
  obtain ⟨t, -, -, rfl⟩ := hp
  intro hmax
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
  exact hprin ⟨⟨t, hmax.symm⟩⟩

/-- Two regular curve germs in a 2-dimensional regular local ring with `p ≤ q` are equal. -/
theorem RegularCurve.eq_of_le (hdim : ringKrullDim A = 2) {p q : Ideal A}
    (hp : RegularCurve p) (hq : RegularCurve q) (hle : p ≤ q) : p = q := by
  by_contra hne
  let s : LTSeries (PrimeSpectrum A) :=
    { length := 3
      toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨p, hp.isPrime⟩, ⟨q, hq.isPrime⟩,
        ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩]
      step := fun i ↦ by
        fin_cases i
        · exact bot_lt_iff_ne_bot.mpr hp.ne_bot
        · exact lt_of_le_of_ne hle hne
        · exact lt_of_le_of_ne hq.le_maximalIdeal (hq.ne_maximalIdeal hdim) }
  have h3 : (3 : WithBot ℕ∞) ≤ ringKrullDim A := by
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr
      (le_iSup (fun t : LTSeries (PrimeSpectrum A) ↦ (t.length : ℕ∞)) s)
  rw [hdim] at h3
  exact absurd h3 (by decide)

/-- For any two distinct regular curves `p ≠ q` in a 2-dimensional regular local ring,
`(curveContact p q : ℕ∞) = Module.length A (A ⧸ (p ⊔ q))`. -/
theorem curveContact_cast_eq (hdim : ringKrullDim A = 2) {p q : Ideal A}
    (hp : RegularCurve p) (hq : RegularCurve q) (hne : p ≠ q) :
    (curveContact p q : ℕ∞) = Module.length A (A ⧸ (p ⊔ q)) := by
  have hp_isP := hp.isPrime
  obtain ⟨t₁, ht₁m, ht₁2, rfl⟩ := hp
  obtain ⟨t₂, ht₂m, ht₂2, rfl⟩ := hq
  have ht₁0 : t₁ ≠ 0 := fun h0 ↦ ht₁2 (h0 ▸ zero_mem _)
  have ht₂_not : t₂ ∉ Ideal.span {t₁} := fun hmem ↦
    hne.symm (RegularCurve.eq_of_le hdim ⟨t₂, ht₂m, ht₂2, rfl⟩ ⟨t₁, ht₁m, ht₁2, rfl⟩
      ((Ideal.span_singleton_le_iff_mem _).mpr hmem))
  have hsup : Ideal.span {t₁} ⊔ Ideal.span {t₂} = Ideal.span {t₁, t₂} := by
    rw [Ideal.span_insert]
  have hfin : IsFiniteLength A (A ⧸ Ideal.span {t₁, t₂}) :=
    TauCeti.isFiniteLength_quotient_span_pair_of_prime hdim
      (mem_nonZeroDivisors_of_ne_zero ht₁0) hp_isP ht₂_not
  rw [curveContact, hsup, ENat.natCast_toNat (Module.length_ne_top_iff.mpr hfin)]

/-- Distinct regular curves in a 2-dimensional regular local ring have `1 ≤ curveContact p q`. -/
theorem one_le_curveContact (hdim : ringKrullDim A = 2) {p q : Ideal A}
    (hp : RegularCurve p) (hq : RegularCurve q) (hne : p ≠ q) :
    1 ≤ curveContact p q := by
  have hcast := curveContact_cast_eq hdim hp hq hne
  obtain ⟨t₁, ht₁m, -, rfl⟩ := hp
  obtain ⟨t₂, ht₂m, -, rfl⟩ := hq
  have hsup : Ideal.span {t₁} ⊔ Ideal.span {t₂} = Ideal.span {t₁, t₂} := by rw [Ideal.span_insert]
  have hge : (1 : ℕ∞) ≤ Module.length A (A ⧸ Ideal.span {t₁, t₂}) :=
    TauCeti.one_le_length_quotient_span_pair ht₁m ht₂m
  rw [← hsup, ← hcast] at hge
  exact Nat.cast_le.mp hge

/-- For distinct regular curves `p ≠ q`, `curveContact p q = 1 ↔ p ⊔ q = maximalIdeal A`. -/
theorem curveContact_eq_one_iff (hdim : ringKrullDim A = 2) {p q : Ideal A}
    (hp : RegularCurve p) (hq : RegularCurve q) (hne : p ≠ q) :
    curveContact p q = 1 ↔ p ⊔ q = maximalIdeal A := by
  have hcast := curveContact_cast_eq hdim hp hq hne
  have hle : p ⊔ q ≤ maximalIdeal A := sup_le hp.le_maximalIdeal hq.le_maximalIdeal
  have hlen_res : Module.length A (A ⧸ maximalIdeal A) = 1 :=
    Module.length_eq_one_iff.mpr (isSimpleModule_iff_quot_maximal.mpr
      ⟨maximalIdeal A, IsLocalRing.maximalIdeal.isMaximal A, ⟨LinearEquiv.refl A _⟩⟩)
  constructor
  · intro h1
    have hlen1 : Module.length A (A ⧸ (p ⊔ q)) = 1 := by rw [← hcast, h1]; rfl
    let M : Submodule A (A ⧸ (p ⊔ q)) := Submodule.map (Submodule.mkQ (p ⊔ q)) (maximalIdeal A)
    have hadd : Module.length A M + Module.length A ((A ⧸ (p ⊔ q)) ⧸ M) =
        Module.length A (A ⧸ (p ⊔ q)) := by
      have hex : Function.Exact M.subtype M.mkQ := by
        rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
      exact (Module.length_eq_add_of_exact M.subtype M.mkQ M.injective_subtype
        (Submodule.mkQ_surjective M) hex).symm
    have hquot_equiv : ((A ⧸ (p ⊔ q)) ⧸ M) ≃ₗ[A] (A ⧸ maximalIdeal A) :=
      Submodule.quotientQuotientEquivQuotient (p ⊔ q) (maximalIdeal A) hle
    rw [hquot_equiv.length_eq, hlen_res, hlen1] at hadd
    have hM0 : Module.length A M = 0 := by
      cases h : Module.length A M with
      | top => simp [h] at hadd
      | coe n =>
        rw [h] at hadd
        have hn : n + 1 = 1 := by exact_mod_cast hadd
        have : n = 0 := by omega
        rw [this]; rfl
    have hMbot : M = ⊥ := by
      have _ : Subsingleton M := Module.length_eq_zero_iff.mp hM0
      exact Submodule.eq_bot_of_subsingleton
    refine le_antisymm hle fun a ha ↦ ?_
    have hmem : (Submodule.mkQ (p ⊔ q)) a ∈ M := Submodule.mem_map_of_mem ha
    rw [hMbot, Submodule.mem_bot] at hmem
    exact (Submodule.Quotient.mk_eq_zero (p ⊔ q)).mp hmem
  · intro hmax
    have h1 : (curveContact p q : ℕ∞) = 1 := by rw [hcast, hmax, hlen_res]
    exact Nat.cast_injective h1

/-- Two elements `t₁, t₂ ∈ 𝔪` have linearly independent images in the cotangent space `𝔪 / 𝔪²`
iff `Ideal.span {t₁} ⊔ Ideal.span {t₂} = maximalIdeal A`. -/
theorem linearIndependent_toCotangentSpace_pair_iff (hdim : ringKrullDim A = 2)
    {t₁ t₂ : A} (ht₁ : t₁ ∈ maximalIdeal A) (ht₂ : t₂ ∈ maximalIdeal A) :
    LinearIndependent (ResidueField A)
      (fun i : Fin 2 ↦ toCotangentSpace A ⟨![t₁, t₂] i, by fin_cases i <;> assumption⟩) ↔
      Ideal.span {t₁} ⊔ Ideal.span {t₂} = maximalIdeal A := by
  let v : Fin 2 → CotangentSpace A :=
    fun i ↦ toCotangentSpace A ⟨![t₁, t₂] i, by fin_cases i <;> assumption⟩
  have hfin : Module.finrank (ResidueField A) (CotangentSpace A) = 2 :=
    finrank_cotangentSpace_eq_two hdim
  have _ : FiniteDimensional (ResidueField A) (CotangentSpace A) :=
    Module.finite_of_finrank_pos (by omega)
  constructor
  · intro hli
    have hsp := span_pair_eq_maximalIdeal_of_linearIndependent hdim
      (fun i ↦ by fin_cases i <;> assumption) hli
    simpa [Ideal.span_insert] using hsp
  · intro hsup
    have hspan_top : Submodule.span (ResidueField A) (Set.range v) = ⊤ := by
      refine eq_top_iff.mpr fun w _ ↦ ?_
      obtain ⟨⟨m, hm⟩, rfl⟩ := Ideal.toCotangent_surjective (maximalIdeal A) w
      have hpair : Ideal.span {t₁, t₂} = maximalIdeal A := by rw [Ideal.span_insert, hsup]
      have hm' : m ∈ Ideal.span {t₁, t₂} := hpair.symm ▸ hm
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hm'
      have hvec : (⟨m, hm⟩ : maximalIdeal A) = a • ⟨t₁, ht₁⟩ + b • ⟨t₂, ht₂⟩ := by
        ext; exact hab.symm
      change (maximalIdeal A).toCotangent ⟨m, hm⟩ ∈ _
      rw [hvec, map_add, map_smul, map_smul]
      refine Submodule.add_mem _ ?_ ?_
      · change residue A a • v 0 ∈ _
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · change residue A b • v 1 ∈ _
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top.ge (by simp [hfin])

/-- Intersection of a finite set of distinct incomparable principal prime ideals in a domain is
the principal ideal generated by the product of their generators. -/
theorem inf_span_singleton_eq_span_prod {R : Type*} [CommRing R]
    {ι : Type*} (s : Finset ι) (g : ι → R)
    (hprime : ∀ i ∈ s, (Ideal.span {g i}).IsPrime)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, Ideal.span {g i} = Ideal.span {g j} → i = j)
    (hnot_le : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Ideal.span {g i} ≤ Ideal.span {g j}) :
    s.inf (fun i ↦ Ideal.span {g i}) = Ideal.span {∏ i ∈ s, g i} := by
  classical
  induction s using Finset.induction with
  | empty => simp [Ideal.span_singleton_one]
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.prod_insert ha,
      ih (fun i hi ↦ hprime i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj h ↦ hinj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) h)
        (fun i hi j hj h ↦
          hnot_le i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) h)]
    have hpa : (Ideal.span {g a}).IsPrime := hprime a (Finset.mem_insert_self a s)
    have hprod_not : ∏ i ∈ s, g i ∉ Ideal.span {g a} := by
      intro hmem
      obtain ⟨j, hj, hgj⟩ := hpa.prod_mem_iff.mp hmem
      have hne : j ≠ a := fun h ↦ ha (h ▸ hj)
      exact hnot_le j (Finset.mem_insert_of_mem hj) a (Finset.mem_insert_self a s) hne
        ((Ideal.span_singleton_le_iff_mem _).mpr hgj)
    refine le_antisymm ?_ (le_inf
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right _ _))
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left _ _)))
    intro z hz
    rcases hz with ⟨hza, hzs⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hzs
    have hca : c * ∏ i ∈ s, g i ∈ Ideal.span {g a} := hc ▸ hza
    have hc_mem : c ∈ Ideal.span {g a} := (hpa.mem_or_mem hca).resolve_right hprod_not
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hc_mem
    exact Ideal.mem_span_singleton'.mpr ⟨d, by rw [← hc, ← hd]; ring⟩

/-- A radical ideal `I : Ideal A` whose minimal primes are all regular curves is principal,
generated by the product of generators of its minimal primes. -/
theorem radical_eq_span_prod_of_forall_regularCurve
    {I : Ideal A} (hrad : I.IsRadical) (hreg : ∀ p ∈ I.minimalPrimes, RegularCurve p)
    (gen : Ideal A → A) (hgen : ∀ p ∈ I.minimalPrimes, p = Ideal.span {gen p}) :
    let F := (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset
    I = Ideal.span {∏ p ∈ F, gen p} := by
  classical
  intro F
  have hI_sInf : I = sInf I.minimalPrimes := by
    rw [Ideal.sInf_minimalPrimes, Ideal.radical_eq_iff.mpr hrad]
  have hsInf_eq : sInf I.minimalPrimes = F.inf id := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf_iff]
      intro p hp
      exact sInf_le ((I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hp)
    · rw [le_sInf_iff]
      intro p hp
      exact Finset.inf_le ((I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mpr hp)
  have hF_inf : F.inf id = F.inf (fun p ↦ Ideal.span {gen p}) := by
    refine Finset.inf_congr rfl fun p hp ↦ ?_
    exact hgen p ((I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hp)
  rw [hI_sInf, hsInf_eq, hF_inf]
  refine inf_span_singleton_eq_span_prod F gen ?_ ?_ ?_
  · intro p hp
    have hp' := (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hp
    rw [← hgen p hp']
    exact (hreg p hp').isPrime
  · intro p hp q hq heq
    have hp' := (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hp
    have hq' := (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hq
    rw [← hgen p hp', ← hgen q hq'] at heq
    exact heq
  · intro p hp q hq hne hle
    have hp' := (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hp
    have hq' := (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hq
    rw [← hgen p hp', ← hgen q hq'] at hle
    have hmin_q := hq'.2 ⟨hp'.1.1, hp'.1.2⟩ hle
    exact hne (le_antisymm hle hmin_q)

/-- If `I = Ideal.span {∏ i : Fin r, t i}` is locally RNC in a 2-dimensional regular local ring `A`,
then `I.minimalPrimes` has cardinality `≤ 2`, every element is a `RegularCurve`, and every pair of
distinct minimal primes has `curveContact = 1`. -/
theorem minimalPrimes_of_localRNC (hdim : ringKrullDim A = 2) {r : ℕ} {t : Fin r → A}
    (ht : ∀ i, t i ∈ maximalIdeal A)
    (hli : LinearIndependent (ResidueField A) (fun i ↦ toCotangentSpace A ⟨t i, ht i⟩)) :
    let I := Ideal.span {∏ i, t i}
    I.minimalPrimes.ncard ≤ 2 ∧
    (∀ p ∈ I.minimalPrimes, RegularCurve p) ∧
    (∀ p ∈ I.minimalPrimes, ∀ q ∈ I.minimalPrimes, p ≠ q → curveContact p q = 1) := by
  classical
  intro I
  have hr : r ≤ 2 := card_le_two_of_linearIndependent_cotangentSpace (le_of_eq hdim) ht hli
  have ht2 : ∀ i, t i ∉ maximalIdeal A ^ 2 := fun i hsq ↦
    hli.ne_zero i ((Ideal.toCotangent_eq_zero _ _).mpr hsq)
  have hprime : ∀ i, (Ideal.span {t i}).IsPrime := fun i ↦
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq (ht i) (ht2 i)
  have hsub : I.minimalPrimes ⊆ Set.range (fun i : Fin r ↦ Ideal.span {t i}) := by
    intro p hp
    have hprod : ∏ i, t i ∈ p := hp.1.2 (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨i, -, hi⟩ := hp.1.1.prod_mem_iff.mp hprod
    have hle : Ideal.span {t i} ≤ p := (Ideal.span_singleton_le_iff_mem _).mpr hi
    have hI_le : I ≤ Ideal.span {t i} :=
      Ideal.span_singleton_le_span_singleton.mpr (Finset.dvd_prod_of_mem t (Finset.mem_univ i))
    have heq : p = Ideal.span {t i} := le_antisymm (hp.2 ⟨hprime i, hI_le⟩ hle) hle
    exact ⟨i, heq.symm⟩
  have hcard : I.minimalPrimes.ncard ≤ 2 := by
    calc I.minimalPrimes.ncard
        ≤ (Set.range (fun i : Fin r ↦ Ideal.span {t i})).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_range _)
      _ ≤ (Finset.univ.image (fun i : Fin r ↦ Ideal.span {t i})).card := by
          rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
      _ ≤ r := by
          simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin r)))
            (f := fun i : Fin r ↦ Ideal.span {t i}))
      _ ≤ 2 := hr
  refine ⟨hcard, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := hsub hp
    exact ⟨t i, ht i, ht2 i, rfl⟩
  · intro p hp q hq hne
    obtain ⟨i, rfl⟩ := hsub hp
    obtain ⟨j, rfl⟩ := hsub hq
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    have hreg_i : RegularCurve (Ideal.span {t i}) := ⟨t i, ht i, ht2 i, rfl⟩
    have hreg_j : RegularCurve (Ideal.span {t j}) := ⟨t j, ht j, ht2 j, rfl⟩
    rw [curveContact_eq_one_iff hdim hreg_i hreg_j hne]
    let f : Fin 2 → Fin r := ![i, j]
    have hf_inj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hij hab)
      · exact False.elim (hij hab.symm)
      · rfl
    have hli2 : LinearIndependent (ResidueField A)
        (fun k : Fin 2 ↦ toCotangentSpace A ⟨![t i, t j] k, by
          fin_cases k
          · exact ht i
          · exact ht j⟩) := by
      convert hli.comp f hf_inj using 1
      ext k
      fin_cases k <;> rfl
    exact (linearIndependent_toCotangentSpace_pair_iff hdim (ht i) (ht j)).mp hli2

/-- Converse RNC criterion in a 2-dimensional regular local ring: a radical ideal with at most `2`
minimal primes, all regular curves and pairwise transverse (`curveContact = 1`), is locally RNC. -/
theorem exists_localRNC_of_minimalPrimes (hdim : ringKrullDim A = 2) {I : Ideal A}
    (hrad : I.IsRadical)
    (hreg : ∀ p ∈ I.minimalPrimes, RegularCurve p)
    (htrans : ∀ p ∈ I.minimalPrimes, ∀ q ∈ I.minimalPrimes, p ≠ q → curveContact p q = 1)
    (hcard : I.minimalPrimes.ncard ≤ 2) :
    ∃ (r : ℕ) (t : Fin r → A) (ht : ∀ i, t i ∈ maximalIdeal A),
      LinearIndependent (ResidueField A) (fun i ↦ toCotangentSpace A ⟨t i, ht i⟩) ∧
      I = Ideal.span {∏ i, t i} := by
  classical
  let F := (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset
  have hF_card : F.card ≤ 2 := by
    have heq : F.card = I.minimalPrimes.ncard := by
      rw [Set.ncard_eq_toFinset_card _ (I.finite_minimalPrimes_of_isNoetherianRing A)]
    omega
  have hchoose : ∀ p ∈ I.minimalPrimes,
      ∃ t ∈ maximalIdeal A, t ∉ maximalIdeal A ^ 2 ∧ p = Ideal.span {t} := fun p hp ↦ hreg p hp
  let gen : Ideal A → A := fun p ↦ if hp : p ∈ I.minimalPrimes then (hchoose p hp).choose else 1
  have hgen_mem : ∀ p ∈ I.minimalPrimes, gen p ∈ maximalIdeal A := fun p hp ↦ by
    simp only [gen, hp, ↓reduceDIte]; exact (hchoose p hp).choose_spec.1
  have hgen_sq : ∀ p ∈ I.minimalPrimes, gen p ∉ maximalIdeal A ^ 2 := fun p hp ↦ by
    simp only [gen, hp, ↓reduceDIte]; exact (hchoose p hp).choose_spec.2.1
  have hgen_eq : ∀ p ∈ I.minimalPrimes, p = Ideal.span {gen p} := fun p hp ↦ by
    simp only [gen, hp, ↓reduceDIte]; exact (hchoose p hp).choose_spec.2.2
  have hI_prod : I = Ideal.span {∏ p ∈ F, gen p} :=
    radical_eq_span_prod_of_forall_regularCurve hrad hreg gen hgen_eq
  rcases Nat.le_succ_iff.mp hF_card with hle1 | h2
  · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
    · have hF_empty : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h0)
      refine ⟨0, Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, ?_⟩
      rw [hI_prod, hF_empty, Finset.prod_empty, Fin.prod_univ_zero]
    · obtain ⟨p, hpF⟩ := Finset.card_eq_one.mp h1
      have hp_in_F : p ∈ F := by rw [hpF]; exact Finset.mem_singleton_self p
      have hp : p ∈ I.minimalPrimes :=
        (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hp_in_F
      refine ⟨1, fun _ ↦ gen p, fun _ ↦ hgen_mem p hp, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro c hc i
        fin_cases i
        rw [Fin.sum_univ_one] at hc
        have hne : toCotangentSpace A ⟨gen p, hgen_mem p hp⟩ ≠ 0 := fun h0 ↦
          hgen_sq p hp ((Ideal.toCotangent_eq_zero _ _).mp h0)
        exact (smul_eq_zero.mp hc).resolve_right hne
      · rw [hI_prod, hpF, Finset.prod_singleton, Fin.prod_univ_one]
  · obtain ⟨p, q, hpq, hF_pair⟩ := Finset.card_eq_two.mp h2
    have hp_in_F : p ∈ F := by rw [hF_pair]; exact Finset.mem_insert_self p {q}
    have hq_in_F : q ∈ F := by
      rw [hF_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hp : p ∈ I.minimalPrimes :=
      (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hp_in_F
    have hq : q ∈ I.minimalPrimes :=
      (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hq_in_F
    have hsup : Ideal.span {gen p} ⊔ Ideal.span {gen q} = maximalIdeal A := by
      rw [← hgen_eq p hp, ← hgen_eq q hq]
      exact (curveContact_eq_one_iff hdim (hreg p hp) (hreg q hq) hpq).mp (htrans p hp q hq hpq)
    refine ⟨2, ![gen p, gen q],
      fun i ↦ Fin.cases (hgen_mem p hp) (Fin.cases (hgen_mem q hq) (fun j ↦ j.elim0)) i,
      (linearIndependent_toCotangentSpace_pair_iff hdim (hgen_mem p hp) (hgen_mem q hq)).mpr hsup,
      ?_⟩
    rw [hI_prod, hF_pair, Finset.prod_pair hpq, Fin.prod_univ_two]
    rfl

end DimTwoLocal

section LocalRNCExcess

/-- Local regular-normal-crossings predicate for an ideal `I` in a local ring `A`:
`I = Ideal.span {∏ i : Fin r, t i}` with `t i ∈ maximalIdeal A` having linearly independent images
in the Zariski cotangent space `𝔪 / 𝔪²`. -/
@[expose] def IsLocalRNC {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A) : Prop :=
  ∃ (r : ℕ) (t : Fin r → A) (ht : ∀ i, t i ∈ maximalIdeal A),
    LinearIndependent (ResidueField A) (fun i ↦ toCotangentSpace A ⟨t i, ht i⟩) ∧
    I = Ideal.span {∏ i, t i}

/-- Total ordered-pair contact excess of an ideal `I` in a Noetherian ring `A`:
`∑ p ∈ F, ∑ q ∈ F.erase p, (curveContact p q - 1)` where `F` is the finite set of minimal primes
of `I`. -/
noncomputable def idealContactExcess {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) : ℕ := by
  classical
  let F := (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset
  exact ∑ p ∈ F, ∑ q ∈ F.erase p, (curveContact p q - 1)

/-- Reformulation of a double sum over `p ∈ F, q ∈ F.erase p` as a sum over `F.offDiag`. -/
theorem sum_offDiag_eq_sum_erase {α : Type*} [DecidableEq α] (F : Finset α)
    (g : α → α → ℕ) :
    ∑ w ∈ F.offDiag, g w.1 w.2 = ∑ p ∈ F, ∑ q ∈ F.erase p, g p q := by
  have hbi : F.offDiag =
      F.biUnion (fun p ↦ (F.erase p).map ⟨fun q ↦ (p, q), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_map, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hq, hpq⟩
      exact ⟨p, hp, q, ⟨hpq.symm, hq⟩, rfl⟩
    · rintro ⟨p', hp', q', ⟨hne, hq'⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨hp', hq', hne.symm⟩
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_map]; rfl
  · intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_map] at hw₁ hw₂
    obtain ⟨_, _, rfl⟩ := hw₁
    obtain ⟨_, _, hEq⟩ := hw₂
    exact hne (Prod.mk.inj hEq).1.symm

/-- Reformulation of `idealContactExcess` as a sum over `F.offDiag`. -/
theorem idealContactExcess_eq_sum_offDiag {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) :
    let _ : DecidableEq (Ideal A) := Classical.decEq _
    let F := (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset
    idealContactExcess I = ∑ w ∈ F.offDiag, (curveContact w.1 w.2 - 1) := by
  classical
  dsimp only [idealContactExcess]
  exact (sum_offDiag_eq_sum_erase _ (fun p q ↦ curveContact p q - 1)).symm

/-- Mapping an ideal along a ring isomorphism commutes with `Ideal.radical`. -/
theorem map_radical_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    Ideal.map e.toRingHom I.radical = (Ideal.map e.toRingHom I).radical := by
  ext y
  rw [Ideal.mem_radical_iff, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  constructor
  · rintro ⟨x, ⟨n, hxn⟩, rfl⟩
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.mem_map_of_mem e.toRingHom hxn
  · rintro ⟨n, hyn⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    refine ⟨x, ⟨n, ?_⟩, rfl⟩
    rw [← map_pow] at hyn
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hyn
    exact e.injective hax ▸ ha

private lemma isPrime_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {p : Ideal R} (hp : p.IsPrime) : (p.map e.toRingHom).IsPrime := by
  have hcomap : p.map e.toRingHom = p.comap e.symm.toRingHom := by
    ext y
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rw [hcomap]
  exact hp.comap e.symm.toRingHom

/-- Mapping an ideal along a ring isomorphism commutes with `Ideal.minimalPrimes`. -/
theorem minimalPrimes_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    (I.map e.toRingHom).minimalPrimes = (Ideal.map e.toRingHom) '' I.minimalPrimes := by
  have hcompL : ∀ J : Ideal R, (J.map e.toRingHom).map e.symm.toRingHom = J := fun J ↦ by
    rw [Ideal.map_map]; convert Ideal.map_id J; ext x; exact e.symm_apply_apply x
  have hcompR : ∀ K : Ideal S, (K.map e.symm.toRingHom).map e.toRingHom = K := fun K ↦ by
    rw [Ideal.map_map]; convert Ideal.map_id K; ext x; exact e.apply_symm_apply x
  ext q
  constructor
  · intro hq
    refine ⟨q.map e.symm.toRingHom, ⟨⟨isPrime_map_ringEquiv e.symm hq.1.1, ?_⟩, ?_⟩, hcompR q⟩
    · have h1 := Ideal.map_mono (f := e.symm.toRingHom) hq.1.2
      rwa [hcompL] at h1
    · intro p ⟨hp_prime, hIp⟩ hp_le
      have h1 : q ≤ p.map e.toRingHom :=
        hq.2 ⟨isPrime_map_ringEquiv e hp_prime, Ideal.map_mono hIp⟩
          ((Ideal.map_mono hp_le).trans (le_of_eq (hcompR q)))
      have h2 := Ideal.map_mono (f := e.symm.toRingHom) h1
      rwa [hcompL] at h2
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨isPrime_map_ringEquiv e hp.1.1, Ideal.map_mono hp.1.2⟩,
      fun q ⟨hq_prime, hIq⟩ hq_le ↦ ?_⟩
    have h1 : p ≤ q.map e.symm.toRingHom := by
      refine hp.2 ⟨isPrime_map_ringEquiv e.symm hq_prime, ?_⟩ ?_
      · have h := Ideal.map_mono (f := e.symm.toRingHom) hIq; rwa [hcompL] at h
      · have h := Ideal.map_mono (f := e.symm.toRingHom) hq_le; rwa [hcompL] at h
    have h2 := Ideal.map_mono (f := e.toRingHom) h1
    rwa [hcompR] at h2

/-- `IsLocalRNC` is preserved by ring isomorphisms of local rings. -/
theorem isLocalRNC_map_ringEquiv {A B : Type u} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (e : A ≃+* B) {I : Ideal A} (hI : IsLocalRNC I) :
    IsLocalRNC (I.map e.toRingHom) := by
  obtain ⟨r, t, ht, hli, hspan⟩ := hI
  have _ : IsLocalHom e.toRingHom :=
    ⟨fun a ha ↦ by simpa [e.symm_apply_apply] using ha.map e.symm.toRingHom⟩
  have hmap_max : (maximalIdeal B).map e.symm.toRingHom = maximalIdeal A := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [IsLocalRing.mem_maximalIdeal] at hw ⊢
      exact fun hu ↦ hw (by simpa using hu.map e.toRingHom)
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      rw [IsLocalRing.mem_maximalIdeal] at hx ⊢
      exact fun hu ↦ hx (by simpa using hu.map e.symm.toRingHom)
  have ht' : ∀ i, e (t i) ∈ maximalIdeal B := fun i ↦ by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (IsLocalRing.mem_maximalIdeal _).mp (ht i)
      (by simpa [e.symm_apply_apply] using hu.map e.symm.toRingHom)
  refine ⟨r, fun i ↦ e (t i), ht', ?_, ?_⟩
  · let eRes : ResidueField A ≃+* ResidueField B := IsLocalRing.ResidueField.mapEquiv e
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg i
    have hg' : ∑ j, eRes.symm (g j) • toCotangentSpace A ⟨t j, ht j⟩ = 0 := by
      choose a ha using fun j ↦ Ideal.Quotient.mk_surjective (g j)
      have hsum_sq : ∑ j, a j * e (t j) ∈ maximalIdeal B ^ 2 := by
        have hcot : (maximalIdeal B).toCotangent
            ⟨∑ j, a j * e (t j), Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (ht' j)⟩ =
            0 := by
          have hvec : (⟨∑ j, a j * e (t j),
              Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (ht' j)⟩ : maximalIdeal B) =
              ∑ j, a j • ⟨e (t j), ht' j⟩ := by ext; simp [smul_eq_mul]
          rw [hvec, map_sum]
          convert hg using 2 with j
          rw [map_smul, ← ha j]; rfl
        exact (Ideal.toCotangent_eq_zero _ _).mp hcot
      have hsum_sq₁ : ∑ j, e.symm (a j) * t j ∈ maximalIdeal A ^ 2 := by
        have hmem := Ideal.mem_map_of_mem e.symm.toRingHom hsum_sq
        rw [Ideal.map_pow, hmap_max] at hmem
        simpa [map_sum, map_mul] using hmem
      have hcot₁ : (maximalIdeal A).toCotangent
          ⟨∑ j, e.symm (a j) * t j, Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (ht j)⟩ =
          0 := (Ideal.toCotangent_eq_zero _ _).mpr hsum_sq₁
      have hvec₁ : (⟨∑ j, e.symm (a j) * t j,
          Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (ht j)⟩ : maximalIdeal A) =
          ∑ j, e.symm (a j) • ⟨t j, ht j⟩ := by ext; simp [smul_eq_mul]
      rw [hvec₁, map_sum] at hcot₁
      rw [← hcot₁]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      change eRes.symm (g j) • toCotangentSpace A ⟨t j, ht j⟩ =
        residue A (e.symm (a j)) • toCotangentSpace A ⟨t j, ht j⟩
      congr 1
      apply eRes.injective
      rw [RingEquiv.apply_symm_apply, ← ha j]
      have hres : eRes (residue A (e.symm (a j))) = residue B (a j) := by
        change IsLocalRing.ResidueField.map e.toRingHom (residue A (e.symm (a j))) = _
        rw [IsLocalRing.ResidueField.map_residue]
        exact congrArg (residue B) (e.apply_symm_apply (a j))
      exact hres.symm
    exact eRes.symm.injective ((hli _ hg' i).trans (map_zero eRes.symm).symm)
  · rw [hspan, Ideal.map_span, Set.image_singleton]
    change Ideal.span {e (∏ i, t i)} = Ideal.span {∏ i, e (t i)}
    rw [map_prod]

/-- `idealContactExcess` is invariant under ring isomorphisms. -/
theorem idealContactExcess_map_ringEquiv {A B : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [IsNoetherianRing B] (e : A ≃+* B) (I : Ideal A) :
    idealContactExcess (I.map e.toRingHom) = idealContactExcess I := by
  classical
  dsimp only [idealContactExcess]
  let FA := (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset
  let FB := ((I.map e.toRingHom).finite_minimalPrimes_of_isNoetherianRing B).toFinset
  have hinj : Function.Injective (Ideal.map e.toRingHom) := fun J₁ J₂ h ↦ by
    have h1 := congrArg (Ideal.map e.symm.toRingHom) h
    rw [Ideal.map_map, Ideal.map_map] at h1
    have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := by
      ext x; exact e.symm_apply_apply x
    rw [hid, Ideal.map_id, Ideal.map_id] at h1
    exact h1
  have hFB : FB = FA.image (Ideal.map e.toRingHom) := by
    ext q
    simp only [FB, FA, Set.Finite.mem_toFinset, Finset.mem_image]
    rw [minimalPrimes_map_ringEquiv e I]
    rfl
  change ∑ p ∈ FB, ∑ q ∈ FB.erase p, (curveContact p q - 1) =
    ∑ p ∈ FA, ∑ q ∈ FA.erase p, (curveContact p q - 1)
  rw [hFB, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have herase : (FA.image (Ideal.map e.toRingHom)).erase (p.map e.toRingHom) =
      (FA.erase p).image (Ideal.map e.toRingHom) := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, p', hp', rfl⟩
      exact ⟨p', ⟨fun h ↦ hne (congrArg _ h), hp'⟩, rfl⟩
    · rintro ⟨p', ⟨hne, hp'⟩, rfl⟩
      exact ⟨fun h ↦ hne (hinj h), p', hp', rfl⟩
  rw [herase, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [curveContact_map_ringEquiv e p q]

/-- In a regular local ring of dimension at most `1`, every nonzero radical ideal is locally RNC
and has zero contact excess. -/
theorem isLocalRNC_and_excess_zero_of_dim_le_one {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A ≤ 1) {I : Ideal A} (hrad : I.IsRadical) (hI0 : I ≠ ⊥) :
    IsLocalRNC I ∧ idealContactExcess I = 0 := by
  classical
  have _ : ValuationRing A := TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one hdim
  by_cases htop : I = ⊤
  · refine ⟨⟨0, Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, ?_⟩, ?_⟩
    · rw [htop, Fin.prod_univ_zero, Ideal.span_singleton_one]
    · dsimp only [idealContactExcess]
      have hmin : I.minimalPrimes = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        hp.1.1.ne_top (top_le_iff.mp (htop ▸ hp.1.2))
      have hF : (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset = ∅ := by
        ext q; simp [hmin]
      rw [hF]; simp
  · have hI_eq_max : I = maximalIdeal A := by
      have hle : I ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal htop
      have hprimes : ∀ p : Ideal A, p.IsPrime → I ≤ p → p = maximalIdeal A := fun p hp hIp ↦ by
        refine le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top) ?_
        by_contra hnot
        have hlt : p < maximalIdeal A :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) (fun h ↦ hnot (le_of_eq h.symm))
        have hp_ne_bot : p ≠ ⊥ := fun hbot ↦ hI0 (le_bot_iff.mp (hbot ▸ hIp))
        let ch : LTSeries (PrimeSpectrum A) :=
          { length := 2
            toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨p, hp⟩,
              ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩]
            step := fun i ↦ by
              fin_cases i
              · exact bot_lt_iff_ne_bot.mpr hp_ne_bot
              · exact hlt }
        have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim A := by
          rw [ringKrullDim, Order.krullDim_eq_iSup_length]
          exact WithBot.coe_le_coe.mpr
            (le_iSup (fun l : LTSeries (PrimeSpectrum A) ↦ (l.length : ℕ∞)) ch)
        exact absurd (h2.trans hdim) (by decide)
      rw [← hrad.radical, Ideal.radical_eq_sInf]
      refine le_antisymm (sInf_le ⟨hle, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩)
        (le_sInf fun p ⟨hIp, hp⟩ ↦ (hprimes p hp hIp) ▸ le_rfl)
    obtain ⟨ϖ, hϖ_eq⟩ := (IsPrincipalIdealRing.principal (maximalIdeal A)).principal
    rw [Ideal.submodule_span_eq] at hϖ_eq
    have hϖ_mem : ϖ ∈ maximalIdeal A := hϖ_eq ▸ Ideal.subset_span (Set.mem_singleton ϖ)
    have hϖ_sq : ϖ ∉ maximalIdeal A ^ 2 := by
      intro hsq
      rw [hϖ_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hsq
      obtain ⟨r, hr⟩ := hsq
      have hfac : (1 - r * ϖ) * ϖ = 0 := by
        calc (1 - r * ϖ) * ϖ = ϖ - r * ϖ ^ 2 := by ring
          _ = ϖ - ϖ := by rw [hr]
          _ = 0 := sub_self ϖ
      have hu : IsUnit (1 - r * ϖ) := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        intro hmem
        have h1 : (1 : A) ∈ maximalIdeal A := by
          have hsub := (maximalIdeal A).add_mem hmem ((maximalIdeal A).mul_mem_left r hϖ_mem)
          simpa only [sub_add_cancel] using hsub
        exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
          (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      have hϖ0 : ϖ = 0 := by
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact False.elim (hu.ne_zero h0)
        · exact h0
      apply hI0
      rw [hI_eq_max, hϖ_eq, hϖ0, Ideal.span_singleton_zero]
    have hmin_sing : I.minimalPrimes = {maximalIdeal A} := by
      ext q
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hq ↦ le_antisymm (IsLocalRing.le_maximalIdeal hq.1.1.ne_top)
        (hI_eq_max ▸ hq.1.2), ?_⟩
      rintro rfl
      exact ⟨⟨(IsLocalRing.maximalIdeal.isMaximal A).isPrime, hI_eq_max ▸ le_rfl⟩,
        fun p ⟨_, hp⟩ _ ↦ hI_eq_max ▸ hp⟩
    refine ⟨⟨1, fun _ ↦ ϖ, fun _ ↦ hϖ_mem, ?_, ?_⟩, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      rw [Fin.sum_univ_one] at hc
      have hne : toCotangentSpace A ⟨ϖ, hϖ_mem⟩ ≠ 0 := fun h0 ↦
        hϖ_sq ((Ideal.toCotangent_eq_zero _ _).mp h0)
      exact (smul_eq_zero.mp hc).resolve_right hne
    · rw [hI_eq_max, hϖ_eq, Fin.prod_univ_one]
    · dsimp only [idealContactExcess]
      have hF : (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset = {maximalIdeal A} := by
        ext q; simp [hmin_sing]
      rw [hF]; simp

/-- In a 2-dimensional regular local ring, for a radical ideal whose minimal primes are all
`RegularCurve`s, `idealContactExcess I = 0` iff all distinct minimal primes have contact `1`. -/
theorem idealContactExcess_eq_zero_iff {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 2) {I : Ideal A}
    (hreg : ∀ p ∈ I.minimalPrimes, RegularCurve p) :
    idealContactExcess I = 0 ↔
      ∀ p ∈ I.minimalPrimes, ∀ q ∈ I.minimalPrimes, p ≠ q → curveContact p q = 1 := by
  classical
  dsimp only [idealContactExcess]
  let F := (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h p hp q hq hpq
    have hpF : p ∈ F := (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mpr hp
    have hqF : q ∈ F.erase p :=
      Finset.mem_erase.mpr
        ⟨hpq.symm, (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mpr hq⟩
    have hsub : curveContact p q - 1 = 0 := Finset.sum_eq_zero_iff.mp (h p hpF) q hqF
    have hge : 1 ≤ curveContact p q := one_le_curveContact hdim (hreg p hp) (hreg q hq) hpq
    omega
  · intro h p hpF
    refine Finset.sum_eq_zero fun q hqF ↦ ?_
    have hp : p ∈ I.minimalPrimes :=
      (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp hpF
    have hq : q ∈ I.minimalPrimes :=
      (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp (Finset.mem_of_mem_erase hqF)
    have hpq : p ≠ q := (Finset.ne_of_mem_erase hqF).symm
    rw [h p hp q hq hpq, Nat.sub_self]

/-- Characterization of `IsLocalRNC` in dimension `2` via `minimalPrimes.ncard ≤ 2` and
`idealContactExcess = 0`. -/
theorem isLocalRNC_iff_minimalPrimes {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 2) {I : Ideal A} (hrad : I.IsRadical)
    (hreg : ∀ p ∈ I.minimalPrimes, RegularCurve p) :
    IsLocalRNC I ↔ I.minimalPrimes.ncard ≤ 2 ∧ idealContactExcess I = 0 := by
  constructor
  · rintro ⟨r, t, ht, hli, hsp⟩
    subst hsp
    obtain ⟨hcard, _, htrans⟩ := minimalPrimes_of_localRNC hdim ht hli
    exact ⟨hcard, (idealContactExcess_eq_zero_iff hdim hreg).mpr htrans⟩
  · rintro ⟨hcard, hzero⟩
    exact exists_localRNC_of_minimalPrimes hdim hrad hreg
      ((idealContactExcess_eq_zero_iff hdim hreg).mp hzero) hcard

/-- Purely combinatorial formula for `idealContactExcess` of an ideal `I_P` whose minimal primes
have the blowup form `insert E_P (f_P '' S_P)` with `curveContact E_P (f_P p) = 1` and
`curveContact (f_P p) (f_P q) = curveContact p q - 1`. -/
theorem idealContactExcess_blowup_formula {A B : Type u} [CommRing A]
    [CommRing B] [IsRegularLocalRing B] (hdimB : ringKrullDim B = 2)
    {I : Ideal A} {I_P E_P : Ideal B} (hradP : I_P.IsRadical)
    (hregP : ∀ q ∈ I_P.minimalPrimes, RegularCurve q)
    (S_P : Set I.minimalPrimes) (f_P : I.minimalPrimes → Ideal B)
    (B_P : Finset (Ideal A))
    (hB_mem : ∀ {p : Ideal A},
      p ∈ B_P ↔ ∃ hp : p ∈ I.minimalPrimes, (⟨p, hp⟩ : I.minimalPrimes) ∈ S_P)
    (hmin_eq : I_P.minimalPrimes = insert E_P (f_P '' S_P))
    (hE_not : E_P ∉ f_P '' S_P) (hinj : Set.InjOn f_P S_P)
    (hconE : ∀ p ∈ S_P, curveContact E_P (f_P p) = 1)
    (hcon_pair : ∀ p ∈ S_P, ∀ q ∈ S_P, p ≠ q →
      2 ≤ curveContact p.1 q.1 ∧ curveContact (f_P p) (f_P q) = curveContact p.1 q.1 - 1) :
    let _ : DecidableEq (Ideal A) := Classical.decEq _
    idealContactExcess I_P = ∑ w ∈ B_P.offDiag, (curveContact w.1 w.2 - 2) ∧
    (B_P.card ≤ 1 → IsLocalRNC I_P) ∧
    (∀ w ∈ B_P.offDiag, 2 ≤ curveContact w.1 w.2) := by
  classical
  intro _
  let FP := (I_P.finite_minimalPrimes_of_isNoetherianRing B).toFinset
  let f_val : Ideal A → Ideal B := fun p ↦
    if hp : p ∈ I.minimalPrimes then f_P ⟨p, hp⟩ else ⊤
  have hFP_eq : FP = insert E_P (B_P.image f_val) := by
    ext q
    simp only [FP, Set.Finite.mem_toFinset, hmin_eq, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨p, hpS, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨p.1, hB_mem.mpr ⟨p.2, hpS⟩, ?_⟩
        simp only [f_val, p.2, ↓reduceDIte]
    · rintro (rfl | ⟨p, hpB, rfl⟩)
      · exact Or.inl rfl
      · obtain ⟨hp, hpS⟩ := hB_mem.mp hpB
        refine Or.inr ⟨⟨p, hp⟩, hpS, ?_⟩
        simp only [f_val, hp, ↓reduceDIte]
  have hf_inj_B : Set.InjOn f_val (B_P : Set (Ideal A)) := by
    intro p hp q hq hEq
    obtain ⟨hpI, hpS⟩ := hB_mem.mp hp
    obtain ⟨hqI, hqS⟩ := hB_mem.mp hq
    simp only [f_val, hpI, hqI, ↓reduceDIte] at hEq
    exact congrArg Subtype.val (hinj hpS hqS hEq)
  have hE_not_img : E_P ∉ B_P.image f_val := by
    intro hmem
    obtain ⟨p, hpB, hpE⟩ := Finset.mem_image.mp hmem
    obtain ⟨hpI, hpS⟩ := hB_mem.mp hpB
    simp only [f_val, hpI, ↓reduceDIte] at hpE
    exact hE_not ⟨⟨p, hpI⟩, hpS, hpE⟩
  have hpair_ge2 : ∀ w ∈ B_P.offDiag, 2 ≤ curveContact w.1 w.2 := by
    intro w hw
    rw [Finset.mem_offDiag] at hw
    obtain ⟨hpI, hpS⟩ := hB_mem.mp hw.1
    obtain ⟨hqI, hqS⟩ := hB_mem.mp hw.2.1
    exact (hcon_pair ⟨w.1, hpI⟩ hpS ⟨w.2, hqI⟩ hqS (fun h ↦ hw.2.2 (congrArg Subtype.val h))).1
  have hexcess_eq : idealContactExcess I_P = ∑ w ∈ B_P.offDiag, (curveContact w.1 w.2 - 2) := by
    dsimp only [idealContactExcess]
    change ∑ p ∈ FP, ∑ q ∈ FP.erase p, (curveContact p q - 1) = _
    rw [hFP_eq, Finset.sum_insert hE_not_img]
    have hE_zero :
        ∑ q ∈ (insert E_P (B_P.image f_val)).erase E_P, (curveContact E_P q - 1) = 0 := by
      rw [Finset.erase_insert hE_not_img]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      obtain ⟨p, hpB, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hpI, hpS⟩ := hB_mem.mp hpB
      simp only [f_val, hpI, ↓reduceDIte, hconE ⟨p, hpI⟩ hpS, Nat.sub_self]
    rw [hE_zero, zero_add, Finset.sum_image (fun a ha b hb h ↦ hf_inj_B ha hb h)]
    rw [sum_offDiag_eq_sum_erase B_P (fun p q ↦ curveContact p q - 2)]
    refine Finset.sum_congr rfl fun p hpB ↦ ?_
    have hneE : f_val p ≠ E_P := fun h ↦ hE_not_img (h ▸ Finset.mem_image_of_mem f_val hpB)
    rw [Finset.erase_insert_of_ne hneE.symm,
      Finset.sum_insert (fun h ↦ hE_not_img (Finset.mem_of_mem_erase h))]
    obtain ⟨hpI, hpS⟩ := hB_mem.mp hpB
    have hE_term : curveContact (f_val p) E_P - 1 = 0 := by
      simp only [f_val, hpI, ↓reduceDIte]
      rw [curveContact_comm, hconE ⟨p, hpI⟩ hpS]
    rw [hE_term, zero_add]
    have herase : (B_P.image f_val).erase (f_val p) = (B_P.erase p).image f_val := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, p', hp', rfl⟩
        exact ⟨p', ⟨fun h ↦ hne (congrArg f_val h), hp'⟩, rfl⟩
      · rintro ⟨p', ⟨hne, hp'⟩, rfl⟩
        exact ⟨fun h ↦ hne (hf_inj_B hp' hpB h), p', hp', rfl⟩
    rw [herase, Finset.sum_image (fun a ha b hb h ↦ hf_inj_B (Finset.mem_of_mem_erase ha)
      (Finset.mem_of_mem_erase hb) h)]
    refine Finset.sum_congr rfl fun q hqB ↦ ?_
    obtain ⟨hqI, hqS⟩ := hB_mem.mp (Finset.mem_of_mem_erase hqB)
    have hpq : p ≠ q := (Finset.ne_of_mem_erase hqB).symm
    simp only [f_val, hpI, hqI, ↓reduceDIte]
    have hsub := (hcon_pair ⟨p, hpI⟩ hpS ⟨q, hqI⟩ hqS (fun h ↦ hpq (congrArg Subtype.val h))).2
    rw [hsub]
    change curveContact p q - 1 - 1 = curveContact p q - 2
    omega
  refine ⟨hexcess_eq, fun hcard ↦ ?_, hpair_ge2⟩
  rw [isLocalRNC_iff_minimalPrimes hdimB hradP hregP]
  refine ⟨?_, ?_⟩
  · have hncard : I_P.minimalPrimes.ncard = FP.card :=
      Set.ncard_eq_toFinset_card _ (I_P.finite_minimalPrimes_of_isNoetherianRing B)
    rw [hncard, hFP_eq, Finset.card_insert_of_notMem hE_not_img]
    have himg : (B_P.image f_val).card ≤ B_P.card := Finset.card_image_le
    omega
  · rw [hexcess_eq]
    have hoff_empty : B_P.offDiag = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [Finset.mem_offDiag] at hw
      exact hw.2.2 (Finset.card_le_one.mp hcard w.1 hw.1 w.2 hw.2.1)
    rw [hoff_empty, Finset.sum_empty]

end LocalRNCExcess

end AlgebraicGeometry
