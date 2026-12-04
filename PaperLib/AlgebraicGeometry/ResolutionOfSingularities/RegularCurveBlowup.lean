module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularCurveContact
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.WeakTransformColength

import TauCeti.RingTheory.Intersection

/-!
# Strict Transform of Regular Curves on Affine Charts of a Surface Point Blowup

For a 2-dimensional regular local ring `(A, 𝔪)` with regular system of parameters
`hxy : Ideal.span {x, y} = 𝔪`, this module analyzes the strict transforms of regular curve germs
`p = Ideal.span {t}` (`t ∈ 𝔪 \ 𝔪²`) on the affine blowup charts `B_x = A[𝔪/x]` and `B_y = A[𝔪/y]`:

1. `strictParam hxy ht`: the element `t_x ∈ B_x` satisfying `x * t_x = t`.
2. `exists_quotientStrictParamEquiv`, `strictParam_isMaximal_and_unique`, and
   `strictParam_local_spec`: whenever `t_x` meets the exceptional divisor `V(x)`, it vanishes at a
   unique maximal ideal `P_t = (x, t_x)` of `B_x`, giving an isomorphism
   `A ⧸ (t) ≃+* (B_x)_{P_t} ⧸ (t_x)` and transverse intersection `curveContact (x) (t_x) = 1`.
3. `curveContact_strictParam_eq_sub_one`: if two distinct regular curves `t₁, t₂` both vanish at a
   prime `P` of `B_x` containing `x`, then `2 ≤ curveContact (t₁) (t₂)` and their strict transforms
   at `P` have exact contact `curveContact (t₁) (t₂) - 1`.
4. `strictParam_chart_trichotomy` & `minimalPrimes_blowup_chart`: complete minimal-prime
   classification of the reduced total transform on `B_x` (and symmetrically at `infinityIdeal hxy`
   on `B_y`).
-/

public section

universe u

open IsLocalRing TauCeti TauCeti.Localization

namespace AlgebraicGeometry

section AbstractHelpers

/-- Extension of contraction of any ideal in `Localization.AtPrime P` equals the ideal. -/
private lemma map_comap_atPrime_eq {R : Type u} [CommRing R] (P : Ideal R) [P.IsPrime]
    (J : Ideal (Localization.AtPrime P)) :
    (J.comap (algebraMap R (Localization.AtPrime P))).map
      (algebraMap R (Localization.AtPrime P)) = J := by
  refine le_antisymm Ideal.map_comap_le fun z hz ↦ ?_
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
  have hr : algebraMap R (Localization.AtPrime P) r ∈ J := by
    rw [← IsLocalization.mk'_spec (Localization.AtPrime P) r s]
    exact J.mul_mem_right _ hz
  have hmem : algebraMap R (Localization.AtPrime P) r ∈
      (J.comap (algebraMap R (Localization.AtPrime P))).map
        (algebraMap R (Localization.AtPrime P)) := Ideal.mem_map_of_mem _ hr
  have hs_unit : IsUnit (algebraMap R (Localization.AtPrime P) s.1) :=
    IsLocalization.map_units (Localization.AtPrime P) s
  obtain ⟨u, hu⟩ := hs_unit.exists_left_inv
  have hmk : IsLocalization.mk' (Localization.AtPrime P) r s =
      u * algebraMap R (Localization.AtPrime P) r := by
    rw [← IsLocalization.mk'_spec (Localization.AtPrime P) r s, mul_comm u, mul_assoc,
      mul_comm _ u, hu, mul_one]
  rw [hmk]
  exact Ideal.mul_mem_left _ u hmem

/-- `ringKrullDim (Localization.AtPrime P) ≤ ringKrullDim R` for any prime `P`. -/
private lemma ringKrullDim_atPrime_le {R : Type u} [CommRing R] (P : Ideal R) [P.IsPrime] :
    ringKrullDim (Localization.AtPrime P) ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono
    (PrimeSpectrum.comap (algebraMap R (Localization.AtPrime P))) (fun p₁ p₂ hlt ↦ ?_)
  have hle : p₁.asIdeal.comap (algebraMap R _) ≤ p₂.asIdeal.comap (algebraMap R _) :=
    Ideal.comap_mono hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ hlt.ne (PrimeSpectrum.ext ?_)
  have heq' : p₁.asIdeal.comap (algebraMap R (Localization.AtPrime P)) =
      p₂.asIdeal.comap (algebraMap R (Localization.AtPrime P)) :=
    congrArg PrimeSpectrum.asIdeal heq
  rw [← map_comap_atPrime_eq P p₁.asIdeal, ← map_comap_atPrime_eq P p₂.asIdeal, heq']

/-- Contraction of the extension of a prime ideal `I ≤ P` in `Localization.AtPrime P` equals `I`. -/
private lemma comap_map_atPrime_eq {R : Type u} [CommRing R] {P I : Ideal R} [P.IsPrime]
    (hI : I.IsPrime) (hIP : I ≤ P) :
    (I.map (algebraMap R (Localization.AtPrime P))).comap
      (algebraMap R (Localization.AtPrime P)) = I := by
  refine le_antisymm (fun a ha ↦ ?_) Ideal.le_comap_map
  obtain ⟨⟨⟨i, hi⟩, ⟨r, hr⟩⟩, hEq⟩ :=
    (IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)).mp ha
  have hmul : algebraMap R (Localization.AtPrime P) (r * a) =
      algebraMap R (Localization.AtPrime P) i := by
    rw [map_mul, mul_comm]; exact hEq
  obtain ⟨⟨c, hc⟩, hcEq⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) hmul
  have hmem : c * (r * a) ∈ I := hcEq.symm ▸ I.mul_mem_left c hi
  have hra : r * a ∈ I := (hI.mem_or_mem hmem).resolve_left fun hcI ↦ hc (hIP hcI)
  exact (hI.mem_or_mem hra).resolve_left fun hrI ↦ hr (hIP hrI)

/-- In `Localization.AtPrime P`, the extension of a strictly smaller prime `I < P` is strictly
smaller than `maximalIdeal (Localization.AtPrime P)`. -/
private lemma map_lt_maximalIdeal_atPrime {R : Type u} [CommRing R] {P I : Ideal R}
    [hP : P.IsPrime] (hI : I.IsPrime) (hIP : I ≤ P) (hne : I ≠ P) :
    I.map (algebraMap R (Localization.AtPrime P)) < maximalIdeal (Localization.AtPrime P) := by
  have hmax : maximalIdeal (Localization.AtPrime P) =
      P.map (algebraMap R (Localization.AtPrime P)) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)).symm
  refine lt_of_le_of_ne (hmax ▸ Ideal.map_mono hIP) fun heq ↦ hne ?_
  have h1 := comap_map_atPrime_eq (P := P) hI hIP
  have h2 := comap_map_atPrime_eq (P := P) hP le_rfl
  calc I = (I.map (algebraMap R (Localization.AtPrime P))).comap
              (algebraMap R (Localization.AtPrime P)) := h1.symm
    _ = (maximalIdeal (Localization.AtPrime P)).comap
          (algebraMap R (Localization.AtPrime P)) := by rw [heq]
    _ = (P.map (algebraMap R (Localization.AtPrime P))).comap
          (algebraMap R (Localization.AtPrime P)) := by rw [hmax]
    _ = P := h2

/-- If every element outside `P` is already a unit in `R ⧸ I` (for prime `I ≤ P`), then the
canonical map `R ⧸ I → (Localization.AtPrime P) ⧸ I.map` is a ring isomorphism. -/
private lemma exists_quotient_atPrime_equiv {R : Type u} [CommRing R] {P I : Ideal R}
    [hP : P.IsPrime] (hI : I.IsPrime) (hIP : I ≤ P)
    (hunit : ∀ w ∈ P.primeCompl, IsUnit (Ideal.Quotient.mk I w)) :
    let Rp := Localization.AtPrime P
    ∃ e : (R ⧸ I) ≃+* (Rp ⧸ I.map (algebraMap R Rp)),
      ∀ z : R, e (Ideal.Quotient.mk I z) =
        Ideal.Quotient.mk (I.map (algebraMap R Rp)) (algebraMap R Rp z) := by
  intro Rp
  let qMap : (R ⧸ I) →+* (Rp ⧸ I.map (algebraMap R Rp)) :=
    Ideal.Quotient.lift I
      ((Ideal.Quotient.mk (I.map (algebraMap R Rp))).comp (algebraMap R Rp))
      fun z hz ↦ by
        change Ideal.Quotient.mk _ (algebraMap R Rp z) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hz)
  have hbij : Function.Bijective qMap := by
    constructor
    · intro u₁ u₂ heq
      obtain ⟨z₁, rfl⟩ := Ideal.Quotient.mk_surjective u₁
      obtain ⟨z₂, rfl⟩ := Ideal.Quotient.mk_surjective u₂
      have hdiff : algebraMap R Rp (z₁ - z₂) ∈ I.map (algebraMap R Rp) := by
        rw [map_sub]; exact Ideal.Quotient.eq.mp heq
      have hmem : z₁ - z₂ ∈ I := (comap_map_atPrime_eq hI hIP) ▸ hdiff
      exact Ideal.Quotient.eq.mpr hmem
    · intro v
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective v
      obtain ⟨w, s₀, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
      obtain ⟨u_inv, hu_inv⟩ := (hunit s₀.1 s₀.2).exists_left_inv
      refine ⟨u_inv * Ideal.Quotient.mk I w, ?_⟩
      have hmul_s : qMap (u_inv * Ideal.Quotient.mk I w) *
          Ideal.Quotient.mk (I.map (algebraMap R Rp)) (algebraMap R Rp s₀.1) =
          Ideal.Quotient.mk (I.map (algebraMap R Rp)) (algebraMap R Rp w) := by
        have hqs : qMap (Ideal.Quotient.mk I s₀.1) =
            Ideal.Quotient.mk (I.map (algebraMap R Rp)) (algebraMap R Rp s₀.1) := rfl
        rw [← hqs, ← map_mul, mul_right_comm, hu_inv, one_mul]; rfl
      have hmk_spec : IsLocalization.mk' Rp w s₀ * algebraMap R Rp s₀.1 = algebraMap R Rp w :=
        IsLocalization.mk'_spec Rp w s₀
      have hunit_s : IsUnit (Ideal.Quotient.mk (I.map (algebraMap R Rp))
          (algebraMap R Rp s₀.1)) := (IsLocalization.map_units Rp s₀).map _
      exact hunit_s.mul_right_cancel (by rw [hmul_s, ← map_mul, hmk_spec])
  exact ⟨RingEquiv.ofBijective qMap hbij, fun _ ↦ rfl⟩

/-- Composing a quotient ring isomorphism `A ⧸ (t) ≃+* R ⧸ (tx)` with localization at a prime
`P ≥ (tx)` where all elements outside `P` are units modulo `(tx)`. -/
private lemma exists_quotient_atPrime_comp_equiv {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] {P : Ideal R} [P.IsPrime] {t : A} {tx : R}
    (e0 : (A ⧸ Ideal.span {t}) ≃+* (R ⧸ Ideal.span {tx}))
    (he0 : ∀ c : A, e0 (Ideal.Quotient.mk (Ideal.span {t}) c) =
      Ideal.Quotient.mk (Ideal.span {tx}) (algebraMap A R c))
    (htx : (Ideal.span {tx}).IsPrime) (htxP : Ideal.span {tx} ≤ P)
    (hunit : ∀ w ∈ P.primeCompl, IsUnit (Ideal.Quotient.mk (Ideal.span {tx}) w)) :
    ∃ e : (A ⧸ Ideal.span {t}) ≃+*
        (Localization.AtPrime P ⧸ Ideal.span {algebraMap R (Localization.AtPrime P) tx}),
      ∀ c : A, e (Ideal.Quotient.mk (Ideal.span {t}) c) =
        Ideal.Quotient.mk (Ideal.span {algebraMap R (Localization.AtPrime P) tx})
          (algebraMap A (Localization.AtPrime P) c) := by
  have hm : (Ideal.span {tx}).map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) tx} := by
    rw [Ideal.map_span, Set.image_singleton]
  obtain ⟨qEquiv, hqEquiv⟩ := exists_quotient_atPrime_equiv htx htxP hunit
  refine ⟨(e0.trans qEquiv).trans (Ideal.quotEquivOfEq hm), fun c ↦ ?_⟩
  simp only [RingEquiv.trans_apply, he0 c, hqEquiv (algebraMap A R c), Ideal.quotEquivOfEq_mk,
    ← IsScalarTower.algebraMap_apply A R (Localization.AtPrime P) c]

/-- In a domain `R`, if `I` is a nonzero prime strictly contained in `P` and `ringKrullDim R ≤ 2`,
then `ringKrullDim (Localization.AtPrime P) = 2`. -/
private lemma ringKrullDim_atPrime_eq_two_of_prime {R : Type u} [CommRing R] [IsDomain R]
    (hdimR : ringKrullDim R ≤ 2) {P I : Ideal R} [hP : P.IsPrime]
    (hI : I.IsPrime) (hI0 : I ≠ ⊥) (hIP : I ≤ P) (hne : I ≠ P) :
    ringKrullDim (Localization.AtPrime P) = 2 := by
  have hdisj : Disjoint (P.primeCompl : Set R) (I : Set R) :=
    Set.disjoint_left.mpr fun z hz hzI ↦ hz (hIP hzI)
  have hI_prime : (I.map (algebraMap R (Localization.AtPrime P))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl _ I hI hdisj
  have hI_ne_bot : I.map (algebraMap R (Localization.AtPrime P)) ≠ ⊥ := by
    intro hbot
    have hcomap := comap_map_atPrime_eq (P := P) hI hIP
    rw [hbot] at hcomap
    apply hI0
    rw [← hcomap, eq_bot_iff]
    intro a ha
    have h0 : algebraMap R (Localization.AtPrime P) a = 0 := Ideal.mem_bot.mp ha
    have hle : P.primeCompl ≤ nonZeroDivisors R := fun _ hr ↦
      mem_nonZeroDivisors_of_ne_zero fun hz ↦ hr (hz ▸ P.zero_mem)
    exact Ideal.mem_bot.mpr (IsLocalization.injective _ hle (h0.trans (map_zero _).symm))
  have hlt_max := map_lt_maximalIdeal_atPrime (P := P) hI hIP hne
  let ch : LTSeries (PrimeSpectrum (Localization.AtPrime P)) :=
    { length := 2
      toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨I.map (algebraMap R _), hI_prime⟩,
        ⟨maximalIdeal (Localization.AtPrime P),
          (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩]
      step := fun i ↦ by
        fin_cases i
        · exact bot_lt_iff_ne_bot.mpr hI_ne_bot
        · exact hlt_max }
  have hge : (2 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P) := by
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr
      (le_iSup (fun l : LTSeries (PrimeSpectrum (Localization.AtPrime P)) ↦ (l.length : ℕ∞)) ch)
  exact le_antisymm ((ringKrullDim_atPrime_le P).trans hdimR) hge

/-- If a prime ideal `q` contains a finite product of ideals, it contains one factor. -/
private lemma exists_mem_le_of_finset_prod_le {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Ideal R) {q : Ideal R} (hq : q.IsPrime)
    (hle : ∏ i ∈ s, f i ≤ q) : ∃ i ∈ s, f i ≤ q := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top] at hle
    exact False.elim (hq.ne_top (top_le_iff.mp hle))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hle
    rcases hq.mul_le.mp hle with hfa | hprod
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih hprod
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

/-- Minimal primes of a finite intersection of pairwise-incomparable primes in a ring. -/
private lemma minimalPrimes_finset_inf_primes {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Ideal R) (hf : ∀ i ∈ s, (f i).IsPrime)
    (hincomp : ∀ i ∈ s, ∀ j ∈ s, f i ≤ f j → f i = f j) :
    (s.inf f).minimalPrimes = f '' (s : Set ι) := by
  ext q
  constructor
  · intro hq
    have hprod_le : ∏ i ∈ s, f i ≤ s.inf f := Ideal.prod_le_inf
    obtain ⟨i, hi, hfi_q⟩ := exists_mem_le_of_finset_prod_le s f hq.1.1 (hprod_le.trans hq.1.2)
    have hq_le : q ≤ f i := hq.2 ⟨hf i hi, Finset.inf_le hi⟩ hfi_q
    exact ⟨i, hi, le_antisymm hfi_q hq_le⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨hf i hi, Finset.inf_le hi⟩, fun q ⟨hq_prime, hq_inf⟩ hq_le ↦ ?_⟩
    obtain ⟨j, hj, hfj_q⟩ :=
      exists_mem_le_of_finset_prod_le s f hq_prime (Ideal.prod_le_inf.trans hq_inf)
    have heq : f j = f i := hincomp j hj i hi (hfj_q.trans hq_le)
    exact heq ▸ hfj_q

/-- `Module.length` of `(R ⧸ I) ⧸ (J.map (mk I))` equals `Module.length R (R ⧸ (I ⊔ J))`. -/
private lemma length_quotient_sup_eq_quotient {R : Type*} [CommRing R] (I J : Ideal R) :
    Module.length R (R ⧸ (I ⊔ J)) =
      Module.length (R ⧸ I) ((R ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) := by
  let _ : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  have hmap : Submodule.map (Submodule.mkQ I) (I ⊔ J) =
      (J.map (Ideal.Quotient.mk I)).restrictScalars R := by
    rw [Submodule.map_sup]
    have hbot : Submodule.map (Submodule.mkQ I) I = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨a, ha, rfl⟩
      exact (Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero I).mpr ha)
    rw [hbot, bot_sup_eq]
    ext x
    simp only [Submodule.mem_map, Submodule.mkQ_apply, Submodule.restrictScalars_mem,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    rfl
  let eM : (R ⧸ (I ⊔ J)) ≃ₗ[R] ((R ⧸ I) ⧸ (J.map (Ideal.Quotient.mk I)).restrictScalars R) :=
    (Submodule.quotientQuotientEquivQuotient I (I ⊔ J) le_sup_left).symm.trans
      (Submodule.quotEquivOfEq _ _ hmap)
  rw [eM.length_eq]
  let g : ((R ⧸ I) ⧸ (J.map (Ideal.Quotient.mk I)).restrictScalars R) →ₛₗ[Ideal.Quotient.mk I]
      ((R ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        induction x using Submodule.Quotient.induction_on
        rfl }
  exact LinearMap.length_eq_of_bijective g Function.bijective_id

/-- Abstract length transfer along a quotient ring isomorphism `(R₁ ⧸ (a)) ≃+* (R₂ ⧸ (b))`. -/
private lemma length_quotient_sup_eq_of_quotientEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    {a : R₁} {b : R₂} (e : (R₁ ⧸ Ideal.span {a}) ≃+* (R₂ ⧸ Ideal.span {b}))
    {c : R₁} {d : R₂}
    (hcd : e (Ideal.Quotient.mk (Ideal.span {a}) c) = Ideal.Quotient.mk (Ideal.span {b}) d) :
    Module.length R₁ (R₁ ⧸ (Ideal.span {a} ⊔ Ideal.span {c})) =
      Module.length R₂ (R₂ ⧸ Ideal.span {b, d}) := by
  have hsup : Ideal.span {b, d} = Ideal.span {b} ⊔ Ideal.span {d} := by rw [Ideal.span_insert]
  have hmap : ((Ideal.span {c}).map (Ideal.Quotient.mk (Ideal.span {a}))).map e.toRingHom =
      (Ideal.span {d}).map (Ideal.Quotient.mk (Ideal.span {b})) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton]
    change Ideal.span {e (Ideal.Quotient.mk (Ideal.span {a}) c)} = _
    rw [hcd]
  rw [hsup, length_quotient_sup_eq_quotient, length_quotient_sup_eq_quotient,
    length_quotient_map_ringEquiv e, hmap]

/-- Abstract contact-drop step between two 2-dimensional regular local rings `A` and `B`. -/
private lemma curveContact_drop_abstract {A B : Type u} [CommRing A] [IsRegularLocalRing A]
    [CommRing B] [IsRegularLocalRing B]
    (hdimA : ringKrullDim A = 2) (hdimB : ringKrullDim B = 2)
    (φ : A →+* B) {x t₁ t₂ : A} {tx₁ tx₂ : B}
    (ht₁ : RegularCurve (Ideal.span {t₁})) (ht₂ : RegularCurve (Ideal.span {t₂}))
    (hne : Ideal.span {t₁} ≠ Ideal.span {t₂})
    (hreg_x : RegularCurve (Ideal.span {φ x}))
    (hreg₁ : RegularCurve (Ideal.span {tx₁})) (hreg₂ : RegularCurve (Ideal.span {tx₂}))
    (hne_x1 : Ideal.span {φ x} ≠ Ideal.span {tx₁})
    (hcon_x1 : curveContact (Ideal.span {φ x}) (Ideal.span {tx₁}) = 1)
    (hfac₂ : φ t₂ = φ x * tx₂)
    (e₁ : (A ⧸ Ideal.span {t₁}) ≃+* (B ⧸ Ideal.span {tx₁}))
    (he₁ : ∀ c, e₁ (Ideal.Quotient.mk (Ideal.span {t₁}) c) =
      Ideal.Quotient.mk (Ideal.span {tx₁}) (φ c)) :
    2 ≤ curveContact (Ideal.span {t₁}) (Ideal.span {t₂}) ∧
    Ideal.span {tx₁} ≠ Ideal.span {tx₂} ∧
    curveContact (Ideal.span {tx₁}) (Ideal.span {tx₂}) =
      curveContact (Ideal.span {t₁}) (Ideal.span {t₂}) - 1 := by
  have hne_strict : Ideal.span {tx₁} ≠ Ideal.span {tx₂} := by
    intro heq
    have hmem2 : tx₂ ∈ Ideal.span {tx₁} := heq ▸ Ideal.subset_span (Set.mem_singleton tx₂)
    have h0 : e₁ (Ideal.Quotient.mk (Ideal.span {t₁}) t₂) = 0 := by
      rw [he₁ t₂, hfac₂, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ hmem2
    have ht₂_in_t₁ : t₂ ∈ Ideal.span {t₁} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (e₁.injective (h0.trans (map_zero e₁).symm))
    exact hne.symm (RegularCurve.eq_of_le hdimA ht₂ ht₁
      ((Ideal.span_singleton_le_iff_mem _).mpr ht₂_in_t₁))
  have hlen_eq : Module.length A (A ⧸ (Ideal.span {t₁} ⊔ Ideal.span {t₂})) =
      Module.length B (B ⧸ Ideal.span {tx₁, φ t₂}) :=
    length_quotient_sup_eq_of_quotientEquiv e₁ (he₁ t₂)
  have htx₂_not_in : tx₂ ∉ Ideal.span {tx₁} := fun hmem ↦
    hne_strict.symm (RegularCurve.eq_of_le hdimB hreg₂ hreg₁
      ((Ideal.span_singleton_le_iff_mem _).mpr hmem))
  have hadd := TauCeti.length_quotient_span_pair_mul_eq_add hreg₁.isPrime htx₂_not_in (g := φ x)
  rw [← hfac₂, ← hlen_eq] at hadd
  have hcast_old := curveContact_cast_eq hdimA ht₁ ht₂ hne
  have hcast_new := curveContact_cast_eq hdimB hreg₁ hreg₂ hne_strict
  have hcast_x := curveContact_cast_eq hdimB hreg₁ hreg_x hne_x1.symm
  have hsup1x : Ideal.span {tx₁, φ x} = Ideal.span {tx₁} ⊔ Ideal.span {φ x} := by
    rw [Ideal.span_insert]
  have hsup12 : Ideal.span {tx₁, tx₂} = Ideal.span {tx₁} ⊔ Ideal.span {tx₂} := by
    rw [Ideal.span_insert]
  rw [← hcast_old, hsup1x, hsup12, ← hcast_x, ← hcast_new,
    curveContact_comm (Ideal.span {tx₁}) (Ideal.span {φ x}), hcon_x1] at hadd
  have hnat : curveContact (Ideal.span {t₁}) (Ideal.span {t₂}) =
      1 + curveContact (Ideal.span {tx₁}) (Ideal.span {tx₂}) := by exact_mod_cast hadd
  have hpos_new : 1 ≤ curveContact (Ideal.span {tx₁}) (Ideal.span {tx₂}) :=
    one_le_curveContact hdimB hreg₁ hreg₂ hne_strict
  exact ⟨by omega, hne_strict, by omega⟩

/-- Abstract helper: if `(u) ⊔ (v) = maximalIdeal B` in a 2-dimensional regular local ring `B`,
then `(u)` and `(v)` are distinct regular curves with `curveContact (u) (v) = 1`. -/
private lemma regularCurve_pair_of_span_eq_maximalIdeal {B : Type u} [CommRing B]
    [IsRegularLocalRing B] (hdimB : ringKrullDim B = 2) {u v : B}
    (hsup : Ideal.span {u} ⊔ Ideal.span {v} = maximalIdeal B) :
    RegularCurve (Ideal.span {u}) ∧ RegularCurve (Ideal.span {v}) ∧
    Ideal.span {u} ≠ Ideal.span {v} ∧
    curveContact (Ideal.span {u}) (Ideal.span {v}) = 1 := by
  have hprinB : ¬ (maximalIdeal B).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdimB ▸ by decide)
  have hpair : Ideal.span {u, v} = maximalIdeal B := by rw [Ideal.span_insert, hsup]
  have hpair' : Ideal.span {v, u} = maximalIdeal B := by rw [Set.pair_comm]; exact hpair
  have hreg_u : RegularCurve (Ideal.span {u}) :=
    (regularCurve_iff _).mpr ⟨u, hpair ▸ Ideal.subset_span (by simp),
      TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprinB hpair, rfl⟩
  have hreg_v : RegularCurve (Ideal.span {v}) :=
    (regularCurve_iff _).mpr ⟨v, hpair' ▸ Ideal.subset_span (by simp),
      TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprinB hpair', rfl⟩
  have hne : Ideal.span {u} ≠ Ideal.span {v} := by
    intro heq
    rw [heq, sup_idem] at hsup
    exact hreg_v.ne_maximalIdeal hdimB hsup
  exact ⟨hreg_u, hreg_v, hne, (curveContact_eq_one_iff hdimB hreg_u hreg_v hne).mpr hsup⟩

/-- Abstract helper: in a 2-dimensional regular local ring `B`, a prime ideal `E < maximalIdeal B`
that is locally RNC (`E = Ideal.span {∏ i : Fin r, u i}`) is a `RegularCurve`. -/
private lemma regularCurve_of_prime_eq_localRNC {B : Type u} [CommRing B] [IsRegularLocalRing B]
    (hdimB : ringKrullDim B = 2) {E : Ideal B} (hE_prime : E.IsPrime)
    (hE_lt : E < maximalIdeal B)
    (hRNC : ∃ (r : ℕ) (u : Fin r → B) (hu : ∀ i, u i ∈ maximalIdeal B),
      LinearIndependent (ResidueField B) (fun i ↦ toCotangentSpace B ⟨u i, hu i⟩) ∧
      E = Ideal.span {∏ i, u i}) :
    RegularCurve E := by
  obtain ⟨r, u, hu, hli, hsp⟩ := hRNC
  have hr : r ≤ 2 := card_le_two_of_linearIndependent_cotangentSpace (le_of_eq hdimB) hu hli
  have hu2 : ∀ i, u i ∉ maximalIdeal B ^ 2 := fun i hsq ↦
    hli.ne_zero i ((Ideal.toCotangent_eq_zero _ _).mpr hsq)
  match r with
  | 0 =>
    rw [Fin.prod_univ_zero, Ideal.span_singleton_one] at hsp
    exact False.elim (hE_prime.ne_top hsp)
  | 1 =>
    rw [Fin.prod_univ_one] at hsp
    exact (regularCurve_iff _).mpr ⟨u 0, hu 0, hu2 0, hsp⟩
  | 2 =>
    rw [Fin.prod_univ_two] at hsp
    have hreg0 : RegularCurve (Ideal.span {u 0}) :=
      (regularCurve_iff _).mpr ⟨u 0, hu 0, hu2 0, rfl⟩
    have hreg1 : RegularCurve (Ideal.span {u 1}) :=
      (regularCurve_iff _).mpr ⟨u 1, hu 1, hu2 1, rfl⟩
    have hprod_mem : u 0 * u 1 ∈ E := hsp ▸ Ideal.subset_span (Set.mem_singleton _)
    have hstep : ∀ {q : Ideal B}, RegularCurve q → q ≤ E → q = E := fun {q} hq hle ↦ by
      by_contra hne
      let ch : LTSeries (PrimeSpectrum B) :=
        { length := 3
          toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨q, hq.isPrime⟩, ⟨E, hE_prime⟩,
            ⟨maximalIdeal B, (IsLocalRing.maximalIdeal.isMaximal B).isPrime⟩]
          step := fun i ↦ by
            fin_cases i
            · exact bot_lt_iff_ne_bot.mpr hq.ne_bot
            · exact lt_of_le_of_ne hle hne
            · exact hE_lt }
      have h3 : (3 : WithBot ℕ∞) ≤ ringKrullDim B := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr
          (le_iSup (fun l : LTSeries (PrimeSpectrum B) ↦ (l.length : ℕ∞)) ch)
      rw [hdimB] at h3; exact absurd h3 (by decide)
    rcases hE_prime.mem_or_mem hprod_mem with h0 | h1
    · exact (hstep hreg0 ((Ideal.span_singleton_le_iff_mem _).mpr h0)) ▸ hreg0
    · exact (hstep hreg1 ((Ideal.span_singleton_le_iff_mem _).mpr h1)) ▸ hreg1
  | _ + 3 => omega

/-- Abstract helper: minimal primes of `(Ideal.span {xB ^ k * (∏ i ∈ s, g i) * u}).radical`
for `k ≥ 1`, unit `u`, and pairwise incomparable principal prime ideals `(xB)` and `(g i)`. -/
private lemma minimalPrimes_radical_pow_mul_prod_unit {B : Type u} [CommRing B]
    {ι : Type*} (s : Finset ι) (S : Set ι) (hS : (s : Set ι) = S)
    (I_P : Ideal B) (xB : B) (g : ι → B) (u : B) (hu : IsUnit u)
    {k : ℕ} (hk : 0 < k)
    (hI_eq : I_P = (Ideal.span {xB ^ k * (∏ i ∈ s, g i) * u}).radical)
    (hx_prime : (Ideal.span {xB}).IsPrime)
    (hg_prime : ∀ i ∈ s, (Ideal.span {g i}).IsPrime)
    (hne_x : ∀ i ∈ s, Ideal.span {xB} ≠ Ideal.span {g i})
    (hinj : ∀ i ∈ s, ∀ j ∈ s, Ideal.span {g i} = Ideal.span {g j} → i = j)
    (hincomp_x : ∀ i ∈ s,
      (Ideal.span {xB} ≤ Ideal.span {g i} → Ideal.span {xB} = Ideal.span {g i}) ∧
      (Ideal.span {g i} ≤ Ideal.span {xB} → Ideal.span {g i} = Ideal.span {xB}))
    (hincomp_g : ∀ i ∈ s, ∀ j ∈ s,
      Ideal.span {g i} ≤ Ideal.span {g j} → Ideal.span {g i} = Ideal.span {g j}) :
    I_P.minimalPrimes = insert (Ideal.span {xB}) ((fun i ↦ Ideal.span {g i}) '' S) := by
  subst hI_eq hS
  classical
  let prodS : B := ∏ i ∈ s, g i
  have hdrop : Ideal.span {xB ^ k * prodS * u} = Ideal.span {xB ^ k * prodS} :=
    Ideal.span_singleton_mul_right_unit hu _
  let sOpt : Finset (Option ι) := insert none (s.image some)
  let gOpt : Option ι → B := fun
    | none => xB
    | some i => g i
  let fOpt : Option ι → Ideal B := fun o ↦ Ideal.span {gOpt o}
  have hmem_s : ∀ i, some i ∈ sOpt → i ∈ s := fun i hi ↦ by
    have h1 := (Finset.mem_insert.mp hi).resolve_left (by simp)
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h1
    exact Option.some_injective _ hji ▸ hj
  have hf_prime : ∀ o ∈ sOpt, (fOpt o).IsPrime := fun o ho ↦ by
    rcases o with _ | i
    · exact hx_prime
    · exact hg_prime i (hmem_s i ho)
  have hf_inj : ∀ o₁ ∈ sOpt, ∀ o₂ ∈ sOpt, fOpt o₁ = fOpt o₂ → o₁ = o₂ := by
    intro o₁ ho₁ o₂ ho₂ heq
    rcases o₁ with _ | i₁ <;> rcases o₂ with _ | i₂
    · rfl
    · exact False.elim (hne_x i₂ (hmem_s i₂ ho₂) heq)
    · exact False.elim (hne_x i₁ (hmem_s i₁ ho₁) heq.symm)
    · exact congrArg some (hinj i₁ (hmem_s i₁ ho₁) i₂ (hmem_s i₂ ho₂) heq)
  have hf_incomp : ∀ o₁ ∈ sOpt, ∀ o₂ ∈ sOpt, fOpt o₁ ≤ fOpt o₂ → fOpt o₁ = fOpt o₂ := by
    intro o₁ ho₁ o₂ ho₂ hle
    rcases o₁ with _ | i₁ <;> rcases o₂ with _ | i₂
    · rfl
    · exact (hincomp_x i₂ (hmem_s i₂ ho₂)).1 hle
    · exact (hincomp_x i₁ (hmem_s i₁ ho₁)).2 hle
    · exact hincomp_g i₁ (hmem_s i₁ ho₁) i₂ (hmem_s i₂ ho₂) hle
  have hmem_inf : ∀ {z : B}, z ∈ sOpt.inf fOpt ↔ ∀ o ∈ sOpt, z ∈ fOpt o := fun {z} ↦ by
    simp only [Finset.inf_eq_iInf, Ideal.mem_iInf]
  have hinf_isRad : (sOpt.inf fOpt).IsRadical := by
    intro z ⟨n, hzn⟩
    rw [hmem_inf] at hzn ⊢
    exact fun o ho ↦ (hf_prime o ho).mem_of_pow_mem n (hzn o ho)
  have hrad_eq : (Ideal.span {xB ^ k * prodS}).radical = sOpt.inf fOpt := by
    refine le_antisymm ?_ ?_
    · rw [← Ideal.radical_eq_iff.mpr hinf_isRad]
      refine Ideal.radical_mono ?_
      rw [Ideal.span_singleton_le_iff_mem, hmem_inf]
      intro o ho
      rcases o with _ | i
      · exact (Ideal.span {xB}).mul_mem_right _
          ((Ideal.span {xB}).pow_mem_of_mem (Ideal.subset_span (Set.mem_singleton xB)) k hk)
      · exact (Ideal.span {g i}).mul_mem_left _
          (Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem g (hmem_s i ho)))
    · have hinf_eq : sOpt.inf fOpt = Ideal.span {∏ o ∈ sOpt, gOpt o} :=
        inf_span_singleton_eq_span_prod sOpt gOpt hf_prime hf_inj
          (fun o₁ ho₁ o₂ ho₂ hne hle ↦ hne (hf_inj o₁ ho₁ o₂ ho₂ (hf_incomp o₁ ho₁ o₂ ho₂ hle)))
      have hprod_opt : ∏ o ∈ sOpt, gOpt o = xB * prodS := by
        rw [Finset.prod_insert (by simp),
          Finset.prod_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
      rw [hinf_eq, hprod_opt, Ideal.span_singleton_le_iff_mem]
      refine ⟨k, ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [mul_pow]
      exact Ideal.mem_span_singleton'.mpr ⟨prodS ^ m, by rw [pow_succ]; ring⟩
  rw [hdrop, hrad_eq, minimalPrimes_finset_inf_primes sOpt fOpt hf_prime hf_incomp]
  ext q
  simp only [sOpt, Finset.coe_insert, Finset.coe_image, Set.image_insert_eq, Set.image_image]
  rfl

/-- Abstract bridge from `IsRegularLocalRing (Localization.AtPrime P)` directly to
`I_P.minimalPrimes` for a factored principal ideal `xB ^ k * (∏ i ∈ s, g i) * u`. Parameterizing
over an abstract ring `R` ensures `Localization.AtPrime P` instances match syntactically at
concrete blowup call sites without unfolding `OreLocalization`. -/
private lemma minimalPrimes_radical_pow_mul_prod_atPrime {R : Type u} [CommRing R]
    (P : Ideal R) [P.IsPrime]
    (hregLoc : IsRegularLocalRing (Localization.AtPrime P))
    (hdimB : ringKrullDim (Localization.AtPrime P) = 2)
    {ι : Type*} (s : Finset ι) (S : Set ι) (hS : (s : Set ι) = S)
    (I_P : Ideal (Localization.AtPrime P)) (xB : Localization.AtPrime P)
    (g : ι → Localization.AtPrime P) (u : Localization.AtPrime P) (hu : IsUnit u)
    {k : ℕ} (hk : 0 < k)
    (hI_eq : I_P = (Ideal.span {xB ^ k * (∏ i ∈ s, g i) * u}).radical)
    (hreg_x : RegularCurve (Ideal.span {xB}))
    (hS_props : ∀ i ∈ S, RegularCurve (Ideal.span {g i}) ∧
      Ideal.span {xB} ≠ Ideal.span {g i} ∧ curveContact (Ideal.span {xB}) (Ideal.span {g i}) = 1)
    (hinj : Set.InjOn (fun i ↦ Ideal.span {g i}) S) :
    I_P.minimalPrimes = insert (Ideal.span {xB}) ((fun i ↦ Ideal.span {g i}) '' S) := by
  have _ : IsRegularLocalRing (Localization.AtPrime P) := hregLoc
  have hmem : ∀ {i : ι}, i ∈ s → i ∈ S := fun {i} hi ↦ hS ▸ (Finset.mem_coe.mpr hi)
  exact minimalPrimes_radical_pow_mul_prod_unit s S hS I_P xB g u hu hk hI_eq
    hreg_x.isPrime (fun i hi ↦ (hS_props i (hmem hi)).1.isPrime)
    (fun i hi ↦ (hS_props i (hmem hi)).2.1)
    (fun i hi j hj hEq ↦ hinj (hmem hi) (hmem hj) hEq)
    (fun i hi ↦ ⟨fun hle ↦ RegularCurve.eq_of_le hdimB hreg_x (hS_props i (hmem hi)).1 hle,
      fun hle ↦ RegularCurve.eq_of_le hdimB (hS_props i (hmem hi)).1 hreg_x hle⟩)
    (fun i hi j hj hle ↦ RegularCurve.eq_of_le hdimB (hS_props i (hmem hi)).1
      (hS_props j (hmem hj)).1 hle)

end AbstractHelpers

section BlowupChartAlgebra

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- Strict-transform element `t_x ∈ B_x = A[𝔪/x]` of an element `t ∈ 𝔪`, satisfying
`algebraMap A B_x x * strictParam hxy ht = algebraMap A B_x t`. -/
noncomputable def strictParam {x y : A} (hxy : Ideal.span {x, y} = maximalIdeal A)
    {t : A} (ht : t ∈ maximalIdeal A) :
    (maximalIdeal A).affineBlowup x (Localization.Away x) :=
  let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
  let hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let s : Bx := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
  have hmem : t ∈ Ideal.span {x, y} := hxy ▸ ht
  let ab := Ideal.mem_span_pair.mp hmem
  algebraMap A Bx ab.choose + algebraMap A Bx ab.choose_spec.choose * s

/-- Fundamental divisibility identity `x * strictParam hxy ht = t` in `B_x = A[𝔪/x]`. -/
theorem mul_strictParam {x y : A} (hxy : Ideal.span {x, y} = maximalIdeal A)
    {t : A} (ht : t ∈ maximalIdeal A) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    algebraMap A Bx x * strictParam hxy ht = algebraMap A Bx t := by
  intro Bx
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let s : Bx := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
  have hxs : algebraMap A Bx x * s = algebraMap A Bx y := by
    ext
    change algebraMap A (Localization.Away x) x * divBy y x = algebraMap A (Localization.Away x) y
    exact algebraMap_mul_divBy (S := Localization.Away x) y x
  dsimp only [strictParam]
  set ab := Ideal.mem_span_pair.mp (hxy ▸ ht : t ∈ Ideal.span {x, y})
  calc algebraMap A Bx x * (algebraMap A Bx ab.choose + algebraMap A Bx ab.choose_spec.choose * s)
      = algebraMap A Bx ab.choose * algebraMap A Bx x +
          algebraMap A Bx ab.choose_spec.choose * (algebraMap A Bx x * s) := by ring
    _ = algebraMap A Bx (ab.choose * x + ab.choose_spec.choose * y) := by
          rw [hxs, map_add, map_mul, map_mul]
    _ = algebraMap A Bx t := congrArg (algebraMap A Bx) ab.choose_spec.choose_spec

private lemma affineBlowup_domain_props (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) :
    x ≠ 0 ∧ Submonoid.powers x ≤ nonZeroDivisors A ∧
    IsDomain (Localization.Away x) ∧
    IsDomain ((maximalIdeal A).affineBlowup x (Localization.Away x)) := by
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
  have hx0 : x ≠ 0 := TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hxy
  have hpow : Submonoid.powers x ≤ nonZeroDivisors A := by
    rintro _ ⟨n, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hx0) n
  have _ : IsDomain (Localization.Away x) := IsLocalization.isDomain_localization hpow
  exact ⟨hx0, hpow, inferInstance, Subalgebra.isDomain _⟩

/-- Explicit formula for `strictParam hxy ht` from any decomposition `t = a * x + b * y`. -/
theorem strictParam_eq_of_decomp (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {t a b : A} (ht : t ∈ maximalIdeal A)
    (hab : a * x + b * y = t) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    strictParam hxy ht =
      algebraMap A Bx a + algebraMap A Bx b * ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩ := by
  intro Bx hym
  obtain ⟨hx0, hpow, _, _⟩ := affineBlowup_domain_props hdim hxy
  have hxB0 : algebraMap A Bx x ≠ 0 := fun h0 ↦
    hx0 (IsLocalization.injective (Localization.Away x) hpow
      ((congrArg Subtype.val h0).trans (map_zero _).symm))
  have hxs : algebraMap A Bx x * (⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩ : Bx) =
      algebraMap A Bx y := by
    ext
    change algebraMap A (Localization.Away x) x * divBy y x = algebraMap A (Localization.Away x) y
    exact algebraMap_mul_divBy (S := Localization.Away x) y x
  apply mul_left_cancel₀ hxB0
  rw [mul_strictParam hxy ht, ← hab]
  calc algebraMap A Bx (a * x + b * y)
      = algebraMap A Bx a * algebraMap A Bx x + algebraMap A Bx b * algebraMap A Bx y := by
          rw [map_add, map_mul, map_mul]
    _ = algebraMap A Bx x *
          (algebraMap A Bx a +
            algebraMap A Bx b * ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩) := by
          rw [← hxs]; ring

/-- If `t = a * x + b * y ∈ 𝔪 \ 𝔪²` with `b ∈ 𝔪`, then `strictParam hxy ht` lies in no prime `P`
of `B_x` containing `x`. -/
theorem strictParam_notMem_of_coeff_mem (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {t a b : A} (ht : t ∈ maximalIdeal A)
    (ht2 : t ∉ maximalIdeal A ^ 2) (hab : a * x + b * y = t) (hb : b ∈ maximalIdeal A)
    {P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))} [P.IsPrime]
    (hxP : algebraMap A _ x ∈ P) : strictParam hxy ht ∉ P := by
  let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let s : Bx := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
  have ha_unit : IsUnit a := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro ha
    apply ht2
    rw [← hab, sq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_mul ha (hxy ▸ Ideal.subset_span (by simp)))
      (Ideal.mul_mem_mul hb hym)
  have hbP : algebraMap A Bx b ∈ P := by
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp (hxy ▸ hb : b ∈ Ideal.span {x, y})
    have hxs : algebraMap A Bx x * s = algebraMap A Bx y := by
      ext
      change algebraMap A (Localization.Away x) x * divBy y x = algebraMap A (Localization.Away x) y
      exact algebraMap_mul_divBy (S := Localization.Away x) y x
    have hbx : algebraMap A Bx b =
        algebraMap A Bx x * (algebraMap A Bx c + algebraMap A Bx d * s) := by
      rw [← hcd, map_add, map_mul, map_mul, ← hxs]; ring
    rw [hbx]
    exact P.mul_mem_right _ hxP
  intro hmem
  have hmem' : algebraMap A Bx a + algebraMap A Bx b * s ∈ P := by
    rw [strictParam_eq_of_decomp hdim hxy ht hab] at hmem; exact hmem
  have haP : algebraMap A Bx a ∈ P := by
    have hsub := P.sub_mem hmem' (P.mul_mem_right s hbP)
    simpa only [add_sub_cancel_right] using hsub
  exact ‹P.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem P haP (ha_unit.map (algebraMap A Bx)))

/-- Key DVR-chart isomorphism: if `t = a * x + b * y ∈ 𝔪 \ 𝔪²` with `b ∉ 𝔪` (a unit in `A`),
then `A ⧸ Ideal.span {t} ≃+* B_x ⧸ Ideal.span {strictParam hxy ht}` via `algebraMap A B_x`. -/
theorem exists_quotientStrictParamEquiv (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {t a b : A} (ht : t ∈ maximalIdeal A)
    (ht2 : t ∉ maximalIdeal A ^ 2) (hab : a * x + b * y = t) (hb : b ∉ maximalIdeal A) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    ∃ e : (A ⧸ Ideal.span {t}) ≃+* (Bx ⧸ Ideal.span {strictParam hxy ht}),
      ∀ c : A, e (Ideal.Quotient.mk (Ideal.span {t}) c) =
        Ideal.Quotient.mk (Ideal.span {strictParam hxy ht}) (algebraMap A Bx c) := by
  intro Bx
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let s : Bx := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
  have htx : strictParam hxy ht = algebraMap A Bx a + algebraMap A Bx b * s :=
    strictParam_eq_of_decomp hdim hxy ht hab
  obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hb
  let φ : A →+* Bx ⧸ Ideal.span {strictParam hxy ht} :=
    (Ideal.Quotient.mk (Ideal.span {strictParam hxy ht})).comp (algebraMap A Bx)
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hs_mem : Ideal.Quotient.mk (Ideal.span {strictParam hxy ht}) s ∈ φ.range := by
      refine ⟨-(u⁻¹ : Aˣ).1 * a, ?_⟩
      change Ideal.Quotient.mk _ (algebraMap A Bx (-(u⁻¹ : Aˣ).1 * a)) = Ideal.Quotient.mk _ s
      rw [Ideal.Quotient.eq]
      have hdiff : algebraMap A Bx (-(u⁻¹ : Aˣ).1 * a) - s =
          -(algebraMap A Bx (u⁻¹ : Aˣ).1) * strictParam hxy ht := by
        rw [htx, map_mul, map_neg]
        have hu : algebraMap A Bx (u⁻¹ : Aˣ).1 * algebraMap A Bx (u : A) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        calc -(algebraMap A Bx (u⁻¹ : Aˣ).1) * algebraMap A Bx a - s
            = -(algebraMap A Bx (u⁻¹ : Aˣ).1) * algebraMap A Bx a -
                (algebraMap A Bx (u⁻¹ : Aˣ).1 * algebraMap A Bx (u : A)) * s := by
                  rw [hu, one_mul]
          _ = -(algebraMap A Bx (u⁻¹ : Aˣ).1) *
                (algebraMap A Bx a + algebraMap A Bx (u : A) * s) := by ring
      rw [hdiff]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hBx_adjoin : (⊤ : Subalgebra A Bx) ≤ Algebra.adjoin A ({s} : Set Bx) := by
      intro w _
      have hB_eq : Bx = Algebra.adjoin A ((fun z ↦ (divBy z x : Localization.Away x)) '' {x, y}) :=
        Ideal.affineBlowup_eq_adjoin_of_span_eq (a := x) (S := Localization.Away x) hxy
      have hw : w.1 ∈ Algebra.adjoin A ((fun z ↦ (divBy z x : Localization.Away x)) '' {x, y}) :=
        hB_eq ▸ w.2
      refine Algebra.adjoin_induction
        (p := fun (z : Localization.Away x)
            (hz : z ∈ Algebra.adjoin A ((fun z ↦ (divBy z x : Localization.Away x)) '' {x, y})) ↦
          (⟨z, hB_eq.symm ▸ hz⟩ : Bx) ∈ Algebra.adjoin A ({s} : Set Bx))
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨w₀, hw₀, rfl⟩
        rcases hw₀ with hw₀ | hw₀
        · subst hw₀
          have h1 : (⟨divBy w₀ w₀, hB_eq.symm ▸ Algebra.subset_adjoin ⟨w₀, by simp, rfl⟩⟩ : Bx) =
              1 := Subtype.ext (divBy_self (S := Localization.Away w₀) w₀)
          rw [h1]; exact one_mem _
        · subst hw₀; exact Algebra.subset_adjoin (Set.mem_singleton s)
      · intro r; exact Subalgebra.algebraMap_mem _ r
      · intro z₁ z₂ _ _ h₁ h₂; exact add_mem h₁ h₂
      · intro z₁ z₂ _ _ h₁ h₂; exact mul_mem h₁ h₂
    refine Algebra.adjoin_induction
      (p := fun (w : Bx) _ ↦ Ideal.Quotient.mk (Ideal.span {strictParam hxy ht}) w ∈ φ.range)
      ?_ ?_ ?_ ?_ (hBx_adjoin trivial)
    · rintro _ rfl; exact hs_mem
    · intro r; exact ⟨r, rfl⟩
    · intro w₁ w₂ _ _ h₁ h₂
      change Ideal.Quotient.mk _ w₁ + Ideal.Quotient.mk _ w₂ ∈ φ.range
      exact add_mem h₁ h₂
    · intro w₁ w₂ _ _ h₁ h₂
      change Ideal.Quotient.mk _ w₁ * Ideal.Quotient.mk _ w₂ ∈ φ.range
      exact mul_mem h₁ h₂
  have hker : RingHom.ker φ = Ideal.span {t} := by
    have hreg_t : RegularCurve (Ideal.span {t}) := (regularCurve_iff _).mpr ⟨t, ht, ht2, rfl⟩
    have ht_prime : (Ideal.span {t}).IsPrime := hreg_t.isPrime
    have hprin : ¬ (maximalIdeal A).IsPrincipal :=
      IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
    have hx2 : x ∉ maximalIdeal A ^ 2 :=
      TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hxy
    have hreg_x : RegularCurve (Ideal.span {x}) := (regularCurve_iff _).mpr ⟨x, hxm, hx2, rfl⟩
    have hx_not_t : x ∉ Ideal.span {t} := by
      intro hxt
      have heq_xt : Ideal.span {x} = Ideal.span {t} :=
        RegularCurve.eq_of_le hdim hreg_x hreg_t ((Ideal.span_singleton_le_iff_mem _).mpr hxt)
      have ht_in_x : t ∈ Ideal.span {x} := heq_xt ▸ Ideal.subset_span (Set.mem_singleton t)
      have huy_in_x : (u : A) * y ∈ Ideal.span {x} := by
        have h1 : (u : A) * y = t - a * x := by rw [← hab]; ring
        rw [h1]
        exact Ideal.sub_mem _ ht_in_x
          (Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_singleton x)))
      have hy_in_x : y ∈ Ideal.span {x} :=
        (hreg_x.isPrime.mem_or_mem huy_in_x).resolve_left fun hu ↦
          hreg_x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hu u.isUnit)
      have hmax_x : maximalIdeal A = Ideal.span {x} := by
        rw [← hxy]
        exact le_antisymm (Ideal.span_le.mpr (by
          rintro z (hz | hz)
          · subst hz; exact Ideal.subset_span (Set.mem_singleton z)
          · subst hz; exact hy_in_x))
          ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp)))
      exact hprin ⟨⟨x, hmax_x⟩⟩
    have hx0 : x ≠ 0 := TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hxy
    have hpow : Submonoid.powers x ≤ nonZeroDivisors A := by
      rintro _ ⟨n, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hx0) n
    refine le_antisymm ?_ ?_
    · intro c hc
      rw [RingHom.mem_ker] at hc
      have hmem : algebraMap A Bx c ∈ Ideal.span {strictParam hxy ht} :=
        Ideal.Quotient.eq_zero_iff_mem.mp hc
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hmem
      obtain ⟨r, ⟨_, k, rfl⟩, hr⟩ :=
        IsLocalization.exists_mk'_eq (Submonoid.powers x) (q.1 : Localization.Away x)
      have hxk_q : algebraMap A (Localization.Away x) (x ^ k) * q.1 =
          algebraMap A (Localization.Away x) r := by
        have h1 := IsLocalization.mk'_spec (Localization.Away x) r
          (⟨x ^ k, k, rfl⟩ : Submonoid.powers x)
        rw [hr] at h1
        exact (mul_comm _ _).trans h1
      have hmul : algebraMap A (Localization.Away x) (x ^ (k + 1) * c) =
          algebraMap A (Localization.Away x) (r * t) := by
        have hval := congrArg Subtype.val hq
        change q.1 * (strictParam hxy ht).1 = algebraMap A (Localization.Away x) c at hval
        have hxt_val := congrArg Subtype.val (mul_strictParam hxy ht)
        change algebraMap A (Localization.Away x) x * (strictParam hxy ht).1 =
          algebraMap A (Localization.Away x) t at hxt_val
        calc algebraMap A (Localization.Away x) (x ^ (k + 1) * c)
            = algebraMap A (Localization.Away x) (x ^ k) *
                (algebraMap A (Localization.Away x) x *
                  (q.1 * (strictParam hxy ht).1)) := by
                rw [hval, pow_succ, map_mul, map_mul]; ring
          _ = (algebraMap A (Localization.Away x) (x ^ k) * q.1) *
                (algebraMap A (Localization.Away x) x * (strictParam hxy ht).1) := by ring
          _ = algebraMap A (Localization.Away x) (r * t) := by rw [hxk_q, hxt_val, map_mul]
      have hA_eq : x ^ (k + 1) * c = r * t :=
        IsLocalization.injective (Localization.Away x) hpow hmul
      have hprod_mem : x ^ (k + 1) * c ∈ Ideal.span {t} :=
        hA_eq ▸ Ideal.mul_mem_left _ r (Ideal.subset_span (Set.mem_singleton t))
      exact (ht_prime.mem_or_mem hprod_mem).resolve_left
        fun hpow_mem ↦ hx_not_t (ht_prime.mem_of_pow_mem (k + 1) hpow_mem)
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change Ideal.Quotient.mk (Ideal.span {strictParam hxy ht}) (algebraMap A Bx t) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← mul_strictParam hxy ht]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  refine ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj),
    fun _ ↦ rfl⟩

/-- When `t = a * x + b * y ∈ 𝔪 \ 𝔪²` with `b ∉ 𝔪`, `P_t = Ideal.span {x, strictParam hxy ht}` is
maximal in `B_x`, and for any prime `P` of `B_x` containing `x`, `strictParam hxy ht ∈ P ↔ P = P_t`.
-/
theorem strictParam_isMaximal_and_unique (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {t a b : A} (ht : t ∈ maximalIdeal A)
    (ht2 : t ∉ maximalIdeal A ^ 2) (hab : a * x + b * y = t) (hb : b ∉ maximalIdeal A) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let tx := strictParam hxy ht
    let Pt : Ideal Bx := Ideal.span {algebraMap A Bx x, tx}
    Pt.IsMaximal ∧
    (∀ P : Ideal Bx, P.IsPrime → algebraMap A Bx x ∈ P → (tx ∈ P ↔ P = Pt)) := by
  intro Bx tx Pt
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  obtain ⟨e0, he0⟩ := exists_quotientStrictParamEquiv hdim hxy ht ht2 hab hb
  have hsup_tx : Ideal.span {t, x} = maximalIdeal A := by
    refine le_antisymm (Ideal.span_le.mpr (by
      rintro z (hz | hz)
      · subst hz; exact ht
      · subst hz; exact hxm)) ?_
    rw [← hxy, Ideal.span_le]
    rintro z (hz | hz)
    · subst hz; exact Ideal.subset_span (by simp)
    · subst hz
      obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hb
      have hy_eq : z = (u⁻¹ : Aˣ).1 * t - ((u⁻¹ : Aˣ).1 * a) * x := by
        have h1 : (u : A) * z = t - a * x := by rw [hu, ← hab]; ring
        calc z = (u⁻¹ : Aˣ).1 * ((u : A) * z) := by rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u⁻¹ : Aˣ).1 * (t - a * x) := by rw [h1]
          _ = (u⁻¹ : Aˣ).1 * t - ((u⁻¹ : Aˣ).1 * a) * x := by ring
      rw [hy_eq]
      exact Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have hPt_max : Pt.IsMaximal := by
    let ψ : A →+* Bx ⧸ Pt := (Ideal.Quotient.mk Pt).comp (algebraMap A Bx)
    have hsurj : Function.Surjective ψ := by
      intro q
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, hc⟩ := e0.surjective (Ideal.Quotient.mk (Ideal.span {tx}) z)
      obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨a₀, ?_⟩
      change Ideal.Quotient.mk Pt (algebraMap A Bx a₀) = Ideal.Quotient.mk Pt z
      rw [Ideal.Quotient.eq]
      have hdiff : algebraMap A Bx a₀ - z ∈ Ideal.span {tx} :=
        Ideal.Quotient.eq.mp ((he0 a₀).symm.trans hc)
      exact ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))) hdiff
    have hker : RingHom.ker ψ = maximalIdeal A := by
      refine le_antisymm ?_ ?_
      · intro c hc
        rw [RingHom.mem_ker] at hc
        have hmem : algebraMap A Bx c ∈ Pt := Ideal.Quotient.eq_zero_iff_mem.mp hc
        obtain ⟨u₁, u₂, hu⟩ := Ideal.mem_span_pair.mp hmem
        have hq : Ideal.Quotient.mk (Ideal.span {tx}) (algebraMap A Bx c) =
            Ideal.Quotient.mk (Ideal.span {tx}) (u₁ * algebraMap A Bx x) := by
          rw [Ideal.Quotient.eq]
          have h1 : algebraMap A Bx c - u₁ * algebraMap A Bx x = u₂ * tx := by rw [← hu]; ring
          rw [h1]
          exact Ideal.mul_mem_left _ u₂ (Ideal.subset_span (Set.mem_singleton tx))
        obtain ⟨r, hr⟩ := e0.surjective (Ideal.Quotient.mk (Ideal.span {tx}) u₁)
        obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
        have hq' : e0 (Ideal.Quotient.mk (Ideal.span {t}) c) =
            e0 (Ideal.Quotient.mk (Ideal.span {t}) (r₀ * x)) := by
          rw [he0 c, hq, map_mul, map_mul, map_mul, hr, he0 x]
        have hdiff : c - r₀ * x ∈ Ideal.span {t} := Ideal.Quotient.eq.mp (e0.injective hq')
        have hc_eq : c = (c - r₀ * x) + r₀ * x := by ring
        rw [hc_eq]
        exact Ideal.add_mem _ ((Ideal.span_singleton_le_iff_mem _).mpr ht hdiff)
          (Ideal.mul_mem_left _ r₀ hxm)
      · rw [← hsup_tx, Ideal.span_le]
        rintro z (hz | hz)
        · subst hz
          rw [SetLike.mem_coe, RingHom.mem_ker]
          change Ideal.Quotient.mk Pt (algebraMap A Bx z) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, ← mul_strictParam hxy ht]
          exact Pt.mul_mem_left _ (Ideal.subset_span (Or.inr rfl))
        · subst hz
          rw [SetLike.mem_coe, RingHom.mem_ker]
          change Ideal.Quotient.mk Pt (algebraMap A Bx z) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have eField : (A ⧸ maximalIdeal A) ≃+* (Bx ⧸ Pt) :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact eField.symm.toMulEquiv.isField (Ideal.Quotient.field (maximalIdeal A)).toIsField
  refine ⟨hPt_max, fun P hP hxP ↦ ⟨fun htxP ↦ ?_, fun hEq ↦ hEq ▸ Ideal.subset_span (by simp)⟩⟩
  have hle : Pt ≤ P := Ideal.span_le.mpr (by
    rintro z (hz | hz)
    · subst hz; exact hxP
    · subst hz; exact htxP)
  exact (hPt_max.eq_of_le hP.ne_top hle).symm

/-- Local structure of `strictParam hxy ht` at its unique maximal ideal `P_t = (x, t_x)` on `B_x`:
in `Bp := Localization.AtPrime P_t`, `ringKrullDim Bp = 2`, `(x) ⊔ (t_x) = maximalIdeal Bp`, and
both `(x)` and `(t_x)` are distinct `RegularCurve`s with `curveContact = 1`. -/
theorem strictParam_local_spec (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {t a b : A} (ht : t ∈ maximalIdeal A)
    (ht2 : t ∉ maximalIdeal A ^ 2) (hab : a * x + b * y = t) (hb : b ∉ maximalIdeal A)
    (P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))) [hP : P.IsPrime]
    (hP_eq : P = Ideal.span {algebraMap A _ x, strictParam hxy ht}) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let Bp := Localization.AtPrime P
    let tx := strictParam hxy ht
    ringKrullDim Bp = 2 ∧
    Ideal.span {algebraMap A Bp x} ⊔ Ideal.span {algebraMap Bx Bp tx} = maximalIdeal Bp ∧
    RegularCurve (Ideal.span {algebraMap A Bp x}) ∧
    RegularCurve (Ideal.span {algebraMap Bx Bp tx}) ∧
    Ideal.span {algebraMap A Bp x} ≠ Ideal.span {algebraMap Bx Bp tx} ∧
    curveContact (Ideal.span {algebraMap A Bp x}) (Ideal.span {algebraMap Bx Bp tx}) = 1 := by
  intro Bx Bp tx
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  obtain ⟨e0, he0⟩ := exists_quotientStrictParamEquiv hdim hxy ht ht2 hab hb
  have hreg_t : RegularCurve (Ideal.span {t}) := (regularCurve_iff _).mpr ⟨t, ht, ht2, rfl⟩
  have _ : (Ideal.span {t}).IsPrime := hreg_t.isPrime
  have _ : IsDomain (A ⧸ Ideal.span {t}) := Ideal.Quotient.isDomain (Ideal.span {t})
  have htx_prime : (Ideal.span {tx}).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact e0.symm.toMulEquiv.isDomain (A ⧸ Ideal.span {t})
  have hdimBx : ringKrullDim Bx ≤ 2 := ringKrullDim_affineBlowup_maximalIdeal_le_two hdim hxy
  have hmaxBp : maximalIdeal Bp = P.map (algebraMap Bx Bp) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal P Bp).symm
  have hsupBp : Ideal.span {algebraMap A Bp x} ⊔ Ideal.span {algebraMap Bx Bp tx} =
      maximalIdeal Bp := by
    rw [hmaxBp]
    have hcongr : P.map (algebraMap Bx Bp) =
        (Ideal.span {algebraMap A Bx x, tx}).map (algebraMap Bx Bp) :=
      congrArg (Ideal.map (algebraMap Bx Bp)) hP_eq
    rw [hcongr, Ideal.map_span, Set.image_pair, ← IsScalarTower.algebraMap_apply A Bx Bp x,
      Ideal.span_insert]
  have htx_le_P : Ideal.span {tx} ≤ P := by
    rw [hP_eq]; exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Or.inr rfl))
  have hsup_tx : Ideal.span {t, x} = maximalIdeal A := by
    refine le_antisymm (Ideal.span_le.mpr (by
      rintro z (hz | hz)
      · subst hz; exact ht
      · subst hz; exact hxm)) ?_
    rw [← hxy, Ideal.span_le]
    rintro z (hz | hz)
    · subst hz; exact Ideal.subset_span (by simp)
    · subst hz
      obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hb
      have hy_eq : z = (u⁻¹ : Aˣ).1 * t - ((u⁻¹ : Aˣ).1 * a) * x := by
        have h1 : (u : A) * z = t - a * x := by rw [hu, ← hab]; ring
        calc z = (u⁻¹ : Aˣ).1 * ((u : A) * z) := by rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u⁻¹ : Aˣ).1 * (t - a * x) := by rw [h1]
          _ = (u⁻¹ : Aˣ).1 * t - ((u⁻¹ : Aˣ).1 * a) * x := by ring
      rw [hy_eq]
      exact Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have htx_ne_P : Ideal.span {tx} ≠ P := by
    intro heq
    have hx_in : algebraMap A Bx x ∈ Ideal.span {tx} := by
      rw [heq, hP_eq]; exact Ideal.subset_span (Or.inl rfl)
    have h0 : e0 (Ideal.Quotient.mk (Ideal.span {t}) x) = 0 := by
      rw [he0 x]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx_in
    have hx_in_t : x ∈ Ideal.span {t} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (e0.injective (h0.trans (map_zero e0).symm))
    have hmax_eq : maximalIdeal A = Ideal.span {t} := by
      rw [← hsup_tx]
      exact le_antisymm (Ideal.span_le.mpr (by
        rintro z (hz | hz)
        · subst hz; exact Ideal.subset_span (Set.mem_singleton z)
        · subst hz; exact hx_in_t))
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp)))
    exact hreg_t.ne_maximalIdeal hdim hmax_eq.symm
  obtain ⟨_, hpow, _, _⟩ := affineBlowup_domain_props hdim hxy
  have htx_ne_bot : Ideal.span {tx} ≠ ⊥ := by
    intro hbot
    have h0 : tx = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton tx))
    have h1 : algebraMap A Bx x * tx = algebraMap A Bx t := mul_strictParam hxy ht
    rw [h0, mul_zero] at h1
    have ht0 : t = 0 := IsLocalization.injective (Localization.Away x) hpow
      ((congrArg Subtype.val h1.symm).trans (map_zero _).symm)
    exact ht2 (ht0 ▸ zero_mem _)
  have hdimBp : ringKrullDim Bp = 2 :=
    ringKrullDim_atPrime_eq_two_of_prime hdimBx htx_prime htx_ne_bot htx_le_P htx_ne_P
  have _ : IsRegularLocalRing Bp :=
    (isRegularRing_affineBlowup_maximalIdeal hdim hxy).isRegularLocalRing_localization P
  obtain ⟨hreg_x, hreg_tx, hne_x_tx, hcon_eq⟩ :=
    regularCurve_pair_of_span_eq_maximalIdeal hdimBp hsupBp
  exact ⟨hdimBp, hsupBp, hreg_x, hreg_tx, hne_x_tx, hcon_eq⟩

/-- Helper: every element of `B_x` outside `P_t = (x, t_x)` is already a unit in `B_x ⧸ (t_x)`. -/
private lemma isUnit_mk_of_notMem_strictParam_ideal (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {t a b : A} (ht : t ∈ maximalIdeal A)
    (ht2 : t ∉ maximalIdeal A ^ 2) (hab : a * x + b * y = t) (hb : b ∉ maximalIdeal A)
    {P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))}
    (hP_eq : P = Ideal.span {algebraMap A _ x, strictParam hxy ht})
    {w : (maximalIdeal A).affineBlowup x (Localization.Away x)} (hw : w ∉ P) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {strictParam hxy ht}) w) := by
  let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
  let tx := strictParam hxy ht
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  obtain ⟨e0, he0⟩ := exists_quotientStrictParamEquiv hdim hxy ht ht2 hab hb
  have htx_le_P : Ideal.span {tx} ≤ P := by
    rw [hP_eq]; exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Or.inr rfl))
  obtain ⟨c, hc⟩ := e0.surjective (Ideal.Quotient.mk (Ideal.span {tx}) w)
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← hc]
  refine IsUnit.map e0.toRingHom ?_
  have ha₀_unit : IsUnit a₀ := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro ha₀
    have hw_P : w ∈ P := by
      have hdiff : algebraMap A Bx a₀ - w ∈ Ideal.span {tx} :=
        Ideal.Quotient.eq.mp ((he0 a₀).symm.trans hc)
      have ha₀_P : algebraMap A Bx a₀ ∈ P := by
        obtain ⟨c₁, c₂, hc₁₂⟩ := Ideal.mem_span_pair.mp (hxy ▸ ha₀ : a₀ ∈ Ideal.span {x, y})
        have hxs : algebraMap A Bx x * (⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩ : Bx) =
            algebraMap A Bx y := by
          ext
          change algebraMap A (Localization.Away x) x * divBy y x =
            algebraMap A (Localization.Away x) y
          exact algebraMap_mul_divBy (S := Localization.Away x) y x
        have hax : algebraMap A Bx a₀ = algebraMap A Bx x *
            (algebraMap A Bx c₁ + algebraMap A Bx c₂ *
              ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩) := by
          rw [← hc₁₂, map_add, map_mul, map_mul, ← hxs]; ring
        rw [hax]
        exact P.mul_mem_right _ (hP_eq ▸ Ideal.subset_span (Or.inl rfl))
      have hw_eq : w = algebraMap A Bx a₀ - (algebraMap A Bx a₀ - w) := by ring
      rw [hw_eq]
      exact P.sub_mem ha₀_P (htx_le_P hdiff)
    exact hw hw_P
  exact ha₀_unit.map (Ideal.Quotient.mk (Ideal.span {t}))

/-- Localized quotient isomorphism `A ⧸ (t) ≃+* (B_x)_{P_t} ⧸ (t_x)` at the unique closed point
`P_t = (x, t_x)` where the strict transform meets the exceptional divisor. -/
theorem strictParam_quotient_atPrime_equiv (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {t a b : A} (ht : t ∈ maximalIdeal A)
    (ht2 : t ∉ maximalIdeal A ^ 2) (hab : a * x + b * y = t) (hb : b ∉ maximalIdeal A)
    (P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))) [P.IsPrime]
    (hP_eq : P = Ideal.span {algebraMap A _ x, strictParam hxy ht}) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let Bp := Localization.AtPrime P
    let tx := strictParam hxy ht
    ∃ e : (A ⧸ Ideal.span {t}) ≃+* (Bp ⧸ Ideal.span {algebraMap Bx Bp tx}),
      ∀ c : A, e (Ideal.Quotient.mk (Ideal.span {t}) c) =
        Ideal.Quotient.mk (Ideal.span {algebraMap Bx Bp tx}) (algebraMap A Bp c) := by
  intro Bx Bp tx
  obtain ⟨e0, he0⟩ := exists_quotientStrictParamEquiv hdim hxy ht ht2 hab hb
  have hreg_t : RegularCurve (Ideal.span {t}) := (regularCurve_iff _).mpr ⟨t, ht, ht2, rfl⟩
  have _ : (Ideal.span {t}).IsPrime := hreg_t.isPrime
  have _ : IsDomain (A ⧸ Ideal.span {t}) := Ideal.Quotient.isDomain (Ideal.span {t})
  have htx_prime : (Ideal.span {tx}).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact e0.symm.toMulEquiv.isDomain (A ⧸ Ideal.span {t})
  have htx_le_P : Ideal.span {tx} ≤ P := by
    rw [hP_eq]; exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Or.inr rfl))
  exact exists_quotient_atPrime_comp_equiv e0 he0 htx_prime htx_le_P
    (fun _ hw ↦ isUnit_mk_of_notMem_strictParam_ideal hdim hxy ht ht2 hab hb hP_eq hw)

/-- Pairwise contact drop on an affine chart `B_x`: if two distinct regular curves `t₁, t₂` both
have strict transforms lying in a prime `P` of `B_x` containing `x`, then
1. `2 ≤ curveContact (t₁) (t₂)` (transverse curves separate!),
2. in `Bp = Localization.AtPrime P`, their strict transforms are distinct regular curves with
   `curveContact (t₁_x) (t₂_x) = curveContact (t₁) (t₂) - 1`. -/
theorem curveContact_strictParam_eq_sub_one (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A)
    {t₁ t₂ : A} (ht₁ : t₁ ∈ maximalIdeal A) (ht₁2 : t₁ ∉ maximalIdeal A ^ 2)
    (ht₂ : t₂ ∈ maximalIdeal A) (ht₂2 : t₂ ∉ maximalIdeal A ^ 2)
    (hne : Ideal.span {t₁} ≠ Ideal.span {t₂})
    {P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))} [hP : P.IsPrime]
    (hxP : algebraMap A _ x ∈ P)
    (ht₁P : strictParam hxy ht₁ ∈ P) (ht₂P : strictParam hxy ht₂ ∈ P) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let Bp := Localization.AtPrime P
    2 ≤ curveContact (Ideal.span {t₁}) (Ideal.span {t₂}) ∧
    Ideal.span {algebraMap Bx Bp (strictParam hxy ht₁)} ≠
      Ideal.span {algebraMap Bx Bp (strictParam hxy ht₂)} ∧
    curveContact (Ideal.span {algebraMap Bx Bp (strictParam hxy ht₁)})
      (Ideal.span {algebraMap Bx Bp (strictParam hxy ht₂)}) =
      curveContact (Ideal.span {t₁}) (Ideal.span {t₂}) - 1 := by
  intro Bx Bp
  have _ : IsRegularLocalRing Bp :=
    (isRegularRing_affineBlowup_maximalIdeal hdim hxy).isRegularLocalRing_localization P
  obtain ⟨a₁, b₁, hab₁⟩ := Ideal.mem_span_pair.mp (hxy ▸ ht₁ : t₁ ∈ Ideal.span {x, y})
  obtain ⟨a₂, b₂, hab₂⟩ := Ideal.mem_span_pair.mp (hxy ▸ ht₂ : t₂ ∈ Ideal.span {x, y})
  have hb₁ : b₁ ∉ maximalIdeal A := fun hmem ↦
    strictParam_notMem_of_coeff_mem hdim hxy ht₁ ht₁2 hab₁ hmem hxP ht₁P
  have hb₂ : b₂ ∉ maximalIdeal A := fun hmem ↦
    strictParam_notMem_of_coeff_mem hdim hxy ht₂ ht₂2 hab₂ hmem hxP ht₂P
  obtain ⟨-, huniq₁⟩ := strictParam_isMaximal_and_unique hdim hxy ht₁ ht₁2 hab₁ hb₁
  obtain ⟨-, huniq₂⟩ := strictParam_isMaximal_and_unique hdim hxy ht₂ ht₂2 hab₂ hb₂
  have hP_eq₁ : P = Ideal.span {algebraMap A Bx x, strictParam hxy ht₁} :=
    (huniq₁ P hP hxP).mp ht₁P
  have hP_eq₂ : P = Ideal.span {algebraMap A Bx x, strictParam hxy ht₂} :=
    (huniq₂ P hP hxP).mp ht₂P
  obtain ⟨hdimBp, -, hreg_x, hreg₁, hne_x1, hcon_x1⟩ :=
    strictParam_local_spec hdim hxy ht₁ ht₁2 hab₁ hb₁ P hP_eq₁
  obtain ⟨e₁, he₁⟩ := strictParam_quotient_atPrime_equiv hdim hxy ht₁ ht₁2 hab₁ hb₁ P hP_eq₁
  obtain ⟨-, -, -, hreg₂, -⟩ :=
    strictParam_local_spec hdim hxy ht₂ ht₂2 hab₂ hb₂ P hP_eq₂
  have hfac₂ : algebraMap A Bp t₂ =
      algebraMap A Bp x * algebraMap Bx Bp (strictParam hxy ht₂) := by
    rw [IsScalarTower.algebraMap_apply A Bx Bp t₂, ← mul_strictParam hxy ht₂, map_mul,
      ← IsScalarTower.algebraMap_apply A Bx Bp x]
  exact curveContact_drop_abstract hdim hdimBp (algebraMap A Bp)
    ((regularCurve_iff _).mpr ⟨t₁, ht₁, ht₁2, rfl⟩)
    ((regularCurve_iff _).mpr ⟨t₂, ht₂, ht₂2, rfl⟩)
    hne hreg_x hreg₁ hreg₂ hne_x1 hcon_x1 hfac₂ e₁ he₁

/-- Every regular curve `p = (t)` (`t ∈ 𝔪 \ 𝔪²`) meets the exceptional divisor of the point blowup
at a unique closed point: either at a unique maximal ideal of `B_x` containing `x` (and NOT at
`infinityIdeal hxy` on `B_y`), OR at `infinityIdeal hxy` on `B_y` (and at NO prime of `B_x`
containing `x`). -/
theorem strictParam_chart_trichotomy (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {t : A}
    (ht : t ∈ maximalIdeal A) (ht2 : t ∉ maximalIdeal A ^ 2) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let hyx : Ideal.span {y, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxy
    ((∃! P : PrimeSpectrum Bx, algebraMap A Bx x ∈ P.asIdeal ∧ strictParam hxy ht ∈ P.asIdeal) ∧
      strictParam hyx ht ∉ infinityIdeal hxy) ∨
    ((∀ P : PrimeSpectrum Bx, algebraMap A Bx x ∈ P.asIdeal → strictParam hxy ht ∉ P.asIdeal) ∧
      strictParam hyx ht ∈ infinityIdeal hxy) := by
  intro Bx hyx
  let By := (maximalIdeal A).affineBlowup y (Localization.Away y)
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (hxy ▸ ht : t ∈ Ideal.span {x, y})
  have hab' : b * y + a * x = t := by rw [add_comm]; exact hab
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let s_y : By := ⟨divBy x y, Ideal.divBy_mem_affineBlowup hxm⟩
  by_cases hb : b ∈ maximalIdeal A
  · right
    refine ⟨fun P hxP ↦ strictParam_notMem_of_coeff_mem hdim hxy ht ht2 hab hb hxP, ?_⟩
    rw [strictParam_eq_of_decomp hdim hyx ht hab', infinityIdeal_eq_span hxy]
    have hb_in : algebraMap A By b ∈ Ideal.span {algebraMap A By y, s_y} := by
      obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp (hxy ▸ hb : b ∈ Ideal.span {x, y})
      have hys : algebraMap A By y * s_y = algebraMap A By x := by
        ext
        change algebraMap A (Localization.Away y) y * divBy x y =
          algebraMap A (Localization.Away y) x
        exact algebraMap_mul_divBy (S := Localization.Away y) x y
      have hby : algebraMap A By b =
          algebraMap A By y * (algebraMap A By c * s_y + algebraMap A By d) := by
        rw [← hcd, map_add, map_mul, map_mul, ← hys]; ring
      rw [hby]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    exact Ideal.add_mem _ hb_in (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · left
    obtain ⟨hmax, huniq⟩ := strictParam_isMaximal_and_unique hdim hxy ht ht2 hab hb
    refine ⟨⟨⟨Ideal.span {algebraMap A Bx x, strictParam hxy ht}, hmax.isPrime⟩,
      ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩, ?_⟩, ?_⟩
    · intro P ⟨hxP, htP⟩
      exact PrimeSpectrum.ext ((huniq P.asIdeal P.isPrime hxP).mp htP)
    · intro hmem
      have hmem' : algebraMap A By b + algebraMap A By a * s_y ∈ infinityIdeal hxy := by
        rw [strictParam_eq_of_decomp hdim hyx ht hab'] at hmem; exact hmem
      have hinf_mem : s_y ∈ infinityIdeal hxy := by
        rw [infinityIdeal_eq_span hxy]; exact Ideal.subset_span (Or.inr rfl)
      have hb_in : algebraMap A By b ∈ infinityIdeal hxy := by
        have hsub := (infinityIdeal hxy).sub_mem hmem'
          ((infinityIdeal hxy).mul_mem_left (algebraMap A By a) hinf_mem)
        simpa only [add_sub_cancel_right] using hsub
      have hb_unit : IsUnit b := IsLocalRing.notMem_maximalIdeal.mp hb
      exact (isMaximal_infinityIdeal hdim hxy).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hb_in (hb_unit.map (algebraMap A By)))

/-- Helper: in `Bp = Localization.AtPrime P` at any maximal ideal `P` of `B_x` containing `x`,
`ringKrullDim Bp = 2` and `E_P = Ideal.span {algebraMap A Bp x}` is a `RegularCurve`. -/
private lemma dim_and_regularCurve_exceptional_at_maximal (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A)
    {P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))}
    (hP_max : P.IsMaximal) (hxP : algebraMap A _ x ∈ P) :
    let _ : P.IsPrime := hP_max.isPrime
    let Bp := Localization.AtPrime P
    ringKrullDim Bp = 2 ∧ RegularCurve (Ideal.span {algebraMap A Bp x}) := by
  intro _ Bp
  let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
  have hdimBx : ringKrullDim Bx ≤ 2 := ringKrullDim_affineBlowup_maximalIdeal_le_two hdim hxy
  obtain ⟨hx0, hpow, _, _⟩ := affineBlowup_domain_props hdim hxy
  let ePoly := affineBlowupQuotSpanEquivPolynomial hdim hxy
  have hx_prime_Bx : (Ideal.span {algebraMap A Bx x}).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact ePoly.toMulEquiv.isDomain (Polynomial (ResidueField A))
  have hx_ne_P : Ideal.span {algebraMap A Bx x} ≠ P := by
    intro heq
    have hfield : IsField (Polynomial (ResidueField A)) := by
      have h1 : IsField (Bx ⧸ P) := (Ideal.Quotient.field P).toIsField
      rw [← heq] at h1
      exact ePoly.symm.toMulEquiv.isField h1
    have hX0 : (Polynomial.X : Polynomial (ResidueField A)) ≠ 0 := Polynomial.X_ne_zero
    obtain ⟨g, hg⟩ := hfield.mul_inv_cancel hX0
    have hg0 : g ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, mul_zero] at hg; exact hg)
    have hdeg := congrArg Polynomial.natDegree hg
    rw [Polynomial.natDegree_one, Polynomial.natDegree_mul hX0 hg0, Polynomial.natDegree_X] at hdeg
    omega
  have hx_ne_bot : Ideal.span {algebraMap A Bx x} ≠ ⊥ := by
    intro hbot
    have h0 : algebraMap A Bx x = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _))
    exact hx0 (IsLocalization.injective (Localization.Away x) hpow
      ((congrArg Subtype.val h0).trans (map_zero _).symm))
  have hx_le_P : Ideal.span {algebraMap A Bx x} ≤ P :=
    (Ideal.span_singleton_le_iff_mem _).mpr hxP
  have hdimBp : ringKrullDim Bp = 2 :=
    ringKrullDim_atPrime_eq_two_of_prime hdimBx hx_prime_Bx hx_ne_bot hx_le_P hx_ne_P
  have hm_E : (Ideal.span {algebraMap A Bx x}).map (algebraMap Bx Bp) =
      Ideal.span {algebraMap A Bp x} := by
    rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply A Bx Bp x]
  have hdisj_x : Disjoint (P.primeCompl : Set Bx) (Ideal.span {algebraMap A Bx x} : Set Bx) :=
    Set.disjoint_left.mpr fun z hz hzx ↦ hz (hx_le_P hzx)
  have hEP_prime : (Ideal.span {algebraMap A Bp x}).IsPrime := by
    rw [← hm_E]
    exact IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl Bp _ hx_prime_Bx hdisj_x
  have hEP_lt_max : Ideal.span {algebraMap A Bp x} < maximalIdeal Bp := by
    rw [← hm_E]; exact map_lt_maximalIdeal_atPrime hx_prime_Bx hx_le_P hx_ne_P
  have _ : IsRegularLocalRing Bp :=
    (isRegularRing_affineBlowup_maximalIdeal hdim hxy).isRegularLocalRing_localization P
  have hRNC : ∃ (r : ℕ) (u : Fin r → Bp) (hu : ∀ i, u i ∈ maximalIdeal Bp),
      LinearIndependent (ResidueField Bp) (fun i ↦ toCotangentSpace Bp ⟨u i, hu i⟩) ∧
      Ideal.span {algebraMap A Bp x} = Ideal.span {∏ i, u i} := by
    rw [← hm_E]; exact localRNC_span_x_atPrime hdim hxy P
  exact ⟨hdimBp, regularCurve_of_prime_eq_localRNC hdimBp hEP_prime hEP_lt_max hRNC⟩

/-- Helper: factorization of the extended ideal `(I.map (algebraMap A Bx)).map (algebraMap Bx Bp)`
into `x ^ k * (∏ strict transforms in P) * unit`. -/
private lemma blowup_chart_ideal_factorization {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A)
    {I : Ideal A} (hrad : I.IsRadical) (hI_ne_top : I ≠ ⊤)
    (hreg : ∀ p ∈ I.minimalPrimes, RegularCurve p)
    (gen : Ideal A → A)
    (hgen_mem : ∀ p ∈ I.minimalPrimes, gen p ∈ maximalIdeal A)
    (hgen_eq : ∀ p ∈ I.minimalPrimes, p = Ideal.span {gen p})
    {P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))} [P.IsPrime] :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let Bp := Localization.AtPrime P
    let S_P := {p : I.minimalPrimes | strictParam hxy (hgen_mem p.1 p.2) ∈ P}
    let g_P : I.minimalPrimes → Bp :=
      fun p ↦ algebraMap Bx Bp (strictParam hxy (hgen_mem p.1 p.2))
    ∃ (k : ℕ) (F_in : Finset I.minimalPrimes) (u : Bp),
      0 < k ∧ (F_in : Set I.minimalPrimes) = S_P ∧ IsUnit u ∧
      (I.map (algebraMap A Bx)).map (algebraMap Bx Bp) =
        Ideal.span {algebraMap A Bp x ^ k * (∏ p ∈ F_in, g_P p) * u} := by
  classical
  intro Bx Bp S_P g_P
  let F := (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset
  have hF_nonempty : F.Nonempty := by
    obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hI_ne_top
    exact ⟨p, (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mpr hp⟩
  have hI_prod : I = Ideal.span {∏ p ∈ F, gen p} :=
    radical_eq_span_prod_of_forall_regularCurve hrad hreg gen hgen_eq
  let embF : {p // p ∈ F} ↪ I.minimalPrimes :=
    ⟨fun z ↦ ⟨z.1, (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp z.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun u : I.minimalPrimes ↦ u.1) h)⟩
  let F_sub : Finset I.minimalPrimes := F.attach.map embF
  let F_in := F_sub.filter (fun p ↦ strictParam hxy (hgen_mem p.1 p.2) ∈ P)
  let F_out := F_sub.filter (fun p ↦ strictParam hxy (hgen_mem p.1 p.2) ∉ P)
  have hF_in_coe : (F_in : Set I.minimalPrimes) = S_P := by
    ext p
    simp only [F_in, F_sub, embF, Finset.mem_coe, Finset.mem_filter, Finset.mem_map, S_P,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨⟨⟨p.1, (I.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mpr p.2⟩,
        Finset.mem_attach _ _, rfl⟩, h⟩
  have hprod_map : (I.map (algebraMap A Bx)).map (algebraMap Bx Bp) =
      Ideal.span {algebraMap A Bp x ^ F.card * (∏ p ∈ F_in, g_P p) * (∏ p ∈ F_out, g_P p)} := by
    have hmap_I : (I.map (algebraMap A Bx)).map (algebraMap Bx Bp) =
        ((Ideal.span {∏ p ∈ F, gen p}).map (algebraMap A Bx)).map (algebraMap Bx Bp) :=
      congrArg (fun J ↦ (J.map (algebraMap A Bx)).map (algebraMap Bx Bp)) hI_prod
    rw [hmap_I, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    congr 1
    rw [Set.singleton_eq_singleton_iff]
    have h1 : algebraMap Bx Bp (algebraMap A Bx (∏ p ∈ F, gen p)) =
        ∏ p ∈ F_sub, (algebraMap A Bp x * g_P p) := by
      rw [map_prod, map_prod]
      have hre : ∏ p ∈ F, algebraMap Bx Bp (algebraMap A Bx (gen p)) =
          ∏ p ∈ F_sub, algebraMap Bx Bp (algebraMap A Bx (gen p.1)) := by
        rw [Finset.prod_map]
        exact (Finset.prod_attach F _).symm
      rw [hre]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← mul_strictParam hxy (hgen_mem p.1 p.2), map_mul,
        ← IsScalarTower.algebraMap_apply A Bx Bp x]
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard_eq : F_sub.card = F.card := by simp [F_sub]
    rw [hcard_eq, mul_assoc]
    congr 1
    exact (Finset.prod_filter_mul_prod_filter_not F_sub
      (fun p ↦ strictParam hxy (hgen_mem p.1 p.2) ∈ P) g_P).symm
  have hunit_out : IsUnit (∏ p ∈ F_out, g_P p) := by
    refine Finset.prod_induction g_P IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun p hp ↦ ?_
    have hnot : strictParam hxy (hgen_mem p.1 p.2) ∈ P.primeCompl := (Finset.mem_filter.mp hp).2
    exact IsLocalization.map_units Bp ⟨_, hnot⟩
  exact ⟨F.card, F_in, ∏ p ∈ F_out, g_P p, hF_nonempty.card_pos, hF_in_coe, hunit_out, hprod_map⟩

/-- Helper: branchwise regularity, contact with the exceptional curve `E_P`, and pairwise contact
drop for all branches passing through a maximal ideal `P` of `B_x` containing `x`. -/
private lemma blowup_chart_branch_props (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {I : Ideal A}
    (gen : Ideal A → A)
    (hgen_mem : ∀ p ∈ I.minimalPrimes, gen p ∈ maximalIdeal A)
    (hgen_sq : ∀ p ∈ I.minimalPrimes, gen p ∉ maximalIdeal A ^ 2)
    (hgen_eq : ∀ p ∈ I.minimalPrimes, p = Ideal.span {gen p})
    {P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))}
    (hP_max : P.IsMaximal) (hxP : algebraMap A _ x ∈ P) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let _ : P.IsPrime := hP_max.isPrime
    let Bp := Localization.AtPrime P
    let E_P : Ideal Bp := Ideal.span {algebraMap A Bp x}
    let S_P := {p : I.minimalPrimes | strictParam hxy (hgen_mem p.1 p.2) ∈ P}
    let f_P : I.minimalPrimes → Ideal Bp :=
      fun p ↦ Ideal.span {algebraMap Bx Bp (strictParam hxy (hgen_mem p.1 p.2))}
    (∀ p ∈ S_P, RegularCurve (f_P p) ∧ E_P ≠ f_P p ∧ curveContact E_P (f_P p) = 1) ∧
    (∀ p ∈ S_P, ∀ q ∈ S_P, p ≠ q →
      2 ≤ curveContact p.1 q.1 ∧ f_P p ≠ f_P q ∧
      curveContact (f_P p) (f_P q) = curveContact p.1 q.1 - 1) := by
  intro Bx _ Bp E_P S_P f_P
  constructor
  · intro p hp
    obtain ⟨a, b, hab⟩ :=
      Ideal.mem_span_pair.mp (hxy ▸ hgen_mem p.1 p.2 : gen p.1 ∈ Ideal.span {x, y})
    have hb : b ∉ maximalIdeal A := fun hbm ↦
      strictParam_notMem_of_coeff_mem hdim hxy (hgen_mem p.1 p.2) (hgen_sq p.1 p.2) hab hbm hxP hp
    obtain ⟨-, huniq⟩ :=
      strictParam_isMaximal_and_unique hdim hxy (hgen_mem p.1 p.2) (hgen_sq p.1 p.2) hab hb
    have hP_eq : P = Ideal.span {algebraMap A Bx x, strictParam hxy (hgen_mem p.1 p.2)} :=
      (huniq P hP_max.isPrime hxP).mp hp
    obtain ⟨-, -, -, hreg_tx, hne_x_tx, hcon_x_tx⟩ :=
      strictParam_local_spec hdim hxy (hgen_mem p.1 p.2) (hgen_sq p.1 p.2) hab hb P hP_eq
    exact ⟨hreg_tx, hne_x_tx, hcon_x_tx⟩
  · intro p hp q hq hpq
    have hne_gen : Ideal.span {gen p.1} ≠ Ideal.span {gen q.1} := by
      rw [← hgen_eq p.1 p.2, ← hgen_eq q.1 q.2]
      exact fun h ↦ hpq (Subtype.ext h)
    obtain ⟨hge2, hne_f, hsub1⟩ :=
      curveContact_strictParam_eq_sub_one hdim hxy (hgen_mem p.1 p.2) (hgen_sq p.1 p.2)
        (hgen_mem q.1 q.2) (hgen_sq q.1 q.2) hne_gen hxP hp hq
    rw [← hgen_eq p.1 p.2, ← hgen_eq q.1 q.2] at hge2 hsub1
    exact ⟨hge2, hne_f, hsub1⟩

/-- **Master chart minimal-primes theorem**:
Let `I : Ideal A` be a nonzero radical ideal in a 2-dimensional regular local ring `A` whose
minimal primes are all regular curves, and let `P` be a maximal ideal of `B_x = A[𝔪/x]` containing
`algebraMap A B_x x`. In `Bp := Localization.AtPrime P`, let
`I_P := ((I.map (algebraMap A Bx)).map (algebraMap Bx Bp)).radical` and
`E_P := Ideal.span {algebraMap A Bp x}`.
Then `ringKrullDim Bp = 2`, every minimal prime of `I_P` is a `RegularCurve`, the minimal primes
of `I_P` are precisely `E_P` together with the strict transforms of those `p ∈ I.minimalPrimes`
passing through `P` (distinct from `E_P` and pairwise distinct), every pair with `E_P` has
`curveContact = 1`, and every pair of distinct strict transforms has `2 ≤ curveContact p q` and
`curveContact p' q' = curveContact p q - 1`. -/
theorem minimalPrimes_blowup_chart (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A)
    {I : Ideal A} (hrad : I.IsRadical) (hI_ne_top : I ≠ ⊤)
    (hreg : ∀ p ∈ I.minimalPrimes, RegularCurve p)
    (gen : Ideal A → A)
    (hgen_mem : ∀ p ∈ I.minimalPrimes, gen p ∈ maximalIdeal A)
    (hgen_sq : ∀ p ∈ I.minimalPrimes, gen p ∉ maximalIdeal A ^ 2)
    (hgen_eq : ∀ p ∈ I.minimalPrimes, p = Ideal.span {gen p})
    {P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))}
    (hP_max : P.IsMaximal) (hxP : algebraMap A _ x ∈ P) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let _ : P.IsPrime := hP_max.isPrime
    let Bp := Localization.AtPrime P
    let I_P : Ideal Bp := ((I.map (algebraMap A Bx)).map (algebraMap Bx Bp)).radical
    let E_P : Ideal Bp := Ideal.span {algebraMap A Bp x}
    let S_P := {p : I.minimalPrimes | strictParam hxy (hgen_mem p.1 p.2) ∈ P}
    let f_P : I.minimalPrimes → Ideal Bp :=
      fun p ↦ Ideal.span {algebraMap Bx Bp (strictParam hxy (hgen_mem p.1 p.2))}
    ringKrullDim Bp = 2 ∧
    (∀ q ∈ I_P.minimalPrimes, RegularCurve q) ∧
    I_P.minimalPrimes = insert E_P (f_P '' S_P) ∧
    E_P ∉ f_P '' S_P ∧
    Set.InjOn f_P S_P ∧
    (∀ p ∈ S_P, curveContact E_P (f_P p) = 1) ∧
    (∀ p ∈ S_P, ∀ q ∈ S_P, p ≠ q →
      2 ≤ curveContact p.1 q.1 ∧ curveContact (f_P p) (f_P q) = curveContact p.1 q.1 - 1) := by
  intro Bx _ Bp I_P E_P S_P f_P
  obtain ⟨hdimBp, hreg_EP⟩ := dim_and_regularCurve_exceptional_at_maximal hdim hxy hP_max hxP
  obtain ⟨hS_props, hpair_props⟩ :=
    blowup_chart_branch_props hdim hxy gen hgen_mem hgen_sq hgen_eq hP_max hxP
  have hinj : Set.InjOn f_P S_P := fun p hp q hq heq ↦ by
    by_contra hpq
    exact (hpair_props p hp q hq hpq).2.1 heq
  have hE_not_mem : E_P ∉ f_P '' S_P := by
    rintro ⟨p, hp, hEq⟩
    exact (hS_props p hp).2.1 hEq.symm
  obtain ⟨k, F_in, u, hk, hF_in_coe, hu, hprod_map⟩ :=
    blowup_chart_ideal_factorization hxy hrad hI_ne_top hreg gen hgen_mem hgen_eq (P := P)
  have hI_P_min : I_P.minimalPrimes = insert E_P (f_P '' S_P) :=
    minimalPrimes_radical_pow_mul_prod_atPrime P
      ((isRegularRing_affineBlowup_maximalIdeal hdim hxy).isRegularLocalRing_localization P)
      hdimBp F_in S_P hF_in_coe I_P (algebraMap A Bp x)
      (fun p ↦ algebraMap Bx Bp (strictParam hxy (hgen_mem p.1 p.2)))
      u hu hk (congrArg Ideal.radical hprod_map) hreg_EP hS_props hinj
  have hreg_all : ∀ q ∈ I_P.minimalPrimes, RegularCurve q := by
    intro q hq
    rw [hI_P_min] at hq
    rcases hq with rfl | ⟨p, hp, rfl⟩
    · exact hreg_EP
    · exact (hS_props p hp).1
  exact ⟨hdimBp, hreg_all, hI_P_min, hE_not_mem, hinj, fun p hp ↦ (hS_props p hp).2.2,
    fun p hp q hq hpq ↦ ⟨(hpair_props p hp q hq hpq).1, (hpair_props p hp q hq hpq).2.2⟩⟩

end BlowupChartAlgebra

end AlgebraicGeometry
