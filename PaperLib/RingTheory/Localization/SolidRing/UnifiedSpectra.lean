module

public import PaperLib.RingTheory.Localization.SolidRing.Spectra

import Mathlib.RingTheory.Ideal.NatInt

/-!
# Sequential Tower Spectra and Unified Spectral Theorems for Solid Rings

This module determines the prime spectrum, Zariski topology, and local stalks of the sequential
tower solid rings `PaperLib.Ring.SolidTowerColimit J q hq e`, and establishes the unified spectral
trichotomy and topological theorems for an arbitrary solid commutative ring `R`:

- **Stalk trichotomy (`PaperLib.Ring.IsSolid.stalk_trichotomy`,
  `PaperLib.Ring.IsSolid.stalk_trichotomy_unique`)**: every stalk of a solid commutative ring `R`
  is ring-isomorphic to exactly one of `ℚ`, `ℤ_{(p)}`, or `ZMod (p ^ k)` (`0 < k`).
- **Openness of torsion singletons (`PaperLib.Ring.IsSolid.isOpen_singleton_of_zmodStalk`)**:
  every point with stalk `ZMod (p ^ k)` is an open singleton in `PrimeSpectrum R`.
- **Cofiniteness of `ℚ`-stalk neighborhoods
  (`PaperLib.Ring.IsSolid.compl_finite_of_isOpen_of_ratStalk`)**: every open subset containing a
  point with stalk `ℚ` has finite complement.
- **Specialization (`PaperLib.Ring.IsSolid.ratStalk_mem_of_isOpen_of_intLocalizedStalk`)**: every
  open subset containing a point with stalk `ℤ_{(p)}` also contains a point with stalk `ℚ`.

## Main definitions

- `PaperLib.Ring.IsSolid.localizationAtPrimeEquivOfRingEquiv`: transport of local stalks along a
  ring equivalence between solid rings.
- `PaperLib.Ring.SolidTowerColimit.expFun`,
  `PaperLib.Ring.SolidTowerColimit.ringEquivSolidColimit`,
  `PaperLib.Ring.SolidTowerColimit.homeomorphSolidColimit`,
  `PaperLib.Ring.SolidTowerColimit.genericPrime`,
  `PaperLib.Ring.SolidTowerColimit.primeOfNotMem`,
  `PaperLib.Ring.SolidTowerColimit.primeOfIndex`,
  `PaperLib.Ring.SolidTowerColimit.primeSpectrumEquiv`,
  `PaperLib.Ring.SolidTowerColimit.localizationAtGenericPrimeEquiv`,
  `PaperLib.Ring.SolidTowerColimit.localizationAtPrimeOfNotMemEquiv`,
  `PaperLib.Ring.SolidTowerColimit.localizationAtPrimeOfIndexEquiv`: Type (4) sequential tower
  spectrum and stalks.

## Main results

- `PaperLib.Ring.SolidTowerColimit.isOpen_iff`: Zariski open set characterization for sequential
  tower solid rings.
- `PaperLib.Ring.IsSolid.not_ringEquiv_rat_zmod`,
  `PaperLib.Ring.IsSolid.not_ringEquiv_intLocalized_zmod`,
  `PaperLib.Ring.IsSolid.not_ringEquiv_rat_intLocalized`,
  `PaperLib.Ring.IsSolid.eq_of_ringEquiv_intLocalized`,
  `PaperLib.Ring.IsSolid.eq_of_ringEquiv_zmodPrimePow`,
  `PaperLib.Ring.IsSolid.stalk_trichotomy`, `PaperLib.Ring.IsSolid.stalk_trichotomy_unique`,
  `PaperLib.Ring.IsSolid.isOpen_singleton_of_zmodStalk`,
  `PaperLib.Ring.IsSolid.compl_finite_of_isOpen_of_ratStalk`,
  `PaperLib.Ring.IsSolid.ratStalk_mem_of_isOpen_of_intLocalizedStalk`: unified spectral theorems for
  any solid commutative ring.

## References

- A. K. Bousfield and D. M. Kan, *The core of a ring*, J. Pure Appl. Algebra **2** (1972), 73–81,
  DOI `10.1016/0022-4049(72)90023-0`.
- J. Benabent Guerrero, *All solid rings*, arXiv:2502.02484 (2025).
- M. Dickmann, N. Schwartz, and M. Tressl, *Spectral Spaces*, New Mathematical Monographs,
  Cambridge University Press (2019), DOI `10.1017/9781316543870`.
-/

public section

universe u v

namespace PaperLib

namespace Ring

/-- Stalk ring isomorphism induced by a ring equivalence between solid commutative rings. -/
noncomputable def IsSolid.localizationAtPrimeEquivOfRingEquiv {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [IsSolid A] [IsSolid B] (φ : A ≃+* B) (x : PrimeSpectrum A) :
    Localization.AtPrime x.asIdeal ≃+*
      Localization.AtPrime (PrimeSpectrum.comap φ.symm.toRingHom x).asIdeal := by
  let y := PrimeSpectrum.comap φ.symm.toRingHom x
  let f : A →+* Localization.AtPrime y.asIdeal :=
    (algebraMap B (Localization.AtPrime y.asIdeal)).comp φ.toRingHom
  have hf : ∀ r : x.asIdeal.primeCompl, IsUnit (f r.1) := fun r ↦ by
    have hrB : φ r.1 ∈ y.asIdeal.primeCompl := by
      change φ.symm (φ r.1) ∉ x.asIdeal
      rw [φ.symm_apply_apply]; exact r.2
    exact IsLocalization.map_units (Localization.AtPrime y.asIdeal) ⟨φ r.1, hrB⟩
  let g0 : B →+* Localization.AtPrime x.asIdeal :=
    (algebraMap A (Localization.AtPrime x.asIdeal)).comp φ.symm.toRingHom
  have hg0 : ∀ s : y.asIdeal.primeCompl, IsUnit (g0 s.1) := fun s ↦
    IsLocalization.map_units (Localization.AtPrime x.asIdeal)
      (⟨φ.symm s.1, s.2⟩ : x.asIdeal.primeCompl)
  have _ : IsSolid (Localization.AtPrime y.asIdeal) :=
    IsSolid.instLocalization y.asIdeal.primeCompl
  exact IsSolid.stalkEquiv x.asIdeal f hf (IsLocalization.lift (M := y.asIdeal.primeCompl) hg0)

namespace SolidTowerColimit

/-- Exponent function on `Nat.Primes` extending `e : ℕ → ℕ` along `q : ℕ → Nat.Primes`. -/
noncomputable def expFun (q : ℕ → Nat.Primes) (e : ℕ → ℕ) (p : Nat.Primes) : ℕ := by
  classical
  exact if hp : p ∈ Set.range q then e (Classical.choose hp) else 0

@[simp]
theorem expFun_apply {q : ℕ → Nat.Primes} (hq : Function.Injective q) (e : ℕ → ℕ) (i : ℕ) :
    expFun q e (q i) = e i := by
  classical
  have hmem : q i ∈ Set.range q := ⟨i, rfl⟩
  simp only [expFun, hmem, ↓reduceDIte]
  exact congrArg e (hq (Classical.choose_spec hmem))

/-- Positivity transfer from `e : ℕ → ℕ` to `expFun q e` on `Set.range q`. -/
theorem expFun_pos {q : ℕ → Nat.Primes} (hq : Function.Injective q) {e : ℕ → ℕ}
    (he : ∀ i, 0 < e i) : ∀ p ∈ Set.range q, 0 < expFun q e p := by
  rintro _ ⟨i, rfl⟩
  rw [expFun_apply hq]
  exact he i

/-- Ring isomorphism identifying `SolidTowerColimit J q hq e` with
`SolidColimit J (Set.range q) (expFun q e)`. -/
noncomputable def ringEquivSolidColimit (J : Set Nat.Primes) (q : ℕ → Nat.Primes)
    (hq : Function.Injective q) (e : ℕ → ℕ) :
    SolidTowerColimit J q hq e ≃+* SolidColimit J (Set.range q) (expFun q e) := by
  have heq : (fun i ↦ expFun q e (q i)) = e := funext (expFun_apply hq e)
  exact (heq ▸ solidColimitEquivTower J q hq (expFun q e)).symm

/-- Spectral homeomorphism between `PrimeSpectrum (SolidTowerColimit J q hq e)` and
`PrimeSpectrum (SolidColimit J (Set.range q) (expFun q e))`. -/
noncomputable def homeomorphSolidColimit (J : Set Nat.Primes) (q : ℕ → Nat.Primes)
    (hq : Function.Injective q) (e : ℕ → ℕ) :
    PrimeSpectrum (SolidTowerColimit J q hq e) ≃ₜ
      PrimeSpectrum (SolidColimit J (Set.range q) (expFun q e)) :=
  PrimeSpectrum.homeomorphOfRingEquiv (ringEquivSolidColimit J q hq e)

/-- Generic prime ideal of `SolidTowerColimit J q hq e` (`Set.range q ⊆ J`). -/
noncomputable def genericPrime {J : Set Nat.Primes} {q : ℕ → Nat.Primes}
    (hq : Function.Injective q) (hJ : Set.range q ⊆ J) (e : ℕ → ℕ) :
    PrimeSpectrum (SolidTowerColimit J q hq e) :=
  (homeomorphSolidColimit J q hq e).symm (SolidColimit.genericPrime hJ (expFun q e))

/-- Prime ideal of `SolidTowerColimit J q hq e` associated to `p ∉ J`. -/
noncomputable def primeOfNotMem {J : Set Nat.Primes} {q : ℕ → Nat.Primes}
    (hq : Function.Injective q) (hJ : Set.range q ⊆ J) (e : ℕ → ℕ)
    {p : Nat.Primes} (hp : p ∉ J) : PrimeSpectrum (SolidTowerColimit J q hq e) :=
  (homeomorphSolidColimit J q hq e).symm (SolidColimit.primeOfNotMem hJ (expFun q e) hp)

/-- Torsion prime ideal of `SolidTowerColimit J q hq e` at sequence index `i : ℕ` (`0 < e i`). -/
noncomputable def primeOfIndex (J : Set Nat.Primes) {q : ℕ → Nat.Primes}
    (hq : Function.Injective q) (e : ℕ → ℕ) (i : ℕ) (hei : 0 < e i) :
    PrimeSpectrum (SolidTowerColimit J q hq e) :=
  (homeomorphSolidColimit J q hq e).symm
    (SolidColimit.primeOfMemK J (Set.range q) (expFun q e) ⟨i, rfl⟩
      (by rwa [expFun_apply hq]))

/-- Bijection describing all points of `PrimeSpectrum (SolidTowerColimit J q hq e)`
(`Set.range q ⊆ J`, `∀ i, 0 < e i`). -/
noncomputable def primeSpectrumEquiv {J : Set Nat.Primes} {q : ℕ → Nat.Primes}
    (hq : Function.Injective q) (hJ : Set.range q ⊆ J) {e : ℕ → ℕ} (he : ∀ i, 0 < e i) :
    PrimeSpectrum (SolidTowerColimit J q hq e) ≃
      Option ({p : Nat.Primes // p ∉ J} ⊕ ℕ) :=
  (homeomorphSolidColimit J q hq e).toEquiv.trans <|
    (SolidColimit.primeSpectrumEquiv hJ (expFun_pos hq he)).trans <|
      Equiv.optionCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective q hq).symm)

/-- Stalk of `SolidTowerColimit J q hq e` at `genericPrime` is ring-isomorphic to `ℚ`. -/
noncomputable def localizationAtGenericPrimeEquiv {J : Set Nat.Primes} {q : ℕ → Nat.Primes}
    (hq : Function.Injective q) (hJ : Set.range q ⊆ J) (e : ℕ → ℕ) :
    Localization.AtPrime (genericPrime hq hJ e).asIdeal ≃+* ℚ := by
  let e1 := IsSolid.localizationAtPrimeEquivOfRingEquiv (ringEquivSolidColimit J q hq e)
    (genericPrime hq hJ e)
  have hpt : PrimeSpectrum.comap (ringEquivSolidColimit J q hq e).symm.toRingHom
      (genericPrime hq hJ e) = SolidColimit.genericPrime hJ (expFun q e) :=
    (homeomorphSolidColimit J q hq e).apply_symm_apply _
  exact e1.trans (by
    rw [hpt]; exact SolidColimit.localizationAtGenericPrimeEquiv hJ (expFun q e))

/-- Stalk of `SolidTowerColimit J q hq e` at `primeOfNotMem` (`p ∉ J`) is ring-isomorphic to
`Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)})`. -/
noncomputable def localizationAtPrimeOfNotMemEquiv {J : Set Nat.Primes} {q : ℕ → Nat.Primes}
    (hq : Function.Injective q) (hJ : Set.range q ⊆ J) (e : ℕ → ℕ)
    {p : Nat.Primes} (hp : p ∉ J) :
    Localization.AtPrime (primeOfNotMem hq hJ e hp).asIdeal ≃+*
      Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)}) := by
  let e1 := IsSolid.localizationAtPrimeEquivOfRingEquiv (ringEquivSolidColimit J q hq e)
    (primeOfNotMem hq hJ e hp)
  have hpt : PrimeSpectrum.comap (ringEquivSolidColimit J q hq e).symm.toRingHom
      (primeOfNotMem hq hJ e hp) = SolidColimit.primeOfNotMem hJ (expFun q e) hp :=
    (homeomorphSolidColimit J q hq e).apply_symm_apply _
  exact e1.trans (by
    rw [hpt]; exact SolidColimit.localizationAtPrimeOfNotMemEquiv hJ (expFun q e) hp)

/-- Stalk of `SolidTowerColimit J q hq e` at `primeOfIndex` is ring-isomorphic to
`ZMod ((q i : ℕ) ^ e i)`. -/
noncomputable def localizationAtPrimeOfIndexEquiv (J : Set Nat.Primes) {q : ℕ → Nat.Primes}
    (hq : Function.Injective q) (e : ℕ → ℕ) (i : ℕ) (hei : 0 < e i) :
    Localization.AtPrime (primeOfIndex J hq e i hei).asIdeal ≃+* ZMod ((q i : ℕ) ^ e i) := by
  let e1 := IsSolid.localizationAtPrimeEquivOfRingEquiv (ringEquivSolidColimit J q hq e)
    (primeOfIndex J hq e i hei)
  have hpt : PrimeSpectrum.comap (ringEquivSolidColimit J q hq e).symm.toRingHom
      (primeOfIndex J hq e i hei) =
        SolidColimit.primeOfMemK J (Set.range q) (expFun q e) ⟨i, rfl⟩
          (by rwa [expFun_apply hq]) :=
    (homeomorphSolidColimit J q hq e).apply_symm_apply _
  exact (e1.trans (by
    rw [hpt]
    exact SolidColimit.localizationAtPrimeOfMemKEquiv J (Set.range q) (expFun q e) ⟨i, rfl⟩
      (by rwa [expFun_apply hq]))).trans
    (ZMod.ringEquivCongr (congrArg ((q i : ℕ) ^ ·) (expFun_apply hq e i)))

/-- Complete Zariski open-set characterization for `PrimeSpectrum (SolidTowerColimit J q hq e)`. -/
theorem isOpen_iff {J : Set Nat.Primes} {q : ℕ → Nat.Primes}
    (hq : Function.Injective q) (hJ : Set.range q ⊆ J) {e : ℕ → ℕ} (he : ∀ i, 0 < e i)
    (U : Set (PrimeSpectrum (SolidTowerColimit J q hq e))) :
    IsOpen U ↔
      (genericPrime hq hJ e ∈ U ∧ Uᶜ.Finite) ∨
        (genericPrime hq hJ e ∉ U ∧ ∀ x ∈ U, ∃ i : ℕ, x = primeOfIndex J hq e i (he i)) := by
  let h := homeomorphSolidColimit J q hq e
  have hopen : IsOpen U ↔ IsOpen (h.symm ⁻¹' U) :=
    ⟨fun hU ↦ hU.preimage h.symm.continuous, fun hU ↦ by
      convert hU.preimage h.continuous; ext z; simp⟩
  rw [hopen, SolidColimit.isOpen_iff hJ (expFun_pos hq he)]
  have hgen : SolidColimit.genericPrime hJ (expFun q e) ∈ h.symm ⁻¹' U ↔
      genericPrime hq hJ e ∈ U := Iff.rfl
  have hfin : (h.symm ⁻¹' U)ᶜ.Finite ↔ Uᶜ.Finite :=
    ⟨fun hf ↦ by
      have heq : Uᶜ = h.symm '' (h.symm ⁻¹' U)ᶜ := by
        ext z; simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_preimage]
        exact ⟨fun hz ↦ ⟨h z, by simpa using hz, h.symm_apply_apply z⟩,
          fun ⟨_, hw, hwz⟩ ↦ hwz ▸ hw⟩
      rw [heq]; exact hf.image _,
      fun hf ↦ hf.preimage h.symm.injective.injOn⟩
  rw [hgen, hfin]
  refine or_congr_right (and_congr_right fun _ ↦ ?_)
  refine ⟨fun hall x hx ↦ ?_, fun hall w hw ↦ ?_⟩
  · obtain ⟨r, ⟨i, rfl⟩, hr⟩ := hall (h x) (by simpa using hx)
    refine ⟨i, ?_⟩
    apply h.injective
    rw [hr]
    exact (h.apply_symm_apply _).symm
  · obtain ⟨i, hi⟩ := hall (h.symm w) hw
    refine ⟨q i, ⟨i, rfl⟩, ?_⟩
    have := congrArg h hi
    simpa [h, primeOfIndex] using this

end SolidTowerColimit

/-! ### Unified spectral theorems for arbitrary solid commutative rings -/

namespace IsSolid

/-- No cyclic prime-power quotient `ZMod (p ^ k)` is ring-isomorphic to `ℚ`. -/
theorem not_ringEquiv_rat_zmod (p : Nat.Primes) (k : ℕ) :
    IsEmpty (ℚ ≃+* ZMod ((p : ℕ) ^ k)) := by
  refine ⟨fun φ ↦ ?_⟩
  have hpk0 : (((p : ℕ) ^ k : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero k p.prop.ne_zero)
  have hmap : φ (((p : ℕ) ^ k : ℕ) : ℚ) = 0 := by rw [map_natCast, ZMod.natCast_self]
  exact hpk0 (φ.injective (hmap.trans (map_zero _).symm))

/-- No cyclic prime-power quotient `ZMod (q ^ k)` is ring-isomorphic to `ℤ_{(p)}`. -/
theorem not_ringEquiv_intLocalized_zmod (p q : Nat.Primes) (k : ℕ) :
    IsEmpty (Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)}) ≃+* ZMod ((q : ℕ) ^ k)) := by
  refine ⟨fun φ ↦ ?_⟩
  let P := Ideal.span {((p : ℕ) : ℤ)}
  have hqk0 : (((q : ℕ) ^ k : ℕ) : Localization.AtPrime P) ≠ 0 := fun h0 ↦ by
    have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
    have hcast : algebraMap ℤ (Localization.AtPrime P) (((q : ℕ) ^ k : ℕ) : ℤ) =
        algebraMap ℤ (Localization.AtPrime P) 0 := by simpa using h0
    exact pow_ne_zero k q.prop.ne_zero (Int.ofNat.inj (hinj hcast))
  have hmap : φ (((q : ℕ) ^ k : ℕ) : Localization.AtPrime P) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  exact hqk0 (φ.injective (hmap.trans (map_zero _).symm))

/-- No prime localization `ℤ_{(p)}` is ring-isomorphic to `ℚ`. -/
theorem not_ringEquiv_rat_intLocalized (p : Nat.Primes) :
    IsEmpty (ℚ ≃+* Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)})) := by
  refine ⟨fun φ ↦ ?_⟩
  let P := Ideal.span {((p : ℕ) : ℤ)}
  have hp_not_unit : ¬ IsUnit (((p : ℕ) : ℤ) : Localization.AtPrime P) := by
    rw [← eq_intCast (algebraMap ℤ (Localization.AtPrime P)),
      IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P]
    exact fun h ↦ h (Ideal.subset_span rfl)
  have hp0 : (((p : ℕ) : ℤ) : Localization.AtPrime P) ≠ 0 := fun h0 ↦ by
    have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
    exact p.prop.ne_zero (Int.ofNat.inj (hinj (by simpa using h0)))
  have hq0 : φ.symm (((p : ℕ) : ℤ) : Localization.AtPrime P) ≠ 0 :=
    fun h0 ↦ hp0 (φ.symm.injective (h0.trans (map_zero _).symm))
  have hu : IsUnit (((p : ℕ) : ℤ) : Localization.AtPrime P) := by
    simpa using (Ne.isUnit hq0).map φ.toRingHom
  exact hp_not_unit hu

/-- A ring isomorphism `ℤ_{(p)} ≃+* ℤ_{(q)}` forces `p = q`. -/
theorem eq_of_ringEquiv_intLocalized {p q : Nat.Primes}
    (e : Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)}) ≃+*
      Localization.AtPrime (Ideal.span {((q : ℕ) : ℤ)})) : p = q := by
  let Pp := Ideal.span {((p : ℕ) : ℤ)}
  let Pq := Ideal.span {((q : ℕ) : ℤ)}
  have hp_not_unit : ¬ IsUnit (((p : ℕ) : ℤ) : Localization.AtPrime Pp) := by
    rw [← eq_intCast (algebraMap ℤ (Localization.AtPrime Pp)),
      IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Pp) Pp]
    exact fun h ↦ h (Ideal.subset_span rfl)
  have hq_not_unit : ¬ IsUnit (((p : ℕ) : ℤ) : Localization.AtPrime Pq) := fun hu ↦ by
    apply hp_not_unit
    simpa only [map_natCast, map_intCast] using hu.map e.symm.toRingHom
  rw [← eq_intCast (algebraMap ℤ (Localization.AtPrime Pq)),
    IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Pq) Pq] at hq_not_unit
  change ¬ (((p : ℕ) : ℤ) ∉ Pq) at hq_not_unit
  rw [not_not, Ideal.mem_span_singleton] at hq_not_unit
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp
    (Int.ofNat_dvd.mp hq_not_unit)).symm

/-- A ring isomorphism `ZMod (p ^ k) ≃+* ZMod (q ^ m)` with `0 < k` forces `p = q` and `k = m`. -/
theorem eq_of_ringEquiv_zmodPrimePow {p q : Nat.Primes} {k m : ℕ} (hk : 0 < k)
    (e : ZMod ((p : ℕ) ^ k) ≃+* ZMod ((q : ℕ) ^ m)) : p = q ∧ k = m := by
  have hpk : (((p : ℕ) ^ k : ℕ) : ZMod ((q : ℕ) ^ m)) = 0 := by
    have h0 : (((p : ℕ) ^ k : ℕ) : ZMod ((p : ℕ) ^ k)) = 0 := ZMod.natCast_self _
    simpa only [map_natCast] using (congrArg e h0).trans (map_zero e)
  have hqm : (((q : ℕ) ^ m : ℕ) : ZMod ((p : ℕ) ^ k)) = 0 := by
    have h0 : (((q : ℕ) ^ m : ℕ) : ZMod ((q : ℕ) ^ m)) = 0 := ZMod.natCast_self _
    simpa only [map_natCast] using (congrArg e.symm h0).trans (map_zero e.symm)
  have hd1 : (q : ℕ) ^ m ∣ (p : ℕ) ^ k := (ZMod.natCast_eq_zero_iff _ _).mp hpk
  have hd2 : (p : ℕ) ^ k ∣ (q : ℕ) ^ m := (ZMod.natCast_eq_zero_iff _ _).mp hqm
  have hpow : (p : ℕ) ^ k = (q : ℕ) ^ m := Nat.dvd_antisymm hd2 hd1
  have hp_dvd : (p : ℕ) ∣ (q : ℕ) ^ m := (dvd_pow_self (p : ℕ) hk.ne').trans hd2
  have hpq : p = q :=
    Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (p.prop.dvd_of_dvd_pow hp_dvd))
  refine ⟨hpq, ?_⟩
  rw [hpq] at hpow
  exact Nat.pow_right_injective q.prop.two_le hpow

private theorem zmod_point_stalk {R : Type u} [CommRing R] [IsSolid R] {n : ℕ} (hn : 1 ≤ n)
    (φ : R ≃+* ZMod n) (x : PrimeSpectrum R) :
    ∃ (p : Nat.Primes) (k : ℕ), 0 < k ∧
      Nonempty (Localization.AtPrime x.asIdeal ≃+* ZMod ((p : ℕ) ^ k)) := by
  let p := ZMod.primeSpectrumEquiv hn (PrimeSpectrum.comap φ.symm.toRingHom x)
  have hy : PrimeSpectrum.comap φ.symm.toRingHom x = ZMod.primeOfDvd p.2 := by
    rw [← (ZMod.primeSpectrumEquiv hn).symm_apply_apply
      (PrimeSpectrum.comap φ.symm.toRingHom x), ZMod.primeSpectrumEquiv_symm_apply]
  have hk_pos : 0 < n.factorization (p.1 : ℕ) :=
    Nat.Prime.factorization_pos_of_dvd p.1.prop (by omega) p.2
  exact ⟨p.1, n.factorization (p.1 : ℕ), hk_pos,
    ⟨(localizationAtPrimeEquivOfRingEquiv φ x).trans
      (by rw [hy]; exact ZMod.localizationAtPrimeOfDvdEquiv hn p)⟩⟩

private theorem colimit_point_cases {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    {e : Nat.Primes → ℕ} (he : ∀ p ∈ K, 0 < e p) (y : PrimeSpectrum (SolidColimit J K e)) :
    (y = SolidColimit.genericPrime hKJ e ∧
        Nonempty (Localization.AtPrime y.asIdeal ≃+* ℚ)) ∨
      (∃ (p : Nat.Primes) (hp : p ∉ J), y = SolidColimit.primeOfNotMem hKJ e hp ∧
        Nonempty (Localization.AtPrime y.asIdeal ≃+*
          Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)}))) ∨
      (∃ (q : Nat.Primes) (hq : q ∈ K), y = SolidColimit.primeOfMemK J K e hq (he q hq) ∧
        Nonempty (Localization.AtPrime y.asIdeal ≃+* ZMod ((q : ℕ) ^ e q))) := by
  rcases hy : SolidColimit.primeSpectrumEquiv hKJ he y with _ | (p | q)
  · have hy_eq : y = SolidColimit.genericPrime hKJ e := by
      rw [← (SolidColimit.primeSpectrumEquiv hKJ he).symm_apply_apply y, hy,
        SolidColimit.primeSpectrumEquiv_symm_none]
    exact Or.inl ⟨hy_eq, ⟨by rw [hy_eq]; exact SolidColimit.localizationAtGenericPrimeEquiv hKJ e⟩⟩
  · have hy_eq : y = SolidColimit.primeOfNotMem hKJ e p.2 := by
      rw [← (SolidColimit.primeSpectrumEquiv hKJ he).symm_apply_apply y, hy,
        SolidColimit.primeSpectrumEquiv_symm_inl]
    exact Or.inr (Or.inl ⟨p.1, p.2, hy_eq, ⟨by
      rw [hy_eq]; exact SolidColimit.localizationAtPrimeOfNotMemEquiv hKJ e p.2⟩⟩)
  · have hy_eq : y = SolidColimit.primeOfMemK J K e q.2 (he q.1 q.2) := by
      rw [← (SolidColimit.primeSpectrumEquiv hKJ he).symm_apply_apply y, hy,
        SolidColimit.primeSpectrumEquiv_symm_inr]
    exact Or.inr (Or.inr ⟨q.1, q.2, hy_eq, ⟨by
      rw [hy_eq]; exact SolidColimit.localizationAtPrimeOfMemKEquiv J K e q.2 (he q.1 q.2)⟩⟩)

/-- **Stalk Trichotomy for Solid Commutative Rings**: at every prime ideal `x : PrimeSpectrum R` of
a solid commutative ring `R`, the local stalk `Localization.AtPrime x.asIdeal` is ring-isomorphic
to `ℚ`, `Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)})` for some `p : Nat.Primes`, or
`ZMod ((p : ℕ) ^ k)` for some `p : Nat.Primes` and `0 < k`. -/
theorem stalk_trichotomy {R : Type u} [CommRing R] [IsSolid R] (x : PrimeSpectrum R) :
    Nonempty (Localization.AtPrime x.asIdeal ≃+* ℚ) ∨
      (∃ p : Nat.Primes, Nonempty (Localization.AtPrime x.asIdeal ≃+*
        Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)}))) ∨
      (∃ (p : Nat.Primes) (k : ℕ), 0 < k ∧
        Nonempty (Localization.AtPrime x.asIdeal ≃+* ZMod ((p : ℕ) ^ k))) := by
  rcases classification_unified R with ⟨_, h1, ⟨φ⟩⟩ | ⟨_, J, K, e, hKJ, he, ⟨φ⟩⟩
  · exact Or.inr (Or.inr (zmod_point_stalk h1 φ x))
  · have eStalk := localizationAtPrimeEquivOfRingEquiv φ x
    rcases colimit_point_cases hKJ he (PrimeSpectrum.comap φ.symm.toRingHom x) with
      ⟨_, ⟨eQ⟩⟩ | ⟨p, _, _, ⟨eZp⟩⟩ | ⟨q, hq, _, ⟨eZq⟩⟩
    · exact Or.inl ⟨eStalk.trans eQ⟩
    · exact Or.inr (Or.inl ⟨p, ⟨eStalk.trans eZp⟩⟩)
    · exact Or.inr (Or.inr ⟨q, e q, he q hq, ⟨eStalk.trans eZq⟩⟩)

/-- **Exclusive Stalk Trichotomy for Solid Commutative Rings**: at every prime ideal
`x : PrimeSpectrum R` of a solid commutative ring `R`, the local stalk
`Localization.AtPrime x.asIdeal` is ring-isomorphic to **exactly one** of `ℚ`,
`ℤ_{(p)}` for a unique `p : Nat.Primes`, or `ZMod ((p : ℕ) ^ k)` for a unique pair
`(p, k) : Nat.Primes × ℕ` with `0 < k`. -/
theorem stalk_trichotomy_unique {R : Type u} [CommRing R] [IsSolid R] (x : PrimeSpectrum R) :
    (Nonempty (Localization.AtPrime x.asIdeal ≃+* ℚ) ∧
      (∀ p : Nat.Primes, IsEmpty (Localization.AtPrime x.asIdeal ≃+*
        Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)}))) ∧
      (∀ (p : Nat.Primes) (k : ℕ), IsEmpty (Localization.AtPrime x.asIdeal ≃+*
        ZMod ((p : ℕ) ^ k)))) ∨
    ((∃! p : Nat.Primes, Nonempty (Localization.AtPrime x.asIdeal ≃+*
        Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)}))) ∧
      IsEmpty (Localization.AtPrime x.asIdeal ≃+* ℚ) ∧
      (∀ (p : Nat.Primes) (k : ℕ), IsEmpty (Localization.AtPrime x.asIdeal ≃+*
        ZMod ((p : ℕ) ^ k)))) ∨
    ((∃! pk : Nat.Primes × ℕ, 0 < pk.2 ∧
        Nonempty (Localization.AtPrime x.asIdeal ≃+* ZMod ((pk.1 : ℕ) ^ pk.2))) ∧
      IsEmpty (Localization.AtPrime x.asIdeal ≃+* ℚ) ∧
      (∀ p : Nat.Primes, IsEmpty (Localization.AtPrime x.asIdeal ≃+*
        Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)})))) := by
  rcases stalk_trichotomy x with hQ | ⟨p, hZp⟩ | ⟨p, k, hk, hZq⟩
  · obtain ⟨eQ⟩ := hQ
    refine Or.inl ⟨⟨eQ⟩, fun p ↦ ⟨fun e ↦ (not_ringEquiv_rat_intLocalized p).false
        (eQ.symm.trans e)⟩,
      fun p k ↦ ⟨fun e ↦ (not_ringEquiv_rat_zmod p k).false (eQ.symm.trans e)⟩⟩
  · obtain ⟨eZp⟩ := hZp
    refine Or.inr (Or.inl ⟨⟨p, ⟨eZp⟩, fun q ⟨eZq⟩ ↦ eq_of_ringEquiv_intLocalized
        (eZq.symm.trans eZp)⟩,
      ⟨fun e ↦ (not_ringEquiv_rat_intLocalized p).false (e.symm.trans eZp)⟩,
      fun q k ↦ ⟨fun e ↦ (not_ringEquiv_intLocalized_zmod p q k).false (eZp.symm.trans e)⟩⟩)
  · obtain ⟨eZq⟩ := hZq
    refine Or.inr (Or.inr ⟨⟨(p, k), ⟨hk, ⟨eZq⟩⟩, fun ⟨q, m⟩ ⟨hm, ⟨eZm⟩⟩ ↦ ?_⟩,
      ⟨fun e ↦ (not_ringEquiv_rat_zmod p k).false (e.symm.trans eZq)⟩,
      fun q ↦ ⟨fun e ↦ (not_ringEquiv_intLocalized_zmod q p k).false (e.symm.trans eZq)⟩⟩)
    have hpk := eq_of_ringEquiv_zmodPrimePow hm (eZm.symm.trans eZq)
    exact Prod.ext hpk.1 hpk.2

/-- Every point `x : PrimeSpectrum R` of a solid commutative ring whose stalk is ring-isomorphic to
`ZMod (p ^ k)` is an open singleton. -/
theorem isOpen_singleton_of_zmodStalk {R : Type u} [CommRing R] [IsSolid R]
    {x : PrimeSpectrum R} {p : Nat.Primes} {k : ℕ}
    (hstalk : Nonempty (Localization.AtPrime x.asIdeal ≃+* ZMod ((p : ℕ) ^ k))) :
    IsOpen ({x} : Set (PrimeSpectrum R)) := by
  obtain ⟨ψ⟩ := hstalk
  rcases classification_unified R with ⟨_, h1, ⟨φ⟩⟩ | ⟨_, J, K, e, hKJ, he, ⟨φ⟩⟩
  · have _ : DiscreteTopology (PrimeSpectrum (ZMod (ringChar R))) :=
      ZMod.discreteTopology_primeSpectrum h1
    let h := PrimeSpectrum.homeomorphOfRingEquiv φ
    have hsingleton : ({x} : Set (PrimeSpectrum R)) = h ⁻¹' {h x} := by
      ext z; simp [h.injective.eq_iff]
    rw [hsingleton]; exact (isOpen_discrete _).preimage h.continuous
  · let h := PrimeSpectrum.homeomorphOfRingEquiv φ
    have eStalk : Localization.AtPrime (h x).asIdeal ≃+* ZMod ((p : ℕ) ^ k) :=
      (localizationAtPrimeEquivOfRingEquiv φ x).symm.trans ψ
    rcases colimit_point_cases hKJ he (h x) with ⟨_, ⟨eQ⟩⟩ | ⟨p', _, _, ⟨eZp⟩⟩ | ⟨q, hq, hy, -⟩
    · exact False.elim ((not_ringEquiv_rat_zmod p k).false (eQ.symm.trans eStalk))
    · exact False.elim ((not_ringEquiv_intLocalized_zmod p' p k).false (eZp.symm.trans eStalk))
    · have hsingleton : ({x} : Set (PrimeSpectrum R)) = h ⁻¹' {h x} := by
        ext z; simp [h.injective.eq_iff]
      rw [hsingleton, hy]
      exact (SolidColimit.isClopen_singleton_primeOfMemK J K e hq (he q hq)).2.preimage
        h.continuous

/-- Every open subset `U ⊆ PrimeSpectrum R` of a solid commutative ring containing a point whose
stalk is ring-isomorphic to `ℚ` has finite complement `Uᶜ.Finite`. -/
theorem compl_finite_of_isOpen_of_ratStalk {R : Type u} [CommRing R] [IsSolid R]
    {U : Set (PrimeSpectrum R)} (hU : IsOpen U) {x : PrimeSpectrum R} (hx : x ∈ U)
    (hstalk : Nonempty (Localization.AtPrime x.asIdeal ≃+* ℚ)) :
    Uᶜ.Finite := by
  obtain ⟨ψ⟩ := hstalk
  rcases classification_unified R with ⟨_, h1, ⟨φ⟩⟩ | ⟨_, J, K, e, hKJ, he, ⟨φ⟩⟩
  · obtain ⟨q, k, _, ⟨eZ⟩⟩ := zmod_point_stalk h1 φ x
    exact False.elim ((not_ringEquiv_rat_zmod q k).false (ψ.symm.trans eZ))
  · let h := PrimeSpectrum.homeomorphOfRingEquiv φ
    have eStalk : ℚ ≃+* Localization.AtPrime (h x).asIdeal :=
      ψ.symm.trans (localizationAtPrimeEquivOfRingEquiv φ x)
    rcases colimit_point_cases hKJ he (h x) with ⟨hy, -⟩ | ⟨p', _, _, ⟨eZp⟩⟩ | ⟨q, _, _, ⟨eZq⟩⟩
    · have hgen_in : SolidColimit.genericPrime hKJ e ∈ h.symm ⁻¹' U := by
        change h.symm _ ∈ U; rw [← hy, h.symm_apply_apply]; exact hx
      have hfin_V : (h.symm ⁻¹' U)ᶜ.Finite :=
        (SolidColimit.isOpen_iff_of_genericPrime_mem hKJ he hgen_in).mp
          (hU.preimage h.symm.continuous)
      have heq : Uᶜ = h.symm '' (h.symm ⁻¹' U)ᶜ := by
        ext z; simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_preimage]
        exact ⟨fun hz ↦ ⟨h z, by simpa using hz, h.symm_apply_apply z⟩,
          fun ⟨_, hw, hwz⟩ ↦ hwz ▸ hw⟩
      rw [heq]; exact hfin_V.image _
    · exact False.elim ((not_ringEquiv_rat_intLocalized p').false (eStalk.trans eZp))
    · exact False.elim ((not_ringEquiv_rat_zmod q (e q)).false (eStalk.trans eZq))

/-- Every open subset `U ⊆ PrimeSpectrum R` of a solid commutative ring containing a point whose
stalk is ring-isomorphic to `ℤ_{(p)}` also contains a point whose stalk is ring-isomorphic to `ℚ`.
-/
theorem ratStalk_mem_of_isOpen_of_intLocalizedStalk {R : Type u} [CommRing R] [IsSolid R]
    {U : Set (PrimeSpectrum R)} (hU : IsOpen U) {x : PrimeSpectrum R} (hx : x ∈ U)
    {p : Nat.Primes}
    (hstalk : Nonempty (Localization.AtPrime x.asIdeal ≃+*
      Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)}))) :
    ∃ z ∈ U, Nonempty (Localization.AtPrime z.asIdeal ≃+* ℚ) := by
  obtain ⟨ψ⟩ := hstalk
  rcases classification_unified R with ⟨_, h1, ⟨φ⟩⟩ | ⟨_, J, K, e, hKJ, he, ⟨φ⟩⟩
  · obtain ⟨q, k, _, ⟨eZ⟩⟩ := zmod_point_stalk h1 φ x
    exact False.elim ((not_ringEquiv_intLocalized_zmod p q k).false (ψ.symm.trans eZ))
  · let h := PrimeSpectrum.homeomorphOfRingEquiv φ
    have eStalk : Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)}) ≃+*
        Localization.AtPrime (h x).asIdeal :=
      ψ.symm.trans (localizationAtPrimeEquivOfRingEquiv φ x)
    rcases colimit_point_cases hKJ he (h x) with ⟨_, ⟨eQ⟩⟩ | ⟨p', hp', hy, -⟩ | ⟨q, _, _, ⟨eZq⟩⟩
    · exact False.elim ((not_ringEquiv_rat_intLocalized p).false (eQ.symm.trans eStalk.symm))
    · let g := h.symm (SolidColimit.genericPrime hKJ e)
      have hy_in : h x ∈ h.symm ⁻¹' U := by
        change h.symm (h x) ∈ U; rw [h.symm_apply_apply]; exact hx
      have hg_in : g ∈ U := by
        by_contra hgen
        have hopen : IsOpen (h.symm ⁻¹' U) := hU.preimage h.symm.continuous
        obtain ⟨q, hq, hxq⟩ :=
          (SolidColimit.isOpen_iff_of_genericPrime_notMem hKJ he hgen).mp hopen (h x) hy_in
        have hcontra := congrArg (SolidColimit.primeSpectrumEquiv hKJ he) (hy.symm.trans hxq)
        rw [← SolidColimit.primeSpectrumEquiv_symm_inl hKJ he ⟨p', hp'⟩,
          ← SolidColimit.primeSpectrumEquiv_symm_inr hKJ he ⟨q, hq⟩,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hcontra
        exact absurd hcontra (by simp)
      have hhg : PrimeSpectrum.comap φ.symm.toRingHom g = SolidColimit.genericPrime hKJ e :=
        h.apply_symm_apply _
      exact ⟨g, hg_in, ⟨(localizationAtPrimeEquivOfRingEquiv φ g).trans
        (by rw [hhg]; exact SolidColimit.localizationAtGenericPrimeEquiv hKJ e)⟩⟩
    · exact False.elim ((not_ringEquiv_intLocalized_zmod p q (e q)).false (eStalk.trans eZq))

end IsSolid

end Ring

end PaperLib
