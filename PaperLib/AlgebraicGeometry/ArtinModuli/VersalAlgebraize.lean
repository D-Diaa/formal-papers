module

public import PaperLib.AlgebraicGeometry.ArtinModuli.FilteredColimit
public import PaperLib.AlgebraicGeometry.ArtinModuli.FilteredSyzygy
public import PaperLib.AlgebraicGeometry.ArtinModuli.FormalHull
public import PaperLib.AlgebraicGeometry.ArtinModuli.HenselNeighbourhood

/-!
# Algebraization of Formal Versal Hulls for Algebraic Stacks

Given a limit-preserving groupoid stack `𝒳 : SchPseudofunctor.{u}`, a formal versal hull
`V : StackFormalVersalHull 𝒳 x₀` at a finite-field point `x₀ ∈ 𝒳(Spec k)`, and Artin approximation
(`ArtinApproxProp`) over `henselPolyRing`, constructs a finite-type `ℤ`-algebra `B₁`, a prime
`𝔭₁ : PrimeSpectrum B₁`, an object `x₁ ∈ 𝒳(Spec B₁)`, and a residue field isomorphism
`e : k ≃+* κ(𝔭₁)` with `x₁` formally versal at `𝔭₁` and restricting to `e^* x₀`.

## Main declarations

- `TauCeti.AlgebraicGeometry.ArtinApproxProp`,
  `TauCeti.AlgebraicGeometry.exists_finiteType_versal_of_formalVersalHull`.
-/

@[expose] public section

open CategoryTheory Limits Opposite IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TauCeti.Deformation
open TauCeti.Deformation.ArtinLocalAlg
open PaperLib.AlgebraicGeometry.ArtinModuli

attribute [local instance] uliftCategory

/-! ### 1. Artin Approximation Interface and Basic Local Helpers -/

section BasicHelpers

/-- **Artin approximation interface** over unramified Cohen rings: every homomorphism from a
finitely presented `MvPolynomial (Fin d) C.base`-algebra `E` into `MvPowerSeries (Fin d) C.ring`
can be approximated modulo `𝔪^N` by a homomorphism into an étale neighbourhood `B` of
`(polyLocRing C.dvr d, 𝔪)`. -/
def ArtinApproxProp : Prop :=
  ∀ {k : Type u} [Field k] [Finite k]
    (C : PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing k) (d N : ℕ)
    {E : Type u} [CommRing E] [Algebra (MvPolynomial (Fin d) C.base) E]
    [Algebra.FinitePresentation (MvPolynomial (Fin d) C.base) E]
    (α : E →+* MvPowerSeries (Fin d) C.ring),
    α.comp (algebraMap (MvPolynomial (Fin d) C.base) E) =
      (polyToSeries C.dvr C.ring d).comp (MvPolynomial.map (algebraMap C.base C.dvr)) →
    ∃ (B : TauCeti.Henselization.Neighbourhood.{u, u} (maximalIdeal (polyLocRing C.dvr d)))
      (φ : E →+* B.obj),
      φ.comp (algebraMap (MvPolynomial (Fin d) C.base) E) =
        (algebraMap (polyLocRing C.dvr d) B.obj).comp
          ((algebraMap (MvPolynomial (Fin d) C.dvr) (polyLocRing C.dvr d)).comp
            (MvPolynomial.map (algebraMap C.base C.dvr))) ∧
      ∀ e : E,
        henselToSeries C.dvr C.ring d
          (TauCeti.Henselization.stage (maximalIdeal (polyLocRing C.dvr d)) B (φ e)) - α e ∈
          maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N

private lemma ker_artin_augmentation {k : Type u} [Field k] (A : ArtinLocalAlg.{0, u} ℤ k) :
    RingHom.ker A.augmentation.toRingHom = maximalIdeal A.obj.left := by
  have hmax : (RingHom.ker A.augmentation.toRingHom).IsMaximal := by
    have hfield : IsField (A.obj.left ⧸ RingHom.ker A.augmentation.toRingHom) :=
      (RingHom.quotientKerEquivOfSurjective A.augmentation_surjective).toMulEquiv.isField
        (Field.toIsField k)
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hfield
  exact IsLocalRing.eq_maximalIdeal hmax

private lemma maximalIdeal_pow_eq_bot_of_surj {k : Type u} [Field k]
    {A' A : ArtinLocalAlg.{0, u} ℤ k} (π : A' ⟶ A)
    (hπ : Function.Surjective π.hom.left.hom) {m : ℕ}
    (hm : maximalIdeal A'.obj.left ^ m = ⊥) :
    maximalIdeal A.obj.left ^ m = ⊥ := by
  have hker_le : RingHom.ker π.hom.left.hom.toRingHom ≤ maximalIdeal A'.obj.left := by
    intro x hx
    rw [← ker_artin_augmentation A', RingHom.mem_ker]
    have h := ArtinLocalAlg.augmentation_hom_apply π x
    have h0 : π.hom.left.hom x = 0 := RingHom.mem_ker.mp hx
    change A'.augmentation x = 0
    rw [← h, h0, map_zero]
  have hmax_map : (maximalIdeal A'.obj.left).map π.hom.left.hom.toRingHom =
      maximalIdeal A.obj.left := by
    apply IsLocalRing.eq_maximalIdeal
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le hπ hker_le
  rw [← hmax_map, ← Ideal.map_pow, hm, Ideal.map_bot]

private lemma ker_factor_sup_pow {S : Type u} [CommRing S] [IsLocalRing S]
    {H : Ideal S} (hH : H ≤ maximalIdeal S) (k : ℕ) :
    let _ : IsLocalRing (S ⧸ H) := isLocalRing_quotient_of_le_maximalIdeal hH
    RingHom.ker (Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ k)) =
      maximalIdeal (S ⧸ H) ^ k := by
  intro _
  have hmax : maximalIdeal (S ⧸ H) = (maximalIdeal S).map (Ideal.Quotient.mk H) :=
    (IsLocalRing.eq_maximalIdeal (isMaximal_map_maximalIdeal_quotient hH)).symm
  rw [hmax, ← Ideal.map_pow]
  ext y
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, Submodule.mem_sup]
  constructor
  · rintro ⟨h, hh, m, hm, rfl⟩
    refine ⟨m, hm, ?_⟩
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hh, zero_add]
  · rintro ⟨m, hm, hms⟩
    have hdiff : s - m ∈ H := Ideal.Quotient.eq.mp hms.symm
    exact ⟨s - m, hdiff, m, hm, by ring⟩

private lemma smod_pow_iff_sub_mem {R : Type u} [CommRing R] (I : Ideal R) (n : ℕ) (x y : R) :
    x ≡ y [SMOD (I ^ n • (⊤ : Submodule R R))] ↔ x - y ∈ I ^ n := by
  have htop : (I ^ n • (⊤ : Submodule R R) : Submodule R R) = I ^ n := by
    change (I ^ n : Ideal R) * (⊤ : Ideal R) = I ^ n
    exact Ideal.mul_top _
  rw [htop, SModEq.sub_mem]

private lemma exists_adic_limit_ringHom {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    {H : Ideal S} (hH : H ≤ maximalIdeal S) {N : ℕ}
    (θn : ∀ n : ℕ, R →+* S ⧸ (H ⊔ maximalIdeal S ^ (N + n)))
    (hcompat : ∀ n : ℕ,
      (Ideal.Quotient.factor (sup_le_sup_left
        (Ideal.pow_le_pow_right (Nat.le_succ (N + n))) H)).comp (θn (n + 1)) = θn n) :
    ∃ θ : R →+* S ⧸ H, ∀ n : ℕ,
      (Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n))).comp θ = θn n := by
  classical
  let _ : IsLocalRing (S ⧸ H) := isLocalRing_quotient_of_le_maximalIdeal hH
  have hH_ne : H ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hH
  have : IsAdicComplete (maximalIdeal (S ⧸ H)) (S ⧸ H) :=
    isAdicComplete_quotient_maximalIdeal H hH_ne
  let 𝔪H := maximalIdeal (S ⧸ H)
  have hfac_sub : ∀ (n : ℕ) (x y : S ⧸ H),
      Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n)) x =
        Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n)) y →
      x - y ∈ 𝔪H ^ (N + n) := by
    intro n x y hxy
    have hker : x - y ∈ RingHom.ker
        (Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n))) := by
      rw [RingHom.mem_ker, map_sub, hxy, sub_self]
    rwa [ker_factor_sup_pow hH (N + n)] at hker
  have hlift : ∀ (r : R) (n : ℕ), ∃ x : S ⧸ H,
      Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n)) x = θn n r := by
    intro r n
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (θn n r)
    exact ⟨Ideal.Quotient.mk H s, by rw [Ideal.Quotient.factor_mk, hs]⟩
  have hlim : ∀ r : R, ∃ L : S ⧸ H, ∀ n : ℕ,
      Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n)) L = θn n r := by
    intro r
    choose seq hseq using hlift r
    have hstep : ∀ n : ℕ, seq (n + 1) - seq n ∈ 𝔪H ^ n := by
      intro n
      have h1 : Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n))
          (seq (n + 1)) = θn n r := by
        have hc := DFunLike.congr_fun (hcompat n) r
        rw [RingHom.comp_apply, ← hseq (n + 1)] at hc
        simpa only [← RingHom.comp_apply, Ideal.Quotient.factor_comp] using hc
      exact Ideal.pow_le_pow_right (Nat.le_add_left n N) (hfac_sub n _ _ (h1.trans (hseq n).symm))
    have hcauchy : ∀ {m n : ℕ}, m ≤ n →
        seq m ≡ seq n [SMOD (𝔪H ^ m • (⊤ : Submodule (S ⧸ H) (S ⧸ H)))] := by
      intro m n hmn
      rw [smod_pow_iff_sub_mem]
      induction hmn with
      | refl => rw [sub_self]; exact Ideal.zero_mem _
      | @step k hmk ih =>
        have hEq : seq m - seq (k + 1) = (seq m - seq k) - (seq (k + 1) - seq k) := by ring
        rw [hEq]
        exact Ideal.sub_mem _ ih (Ideal.pow_le_pow_right hmk (hstep k))
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := 𝔪H) seq hcauchy
    refine ⟨L, fun n ↦ ?_⟩
    have hsub : seq (N + n) - L ∈ 𝔪H ^ (N + n) := (smod_pow_iff_sub_mem 𝔪H _ _ _).mp (hL (N + n))
    have hker : seq (N + n) - L ∈ RingHom.ker
        (Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n))) := by
      rwa [ker_factor_sup_pow hH (N + n)]
    have hEq1 : Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n))
        (seq (N + n)) =
        Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n)) L :=
      sub_eq_zero.mp (by rw [← map_sub]; exact RingHom.mem_ker.mp hker)
    have hEq2 : ∀ j : ℕ,
        Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n)) (seq (n + j)) =
          θn n r := by
      intro j
      induction j with
      | zero => exact hseq n
      | succ j ih =>
        have h1 : Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + (n + j)))
            (seq (n + j + 1)) = θn (n + j) r := by
          have hc := DFunLike.congr_fun (hcompat (n + j)) r
          rw [RingHom.comp_apply, ← hseq (n + j + 1)] at hc
          simpa only [← RingHom.comp_apply, Ideal.Quotient.factor_comp] using hc
        have hle : H ⊔ maximalIdeal S ^ (N + (n + j)) ≤ H ⊔ maximalIdeal S ^ (N + n) :=
          sup_le_sup_left (Ideal.pow_le_pow_right (by omega)) H
        have h2 := congrArg (Ideal.Quotient.factor hle) (h1.trans (hseq (n + j)).symm)
        have h3 : (Ideal.Quotient.factor hle).comp
            (Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + (n + j)))) =
            Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n)) :=
          Ideal.Quotient.factor_comp _ _
        change (Ideal.Quotient.factor hle)
            (Ideal.Quotient.factor _ (seq (n + j + 1))) =
            (Ideal.Quotient.factor hle) (Ideal.Quotient.factor _ (seq (n + j))) at h2
        rw [← RingHom.comp_apply, ← RingHom.comp_apply, h3] at h2
        exact h2.trans ih
    rw [← hEq1, show seq (N + n) = seq (n + N) from congrArg seq (Nat.add_comm N n)]
    exact hEq2 N
  choose θFun hθFun using hlim
  have heq_of_fac : ∀ {x y : S ⧸ H},
      (∀ n : ℕ, Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n)) x =
        Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ maximalIdeal S ^ (N + n)) y) → x = y := by
    intro x y hxy
    have h0 : x - y = 0 := IsHausdorff.haus' (I := 𝔪H) (x - y) fun n ↦ by
      rw [smod_pow_iff_sub_mem, sub_zero]
      exact Ideal.pow_le_pow_right (Nat.le_add_left n N) (hfac_sub n x y (hxy n))
    exact sub_eq_zero.mp h0
  refine ⟨
    { toFun := θFun
      map_one' := heq_of_fac fun n ↦ by rw [hθFun 1 n, map_one, map_one]
      map_mul' := fun a b ↦ heq_of_fac fun n ↦ by
        rw [hθFun (a * b) n, map_mul, map_mul, hθFun a n, hθFun b n]
      map_zero' := heq_of_fac fun n ↦ by rw [hθFun 0 n, map_zero, map_zero]
      map_add' := fun a b ↦ heq_of_fac fun n ↦ by
        rw [hθFun (a + b) n, map_add, map_add, hθFun a n, hθFun b n] },
    fun n ↦ RingHom.ext fun r ↦ hθFun r n⟩

end BasicHelpers

/-! ### 2. Quotient Localization and Quotient-Power Bijections -/

section QuotientLocalizationEquiv

/-- Packaged quotient-localization comparison data for `B₁ = B₀ ⧸ I₀` at `𝔭₁ = 𝔭₀ ⧸ I₀`
against `S ⧸ (H ⊔ 𝔪^k)`. -/
private structure QuotLocData {B₀ S : Type u} [CommRing B₀] [CommRing S] [IsLocalRing S]
    (𝔭₀ : PrimeSpectrum B₀) (compS : Localization.AtPrime 𝔭₀.asIdeal →+* S)
    (I₀ : Ideal B₀) (H : Ideal S) where
  𝔭₁ : PrimeSpectrum (B₀ ⧸ I₀)
  ePow : ∀ k : ℕ,
    (Localization.AtPrime 𝔭₁.asIdeal ⧸ maximalIdeal (Localization.AtPrime 𝔭₁.asIdeal) ^ k) ≃+*
      (S ⧸ (H ⊔ maximalIdeal S ^ k))
  ρRing : ∀ k : ℕ, (B₀ ⧸ I₀) →+* (S ⧸ (H ⊔ maximalIdeal S ^ k))
  ρRing_eq : ∀ (k : ℕ) (b : B₀ ⧸ I₀),
    ρRing k b = ePow k (Ideal.Quotient.mk _ (algebraMap (B₀ ⧸ I₀)
      (Localization.AtPrime 𝔭₁.asIdeal) b))
  ρRing_mk : ∀ (k : ℕ) (a : B₀),
    ρRing k (Ideal.Quotient.mk I₀ a) =
      Ideal.Quotient.mk (H ⊔ maximalIdeal S ^ k)
        (compS (algebraMap B₀ (Localization.AtPrime 𝔭₀.asIdeal) a))
  ρRing_compat : ∀ {k₁ k₂ : ℕ} (h : k₂ ≤ k₁),
    (Ideal.Quotient.factor (sup_le_sup_left (Ideal.pow_le_pow_right h) H)).comp (ρRing k₁) =
      ρRing k₂

private noncomputable def mkQuotLocData {B₀ S : Type u} [CommRing B₀] [CommRing S] [IsLocalRing S]
    (𝔭₀ : PrimeSpectrum B₀) (compS : Localization.AtPrime 𝔭₀.asIdeal →+* S)
    [IsLocalHom compS]
    (hbij₀ : ∀ k : ℕ, Function.Bijective
      (Ideal.quotientMap (I := maximalIdeal (Localization.AtPrime 𝔭₀.asIdeal) ^ k)
        (maximalIdeal S ^ k) compS
        ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
          (IsLocalRing.map_maximalIdeal_le compS)) k).trans (Ideal.le_comap_pow _ k))))
    (I₀ : Ideal B₀) (H : Ideal S)
    (hI₀_map : (I₀.map (algebraMap B₀ (Localization.AtPrime 𝔭₀.asIdeal))).map compS = H)
    (hH_le : H ≤ maximalIdeal S) :
    QuotLocData 𝔭₀ compS I₀ H := by
  let L₀ := Localization.AtPrime 𝔭₀.asIdeal
  let B₁ := B₀ ⧸ I₀
  let qB : B₀ →+* B₁ := Ideal.Quotient.mk I₀
  have hI₀_le : I₀ ≤ 𝔭₀.asIdeal := by
    intro a ha
    have hmemS : compS (algebraMap B₀ L₀ a) ∈ maximalIdeal S :=
      hH_le (hI₀_map ▸ Ideal.mem_map_of_mem compS (Ideal.mem_map_of_mem _ ha))
    have hmemL₀ : algebraMap B₀ L₀ a ∈ maximalIdeal L₀ := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmemS ⊢
      intro hu; exact hmemS (hu.map compS)
    have hcomap : (maximalIdeal L₀).comap (algebraMap B₀ L₀) = 𝔭₀.asIdeal :=
      IsLocalization.AtPrime.under_maximalIdeal L₀ 𝔭₀.asIdeal
    rw [← hcomap, Ideal.mem_comap]
    exact hmemL₀
  have h𝔭₁_prime : (𝔭₀.asIdeal.map qB).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  let 𝔭₁ : PrimeSpectrum B₁ := ⟨𝔭₀.asIdeal.map qB, h𝔭₁_prime⟩
  have h𝔭₁_comap : 𝔭₁.asIdeal.comap qB = 𝔭₀.asIdeal := by
    change (𝔭₀.asIdeal.map qB).comap qB = 𝔭₀.asIdeal
    rw [Ideal.comap_map_of_surjective qB Ideal.Quotient.mk_surjective]
    change 𝔭₀.asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk I₀) = 𝔭₀.asIdeal
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr hI₀_le
  let L₁ := Localization.AtPrime 𝔭₁.asIdeal
  have hunits : ∀ s : 𝔭₀.asIdeal.primeCompl, IsUnit (algebraMap B₁ L₁ (qB s.1)) := by
    intro s
    have hs : qB s.1 ∈ 𝔭₁.asIdeal.primeCompl := by
      intro hmem
      have : s.1 ∈ 𝔭₁.asIdeal.comap qB := hmem
      rw [h𝔭₁_comap] at this
      exact s.2 this
    exact IsLocalization.map_units L₁ ⟨qB s.1, hs⟩
  let locQ : L₀ →+* L₁ := IsLocalization.lift (M := 𝔭₀.asIdeal.primeCompl)
    (g := (algebraMap B₁ L₁).comp qB) hunits
  have hlocQ_alg : ∀ a : B₀, locQ (algebraMap B₀ L₀ a) = algebraMap B₁ L₁ (qB a) := fun a ↦
    IsLocalization.lift_eq (M := 𝔭₀.asIdeal.primeCompl) hunits a
  have hlocQ_surj : Function.Surjective locQ := by
    intro z
    obtain ⟨⟨b, ⟨t, ht⟩⟩, hz⟩ := IsLocalization.surj 𝔭₁.asIdeal.primeCompl z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
    have hs : s ∈ 𝔭₀.asIdeal.primeCompl := by
      intro hmem; exact ht (Ideal.mem_map_of_mem qB hmem)
    refine ⟨IsLocalization.mk' L₀ a ⟨s, hs⟩, ?_⟩
    apply (hunits ⟨s, hs⟩).mul_right_cancel
    rw [hz, ← hlocQ_alg s, ← map_mul, IsLocalization.mk'_spec, hlocQ_alg a]
  let J₀ : Ideal L₀ := I₀.map (algebraMap B₀ L₀)
  have hker_locQ : RingHom.ker locQ = J₀ := by
    refine le_antisymm ?_ ?_
    · intro z hz
      obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj 𝔭₀.asIdeal.primeCompl z
      dsimp only at hzs
      have h0 : algebraMap B₁ L₁ (qB a) = 0 := by
        have h1 := congrArg locQ hzs
        rw [map_mul, RingHom.mem_ker.mp hz, zero_mul, hlocQ_alg a] at h1
        exact h1.symm
      obtain ⟨⟨t, ht⟩, hta⟩ := (IsLocalization.map_eq_zero_iff 𝔭₁.asIdeal.primeCompl L₁ _).mp h0
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
      have hr : r ∈ 𝔭₀.asIdeal.primeCompl := fun hmem ↦ ht (Ideal.mem_map_of_mem qB hmem)
      have hra : r * a ∈ I₀ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa only [map_mul] using hta
      have hmul : algebraMap B₀ L₀ (r * s.1) * z = algebraMap B₀ L₀ (r * a) := by
        rw [map_mul, map_mul, mul_assoc, mul_comm (algebraMap B₀ L₀ s.1) z, hzs]
      have hu : IsUnit (algebraMap B₀ L₀ (r * s.1)) :=
        IsLocalization.map_units L₀ ⟨r * s.1, 𝔭₀.asIdeal.primeCompl.mul_mem hr s.2⟩
      obtain ⟨u, huEq⟩ := hu
      have hz_eq : z = (u⁻¹ : L₀ˣ) * algebraMap B₀ L₀ (r * a) := by
        apply u.isUnit.mul_left_cancel
        rw [huEq, hmul, ← mul_assoc, ← huEq, Units.mul_inv, one_mul]
      rw [hz_eq]
      exact J₀.mul_mem_left _ (Ideal.mem_map_of_mem _ hra)
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, hlocQ_alg a, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
        map_zero]
  have hlocQ_max : (maximalIdeal L₀).map locQ = maximalIdeal L₁ := by
    apply IsLocalRing.eq_maximalIdeal
    refine Ideal.IsMaximal.map_of_surjective_of_ker_le hlocQ_surj ?_
    have hcomap : (maximalIdeal L₀).comap (algebraMap B₀ L₀) = 𝔭₀.asIdeal :=
      IsLocalization.AtPrime.under_maximalIdeal L₀ 𝔭₀.asIdeal
    rw [hker_locQ, Ideal.map_le_iff_le_comap, hcomap]
    exact hI₀_le
  have hJ₀_approx : ∀ (k : ℕ) (h : S), h ∈ H →
      ∃ j ∈ J₀, compS j - h ∈ maximalIdeal S ^ k := by
    intro k h hh
    rw [← hI₀_map, Ideal.map] at hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, hj, by rw [sub_self]; exact Ideal.zero_mem _⟩
    · exact ⟨0, J₀.zero_mem, by rw [map_zero, sub_self]; exact Ideal.zero_mem _⟩
    · rintro h₁ h₂ _ _ ⟨j₁, hj₁, h₁k⟩ ⟨j₂, hj₂, h₂k⟩
      refine ⟨j₁ + j₂, J₀.add_mem hj₁ hj₂, ?_⟩
      have hEq : compS (j₁ + j₂) - (h₁ + h₂) =
          (compS j₁ - h₁) + (compS j₂ - h₂) := by
        rw [map_add]; ring
      rw [hEq]
      exact Ideal.add_mem _ h₁k h₂k
    · rintro s h₁ _ ⟨j₁, hj₁, h₁k⟩
      obtain ⟨q, hq⟩ := (hbij₀ k).2 (Ideal.Quotient.mk (maximalIdeal S ^ k) s)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hq
      refine ⟨a * j₁, J₀.mul_mem_left a hj₁, ?_⟩
      have hEq : compS (a * j₁) - s • h₁ =
          (compS a - s) * compS j₁ + s * (compS j₁ - h₁) := by
        rw [map_mul, smul_eq_mul]; ring
      rw [hEq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hq) (Ideal.mul_mem_left _ _ h₁k)
  let eL₁ : (L₀ ⧸ J₀) ≃+* L₁ :=
    (Ideal.quotEquivOfEq hker_locQ.symm).trans (RingHom.quotientKerEquivOfSurjective hlocQ_surj)
  have heL₁_mk : ∀ x : L₀, eL₁ (Ideal.Quotient.mk J₀ x) = locQ x := fun _ ↦ rfl
  let fPowRaw (k : ℕ) : L₁ →+* (S ⧸ (H ⊔ maximalIdeal S ^ k)) :=
    (Ideal.Quotient.lift J₀ ((Ideal.Quotient.mk (H ⊔ maximalIdeal S ^ k)).comp compS)
      (fun j hj ↦ by
        change Ideal.Quotient.mk (H ⊔ maximalIdeal S ^ k) (compS j) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Submodule.mem_sup_left (hI₀_map ▸ Ideal.mem_map_of_mem compS hj))).comp
      eL₁.symm.toRingHom
  have hfPowRaw_locQ : ∀ (k : ℕ) (x : L₀),
      fPowRaw k (locQ x) = Ideal.Quotient.mk (H ⊔ maximalIdeal S ^ k) (compS x) := by
    intro k x
    dsimp only [fPowRaw]
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      ← heL₁_mk x, eL₁.symm_apply_apply, Ideal.Quotient.lift_mk]
    rfl
  have hfPowRaw_ker : ∀ k : ℕ, maximalIdeal L₁ ^ k ≤ RingHom.ker (fPowRaw k) := by
    intro k
    rw [← hlocQ_max, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, hfPowRaw_locQ k x, Ideal.Quotient.eq_zero_iff_mem]
    have hcomp_pow : (maximalIdeal L₀ ^ k).map compS ≤ maximalIdeal S ^ k := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le compS) k
    exact Submodule.mem_sup_right (hcomp_pow (Ideal.mem_map_of_mem compS hx))
  let fPow (k : ℕ) : (L₁ ⧸ maximalIdeal L₁ ^ k) →+* (S ⧸ (H ⊔ maximalIdeal S ^ k)) :=
    Ideal.Quotient.lift (maximalIdeal L₁ ^ k) (fPowRaw k) (fun y hy ↦ hfPowRaw_ker k hy)
  have hfPow_bij : ∀ k : ℕ, Function.Bijective (fPow k) := by
    intro k
    constructor
    · refine (injective_iff_map_eq_zero (fPow k)).mpr fun q hq ↦ ?_
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨x, rfl⟩ := hlocQ_surj y
      change fPowRaw k (locQ x) = 0 at hq
      rw [hfPowRaw_locQ k x, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup] at hq
      rcases hq with ⟨h, hh, m, hm, hEq⟩
      obtain ⟨j, hj, hjh⟩ := hJ₀_approx k h hh
      have hdiff : compS (x - j) ∈ maximalIdeal S ^ k := by
        have hrew : compS (x - j) = m - (compS j - h) := by
          rw [map_sub, ← hEq]; ring
        rw [hrew]
        exact Ideal.sub_mem _ hm hjh
      have hq0 : Ideal.quotientMap (I := maximalIdeal L₀ ^ k) (maximalIdeal S ^ k) compS
          ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
            (IsLocalRing.map_maximalIdeal_le compS)) k).trans (Ideal.le_comap_pow _ k))
          (Ideal.Quotient.mk (maximalIdeal L₀ ^ k) (x - j)) = 0 := by
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact hdiff
      have hxj : x - j ∈ maximalIdeal L₀ ^ k :=
        Ideal.Quotient.eq_zero_iff_mem.mp ((hbij₀ k).1 (hq0.trans (map_zero _).symm))
      have hloc_mem : locQ x ∈ maximalIdeal L₁ ^ k := by
        have hlj : locQ j = 0 := RingHom.mem_ker.mp (hker_locQ.symm ▸ hj)
        have hlx : locQ x = locQ (x - j) := by rw [map_sub, hlj, sub_zero]
        rw [hlx, ← hlocQ_max, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem locQ hxj
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hloc_mem
    · intro q
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨q₀, hq₀⟩ := (hbij₀ k).2 (Ideal.Quotient.mk (maximalIdeal S ^ k) s)
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q₀
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hq₀
      refine ⟨Ideal.Quotient.mk (maximalIdeal L₁ ^ k) (locQ x), ?_⟩
      change fPowRaw k (locQ x) = Ideal.Quotient.mk (H ⊔ maximalIdeal S ^ k) s
      rw [hfPowRaw_locQ k x, Ideal.Quotient.eq]
      exact Submodule.mem_sup_right hq₀
  let ePow (k : ℕ) : (L₁ ⧸ maximalIdeal L₁ ^ k) ≃+* (S ⧸ (H ⊔ maximalIdeal S ^ k)) :=
    RingEquiv.ofBijective (fPow k) (hfPow_bij k)
  let ρRing (k : ℕ) : B₁ →+* (S ⧸ (H ⊔ maximalIdeal S ^ k)) :=
    (ePow k).toRingHom.comp ((Ideal.Quotient.mk (maximalIdeal L₁ ^ k)).comp (algebraMap B₁ L₁))
  have hρ_mk : ∀ (k : ℕ) (a : B₀),
      ρRing k (Ideal.Quotient.mk I₀ a) =
        Ideal.Quotient.mk (H ⊔ maximalIdeal S ^ k) (compS (algebraMap B₀ L₀ a)) := by
    intro k a
    change fPowRaw k (algebraMap B₁ L₁ (qB a)) = _
    rw [← hlocQ_alg a, hfPowRaw_locQ k]
  refine
    { 𝔭₁ := 𝔭₁
      ePow := ePow
      ρRing := ρRing
      ρRing_eq := fun _ _ ↦ rfl
      ρRing_mk := hρ_mk
      ρRing_compat := fun {k₁ k₂} h ↦ by
        apply Ideal.Quotient.ringHom_ext
        apply RingHom.ext
        intro a
        simp only [RingHom.comp_apply]
        rw [hρ_mk k₁ a, hρ_mk k₂ a, Ideal.Quotient.factor_mk] }

private noncomputable def QuotLocData.resEquiv {k : Type u} [Field k] [Finite k]
    {C : PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing k} {d : ℕ}
    {B₀ : Type u} [CommRing B₀]
    {𝔭₀ : PrimeSpectrum B₀}
    {compS : Localization.AtPrime 𝔭₀.asIdeal →+* MvPowerSeries (Fin d) C.ring}
    {I₀ : Ideal B₀} {H : Ideal (MvPowerSeries (Fin d) C.ring)}
    (Q : QuotLocData 𝔭₀ compS I₀ H)
    (hH_le : H ≤ maximalIdeal (MvPowerSeries (Fin d) C.ring)) :
    k ≃+* IsLocalRing.ResidueField (Localization.AtPrime Q.𝔭₁.asIdeal) :=
  let S := MvPowerSeries (Fin d) C.ring
  let L₁ := Localization.AtPrime Q.𝔭₁.asIdeal
  let e1 : IsLocalRing.ResidueField L₁ ≃+* (L₁ ⧸ maximalIdeal L₁ ^ 1) :=
    Ideal.quotEquivOfEq (pow_one (maximalIdeal L₁)).symm
  let e2 : (S ⧸ (H ⊔ maximalIdeal S ^ 1)) ≃+* (S ⧸ maximalIdeal S) :=
    Ideal.quotEquivOfEq (by rw [pow_one, sup_eq_right.mpr hH_le])
  let e3 : (S ⧸ maximalIdeal S) ≃+* k :=
    (Ideal.quotEquivOfEq (ker_cohenPowAug C.toUnramifiedCohenRing d).symm).trans
      (RingHom.quotientKerEquivOfSurjective (cohenPowAug_surjective C.toUnramifiedCohenRing d))
  ((e1.trans (Q.ePow 1)).trans (e2.trans e3)).symm

private noncomputable def QuotLocData.augB {k : Type u} [Field k] [Finite k]
    {C : PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing k} {d : ℕ}
    {B₀ : Type u} [CommRing B₀]
    {𝔭₀ : PrimeSpectrum B₀}
    {compS : Localization.AtPrime 𝔭₀.asIdeal →+* MvPowerSeries (Fin d) C.ring}
    {I₀ : Ideal B₀} {H : Ideal (MvPowerSeries (Fin d) C.ring)}
    (Q : QuotLocData 𝔭₀ compS I₀ H)
    (hH_le : H ≤ maximalIdeal (MvPowerSeries (Fin d) C.ring)) :
    (B₀ ⧸ I₀) →+* k :=
  (Q.resEquiv hH_le).symm.toRingHom.comp
    (algebraMap (B₀ ⧸ I₀) (IsLocalRing.ResidueField (Localization.AtPrime Q.𝔭₁.asIdeal)))

private lemma QuotLocData.resEquiv_comp_augB {k : Type u} [Field k] [Finite k]
    {C : PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing k} {d : ℕ}
    {B₀ : Type u} [CommRing B₀]
    {𝔭₀ : PrimeSpectrum B₀}
    {compS : Localization.AtPrime 𝔭₀.asIdeal →+* MvPowerSeries (Fin d) C.ring}
    {I₀ : Ideal B₀} {H : Ideal (MvPowerSeries (Fin d) C.ring)}
    (Q : QuotLocData 𝔭₀ compS I₀ H)
    (hH_le : H ≤ maximalIdeal (MvPowerSeries (Fin d) C.ring)) :
    (Q.resEquiv hH_le).toRingHom.comp (Q.augB hH_le) =
      algebraMap (B₀ ⧸ I₀) (IsLocalRing.ResidueField (Localization.AtPrime Q.𝔭₁.asIdeal)) := by
  ext b
  exact (Q.resEquiv hH_le).apply_symm_apply _

private lemma QuotLocData.augB_mk {k : Type u} [Field k] [Finite k]
    {C : PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing k} {d : ℕ}
    {B₀ : Type u} [CommRing B₀]
    {𝔭₀ : PrimeSpectrum B₀}
    {compS : Localization.AtPrime 𝔭₀.asIdeal →+* MvPowerSeries (Fin d) C.ring}
    {I₀ : Ideal B₀} {H : Ideal (MvPowerSeries (Fin d) C.ring)}
    (Q : QuotLocData 𝔭₀ compS I₀ H)
    (hH_le : H ≤ maximalIdeal (MvPowerSeries (Fin d) C.ring)) (a : B₀) :
    Q.augB hH_le (Ideal.Quotient.mk I₀ a) =
      cohenPowAug C.toUnramifiedCohenRing d
        (compS (algebraMap B₀ (Localization.AtPrime 𝔭₀.asIdeal) a)) := by
  have h1 := Q.ρRing_eq 1 (Ideal.Quotient.mk I₀ a)
  have h2 := Q.ρRing_mk 1 a
  have h3 : Q.ePow 1 (Ideal.Quotient.mk _ (algebraMap (B₀ ⧸ I₀)
      (Localization.AtPrime Q.𝔭₁.asIdeal) (Ideal.Quotient.mk I₀ a))) =
      Ideal.Quotient.mk (H ⊔ maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ 1)
        (compS (algebraMap B₀ (Localization.AtPrime 𝔭₀.asIdeal) a)) := h1.symm.trans h2
  change ((Ideal.quotEquivOfEq (ker_cohenPowAug C.toUnramifiedCohenRing d).symm).trans
    (RingHom.quotientKerEquivOfSurjective (cohenPowAug_surjective C.toUnramifiedCohenRing d)))
      (Ideal.quotEquivOfEq _ (Q.ePow 1 (Ideal.quotEquivOfEq _
        (Ideal.Quotient.mk _ (algebraMap (B₀ ⧸ I₀) (Localization.AtPrime Q.𝔭₁.asIdeal)
          (Ideal.Quotient.mk I₀ a)))))) = _
  rw [Ideal.quotEquivOfEq_mk, h3, Ideal.quotEquivOfEq_mk]
  rfl

private lemma QuotLocData.quotArtin_aug_comp_ρRing {k : Type u} [Field k] [Finite k]
    {C : PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing k} {d : ℕ}
    {B₀ : Type u} [CommRing B₀]
    {𝔭₀ : PrimeSpectrum B₀}
    {compS : Localization.AtPrime 𝔭₀.asIdeal →+* MvPowerSeries (Fin d) C.ring}
    {I₀ : Ideal B₀} {H : Ideal (MvPowerSeries (Fin d) C.ring)}
    (Q : QuotLocData 𝔭₀ compS I₀ H)
    (hH_le : H ≤ maximalIdeal (MvPowerSeries (Fin d) C.ring))
    {m : ℕ} (hm : 1 ≤ m) :
    let hle : H ⊔ maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ m ≤
        maximalIdeal (MvPowerSeries (Fin d) C.ring) :=
      sup_le hH_le (Ideal.pow_le_self (by omega))
    let hpow : ∃ N : ℕ, maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤
        H ⊔ maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ m := ⟨m, le_sup_right⟩
    (quotArtin C.toUnramifiedCohenRing d _ hle hpow).augmentation.toRingHom.comp (Q.ρRing m) =
      Q.augB hH_le := by
  intro hle hpow
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change (quotArtin C.toUnramifiedCohenRing d _ hle hpow).augmentation
      (Q.ρRing m (Ideal.Quotient.mk I₀ a)) =
    Q.augB hH_le (Ideal.Quotient.mk I₀ a)
  rw [Q.ρRing_mk m a, quotArtin_augmentation_mk, Q.augB_mk hH_le a]

private lemma QuotLocData.factor_artin_hom {k : Type u} [Field k] [Finite k]
    {C : PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing k} {d : ℕ}
    {B₀ : Type u} [CommRing B₀]
    {𝔭₀ : PrimeSpectrum B₀}
    {compS : Localization.AtPrime 𝔭₀.asIdeal →+* MvPowerSeries (Fin d) C.ring}
    {I₀ : Ideal B₀} {H : Ideal (MvPowerSeries (Fin d) C.ring)}
    (Q : QuotLocData 𝔭₀ compS I₀ H)
    (hH_le : H ≤ maximalIdeal (MvPowerSeries (Fin d) C.ring))
    {m : ℕ} (hm : 1 ≤ m)
    {A : ArtinLocalAlg.{0, u} ℤ k} (hAm : maximalIdeal A.obj.left ^ m = ⊥)
    (f : Spec (CommRingCat.of A.obj.left) ⟶ Spec (CommRingCat.of (B₀ ⧸ I₀)))
    (hf : artinAugSpec A ≫ f = Spec.map (CommRingCat.ofHom (Q.augB hH_le))) :
    let hle : H ⊔ maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ m ≤
        maximalIdeal (MvPowerSeries (Fin d) C.ring) :=
      sup_le hH_le (Ideal.pow_le_self (by omega))
    let hpow : ∃ N : ℕ, maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤
        H ⊔ maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ m := ⟨m, le_sup_right⟩
    let Qm := quotArtin C.toUnramifiedCohenRing d _ hle hpow
    ∃ u : Spec (CommRingCat.of A.obj.left) ⟶ Spec (CommRingCat.of Qm.obj.left),
      u ≫ Spec.map (CommRingCat.ofHom (Q.ρRing m)) = f ∧
      artinAugSpec A ≫ u = artinAugSpec Qm := by
  intro hle hpow Qm
  let B₁ := B₀ ⧸ I₀
  let L₁ := Localization.AtPrime Q.𝔭₁.asIdeal
  let fRing : B₁ →+* A.obj.left := (Scheme.Spec.preimage f).unop.hom
  have hf_eq : Spec.map (CommRingCat.ofHom fRing) = f := by
    simpa [fRing] using Scheme.Spec.map_preimage f
  have haug_f : A.augmentation.toRingHom.comp fRing = Q.augB hH_le := by
    have hspec : Spec.map (CommRingCat.ofHom (A.augmentation.toRingHom.comp fRing)) =
        Spec.map (CommRingCat.ofHom (Q.augB hH_le)) := by
      rw [← hf, ← hf_eq, artinAugSpec_eq, ← Spec.map_comp]
      rfl
    exact congrArg (fun g ↦ g.unop.hom) (Scheme.Spec.map_injective hspec)
  have hker_augB : RingHom.ker (Q.augB hH_le) = Q.𝔭₁.asIdeal := by
    ext b
    rw [RingHom.mem_ker]
    change (Q.resEquiv hH_le).symm (IsLocalRing.residue L₁ (algebraMap B₁ L₁ b)) = 0 ↔
      b ∈ Q.𝔭₁.asIdeal
    rw [(Q.resEquiv hH_le).symm.map_eq_zero_iff, IsLocalRing.residue_eq_zero_iff]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff L₁ Q.𝔭₁.asIdeal b
  have hf_units : ∀ s : Q.𝔭₁.asIdeal.primeCompl, IsUnit (fRing s.1) := by
    intro s
    by_contra hnu
    have hmem : fRing s.1 ∈ maximalIdeal A.obj.left := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    rw [← ker_artin_augmentation A, RingHom.mem_ker, ← RingHom.comp_apply, haug_f] at hmem
    have hs : s.1 ∈ RingHom.ker (Q.augB hH_le) := hmem
    rw [hker_augB] at hs
    exact s.2 hs
  let fLoc : L₁ →+* A.obj.left :=
    IsLocalization.lift (M := Q.𝔭₁.asIdeal.primeCompl) hf_units
  have hfLoc_alg : ∀ b : B₁, fLoc (algebraMap B₁ L₁ b) = fRing b :=
    fun b ↦ IsLocalization.lift_eq (M := Q.𝔭₁.asIdeal.primeCompl) hf_units b
  have hfLoc_max : (maximalIdeal L₁).map fLoc ≤ maximalIdeal A.obj.left := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q.𝔭₁.asIdeal L₁, Ideal.map_map,
      Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, RingHom.comp_apply, hfLoc_alg b, ← ker_artin_augmentation A,
      RingHom.mem_ker, ← RingHom.comp_apply, haug_f]
    exact RingHom.mem_ker.mp (hker_augB.symm ▸ hb)
  have hfLoc_pow : maximalIdeal L₁ ^ m ≤ RingHom.ker fLoc := by
    change maximalIdeal L₁ ^ m ≤ Ideal.comap fLoc ⊥
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    have h1 : (maximalIdeal L₁).map fLoc ^ m ≤ maximalIdeal A.obj.left ^ m :=
      Ideal.pow_right_mono hfLoc_max m
    rw [hAm] at h1
    exact h1.trans bot_le
  let fQuot : (L₁ ⧸ maximalIdeal L₁ ^ m) →+* A.obj.left :=
    Ideal.Quotient.lift (maximalIdeal L₁ ^ m) fLoc (fun y hy ↦ hfLoc_pow hy)
  let uRing : Qm.obj.left →+* A.obj.left := fQuot.comp (Q.ePow m).symm.toRingHom
  have hu_comp : uRing.comp (Q.ρRing m) = fRing := by
    ext b
    change fQuot ((Q.ePow m).symm (Q.ρRing m b)) = fRing b
    rw [Q.ρRing_eq m b, (Q.ePow m).symm_apply_apply]
    exact hfLoc_alg b
  have hu_aug : A.augmentation.toRingHom.comp uRing = Qm.augmentation.toRingHom := by
    have hres_fLoc : ∀ y : L₁, A.augmentation (fLoc y) =
        (Q.resEquiv hH_le).symm (IsLocalRing.residue L₁ y) := by
      intro y
      obtain ⟨⟨b, s⟩, hy⟩ := IsLocalization.surj Q.𝔭₁.asIdeal.primeCompl y
      dsimp only at hy
      have hs_ne : A.augmentation (fRing s.1) ≠ 0 := by
        change (A.augmentation.toRingHom.comp fRing) s.1 ≠ 0
        rw [haug_f]
        intro h0
        have : s.1 ∈ RingHom.ker (Q.augB hH_le) := h0
        rw [hker_augB] at this
        exact s.2 this
      apply mul_right_cancel₀ hs_ne
      have hs_eq : (Q.resEquiv hH_le).symm (IsLocalRing.residue L₁ (algebraMap B₁ L₁ s.1)) =
          A.augmentation (fRing s.1) := by
        change Q.augB hH_le s.1 = (A.augmentation.toRingHom.comp fRing) s.1
        rw [haug_f]
      have hLHS : A.augmentation (fLoc y) * A.augmentation (fRing s.1) = Q.augB hH_le b := by
        rw [← hfLoc_alg s.1, ← map_mul, ← map_mul, hy, hfLoc_alg b]
        exact DFunLike.congr_fun haug_f b
      have hRHS : (Q.resEquiv hH_le).symm (IsLocalRing.residue L₁ y) *
          A.augmentation (fRing s.1) = Q.augB hH_le b := by
        rw [← hs_eq, ← map_mul, ← map_mul, hy]
        rfl
      exact hLHS.trans hRHS.symm
    have hq_aug : ∀ q : L₁ ⧸ maximalIdeal L₁ ^ m,
        A.augmentation (fQuot q) = Qm.augmentation (Q.ePow m q) := by
      intro q
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨⟨b, s⟩, hy⟩ := IsLocalization.surj Q.𝔭₁.asIdeal.primeCompl y
      dsimp only at hy
      have hprod : Q.ePow m (Ideal.Quotient.mk _ y) * Q.ρRing m s.1 = Q.ρRing m b := by
        rw [Q.ρRing_eq m s.1, Q.ρRing_eq m b, ← map_mul, ← map_mul, hy]
      have hs_ne : Q.augB hH_le s.1 ≠ 0 := by
        intro h0
        have : s.1 ∈ RingHom.ker (Q.augB hH_le) := h0
        rw [hker_augB] at this
        exact s.2 this
      apply mul_right_cancel₀ hs_ne
      have haug_ρ := Q.quotArtin_aug_comp_ρRing hH_le hm
      have hs1 : Qm.augmentation (Q.ρRing m s.1) = Q.augB hH_le s.1 :=
        DFunLike.congr_fun haug_ρ s.1
      have hb1 : Qm.augmentation (Q.ρRing m b) = Q.augB hH_le b :=
        DFunLike.congr_fun haug_ρ b
      have hLHS : A.augmentation (fQuot (Ideal.Quotient.mk _ y)) * Q.augB hH_le s.1 =
          Q.augB hH_le b := by
        change A.augmentation (fLoc y) * Q.augB hH_le s.1 = Q.augB hH_le b
        rw [hres_fLoc y]
        change (Q.resEquiv hH_le).symm (IsLocalRing.residue L₁ y) *
          (Q.resEquiv hH_le).symm (IsLocalRing.residue L₁ (algebraMap B₁ L₁ s.1)) =
          (Q.resEquiv hH_le).symm (IsLocalRing.residue L₁ (algebraMap B₁ L₁ b))
        rw [← map_mul, ← map_mul, hy]
      have hmul : Qm.augmentation (Q.ePow m (Ideal.Quotient.mk _ y)) *
          Qm.augmentation (Q.ρRing m s.1) = Qm.augmentation (Q.ρRing m b) := by
        let x1 : Qm.obj.left := Q.ePow m (Ideal.Quotient.mk _ y)
        let x2 : Qm.obj.left := Q.ρRing m s.1
        let x3 : Qm.obj.left := Q.ρRing m b
        have h1 : x1 * x2 = x3 := hprod
        change Qm.augmentation x1 * Qm.augmentation x2 = Qm.augmentation x3
        rw [← map_mul, h1]
      rw [hLHS, ← hs1, hmul, hb1]
    ext z
    have h1 := hq_aug ((Q.ePow m).symm z)
    rw [(Q.ePow m).apply_symm_apply z] at h1
    exact h1
  refine ⟨Spec.map (CommRingCat.ofHom uRing), ?_, ?_⟩
  · rw [← Spec.map_comp, ← hf_eq]
    congr 1
    exact CommRingCat.hom_ext hu_comp
  · rw [artinAugSpec_eq, artinAugSpec_eq, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext hu_aug

end QuotientLocalizationEquiv

/-! ### 3. Versality Transport and Tower Transfer -/

section VersalityTransfer

/-- General transport of `IsStackFormallyVersalOver` along any residue-field isomorphism
`e : k ≃+* κ(𝔭)` intertwining `aug : B →+* k` with `algebraMap B κ(𝔭)`. -/
private theorem isStackFormallyVersalAt_of_isStackFormallyVersalOver_equiv
    (𝒳 : SchPseudofunctor.{u}) {B k : Type u} [CommRing B] [Field k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of B))))) (𝔭 : PrimeSpectrum B)
    (aug : B →+* k)
    (e : k ≃+* IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal))
    (he : e.toRingHom.comp aug =
      algebraMap B (IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal)))
    (hvers : IsStackFormallyVersalOver 𝒳 x (Spec.map (CommRingCat.ofHom aug))) :
    IsStackFormallyVersalAt 𝒳 x 𝔭 := by
  let κ := IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal)
  intro A' A π hπ g hg y' α
  let reAug (C : ArtinLocalAlg.{0, u} ℤ κ) : ArtinLocalAlg.{0, u} ℤ k :=
    @ArtinLocalAlg.mk' ℤ _ k _ _ C.obj.left _ _
      (inferInstanceAs (IsArtinianRing C.obj.left))
      (inferInstanceAs (IsLocalRing C.obj.left))
      (intAlgHomOfRingHom (e.symm.toRingHom.comp C.augmentation.toRingHom))
      (fun c ↦ by
        obtain ⟨b, hb⟩ := C.augmentation_surjective (e c)
        exact ⟨b, by change e.symm (C.augmentation b) = c; rw [hb, e.symm_apply_apply]⟩)
  have hreAug_eq : ∀ (C : ArtinLocalAlg.{0, u} ℤ κ) (b : C.obj.left),
      (reAug C).augmentation b = e.symm (C.augmentation b) := fun C b ↦ by
    have h := @ArtinLocalAlg.augmentation_mk' ℤ _ k _ _ C.obj.left _ _
      (inferInstanceAs (IsArtinianRing C.obj.left))
      (inferInstanceAs (IsLocalRing C.obj.left))
      (intAlgHomOfRingHom (e.symm.toRingHom.comp C.augmentation.toRingHom))
      (fun c ↦ by
        obtain ⟨b, hb⟩ := C.augmentation_surjective (e c)
        exact ⟨b, by change e.symm (C.augmentation b) = c; rw [hb, e.symm_apply_apply]⟩)
    exact DFunLike.congr_fun h b
  let πk : reAug A' ⟶ reAug A :=
    ArtinLocalAlg.homMk' (intAlgHomOfRingHom π.hom.left.hom.toRingHom) <| by
      ext a'
      have hL : (reAug A).augmentation (π.hom.left.hom a') =
          e.symm (A.augmentation (π.hom.left.hom a')) := hreAug_eq A (π.hom.left.hom a')
      have hR : (reAug A').augmentation a' = e.symm (A'.augmentation a') := hreAug_eq A' a'
      change (reAug A).augmentation (π.hom.left.hom a') = (reAug A').augmentation a'
      rw [hL, hR, ArtinLocalAlg.augmentation_hom_apply π a']
  have hπk_hom : ∀ a' : A'.obj.left, πk.hom.left.hom a' = π.hom.left.hom a' := fun a' ↦ by
    dsimp only [πk]; rw [ArtinLocalAlg.homMk'_hom_left_hom]; rfl
  have hπk_surj : Function.Surjective πk.hom.left.hom := fun a ↦ by
    obtain ⟨a', ha'⟩ := hπ a
    exact ⟨a', (hπk_hom a').trans ha'⟩
  have hπk_spec : artinHomSpec (A := reAug A') (B := reAug A) πk = artinHomSpec π := by
    rw [artinHomSpec_eq, artinHomSpec_eq]
    congr 1; apply CommRingCat.hom_ext; ext a'; exact hπk_hom a'
  let gk : Spec (CommRingCat.of (reAug A).obj.left) ⟶ Spec (CommRingCat.of B) := g
  have hg_k : artinAugSpec (reAug A) ≫ gk = Spec.map (CommRingCat.ofHom aug) := by
    have haug_rel : artinAugSpec (reAug A) =
        Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ artinAugSpec A := by
      rw [artinAugSpec_eq, artinAugSpec_eq, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext a
      exact hreAug_eq A a
    have he_aug : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap B κ)) = Spec.map (CommRingCat.ofHom aug) := by
      rw [← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext r
      change e.symm (algebraMap B κ r) = aug r
      rw [← he]; exact e.symm_apply_apply (aug r)
    calc
      artinAugSpec (reAug A) ≫ gk
        = (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ artinAugSpec A) ≫ g := by
            rw [haug_rel]; rfl
      _ = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ (artinAugSpec A ≫ g) :=
            Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap B κ)) := by rw [hg]
      _ = Spec.map (CommRingCat.ofHom aug) := he_aug
  let y'k : 𝒳.obj (.mk (op (Spec (CommRingCat.of (reAug A').obj.left)))) := y'
  suffices ∀ (f : Spec (CommRingCat.of A.obj.left) ⟶ Spec (CommRingCat.of A'.obj.left))
      (hf : f = artinHomSpec (A := reAug A') (B := reAug A) πk)
      (α' : (𝒳.map g.op.toLoc).toFunctor.obj x ≅ (𝒳.map f.op.toLoc).toFunctor.obj y'),
      ∃ (g' : Spec (CommRingCat.of A'.obj.left) ⟶ Spec (CommRingCat.of B))
        (hg' : f ≫ g' = g)
        (β : (𝒳.map g'.op.toLoc).toFunctor.obj x ≅ y'),
        (mcIso x g' f g hg').hom ≫ (𝒳.map f.op.toLoc).toFunctor.map β.hom = α'.hom by
    exact this (artinHomSpec π) hπk_spec.symm α
  rintro f rfl α'
  exact hvers πk hπk_surj gk hg_k y'k α'

/-- Coherence helper for transferring a versal lift across `βn : g_n^* xHat ≅ ρ_n^* x₁`
along a square `p ≫ u' = u` with `u ≫ ρ = f`, `u' ≫ ρ = f'`, `u ≫ g = h`, `u' ≫ g = h'`. -/
private lemma transfer_lift_coherence {𝒳 : SchPseudofunctor.{u}}
    {S_A S_A' S_Q S_B S_V : Scheme.{u}}
    (x₁ : 𝒳.obj (.mk (op S_B))) (xHat : 𝒳.obj (.mk (op S_V))) (y' : 𝒳.obj (.mk (op S_A')))
    (p : S_A ⟶ S_A') (u : S_A ⟶ S_Q) (u' : S_A' ⟶ S_Q)
    (ρ : S_Q ⟶ S_B) (g : S_Q ⟶ S_V)
    (f : S_A ⟶ S_B) (f' : S_A' ⟶ S_B) (h : S_A ⟶ S_V) (h' : S_A' ⟶ S_V)
    (hp : p ≫ u' = u) (hf : u ≫ ρ = f) (hf' : u' ≫ ρ = f')
    (hh : u ≫ g = h) (hh' : u' ≫ g = h')
    (hpf : p ≫ f' = f) (hph : p ≫ h' = h)
    (βn : (𝒳.map g.op.toLoc).toFunctor.obj xHat ≅ (𝒳.map ρ.op.toLoc).toFunctor.obj x₁)
    (α : (𝒳.map f.op.toLoc).toFunctor.obj x₁ ≅ (𝒳.map p.op.toLoc).toFunctor.obj y')
    (γ : (𝒳.map h'.op.toLoc).toFunctor.obj xHat ≅ y')
    (hγ : (mcIso xHat h' p h hph).hom ≫ (𝒳.map p.op.toLoc).toFunctor.map γ.hom =
      ((mcIso xHat g u h hh) ≪≫ (𝒳.map u.op.toLoc).toFunctor.mapIso βn ≪≫
        (mcIso x₁ ρ u f hf).symm ≪≫ α).hom) :
    let β : (𝒳.map f'.op.toLoc).toFunctor.obj x₁ ≅ y' :=
      mcIso x₁ ρ u' f' hf' ≪≫ (𝒳.map u'.op.toLoc).toFunctor.mapIso βn.symm ≪≫
        (mcIso xHat g u' h' hh').symm ≪≫ γ
    (mcIso x₁ f' p f hpf).hom ≫ (𝒳.map p.op.toLoc).toFunctor.map β.hom = α.hom := by
  intro β
  let Fp := (𝒳.map p.op.toLoc).toFunctor
  let Fu := (𝒳.map u.op.toLoc).toFunctor
  let Fu' := (𝒳.map u'.op.toLoc).toFunctor
  have hp1 := mcIso_pentagon x₁ ρ u' p f' u f hf' hp hpf
  have hp2 := mcIso_pentagon xHat g u' p h' u h hh' hp hph
  have hnat : (mcIso ((𝒳.map ρ.op.toLoc).toFunctor.obj x₁) u' p u hp).hom ≫
        Fp.map (Fu'.map βn.inv) =
      Fu.map βn.inv ≫ (mcIso ((𝒳.map g.op.toLoc).toFunctor.obj xHat) u' p u hp).hom :=
    (mcIso_naturality βn.inv u' p u hp).symm
  have hstep1 :
      (mcIso x₁ f' p f hpf).hom ≫
        Fp.map ((mcIso x₁ ρ u' f' hf').hom ≫ Fu'.map βn.inv ≫ (mcIso xHat g u' h' hh').inv) =
      (mcIso x₁ ρ u f hf).hom ≫ Fu.map βn.inv ≫
        (mcIso xHat g u h hh).inv ≫ (mcIso xHat h' p h hph).hom := by
    simp only [CategoryTheory.Functor.map_comp]
    calc
      (mcIso x₁ f' p f hpf).hom ≫
          (Fp.map (mcIso x₁ ρ u' f' hf').hom ≫
            Fp.map (Fu'.map βn.inv) ≫ Fp.map (mcIso xHat g u' h' hh').inv)
        = ((mcIso x₁ f' p f hpf).hom ≫ Fp.map (mcIso x₁ ρ u' f' hf').hom) ≫
            Fp.map (Fu'.map βn.inv) ≫ Fp.map (mcIso xHat g u' h' hh').inv := by
              simp only [Category.assoc]
      _ = ((mcIso x₁ ρ u f hf).hom ≫
            (mcIso ((𝒳.map ρ.op.toLoc).toFunctor.obj x₁) u' p u hp).hom) ≫
            Fp.map (Fu'.map βn.inv) ≫ Fp.map (mcIso xHat g u' h' hh').inv := by rw [hp1]
      _ = (mcIso x₁ ρ u f hf).hom ≫
            ((mcIso ((𝒳.map ρ.op.toLoc).toFunctor.obj x₁) u' p u hp).hom ≫
              Fp.map (Fu'.map βn.inv)) ≫ Fp.map (mcIso xHat g u' h' hh').inv := by
                simp only [Category.assoc]
      _ = (mcIso x₁ ρ u f hf).hom ≫ Fu.map βn.inv ≫
            (mcIso ((𝒳.map g.op.toLoc).toFunctor.obj xHat) u' p u hp).hom ≫
            Fp.map (mcIso xHat g u' h' hh').inv := by rw [hnat]; simp only [Category.assoc]
      _ = (mcIso x₁ ρ u f hf).hom ≫ Fu.map βn.inv ≫
            (mcIso xHat g u h hh).inv ≫ (mcIso xHat h' p h hph).hom := by
              congr 2
              have hinv :
                  (mcIso ((𝒳.map g.op.toLoc).toFunctor.obj xHat) u' p u hp).hom ≫
                    Fp.map (mcIso xHat g u' h' hh').inv =
                  (mcIso xHat g u h hh).inv ≫ (mcIso xHat h' p h hph).hom := by
                rw [Iso.eq_inv_comp]
                have h2 := congrArg (· ≫ Fp.map (mcIso xHat g u' h' hh').inv) hp2.symm
                have hcancel : Fp.map (mcIso xHat g u' h' hh').hom ≫
                    Fp.map (mcIso xHat g u' h' hh').inv = 𝟙 _ := by
                  rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                    CategoryTheory.Functor.map_id]
                dsimp only [Fp] at hcancel h2 ⊢
                simpa only [Category.assoc, hcancel, Category.comp_id] using h2
              exact hinv
  have hβ_eq : β.hom = ((mcIso x₁ ρ u' f' hf').hom ≫ Fu'.map βn.inv ≫
      (mcIso xHat g u' h' hh').inv) ≫ γ.hom := by
    simp only [β, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      Category.assoc, Fu']
  rw [hβ_eq, CategoryTheory.Functor.map_comp, ← Category.assoc, hstep1]
  simp only [Category.assoc]
  rw [hγ]
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, Fu]
  have h1 : (mcIso xHat g u h hh).inv ≫ (mcIso xHat g u h hh).hom = 𝟙 _ := Iso.inv_hom_id _
  have h2 : Fu.map βn.inv ≫ Fu.map βn.hom = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have h3 : (mcIso x₁ ρ u f hf).hom ≫ (mcIso x₁ ρ u f hf).inv = 𝟙 _ := Iso.hom_inv_id _
  rw [← Category.assoc (mcIso xHat g u h hh).inv, h1, Category.id_comp,
    ← Category.assoc (Fu.map βn.inv), h2, Category.id_comp,
    ← Category.assoc (mcIso x₁ ρ u f hf).hom, h3, Category.id_comp]

end VersalityTransfer

/-! ### 4. Main Stage 3B Algebraization Theorem -/

section MainAlgebraization

private lemma residueField_map_surj_of_cohenRing {k : Type u} [Field k] [Finite k]
    (C : PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing k) :
    Function.Surjective (IsLocalRing.ResidueField.map (algebraMap C.dvr C.ring)) := by
  intro y
  obtain ⟨v, hv⟩ := (C.residueDVR.surjective.comp IsLocalRing.residue_surjective) (C.residueRing y)
  refine ⟨IsLocalRing.residue C.dvr v, C.residueRing.injective ?_⟩
  have hmap : IsLocalRing.ResidueField.map (algebraMap C.dvr C.ring)
      (IsLocalRing.residue C.dvr v) = IsLocalRing.residue C.ring (algebraMap C.dvr C.ring v) :=
    IsLocalRing.ResidueField.map_residue (algebraMap C.dvr C.ring) v
  rw [hmap, C.residueRing_comp v]
  exact hv

/-- **Algebraization of a formal versal hull**: given a limit-preserving groupoid stack `𝒳`, a
finite-field object `x₀ ∈ 𝒳(Spec k)`, a formal versal hull `V : StackFormalVersalHull 𝒳 x₀`, and
the Artin approximation property `ArtinApproxProp`, constructs a finite-type `ℤ`-algebra `B₁`, a
prime `𝔭₁ : PrimeSpectrum B₁`, an object `x₁ ∈ 𝒳(Spec B₁)`, and a residue field isomorphism
`e : k ≃+* κ(𝔭₁)` such that `x₁` is formally versal at `𝔭₁` and restricts to `e^* x₀` over
`Spec κ(𝔭₁)`. -/
theorem exists_finiteType_versal_of_formalVersalHull
    (𝒳 : SchPseudofunctor.{u}) [IsLimitPreservingStack 𝒳]
    (hApprox : ArtinApproxProp.{u})
    {k : Type u} [Field k] [Finite k]
    {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (V : StackFormalVersalHull 𝒳 x₀) :
    ∃ (B₁ : Type u) (_ : CommRing B₁) (_ : Algebra.FiniteType ℤ B₁)
      (𝔭₁ : PrimeSpectrum B₁)
      (x₁ : 𝒳.obj (.mk (op (Spec (CommRingCat.of B₁)))))
      (e : k ≃+* IsLocalRing.ResidueField (Localization.AtPrime 𝔭₁.asIdeal)),
      IsStackFormallyVersalAt 𝒳 x₁ 𝔭₁ ∧
        Nonempty ((𝒳.map (Spec.map (CommRingCat.ofHom
            (algebraMap B₁ (IsLocalRing.ResidueField
              (Localization.AtPrime 𝔭₁.asIdeal))))).op.toLoc).toFunctor.obj x₁ ≅
          (𝒳.map (Spec.map (CommRingCat.ofHom e.toRingHom)).op.toLoc).toFunctor.obj x₀) := by
  classical
  let C := V.C
  let d := V.d
  let S := MvPowerSeries (Fin d) C.ring
  let P₁ := MvPolynomial (Fin d) C.base
  let 𝔪 := maximalIdeal S
  have : IsNoetherianRing S := MvPowerSeries.isNoetherianRing C.ring
  have : IsAdicComplete 𝔪 S := isAdicComplete_mvPowerSeries_fin d
  let p1ToS : P₁ →+* S :=
    (polyToSeries C.dvr C.ring d).comp (MvPolynomial.map (algebraMap C.base C.dvr))
  let _ : Algebra P₁ S := p1ToS.toAlgebra
  -- Step 1: Generators `g`, syzygy matrix `L`, and Artin–Rees bound `N ≥ 2`.
  obtain ⟨Tg, hTg⟩ := IsNoetherian.noetherian V.I
  let m := Tg.card
  let eg : Fin m ≃ Tg := (Fintype.equivFinOfCardEq (Fintype.card_coe Tg)).symm
  let g : Fin m → S := fun i ↦ (eg i).1
  have hI_eq : V.I = Ideal.span (Set.range g) := by
    rw [← hTg]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, g]
    constructor
    · intro hx; exact ⟨eg.symm ⟨x, hx⟩, by simp⟩
    · rintro ⟨i, rfl⟩; exact (eg i).2
  obtain ⟨s, L, hgL, hL_gen⟩ := exists_syzygy_matrix g
  obtain ⟨c, hcAR⟩ := exists_artin_rees_bound V.I
  let N : ℕ := max (c + 1) 2
  have hN_ge2 : 2 ≤ N := le_max_right _ _
  have hN_ge1 : 1 ≤ N := by omega
  have hAR : Ideal.span (Set.range g) ⊓ 𝔪 ^ N ≤ 𝔪 * Ideal.span (Set.range g) := by
    rw [← hI_eq]; exact hcAR N (le_max_left _ _)
  -- Step 2: Descend `V.xHat` along `Spec (S ⧸ (g)) ≅ lim_α Spec (E(α) ⧸ (g̃_α))`.
  let eVI : (S ⧸ Ideal.span (Set.range g)) ≃+* V.ring := Ideal.quotEquivOfEq hI_eq.symm
  let mVI : Spec (CommRingCat.of V.ring) ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span (Set.range g))) :=
    Spec.map (CommRingCat.ofHom eVI.toRingHom)
  let mVI_inv : Spec (CommRingCat.of (S ⧸ Ideal.span (Set.range g))) ⟶
      Spec (CommRingCat.of V.ring) :=
    Spec.map (CommRingCat.ofHom eVI.symm.toRingHom)
  have hmVI_comp : mVI ≫ mVI_inv = 𝟙 (Spec (CommRingCat.of V.ring)) := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ eVI.apply_symm_apply x)
  have : ∀ α : (FPAlgIndex P₁ g L hgL)ᵒᵖ,
      IsAffine ((FPAlgIndex.specQuotDiagram P₁ g L hgL).obj α) := fun α ↦ by
    change IsAffine (Spec (CommRingCat.of α.unop.quot)); infer_instance
  obtain ⟨αop, xQ, ⟨isoDesc0⟩⟩ := IsLimitPreservingStack.essSurj
    (FPAlgIndex.specQuotDiagram P₁ g L hgL)
    (FPAlgIndex.specQuotCone P₁ g L hgL)
    (FPAlgIndex.isLimitSpecQuotCone P₁ g L hgL)
    ((𝒳.map mVI_inv.op.toLoc).toFunctor.obj V.xHat)
  let α : FPAlgIndex P₁ g L hgL := αop.unop
  let qToV : α.quot →+* V.ring := eVI.toRingHom.comp α.quotToTarget
  let mQToV : Spec (CommRingCat.of V.ring) ⟶ Spec (CommRingCat.of α.quot) :=
    Spec.map (CommRingCat.ofHom qToV)
  have hmQToV_eq : mVI ≫ (FPAlgIndex.specQuotCone P₁ g L hgL).π.app αop = mQToV := by
    have hπ : (FPAlgIndex.specQuotCone P₁ g L hgL).π.app αop =
        Spec.map (CommRingCat.ofHom α.quotToTarget) := rfl
    rw [hπ]
    exact (Spec.map_comp (CommRingCat.ofHom α.quotToTarget) (CommRingCat.ofHom eVI.toRingHom)).symm
  let isoDesc : (𝒳.map mQToV.op.toLoc).toFunctor.obj xQ ≅ V.xHat :=
    mcIso xQ ((FPAlgIndex.specQuotCone P₁ g L hgL).π.app αop) mVI mQToV hmQToV_eq ≪≫
      (𝒳.map mVI.op.toLoc).toFunctor.mapIso isoDesc0 ≪≫
      (mcIso V.xHat mVI_inv mVI (𝟙 (Spec (CommRingCat.of V.ring))) hmVI_comp).symm ≪≫
      (Cat.Hom.toNatIso (𝒳.mapId (.mk (op (Spec (CommRingCat.of V.ring)))))).app V.xHat
  -- Step 3: Approximate `α.toTarget` in an étale neighbourhood and spread out to finite type `B₀`.
  obtain ⟨B, φ, hφ_alg, hφ_modN⟩ := hApprox C d N α.toTarget.toRingHom (by
    apply RingHom.ext
    intro p
    exact α.toTarget.commutes p)
  obtain ⟨B₀, instB₀, hB₀_ft, φ₀, ι₀, 𝔭₀, locToHensel, hlocLocal, hι₀φ₀, hlocAlg, hbij₀⟩ :=
    exists_spread_out_etale_neighbourhood (ringChar k : C.base) B φ hφ_alg
  let L₀ := Localization.AtPrime 𝔭₀.asIdeal
  let compS : L₀ →+* S := (henselToSeries C.dvr C.ring d).comp locToHensel
  have : IsLocalHom compS := RingHom.isLocalHom_comp (henselToSeries C.dvr C.ring d) locToHensel
  have hcompS_bij : ∀ n : ℕ, Function.Bijective
      (Ideal.quotientMap (I := maximalIdeal L₀ ^ n) (𝔪 ^ n) compS
        ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
          (IsLocalRing.map_maximalIdeal_le compS)) n).trans (Ideal.le_comap_pow _ n))) := by
    intro n
    have hϖΛ : Irreducible (algebraMap C.dvr C.ring (ringChar k : C.dvr)) := by
      simpa only [map_natCast] using C.irreducible_ringChar
    have hHbij := hensel_quotient_pow_bijective (ringChar k : C.dvr)
      C.irreducible_ringChar_dvr hϖΛ (residueField_map_surj_of_cohenRing C) d n
    have hcomp_eq :
        (Ideal.quotientMap (I := maximalIdeal (henselPolyRing C.dvr d) ^ n) (𝔪 ^ n)
          (henselToSeries C.dvr C.ring d)
          ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
            (IsLocalRing.map_maximalIdeal_le (henselToSeries C.dvr C.ring d))) n).trans
              (Ideal.le_comap_pow _ n))).comp
        (Ideal.quotientMap (I := maximalIdeal L₀ ^ n) (maximalIdeal (henselPolyRing C.dvr d) ^ n)
          locToHensel
          ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
            (IsLocalRing.map_maximalIdeal_le locToHensel)) n).trans (Ideal.le_comap_pow _ n))) =
        Ideal.quotientMap (I := maximalIdeal L₀ ^ n) (𝔪 ^ n) compS
          ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
            (IsLocalRing.map_maximalIdeal_le compS)) n).trans (Ideal.le_comap_pow _ n)) := by
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro x
      rfl
    rw [← hcomp_eq]
    exact hHbij.comp (hbij₀ n)
  have hcompS_φ₀ : ∀ e : α.alg,
      compS (algebraMap B₀ L₀ (φ₀ e)) =
        henselToSeries C.dvr C.ring d
          (TauCeti.Henselization.stage (maximalIdeal (polyLocRing C.dvr d)) B (φ e)) := by
    intro e
    change henselToSeries C.dvr C.ring d (locToHensel (algebraMap B₀ L₀ (φ₀ e))) = _
    have h1 := DFunLike.congr_fun hlocAlg (φ₀ e)
    have h2 := DFunLike.congr_fun hι₀φ₀ e
    simp only [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
    rfl
  -- Step 4: Quotient `B₁ := B₀ ⧸ I₀`, define `g', L', H`, and build `QuotLocData`.
  let I₀ : Ideal B₀ := Ideal.span (Set.range (fun i : Fin m ↦ φ₀ (α.gLift i)))
  let g' : Fin m → S := fun i ↦ compS (algebraMap B₀ L₀ (φ₀ (α.gLift i)))
  let L' : Fin m → Fin s → S := fun i j ↦ compS (algebraMap B₀ L₀ (φ₀ (α.LLift i j)))
  let H : Ideal S := Ideal.span (Set.range g')
  have hg_modN : ∀ i : Fin m, g i - g' i ∈ 𝔪 ^ N := by
    intro i
    have h1 := hφ_modN (α.gLift i)
    rw [← hcompS_φ₀ (α.gLift i), AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      FPAlgIndex.toTarget_gLift] at h1
    simpa [g', neg_sub] using (𝔪 ^ N).neg_mem h1
  have hL_mod : ∀ (i : Fin m) (j : Fin s), L i j - L' i j ∈ 𝔪 := by
    intro i j
    have h1 := hφ_modN (α.LLift i j)
    rw [← hcompS_φ₀ (α.LLift i j), AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      FPAlgIndex.toTarget_LLift] at h1
    exact Ideal.pow_le_self (Nat.ne_of_gt hN_ge1) (by simpa [L', neg_sub] using (𝔪 ^ N).neg_mem h1)
  have hg'L' : ∀ j : Fin s, ∑ i : Fin m, g' i * L' i j = 0 := by
    intro j
    have h0 := congrArg (compS.comp ((algebraMap B₀ L₀).comp φ₀)) (α.sum_gLift_mul_LLift j)
    simpa only [map_sum, map_mul, map_zero, RingHom.comp_apply] using h0
  have hH_le : H ≤ 𝔪 := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hgi : g i ∈ 𝔪 := V.I_le_max (hI_eq ▸ Ideal.subset_span ⟨i, rfl⟩)
    have hdiff : g' i - g i ∈ 𝔪 :=
      Ideal.pow_le_self (Nat.ne_of_gt hN_ge1)
        (by simpa [neg_sub] using (𝔪 ^ N).neg_mem (hg_modN i))
    have hEq : g' i = (g' i - g i) + g i := by ring
    rw [hEq]
    exact 𝔪.add_mem hdiff hgi
  have hI₀_map : (I₀.map (algebraMap B₀ L₀)).map compS = H := by
    simp only [I₀, H, Ideal.map_span, ← Set.range_comp]
    rfl
  let Q := mkQuotLocData 𝔭₀ compS hcompS_bij I₀ H hI₀_map hH_le
  let B₁ := B₀ ⧸ I₀
  let 𝔭₁ := Q.𝔭₁
  have hB₁_ft : @Algebra.FiniteType ℤ B₁ _ _ (Ring.toIntAlgebra B₁) := by
    let _ : Algebra ℤ B₀ := Ring.toIntAlgebra B₀
    have hft : Algebra.FiniteType ℤ B₁ :=
      Algebra.FiniteType.of_surjective (intAlgHomOfRingHom (Ideal.Quotient.mk I₀))
        Ideal.Quotient.mk_surjective
    convert hft
    exact Subsingleton.elim _ _
  let φ₁ : α.quot →+* B₁ :=
    Ideal.Quotient.lift (Ideal.span (Set.range α.gLift)) ((Ideal.Quotient.mk I₀).comp φ₀)
      (fun a ha ↦ by
        have hle : Ideal.span (Set.range α.gLift) ≤
            RingHom.ker ((Ideal.Quotient.mk I₀).comp φ₀) := by
          rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span ⟨i, rfl⟩
        exact hle ha)
  let mφ₁ : Spec (CommRingCat.of B₁) ⟶ Spec (CommRingCat.of α.quot) :=
    Spec.map (CommRingCat.ofHom φ₁)
  let x₁ : 𝒳.obj (.mk (op (Spec (CommRingCat.of B₁)))) :=
    (𝒳.map mφ₁.op.toLoc).toFunctor.obj xQ
  -- Step 5: Artin tower `An n = S ⧸ (H ⊔ 𝔪^(N + n))`, order-`N` agreement, and framing iso.
  have hVH_eq : V.I ⊔ 𝔪 ^ N = H ⊔ 𝔪 ^ N := by
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · rw [hI_eq, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hEq : g i = g' i + (g i - g' i) := by ring
      rw [hEq]
      exact Submodule.add_mem_sup (Ideal.subset_span ⟨i, rfl⟩) (hg_modN i)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hEq : g' i = g i + (g' i - g i) := by ring
      rw [hEq]
      exact Submodule.add_mem_sup (hI_eq ▸ Ideal.subset_span ⟨i, rfl⟩)
        (by simpa [neg_sub] using (𝔪 ^ N).neg_mem (hg_modN i))
  let hlePow (n : ℕ) : H ⊔ 𝔪 ^ (N + n) ≤ 𝔪 := sup_le hH_le (Ideal.pow_le_self (by omega))
  let hpowPow (n : ℕ) : ∃ r : ℕ, 𝔪 ^ r ≤ H ⊔ 𝔪 ^ (N + n) := ⟨N + n, le_sup_right⟩
  let An (n : ℕ) : ArtinLocalAlg.{0, u} ℤ k :=
    quotArtin C.toUnramifiedCohenRing d (H ⊔ 𝔪 ^ (N + n)) (hlePow n) (hpowPow n)
  let pStep (n : ℕ) : An (n + 1) ⟶ An n :=
    quotArtinHom C.toUnramifiedCohenRing d
      (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ (N + n))) H)
  let ρ (n : ℕ) : Spec (CommRingCat.of (An n).obj.left) ⟶ Spec (CommRingCat.of B₁) :=
    Spec.map (CommRingCat.ofHom (Q.ρRing (N + n)))
  have hρ_step : ∀ n : ℕ, artinHomSpec (pStep n) ≫ ρ (n + 1) = ρ n := by
    intro n
    rw [artinHomSpec_eq, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro a
    change (pStep n).hom.left.hom (Q.ρRing (N + (n + 1)) (Ideal.Quotient.mk I₀ a)) =
      Q.ρRing (N + n) (Ideal.Quotient.mk I₀ a)
    rw [Q.ρRing_mk (N + (n + 1)) a, Q.ρRing_mk (N + n) a, quotArtinHom_apply_mk]
  have hρ_aug : ∀ n : ℕ,
      artinAugSpec (An n) ≫ ρ n = Spec.map (CommRingCat.ofHom (Q.augB hH_le)) := by
    intro n
    rw [artinAugSpec_eq, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (Q.quotArtin_aug_comp_ρRing hH_le (by omega))
  have hI_le_H0 : V.I ≤ H ⊔ 𝔪 ^ (N + 0) := by
    rw [Nat.add_zero, ← hVH_eq]; exact le_sup_left
  let g0Ring : V.ring →+* (An 0).obj.left := Ideal.Quotient.factor hI_le_H0
  let g0 : Spec (CommRingCat.of (An 0).obj.left) ⟶ Spec (CommRingCat.of V.ring) :=
    Spec.map (CommRingCat.ofHom g0Ring)
  have hg0_aug : artinAugSpec (An 0) ≫ g0 = Spec.map (CommRingCat.ofHom V.aug) := by
    rw [artinAugSpec_eq, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro s
    change (An 0).augmentation (Ideal.Quotient.mk (H ⊔ 𝔪 ^ (N + 0)) s) =
      cohenPowAug C.toUnramifiedCohenRing d s
    exact quotArtin_augmentation_mk C.toUnramifiedCohenRing d _ _ _ s
  have hg0_sq : ρ 0 ≫ mφ₁ = g0 ≫ mQToV := by
    dsimp only [ρ, mφ₁, g0, mQToV]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro e
    change Q.ρRing (N + 0) (Ideal.Quotient.mk I₀ (φ₀ e)) =
      g0Ring (eVI (Ideal.Quotient.mk _ (α.toTarget e)))
    rw [Q.ρRing_mk (N + 0) (φ₀ e), hcompS_φ₀ e, Ideal.quotEquivOfEq_mk]
    change Ideal.Quotient.mk (H ⊔ 𝔪 ^ (N + 0)) _ =
      Ideal.Quotient.mk (H ⊔ 𝔪 ^ (N + 0)) (α.toTarget e)
    rw [Ideal.Quotient.eq]
    have hm : henselToSeries C.dvr C.ring d
        (TauCeti.Henselization.stage (maximalIdeal (polyLocRing C.dvr d)) B (φ e)) -
        α.toTarget e ∈ 𝔪 ^ (N + 0) := by
      rw [Nat.add_zero]
      exact hφ_modN e
    exact Submodule.mem_sup_right hm
  let β0 : (𝒳.map g0.op.toLoc).toFunctor.obj V.xHat ≅
      (𝒳.map (ρ 0).op.toLoc).toFunctor.obj x₁ :=
    (𝒳.map g0.op.toLoc).toFunctor.mapIso isoDesc.symm ≪≫
      (mcIso xQ mQToV g0 (g0 ≫ mQToV) rfl).symm ≪≫
      mcIso xQ mφ₁ (ρ 0) (g0 ≫ mQToV) hg0_sq
  -- Framing isomorphism `((algebraMap B₁ κ(𝔭₁))^* x₁) ≅ e^* x₀`.
  let mAugB : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of B₁) :=
    Spec.map (CommRingCat.ofHom (Q.augB hH_le))
  let isoFrameB : (𝒳.map mAugB.op.toLoc).toFunctor.obj x₁ ≅ x₀ :=
    mcIso x₁ (ρ 0) (artinAugSpec (An 0)) mAugB (hρ_aug 0) ≪≫
      (𝒳.map (artinAugSpec (An 0)).op.toLoc).toFunctor.mapIso β0.symm ≪≫
      (mcIso V.xHat g0 (artinAugSpec (An 0)) (Spec.map (CommRingCat.ofHom V.aug)) hg0_aug).symm ≪≫
      V.framing
  let e := Q.resEquiv hH_le
  let mResB : Spec (CommRingCat.of (IsLocalRing.ResidueField (Localization.AtPrime 𝔭₁.asIdeal))) ⟶
      Spec (CommRingCat.of B₁) :=
    Spec.map (CommRingCat.ofHom
      (algebraMap B₁ (IsLocalRing.ResidueField (Localization.AtPrime 𝔭₁.asIdeal))))
  let mE : Spec (CommRingCat.of (IsLocalRing.ResidueField (Localization.AtPrime 𝔭₁.asIdeal))) ⟶
      Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom e.toRingHom)
  have hmE_comp : mE ≫ mAugB = mResB := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (Q.resEquiv_comp_augB hH_le)
  let isoFrame : (𝒳.map mResB.op.toLoc).toFunctor.obj x₁ ≅
      (𝒳.map mE.op.toLoc).toFunctor.obj x₀ :=
    mcIso x₁ mAugB mE mResB hmE_comp ≪≫ (𝒳.map mE.op.toLoc).toFunctor.mapIso isoFrameB
  -- Step 6: Inductively lift `(g0, β0)` along `pStep n : An (n + 1) ⟶ An n`.
  let liftData (n : ℕ) :=
    Σ (gn : Spec (CommRingCat.of (An n).obj.left) ⟶ Spec (CommRingCat.of V.ring)),
      PLift (artinAugSpec (An n) ≫ gn = Spec.map (CommRingCat.ofHom V.aug)) ×
      ((𝒳.map gn.op.toLoc).toFunctor.obj V.xHat ≅ (𝒳.map (ρ n).op.toLoc).toFunctor.obj x₁)
  have hstepLift : ∀ (n : ℕ) (d : liftData n),
      ∃ d' : liftData (n + 1), artinHomSpec (pStep n) ≫ d'.1 = d.1 := by
    intro n d
    rcases d with ⟨gn, ⟨hgn_aug⟩, βn⟩
    let y' := (𝒳.map (ρ (n + 1)).op.toLoc).toFunctor.obj x₁
    let αn : (𝒳.map gn.op.toLoc).toFunctor.obj V.xHat ≅
        (𝒳.map (artinHomSpec (pStep n)).op.toLoc).toFunctor.obj y' :=
      βn ≪≫ mcIso x₁ (ρ (n + 1)) (artinHomSpec (pStep n)) (ρ n) (hρ_step n)
    obtain ⟨gn', hgn'_comp, βn', _⟩ := V.versalOver (pStep n)
      (quotArtinHom_surjective C.toUnramifiedCohenRing d _) gn hgn_aug y' αn
    have hgn'_aug : artinAugSpec (An (n + 1)) ≫ gn' = Spec.map (CommRingCat.ofHom V.aug) := by
      rw [← artinAugSpec_comp_artinHomSpecZ (pStep n), Category.assoc, hgn'_comp, hgn_aug]
    exact ⟨⟨gn', ⟨hgn'_aug⟩, βn'⟩, hgn'_comp⟩
  let seq : ∀ n : ℕ, liftData n :=
    Nat.rec ⟨g0, ⟨hg0_aug⟩, β0⟩ fun n d ↦ (hstepLift n d).choose
  have hseq_step : ∀ n : ℕ, artinHomSpec (pStep n) ≫ (seq (n + 1)).1 = (seq n).1 :=
    fun n ↦ (hstepLift n (seq n)).choose_spec
  let θn (n : ℕ) : V.ring →+* (An n).obj.left := (Scheme.Spec.preimage (seq n).1).unop.hom
  have hθn_spec : ∀ n : ℕ, Spec.map (CommRingCat.ofHom (θn n)) = (seq n).1 :=
    fun n ↦ by simpa [θn] using Scheme.Spec.map_preimage (seq n).1
  have hθn_0 : θn 0 = g0Ring := by
    have hspec : Spec.map (CommRingCat.ofHom (θn 0)) = Spec.map (CommRingCat.ofHom g0Ring) :=
      hθn_spec 0
    exact congrArg (fun g ↦ g.unop.hom) (Scheme.Spec.map_injective hspec)
  let θnRaw (n : ℕ) : V.ring →+* S ⧸ (H ⊔ 𝔪 ^ (N + n)) := θn n
  have hθn_compat : ∀ n : ℕ,
      (Ideal.Quotient.factor (sup_le_sup_left
        (Ideal.pow_le_pow_right (Nat.le_succ (N + n))) H)).comp (θnRaw (n + 1)) = θnRaw n := by
    intro n
    have hspec : Spec.map (CommRingCat.ofHom
        ((pStep n).hom.left.hom.toRingHom.comp (θn (n + 1)))) =
        Spec.map (CommRingCat.ofHom (θn n)) := by
      rw [hθn_spec n, ← hseq_step n, ← hθn_spec (n + 1), artinHomSpec_eq, ← Spec.map_comp]
      rfl
    have h1 : (pStep n).hom.left.hom.toRingHom.comp (θn (n + 1)) = θn n :=
      congrArg (fun g ↦ g.unop.hom) (Scheme.Spec.map_injective hspec)
    apply RingHom.ext
    intro r
    have h2 : (pStep n).hom.left.hom (θn (n + 1) r) = θn n r := DFunLike.congr_fun h1 r
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (θnRaw (n + 1) r)
    have hle_step : H ⊔ 𝔪 ^ (N + (n + 1)) ≤ H ⊔ 𝔪 ^ (N + n) :=
      sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ (N + n))) H
    change Ideal.Quotient.factor hle_step (θnRaw (n + 1) r) = θn n r
    rw [← h2]
    change Ideal.Quotient.factor hle_step (θnRaw (n + 1) r) =
      (pStep n).hom.left.hom (θnRaw (n + 1) r)
    rw [← hs, Ideal.Quotient.factor_mk]
    exact (quotArtinHom_apply_mk C.toUnramifiedCohenRing d _ s).symm
  -- Step 7: Take the `𝔪H`-adic limit `θ : V.ring →+* S ⧸ H` and prove it is bijective.
  obtain ⟨θ, hθ_fac⟩ := exists_adic_limit_ringHom hH_le θnRaw hθn_compat
  let _ : IsLocalRing (S ⧸ H) := isLocalRing_quotient_of_le_maximalIdeal hH_le
  have hH_ne : H ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hH_le
  have : IsAdicComplete (maximalIdeal (S ⧸ H)) (S ⧸ H) :=
    isAdicComplete_quotient_maximalIdeal H hH_ne
  let augH : (S ⧸ H) →+* k :=
    Ideal.Quotient.lift H (cohenPowAug C.toUnramifiedCohenRing d) fun x hx ↦ by
      rw [← RingHom.mem_ker, ker_cohenPowAug]; exact hH_le hx
  have haugH_surj : Function.Surjective augH := fun c ↦ by
    obtain ⟨s, hs⟩ := cohenPowAug_surjective C.toUnramifiedCohenRing d c
    exact ⟨Ideal.Quotient.mk H s, hs⟩
  have haugH_θ : augH.comp θ = V.aug := by
    let aug0 : (S ⧸ (H ⊔ 𝔪 ^ (N + 0))) →+* k := (An 0).augmentation.toRingHom
    have h1 : aug0.comp
        (Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ 𝔪 ^ (N + 0))) = augH := by
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro s
      change (An 0).augmentation (Ideal.Quotient.mk (H ⊔ 𝔪 ^ (N + 0)) s) =
        cohenPowAug C.toUnramifiedCohenRing d s
      exact quotArtin_augmentation_mk C.toUnramifiedCohenRing d _ _ _ s
    have h2 : aug0.comp g0Ring = V.aug := by
      have hspec : Spec.map (CommRingCat.ofHom ((An 0).augmentation.toRingHom.comp g0Ring)) =
          Spec.map (CommRingCat.ofHom V.aug) := by
        rw [← hg0_aug, artinAugSpec_eq, ← Spec.map_comp]; rfl
      exact congrArg (fun g ↦ g.unop.hom) (Scheme.Spec.map_injective hspec)
    have h0_raw : θnRaw 0 = g0Ring := hθn_0
    rw [← h1, RingHom.comp_assoc, hθ_fac 0, h0_raw, h2]
  have hθ_C : ∀ a : C.ring,
      θ (Ideal.Quotient.mk V.I (MvPowerSeries.C a)) =
        Ideal.Quotient.mk H (MvPowerSeries.C a) := by
    let ψ₁ : C.ring →+* (S ⧸ H) := θ.comp ((Ideal.Quotient.mk V.I).comp MvPowerSeries.C)
    let ψ₂ : C.ring →+* (S ⧸ H) := (Ideal.Quotient.mk H).comp MvPowerSeries.C
    have h1 : augH.comp ψ₁ = C.toUnramifiedCohenRing.residueMap := by
      ext a
      change augH (θ (Ideal.Quotient.mk V.I (MvPowerSeries.C a))) =
        C.toUnramifiedCohenRing.residueMap a
      rw [← RingHom.comp_apply, haugH_θ, V.aug_mk, cohenPowAug_apply,
        MvPowerSeries.constantCoeff_C]
    have h2 : augH.comp ψ₂ = C.toUnramifiedCohenRing.residueMap := by
      ext a
      change cohenPowAug C.toUnramifiedCohenRing d (MvPowerSeries.C a) =
        C.toUnramifiedCohenRing.residueMap a
      rw [cohenPowAug_apply, MvPowerSeries.constantCoeff_C]
    obtain ⟨φC, _, huniqC⟩ :=
      C.toUnramifiedCohenRing.existsUnique_hom_of_isAdicComplete augH haugH_surj
    have hEq : ψ₁ = ψ₂ := (huniqC ψ₁ h1).trans (huniqC ψ₂ h2).symm
    exact fun a ↦ DFunLike.congr_fun hEq a
  have hx_exists : ∀ i : Fin d, ∃ xi : S,
      Ideal.Quotient.mk H xi = θ (Ideal.Quotient.mk V.I (MvPowerSeries.X i)) ∧
      xi - MvPowerSeries.X i ∈ 𝔪 ^ N := by
    intro i
    obtain ⟨yi, hyi⟩ := Ideal.Quotient.mk_surjective
      (θ (Ideal.Quotient.mk V.I (MvPowerSeries.X i)))
    have hmod : yi - MvPowerSeries.X i ∈ H ⊔ 𝔪 ^ N := by
      rw [← Ideal.Quotient.eq]
      have h1 := DFunLike.congr_fun (hθ_fac 0) (Ideal.Quotient.mk V.I (MvPowerSeries.X i))
      have h0_raw : θnRaw 0 = g0Ring := hθn_0
      rw [RingHom.comp_apply, ← hyi, Ideal.Quotient.factor_mk, h0_raw] at h1
      dsimp only [g0Ring] at h1
      rw [Ideal.Quotient.factor_mk] at h1
      simpa only [Nat.add_zero] using h1
    rw [Submodule.mem_sup] at hmod
    rcases hmod with ⟨hi, hhi, mi, hmi, hEq⟩
    refine ⟨yi - hi, ?_, ?_⟩
    · rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hhi, sub_zero, hyi]
    · have hsub : yi - hi - MvPowerSeries.X i = mi := by
        calc
          yi - hi - MvPowerSeries.X i = (yi - MvPowerSeries.X i) - hi := by ring
          _ = (hi + mi) - hi := by rw [← hEq]
          _ = mi := by ring
      rw [hsub]; exact hmi
  choose xLift hx_θ hx_mod using hx_exists
  obtain ⟨Φ, _, _, hΦ_modN, hΦ_comm, hI_le_H⟩ :=
    powerSeries_autoLift_of_mod_pow V.I H θ hN_ge2 hθ_C xLift hx_θ hx_mod
  have hI_map_eq : V.I.map Φ.toRingHom = H := by
    rw [hI_eq] at hI_le_H ⊢
    exact syzygy_artinRees_ideal_map_eq hN_ge1 Φ hΦ_modN g g' L L' hAR hL_gen hg'L'
      hI_le_H hg_modN hL_mod
  have hθ_bij : Function.Bijective θ := by
    constructor
    · refine (injective_iff_map_eq_zero θ).mpr fun q hq ↦ ?_
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      have h0 : Ideal.Quotient.mk H (Φ s) = 0 := by
        have hc := DFunLike.congr_fun hΦ_comm s
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hc
        rw [hc, hq]
      have hmem : Φ s ∈ V.I.map Φ.toRingHom :=
        hI_map_eq.symm ▸ Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [Ideal.mem_map_iff_of_surjective Φ.toRingHom Φ.surjective] at hmem
      rcases hmem with ⟨t, ht, hts⟩
      have hst : s = t := Φ.injective hts.symm
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hst ▸ ht)
    · intro q
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨Ideal.Quotient.mk V.I (Φ.symm s), ?_⟩
      have hc := DFunLike.congr_fun hΦ_comm (Φ.symm s)
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply] at hc
      exact hc.symm
  let θEquiv : V.ring ≃+* (S ⧸ H) := RingEquiv.ofBijective θ hθ_bij
  -- Step 8: Transfer formal versality from `V.xHat` to `x₁` over `Spec k`, then to `𝔭₁`.
  have hversOver : IsStackFormallyVersalOver 𝒳 x₁ mAugB := by
    intro A' A π hπ f hf y' α
    obtain ⟨m₀, hm₀⟩ := exists_maximalIdeal_pow_eq_bot_artin A'
    let n : ℕ := m₀
    have hA'_pow : maximalIdeal A'.obj.left ^ (N + n) = ⊥ :=
      le_antisymm ((Ideal.pow_le_pow_right (Nat.le_add_left n N)).trans hm₀.le) bot_le
    have hA_pow : maximalIdeal A.obj.left ^ (N + n) = ⊥ :=
      maximalIdeal_pow_eq_bot_of_surj π hπ hA'_pow
    obtain ⟨u, hu_ρ, hu_aug⟩ := Q.factor_artin_hom hH_le (m := N + n) (by omega) hA_pow f hf
    let gn := (seq n).1
    let βn := (seq n).2.2
    let h : Spec (CommRingCat.of A.obj.left) ⟶ Spec (CommRingCat.of V.ring) := u ≫ gn
    have hh_aug : artinAugSpec A ≫ h = Spec.map (CommRingCat.ofHom V.aug) := by
      rw [← Category.assoc, hu_aug, (seq n).2.1.down]
    let αV : (𝒳.map h.op.toLoc).toFunctor.obj V.xHat ≅
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.obj y' :=
      mcIso V.xHat gn u h rfl ≪≫ (𝒳.map u.op.toLoc).toFunctor.mapIso βn ≪≫
        (mcIso x₁ (ρ n) u f hu_ρ).symm ≪≫ α
    obtain ⟨h', hh'_comp, γ, hγ⟩ := V.versalOver π hπ h hh_aug y' αV
    let _ : IsLocalRing V.ring := V.isLocalRing
    have hθn_surj : Function.Surjective (θn n) := by
      change Function.Surjective (θnRaw n)
      rw [← hθ_fac n]
      have hfac_surj : Function.Surjective
          (Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ 𝔪 ^ (N + n))) := by
        intro y
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk H s, Ideal.Quotient.factor_mk _ _⟩
      exact hfac_surj.comp θEquiv.surjective
    have hker_θn : RingHom.ker (θn n) = maximalIdeal V.ring ^ (N + n) := by
      change RingHom.ker (θnRaw n) = maximalIdeal V.ring ^ (N + n)
      rw [← hθ_fac n]
      have hmaxV : (maximalIdeal V.ring).map θEquiv.toRingHom = maximalIdeal (S ⧸ H) := by
        apply IsLocalRing.eq_maximalIdeal
        refine Ideal.IsMaximal.map_of_surjective_of_ker_le θEquiv.surjective ?_
        intro x hx
        rw [RingHom.mem_ker] at hx
        have hx0 : x = 0 := θEquiv.injective (hx.trans (map_zero _).symm)
        rw [hx0]
        exact Ideal.zero_mem _
      ext r
      rw [RingHom.mem_ker, RingHom.comp_apply]
      change θEquiv r ∈ RingHom.ker
        (Ideal.Quotient.factor (le_sup_left : H ≤ H ⊔ 𝔪 ^ (N + n))) ↔
        r ∈ maximalIdeal V.ring ^ (N + n)
      rw [ker_factor_sup_pow hH_le (N + n), ← hmaxV, ← Ideal.map_pow,
        Ideal.mem_map_iff_of_surjective θEquiv.toRingHom θEquiv.surjective]
      constructor
      · rintro ⟨t, ht, htr⟩
        exact (θEquiv.injective htr) ▸ ht
      · intro hr; exact ⟨r, hr, rfl⟩
    let h'Ring : V.ring →+* A'.obj.left := (Scheme.Spec.preimage h').unop.hom
    have hh'_eq : Spec.map (CommRingCat.ofHom h'Ring) = h' := by
      simpa [h'Ring] using Scheme.Spec.map_preimage h'
    have hh'_aug : A'.augmentation.toRingHom.comp h'Ring = V.aug := by
      have h1 : artinAugSpec A' ≫ h' = Spec.map (CommRingCat.ofHom V.aug) := by
        rw [← artinAugSpec_comp_artinHomSpecZ π, Category.assoc, hh'_comp, hh_aug]
      have hspec : Spec.map (CommRingCat.ofHom (A'.augmentation.toRingHom.comp h'Ring)) =
          Spec.map (CommRingCat.ofHom V.aug) := by
        rw [← h1, ← hh'_eq, artinAugSpec_eq, ← Spec.map_comp]; rfl
      exact congrArg (fun g ↦ g.unop.hom) (Scheme.Spec.map_injective hspec)
    have hker_le : RingHom.ker (θn n) ≤ RingHom.ker h'Ring := by
      rw [hker_θn]
      change maximalIdeal V.ring ^ (N + n) ≤ Ideal.comap h'Ring ⊥
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      have hmax_le : (maximalIdeal V.ring).map h'Ring ≤ maximalIdeal A'.obj.left := by
        rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, ← ker_artin_augmentation A', RingHom.mem_ker, ← RingHom.comp_apply,
          hh'_aug, ← RingHom.mem_ker, V.ker_aug]
        exact hr
      have hpow_le : (maximalIdeal V.ring).map h'Ring ^ (N + n) ≤
          maximalIdeal A'.obj.left ^ (N + n) := Ideal.pow_right_mono hmax_le (N + n)
      rw [hA'_pow] at hpow_le
      exact hpow_le.trans bot_le
    let eθn : (V.ring ⧸ RingHom.ker (θn n)) ≃+* (An n).obj.left :=
      RingHom.quotientKerEquivOfSurjective hθn_surj
    let u'Ring : (An n).obj.left →+* A'.obj.left :=
      (Ideal.Quotient.lift (RingHom.ker (θn n)) h'Ring
        (fun a ha ↦ RingHom.mem_ker.mp (hker_le ha))).comp eθn.symm.toRingHom
    have hu'Ring_comp : u'Ring.comp (θn n) = h'Ring := by
      apply RingHom.ext
      intro r
      change Ideal.Quotient.lift (RingHom.ker (θn n)) h'Ring
        (fun a ha ↦ RingHom.mem_ker.mp (hker_le ha))
        (eθn.symm (eθn (Ideal.Quotient.mk _ r))) = h'Ring r
      rw [eθn.symm_apply_apply, Ideal.Quotient.lift_mk]
    let u' : Spec (CommRingCat.of A'.obj.left) ⟶ Spec (CommRingCat.of (An n).obj.left) :=
      Spec.map (CommRingCat.ofHom u'Ring)
    have hu'_gn : u' ≫ gn = h' := by
      dsimp only [gn, u']
      rw [← hθn_spec n, ← hh'_eq, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext hu'Ring_comp
    have hpu' : artinHomSpec π ≫ u' = u := by
      let uA : Spec (CommRingCat.of A.obj.left) ⟶ Spec (CommRingCat.of (An n).obj.left) := u
      let uRing : (An n).obj.left →+* A.obj.left := (Scheme.Spec.preimage uA).unop.hom
      have hu_eq : Spec.map (CommRingCat.ofHom uRing) = uA := by
        simpa [uRing] using Scheme.Spec.map_preimage uA
      have hEq_comp :
          (π.hom.left.hom.toRingHom.comp u'Ring).comp (θn n) = uRing.comp (θn n) := by
        have hspec : Spec.map (CommRingCat.ofHom
            ((π.hom.left.hom.toRingHom.comp u'Ring).comp (θn n))) =
            Spec.map (CommRingCat.ofHom (uRing.comp (θn n))) := by
          rw [RingHom.comp_assoc, hu'Ring_comp]
          have hL : Spec.map (CommRingCat.ofHom (π.hom.left.hom.toRingHom.comp h'Ring)) =
              artinHomSpec π ≫ h' := by
            rw [artinHomSpec_eq, ← hh'_eq, ← Spec.map_comp]; rfl
          have hR : Spec.map (CommRingCat.ofHom (uRing.comp (θn n))) = uA ≫ gn := by
            dsimp only [gn]
            rw [← hu_eq, ← hθn_spec n, ← Spec.map_comp]; rfl
          rw [hL, hR]
          exact hh'_comp
        exact congrArg (fun g ↦ g.unop.hom) (Scheme.Spec.map_injective hspec)
      have hEq_ring : π.hom.left.hom.toRingHom.comp u'Ring = uRing := by
        apply RingHom.ext
        intro z
        obtain ⟨r, rfl⟩ := hθn_surj z
        exact DFunLike.congr_fun hEq_comp r
      change artinHomSpec π ≫ u' = uA
      rw [artinHomSpec_eq, ← hu_eq, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext hEq_ring
    let f' : Spec (CommRingCat.of A'.obj.left) ⟶ Spec (CommRingCat.of B₁) := u' ≫ ρ n
    have hf'_comp : artinHomSpec π ≫ f' = f := by
      dsimp only [f']
      rw [← Category.assoc, hpu', hu_ρ]
    let β : (𝒳.map f'.op.toLoc).toFunctor.obj x₁ ≅ y' :=
      mcIso x₁ (ρ n) u' f' rfl ≪≫ (𝒳.map u'.op.toLoc).toFunctor.mapIso βn.symm ≪≫
        (mcIso V.xHat gn u' h' hu'_gn).symm ≪≫ γ
    exact ⟨f', hf'_comp, β,
      transfer_lift_coherence x₁ V.xHat y' (artinHomSpec π) u u' (ρ n) gn f f' h h'
        hpu' hu_ρ rfl rfl hu'_gn hf'_comp hh'_comp βn α γ hγ⟩
  have hversAt : IsStackFormallyVersalAt 𝒳 x₁ 𝔭₁ :=
    isStackFormallyVersalAt_of_isStackFormallyVersalOver_equiv 𝒳 x₁ 𝔭₁ (Q.augB hH_le) e
      (Q.resEquiv_comp_augB hH_le) hversOver
  exact ⟨B₁, inferInstance, hB₁_ft, 𝔭₁, x₁, e, hversAt, ⟨isoFrame⟩⟩

end MainAlgebraization

end TauCeti.AlgebraicGeometry
