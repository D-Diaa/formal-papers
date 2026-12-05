module

public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.MvPolynomial.Ideal

import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.CohenMacaulay.Localization
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.LocalRing.Spectrum
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Hartshorne's Connectedness Theorem and Punctured Spectra

In any Noetherian local ring `(R, 𝔪)` with `2 ≤ depth R`, the punctured spectrum `Spec(R) \ {𝔪}` is
connected, and consequently in any Cohen–Macaulay local ring no decomposition of `Spec(R)` into two
proper Zariski closed subsets intersects in codimension `2` or greater (Hartshorne 1962). We prove
the algebraic ideal-sum obstruction directly from a length-`2` regular sequence and local idempotent
rigidity (`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`), without assuming `R` is reduced, and
construct the sharpness witness of two coordinate planes meeting at a point in `𝔸^4_k` (reduced,
`(R_0)`, `(S_1)`, equidimensional of dimension `2`, disconnected punctured spectrum, `depth = 1`,
not Cohen–Macaulay) alongside the positive depth-`2` witness `IsLocalRing.AffinePlaneLocalRing`.

## Main declarations

* `IsLocalRing.le_nilradical_or_le_nilradical_of_two_le_depth`,
  `IsLocalRing.eq_bot_or_eq_bot_of_two_le_depth`,
  `PrimeSpectrum.zeroLocus_eq_univ_or_eq_univ_of_two_le_depth`: depth-`2` ideal-sum obstructions.
* `IsLocalRing.isConnected_compl_closedPoint_of_two_le_depth`,
  `IsLocalRing.connectedSpace_compl_closedPoint_of_two_le_depth`,
  `Module.IsCohenMacaulay.isConnected_compl_closedPoint`: punctured-spectrum connectedness.
* `Module.IsCohenMacaulay.height_sup_le_one`,
  `Module.IsCohenMacaulay.ringKrullDim_le_ringKrullDim_quotient_sup_add_one`,
  `PrimeSpectrum.height_sup_le_one_of_zeroLocus_union_eq_univ`: codimension-one connectedness.
* `IsLocalRing.TwoPlanesAlgebra`, `IsLocalRing.twoPlanesOriginIdeal`,
  `IsLocalRing.TwoPlanesLocalRing`, `IsLocalRing.twoPlanesLeftIdeal`,
  `IsLocalRing.twoPlanesRightIdeal`, `IsLocalRing.AffinePlaneLocalRing`: negative and positive
  punctured-spectrum connectedness witnesses over any field `k`.
-/

@[expose] public section
universe u
open IsLocalRing RingTheory.Sequence Pointwise
/-! ### Algebraic ideal-sum obstruction in depth at least two -/
namespace IsLocalRing
section DepthTwoObstruction
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
/-- **Algebraic ideal-sum obstruction in depth at least two.** Over a Noetherian local ring `(R, 𝔪)`
with `2 ≤ depth R`, `I ⊓ J ≤ nilradical R` and `𝔪 ≤ (I ⊔ J).radical` force `I ≤ nilradical R` or
`J ≤ nilradical R`. -/
theorem le_nilradical_or_le_nilradical_of_two_le_depth (hdepth : 2 ≤ depth (ModuleCat.of R R))
    {I J : Ideal R} (hIJ : I ⊓ J ≤ nilradical R) (hm : maximalIdeal R ≤ (I ⊔ J).radical) :
    I ≤ nilradical R ∨ J ≤ nilradical R := by
  obtain ⟨m_raw, hm_raw⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical
    (IsNoetherian.noetherian (I * J))).2 (Ideal.mul_le_inf.trans hIJ)
  let m : ℕ := m_raw + 1; let I₀ : Ideal R := I ^ m; let J₀ : Ideal R := J ^ m
  have hI₀J₀ : I₀ * J₀ = ⊥ := by
    change I ^ m * J ^ m = ⊥; rw [← mul_pow, pow_succ, hm_raw, zero_mul, Ideal.zero_eq_bot]
  have hm_rad : maximalIdeal R ≤ (I₀ ⊔ J₀).radical :=
    hm.trans ((I₀ ⊔ J₀).radical_isRadical.radical_le_iff.2
      (sup_le (fun _ ha ↦ ⟨m, Ideal.mem_sup_left (Ideal.pow_mem_pow ha m)⟩)
        (fun _ hb ↦ ⟨m, Ideal.mem_sup_right (Ideal.pow_mem_pow hb m)⟩)))
  obtain ⟨t_raw, ht_raw⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg hm_rad (IsNoetherian.noetherian _)
  let t : ℕ := t_raw + 1
  have ht_le : maximalIdeal R ^ t ≤ I₀ ⊔ J₀ :=
    (Ideal.pow_le_pow_right (Nat.le_succ t_raw)).trans ht_raw
  obtain ⟨rs, hlen, hmem, hreg⟩ := exists_isWeaklyRegular_of_le_depth (ModuleCat.of R R) hdepth
  obtain ⟨x, z, rfl⟩ := List.length_eq_two.1 hlen
  have hreg_x := (isWeaklyRegular_cons_iff R x [z]).1 hreg
  have hreg_xt : IsSMulRegular R (x ^ t) := hreg_x.1.pow t
  have hreg_zt : IsSMulRegular (QuotSMulTop (x ^ t) R) (z ^ t) :=
    hreg.isSMulRegular_quotSMulTop_pow t t
  obtain ⟨u₁, hu₁, v₁, hv₁, hx_eq⟩ := Submodule.mem_sup.1
    (ht_le (Ideal.pow_mem_pow (hmem x (by simp)) t))
  obtain ⟨u₂, hu₂, v₂, hv₂, hz_eq⟩ := Submodule.mem_sup.1
    (ht_le (Ideal.pow_mem_pow (hmem z (by simp)) t))
  have hv₂u₁ : v₂ * u₁ = 0 :=
    (Submodule.mem_bot (R := R)).1 (hI₀J₀ ▸ mul_comm v₂ u₁ ▸ Ideal.mul_mem_mul hu₁ hv₂)
  have hv₁u₂ : v₁ * u₂ = 0 :=
    (Submodule.mem_bot (R := R)).1 (hI₀J₀ ▸ mul_comm v₁ u₂ ▸ Ideal.mul_mem_mul hu₂ hv₁)
  have hrel : (x ^ t) • u₂ = (z ^ t) • u₁ := by
    simp only [smul_eq_mul, ← hx_eq, ← hz_eq]; linear_combination hv₁u₂ - hv₂u₁
  obtain ⟨r, -, hr⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
    ((TauCeti.isSMulRegular_quotSMulTop_iff.1 hreg_zt) u₁ u₂ hrel)
  simp only [smul_eq_mul] at hr
  have hv₁_eq : v₁ = x ^ t * (1 - r) := by
    calc v₁ = (u₁ + v₁) - u₁ := by ring
      _ = x ^ t - x ^ t * r := by rw [hx_eq, hr]
      _ = x ^ t * (1 - r) := by ring
  have hu₁v₁ : u₁ * v₁ = 0 := (Submodule.mem_bot (R := R)).1 (hI₀J₀ ▸ Ideal.mul_mem_mul hu₁ hv₁)
  have hx2t_zero : (x ^ (2 * t)) • (r * (1 - r)) = (x ^ (2 * t)) • (0 : R) := by
    simp only [smul_eq_mul, mul_zero]
    rw [show x ^ (2 * t) * (r * (1 - r)) = u₁ * v₁ by rw [← hr, hv₁_eq, two_mul, pow_add]; ring,
      hu₁v₁]
  have hidem : IsIdempotentElem r := by
    have h0 : r * (1 - r) = 0 := (hreg_x.1.pow (2 * t)) hx2t_zero
    rw [IsIdempotentElem]; linear_combination -h0
  have hkill : ∀ {A B : Ideal R}, A * B = ⊥ → x ^ t ∈ B → A = ⊥ := fun {A B} hAB hxtB ↦
    eq_bot_iff.2 fun a ha ↦ (Submodule.mem_bot (R := R)).2 <| hreg_xt.right_eq_zero_of_smul <| by
      simp only [smul_eq_mul]
      exact (Submodule.mem_bot (R := R)).1 (hAB ▸ mul_comm (x ^ t) a ▸ Ideal.mul_mem_mul ha hxtB)
  rcases hidem.eq_zero_or_eq_one_of_isLocalRing with rfl | rfl
  · have hI₀_bot := hkill hI₀J₀ ((show v₁ = x ^ t by simpa using hv₁_eq) ▸ hv₁)
    exact Or.inl fun a ha ↦ ⟨m, (Submodule.mem_bot (R := R)).1 (hI₀_bot ▸ Ideal.pow_mem_pow ha m)⟩
  · have hJ₀_bot := hkill (mul_comm J₀ I₀ ▸ hI₀J₀)
      ((show u₁ = x ^ t by simpa using hr.symm) ▸ hu₁)
    exact Or.inr fun b hb ↦ ⟨m, (Submodule.mem_bot (R := R)).1 (hJ₀_bot ▸ Ideal.pow_mem_pow hb m)⟩

/-- In a reduced Noetherian local ring `(R, 𝔪)` with `2 ≤ depth R`, `I ⊓ J = ⊥` and
`𝔪 ≤ (I ⊔ J).radical` imply `I = ⊥ ∨ J = ⊥`. -/
theorem eq_bot_or_eq_bot_of_two_le_depth [IsReduced R] (hdepth : 2 ≤ depth (ModuleCat.of R R))
    {I J : Ideal R} (hIJ : I ⊓ J = ⊥) (hm : maximalIdeal R ≤ (I ⊔ J).radical) : I = ⊥ ∨ J = ⊥ := by
  rcases le_nilradical_or_le_nilradical_of_two_le_depth hdepth (hIJ.le.trans bot_le) hm with hI | hJ
  · exact Or.inl (le_bot_iff.1 (by rwa [nilradical_eq_zero, Ideal.zero_eq_bot] at hI))
  · exact Or.inr (le_bot_iff.1 (by rwa [nilradical_eq_zero, Ideal.zero_eq_bot] at hJ))
end DepthTwoObstruction
end IsLocalRing

namespace PrimeSpectrum
section DepthTwoZeroLocus
variable {R : Type u} [CommRing R]
private lemma inf_le_nilradical_of_zeroLocus_union_eq_univ {I J : Ideal R}
    (hcov : zeroLocus (I : Set R) ∪ zeroLocus (J : Set R) = Set.univ) : I ⊓ J ≤ nilradical R := by
  rw [← zeroLocus_inf] at hcov
  have hvan := congrArg vanishingIdeal hcov
  rw [vanishingIdeal_zeroLocus_eq_radical, vanishingIdeal_univ, nilradical] at hvan
  exact Ideal.le_radical.trans hvan.le

private lemma not_le_nilradical_of_zeroLocus_ne_univ {K : Ideal R}
    (hK : zeroLocus (K : Set R) ≠ Set.univ) : ¬ K ≤ nilradical R := fun hle ↦
  hK (Set.eq_univ_iff_forall.2 fun p ↦ show K ≤ p.asIdeal from
    hle.trans (p.isPrime.radical_le_iff.2 bot_le))

variable [IsLocalRing R] [IsNoetherianRing R]
/-- In a Noetherian local ring `(R, 𝔪)` with `2 ≤ depth R`, if `V(I) ∪ V(J) = Spec(R)` and
`V(I ⊔ J) ⊆ {𝔪}`, then `V(I) = Spec(R)` or `V(J) = Spec(R)`. -/
theorem zeroLocus_eq_univ_or_eq_univ_of_two_le_depth (hdepth : 2 ≤ depth (ModuleCat.of R R))
    {I J : Ideal R} (hcov : zeroLocus (I : Set R) ∪ zeroLocus (J : Set R) = Set.univ)
    (hint : zeroLocus ((I ⊔ J : Ideal R) : Set R) ⊆ {closedPoint R}) :
    zeroLocus (I : Set R) = Set.univ ∨ zeroLocus (J : Set R) = Set.univ := by
  have hm : maximalIdeal R ≤ (I ⊔ J).radical := by
    have hvan := vanishingIdeal_anti_mono hint
    rwa [vanishingIdeal_singleton, vanishingIdeal_zeroLocus_eq_radical] at hvan
  rcases le_nilradical_or_le_nilradical_of_two_le_depth hdepth
    (inf_le_nilradical_of_zeroLocus_union_eq_univ hcov) hm with hI | hJ
  · exact Or.inl (Set.eq_univ_iff_forall.2 fun p ↦
      show I ≤ p.asIdeal from hI.trans (p.isPrime.radical_le_iff.2 bot_le))
  · exact Or.inr (Set.eq_univ_iff_forall.2 fun p ↦
      show J ≤ p.asIdeal from hJ.trans (p.isPrime.radical_le_iff.2 bot_le))
end DepthTwoZeroLocus
end PrimeSpectrum
/-! ### Connectedness of the punctured spectrum -/
namespace IsLocalRing
section PuncturedConnectedness
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
/-- In a Noetherian local ring `(R, 𝔪)` satisfying `2 ≤ depth R`, the punctured spectrum
`{closedPoint R}ᶜ` is nonempty. -/
theorem nonempty_compl_closedPoint_of_two_le_depth (hdepth : 2 ≤ depth (ModuleCat.of R R)) :
    ({closedPoint R}ᶜ : Set (PrimeSpectrum R)).Nonempty :=
  (TauCeti.IsLocalRing.dense_compl_singleton_closedPoint_of_one_le_depth
    (one_le_two.trans hdepth)).nonempty

/-- In a Noetherian local ring `(R, 𝔪)` satisfying `2 ≤ depth R`, the punctured spectrum
`{closedPoint R}ᶜ` is preconnected. -/
theorem isPreconnected_compl_closedPoint_of_two_le_depth (hdepth : 2 ≤ depth (ModuleCat.of R R)) :
    IsPreconnected ({closedPoint R}ᶜ : Set (PrimeSpectrum R)) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hcov hdisj
  obtain ⟨I₀, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal u).1 hu
  obtain ⟨J₀, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal v).1 hv
  let I : Ideal R := I₀ ⊓ maximalIdeal R; let J : Ideal R := J₀ ⊓ maximalIdeal R
  have hnorm : ∀ K : Ideal R,
      ({closedPoint R}ᶜ : Set (PrimeSpectrum R)) ∩
        PrimeSpectrum.zeroLocus ((K ⊓ maximalIdeal R : Ideal R) : Set R) =
      ({closedPoint R}ᶜ : Set (PrimeSpectrum R)) ∩ PrimeSpectrum.zeroLocus (K : Set R) := fun K ↦ by
    rw [PrimeSpectrum.zeroLocus_inf]; ext p
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union,
      PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, h.resolve_right fun hm ↦ hp (PrimeSpectrum.ext
      (le_antisymm (le_maximalIdeal p.isPrime.ne_top) hm))⟩, fun ⟨hp, h⟩ ↦ ⟨hp, Or.inl h⟩⟩
  have hI_on_U := hnorm I₀; have hJ_on_U := hnorm J₀
  have huniv : PrimeSpectrum.zeroLocus (I : Set R) ∪ PrimeSpectrum.zeroLocus (J : Set R) =
      Set.univ := Set.eq_univ_iff_forall.2 fun p ↦ by
    by_cases hp : p = closedPoint R
    · subst hp; exact Or.inl (show I ≤ maximalIdeal R from inf_le_right)
    · exact (hcov hp).imp (fun h ↦ (hI_on_U.symm.subset ⟨hp, h⟩).2)
        (fun h ↦ (hJ_on_U.symm.subset ⟨hp, h⟩).2)
  have hIJ_sub : PrimeSpectrum.zeroLocus ((I ⊔ J : Ideal R) : Set R) ⊆ {closedPoint R} := by
    intro p hp; rw [PrimeSpectrum.zeroLocus_sup] at hp; by_contra hne
    have hmem : p ∈ ({closedPoint R}ᶜ : Set (PrimeSpectrum R)) ∩
        (PrimeSpectrum.zeroLocus (I₀ : Set R) ∩ PrimeSpectrum.zeroLocus (J₀ : Set R)) :=
      ⟨hne, (hI_on_U.subset ⟨hne, hp.1⟩).2, (hJ_on_U.subset ⟨hne, hp.2⟩).2⟩
    rw [hdisj] at hmem; exact hmem
  rcases PrimeSpectrum.zeroLocus_eq_univ_or_eq_univ_of_two_le_depth hdepth huniv hIJ_sub with
    hI | hJ
  · exact Or.inl fun p hp ↦ (hI_on_U.subset ⟨hp, hI.symm ▸ Set.mem_univ p⟩).2
  · exact Or.inr fun p hp ↦ (hJ_on_U.subset ⟨hp, hJ.symm ▸ Set.mem_univ p⟩).2

/-- **Hartshorne's punctured-spectrum connectedness theorem.** In a Noetherian local ring `(R, 𝔪)`
with `2 ≤ depth R`, the punctured spectrum `{closedPoint R}ᶜ` is connected. -/
theorem isConnected_compl_closedPoint_of_two_le_depth (hdepth : 2 ≤ depth (ModuleCat.of R R)) :
    IsConnected ({closedPoint R}ᶜ : Set (PrimeSpectrum R)) :=
  ⟨nonempty_compl_closedPoint_of_two_le_depth hdepth,
    isPreconnected_compl_closedPoint_of_two_le_depth hdepth⟩

/-- Subspace `ConnectedSpace` form of punctured-spectrum connectedness in depth at least `2`. -/
theorem connectedSpace_compl_closedPoint_of_two_le_depth (hdepth : 2 ≤ depth (ModuleCat.of R R)) :
    ConnectedSpace ↥({closedPoint R}ᶜ : Set (PrimeSpectrum R)) :=
  isConnected_iff_connectedSpace.1 (isConnected_compl_closedPoint_of_two_le_depth hdepth)
end PuncturedConnectedness
end IsLocalRing
/-! ### Hartshorne's codimension-one connectedness for Cohen–Macaulay local rings -/
namespace Module.IsCohenMacaulay
section GeneralLocalPrelims
variable {S : Type u} [CommRing S] [IsLocalRing S]
/-- In any local ring `(S, 𝔪)`, if `I` and `J` are ideals satisfying `I ⊓ J ≤ nilradical S`,
`¬ I ≤ nilradical S`, and `¬ J ≤ nilradical S`, then `I ⊔ J ≤ 𝔪`. -/
theorem sup_le_maximalIdeal_of_inf_le_nilradical {I J : Ideal S} (hIJ : I ⊓ J ≤ nilradical S)
    (hI : ¬ I ≤ nilradical S) (hJ : ¬ J ≤ nilradical S) : I ⊔ J ≤ maximalIdeal S :=
  sup_le (le_maximalIdeal fun htop ↦ hJ (by rwa [htop, top_inf_eq] at hIJ))
    (le_maximalIdeal fun htop ↦ hI (by rwa [htop, inf_top_eq] at hIJ))

/-- In any local ring `(S, 𝔪)`, if `I` and `J` are ideals satisfying `I ⊓ J ≤ nilradical S`,
`¬ I ≤ nilradical S`, and `¬ J ≤ nilradical S`, then `I ⊔ J ≠ ⊤`. -/
theorem sup_ne_top_of_inf_le_nilradical {I J : Ideal S} (hIJ : I ⊓ J ≤ nilradical S)
    (hI : ¬ I ≤ nilradical S) (hJ : ¬ J ≤ nilradical S) : I ⊔ J ≠ ⊤ := fun htop ↦
  (maximalIdeal.isMaximal S).ne_top
    (top_le_iff.1 (htop ▸ sup_le_maximalIdeal_of_inf_le_nilradical hIJ hI hJ))

/-- In any local ring `(S, 𝔪)`, if `I` and `J` are ideals satisfying `I ⊓ J ≤ nilradical S`,
`¬ I ≤ nilradical S`, and `¬ J ≤ nilradical S`, then `1 ≤ ringKrullDim S`. -/
theorem one_le_ringKrullDim_of_inf_le_nilradical {I J : Ideal S} (hIJ : I ⊓ J ≤ nilradical S)
    (hI : ¬ I ≤ nilradical S) (hJ : ¬ J ≤ nilradical S) : 1 ≤ ringKrullDim S := by
  have hsup_le := sup_le_maximalIdeal_of_inf_le_nilradical hIJ hI hJ
  have hex : ∃ p : PrimeSpectrum S, p.asIdeal < maximalIdeal S := by
    by_contra! hall; refine hI ((le_sup_left.trans hsup_le).trans ?_)
    rw [nilradical, Ideal.radical_eq_sInf]; refine le_sInf ?_
    rintro q ⟨-, hq⟩; by_contra hnot_le
    exact hall ⟨q, hq⟩ (lt_of_le_not_ge (le_maximalIdeal hq.ne_top) hnot_le)
  obtain ⟨p, hp⟩ := hex; exact Order.one_le_krullDim_iff.2 ⟨p, closedPoint S, hp⟩
end GeneralLocalPrelims
section CodimensionOne
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
private lemma ideal_height_add_ringKrullDim_quotient (hCM : Module.IsCohenMacaulay R R)
    {K : Ideal R} (hK : K ≠ ⊤) :
    (K.height : WithBot ℕ∞) + ringKrullDim (R ⧸ K) = ringKrullDim R := by
  refine le_antisymm K.height_add_ringKrullDim_quotient_le ?_
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top hK)
  have hex : ∃ p ∈ K.minimalPrimes, p.height = n := by
    by_contra! hall
    have hgt : ((n + 1 : ℕ) : ℕ∞) ≤ K.height := K.height_eq_inf_minimalPrimes ▸
      le_iInf₂ fun p hp ↦ Order.add_one_le_of_lt
        (lt_of_le_of_ne (hn ▸ K.height_eq_inf_minimalPrimes ▸ iInf₂_le p hp) (hall p hp).symm)
    rw [← hn] at hgt; exact Nat.not_succ_le_self n (by exact_mod_cast hgt)
  obtain ⟨p, hp, hpn⟩ := hex; have := hp.isPrime
  calc ringKrullDim R = (p.height : WithBot ℕ∞) + ringKrullDim (R ⧸ p) :=
        (hCM.height_add_ringKrullDim_quotient p).symm
    _ = (K.height : WithBot ℕ∞) + ringKrullDim (R ⧸ p) := by rw [hpn, hn]
    _ ≤ (K.height : WithBot ℕ∞) + ringKrullDim (R ⧸ K) := by
        gcongr; exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hp.le)

/-- In a Cohen–Macaulay Noetherian local ring `(R, 𝔪)` satisfying `2 ≤ ringKrullDim R`, the
punctured spectrum `{closedPoint R}ᶜ` is connected. -/
theorem isConnected_compl_closedPoint (hCM : Module.IsCohenMacaulay R R)
    (hdim : 2 ≤ ringKrullDim R) : IsConnected ({closedPoint R}ᶜ : Set (PrimeSpectrum R)) := by
  have hdepth_eq : (depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R := by
    simpa only [Module.supportDim_self_eq_ringKrullDim] using hCM.depth_eq
  exact isConnected_compl_closedPoint_of_two_le_depth
    (WithBot.coe_le_coe.1 (hdim.trans_eq hdepth_eq.symm))

/-- **Hartshorne's codimension-one connectedness (height bound).** Over a Cohen–Macaulay local ring,
`I ⊓ J ≤ nilradical R`, `¬ I ≤ nilradical R`, and `¬ J ≤ nilradical R` give `(I ⊔ J).height ≤ 1`. -/
theorem height_sup_le_one (hCM : Module.IsCohenMacaulay R R) {I J : Ideal R}
    (hIJ : I ⊓ J ≤ nilradical R) (hI : ¬ I ≤ nilradical R) (hJ : ¬ J ≤ nilradical R) :
    (I ⊔ J).height ≤ 1 := by
  classical
  let M₀ : Finset (Ideal R) := (minimalPrimes.finite_of_isNoetherianRing R).toFinset
  have hmem_M₀ {q : Ideal R} : q ∈ M₀ ↔ q ∈ minimalPrimes R := Set.Finite.mem_toFinset _
  let M₁ := M₀.filter (I ≤ ·); let M₂ := M₀.filter (J ≤ ·)
  have hcov : ∀ q ∈ minimalPrimes R, q ∈ M₁ ∨ q ∈ M₂ := fun q hq ↦
    (hq.isPrime.inf_le.1 (hIJ.trans (hq.isPrime.radical_le_iff.2 bot_le))).imp
      (fun hIq ↦ Finset.mem_filter.2 ⟨hmem_M₀.2 hq, hIq⟩)
      (fun hJq ↦ Finset.mem_filter.2 ⟨hmem_M₀.2 hq, hJq⟩)
  have hne_of : ∀ {A : Finset (Ideal R)} {K : Ideal R}, ¬ K ≤ nilradical R →
      (∀ q ∈ minimalPrimes R, q ∉ A → K ≤ q) → A.Nonempty := fun hK hle ↦ by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hK ?_; rw [nilradical, ← Ideal.sInf_minimalPrimes]
    exact le_sInf fun q hq ↦ hle q hq (hemp ▸ Finset.notMem_empty q)
  have hM₁_ne := hne_of hJ fun q hq hn ↦ (Finset.mem_filter.1 ((hcov q hq).resolve_left hn)).2
  have hM₂_ne := hne_of hI fun q hq hn ↦ (Finset.mem_filter.1 ((hcov q hq).resolve_right hn)).2
  by_cases hinter : (M₁ ∩ M₂).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hinter; obtain ⟨hq₀₁, hq₀₂⟩ := Finset.mem_inter.1 hq₀
    have hq₀_min : q₀ ∈ minimalPrimes R := hmem_M₀.1 (Finset.mem_filter.1 hq₀₁).1
    have := hq₀_min.isPrime
    calc (I ⊔ J).height ≤ q₀.height :=
          Ideal.height_mono (sup_le (Finset.mem_filter.1 hq₀₁).2 (Finset.mem_filter.1 hq₀₂).2)
      _ = 0 := Ideal.height_eq_zero_iff.2 hq₀_min
      _ ≤ 1 := zero_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hinter
    let I₁ : Ideal R := M₁.inf id; let J₁ : Ideal R := M₂.inf id
    have hIJ_le_₁ : I ⊔ J ≤ I₁ ⊔ J₁ := sup_le_sup
      (Finset.le_inf fun _ hq ↦ (Finset.mem_filter.1 hq).2)
      (Finset.le_inf fun _ hq ↦ (Finset.mem_filter.1 hq).2)
    have hle_m_of : ∀ {A : Finset (Ideal R)}, A.Nonempty → (∀ q ∈ A, q ∈ M₀) →
        A.inf id ≤ maximalIdeal R := fun ⟨_, hq⟩ hsub ↦
      (Finset.inf_le hq).trans (le_maximalIdeal (hmem_M₀.1 (hsub _ hq)).isPrime.ne_top)
    have hI₁J₁_nil : I₁ ⊓ J₁ = nilradical R := by
      rw [nilradical, ← Ideal.sInf_minimalPrimes]
      refine le_antisymm (le_sInf fun q hq ↦ (hcov q hq).elim
        (fun h1 ↦ inf_le_left.trans (Finset.inf_le h1))
        (fun h2 ↦ inf_le_right.trans (Finset.inf_le h2)))
        (le_inf (Finset.le_inf fun _ hq ↦ sInf_le (hmem_M₀.1 (Finset.mem_filter.1 hq).1))
          (Finset.le_inf fun _ hq ↦ sInf_le (hmem_M₀.1 (Finset.mem_filter.1 hq).1)))
    have hsup_ne_top : I₁ ⊔ J₁ ≠ ⊤ := fun htop ↦ (maximalIdeal.isMaximal R).ne_top (top_le_iff.1
      (htop ▸ sup_le (hle_m_of hM₁_ne fun _ h ↦ (Finset.mem_filter.1 h).1)
        (hle_m_of hM₂_ne fun _ h ↦ (Finset.mem_filter.1 h).1)))
    obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes hsup_ne_top
    have hp_pr : p.IsPrime := hp.isPrime
    obtain ⟨q₁, hq₁M₁, hq₁p⟩ := (hp_pr.inf_le'.1 (le_sup_left.trans hp.le) : ∃ i ∈ M₁, i ≤ p)
    obtain ⟨q₂, hq₂M₂, hq₂p⟩ := (hp_pr.inf_le'.1 (le_sup_right.trans hp.le) : ∃ i ∈ M₂, i ≤ p)
    let Rₚ := Localization.AtPrime p; have hCM_p := hCM.localization_atPrime p
    let I₁ₚ : Ideal Rₚ := I₁.map (algebraMap R Rₚ); let J₁ₚ : Ideal Rₚ := J₁.map (algebraMap R Rₚ)
    have hinf_p : I₁ₚ ⊓ J₁ₚ ≤ nilradical Rₚ := by
      rw [← IsLocalization.map_inf p.primeCompl Rₚ, hI₁J₁_nil, nilradical, Ideal.zero_eq_bot,
        IsLocalization.map_radical p.primeCompl Rₚ (⊥ : Ideal R), Ideal.map_bot]; exact le_rfl
    have hsup_rad_p : maximalIdeal Rₚ ≤ (I₁ₚ ⊔ J₁ₚ).radical := by
      rw [← Ideal.map_sup, IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes Rₚ p _ hp,
        Localization.AtPrime.map_eq_maximalIdeal]
    have hnot_nil : ∀ {A : Finset (Ideal R)} {q : Ideal R},
        q ∈ M₀ → q ≤ p → (∀ q' ∈ A, q' ≠ q) → (∀ q' ∈ A, q' ∈ M₀) →
        ¬ (A.inf id).map (algebraMap R Rₚ) ≤ nilradical Rₚ := by
      intro A q hqM₀ hqp hne_q hA_sub hle
      have hq_min : q ∈ minimalPrimes R := hmem_M₀.1 hqM₀
      have hq_disj : Disjoint (p.primeCompl : Set R) q :=
        Set.disjoint_left.2 fun _ hs hsq ↦ hs (hqp hsq)
      have hqₚ_pr : (q.map (algebraMap R Rₚ)).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl Rₚ q hq_min.isPrime hq_disj
      have hA_le_q : A.inf id ≤ q := Ideal.le_comap_map.trans <|
        (Ideal.comap_mono (hle.trans (hqₚ_pr.radical_le_iff.2 bot_le))).trans_eq
          (IsLocalization.under_map_of_isPrime_disjoint p.primeCompl Rₚ hq_min.isPrime hq_disj)
      obtain ⟨q', hq'A, hq'q⟩ := (hq_min.isPrime.inf_le'.1 hA_le_q : ∃ i ∈ A, i ≤ q)
      have hq'_min : q' ∈ minimalPrimes R := hmem_M₀.1 (hA_sub q' hq'A)
      exact hne_q q' hq'A (le_antisymm hq'q (hq_min.2 ⟨hq'_min.isPrime, bot_le⟩ hq'q))
    have hnot_I₁ₚ : ¬ I₁ₚ ≤ nilradical Rₚ := hnot_nil (Finset.mem_filter.1 hq₂M₂).1 hq₂p
      (fun _ hq'M₁ heq ↦ Finset.notMem_empty q₂ (hinter ▸ Finset.mem_inter.2 ⟨heq ▸ hq'M₁, hq₂M₂⟩))
      (fun _ hq' ↦ (Finset.mem_filter.1 hq').1)
    have hnot_J₁ₚ : ¬ J₁ₚ ≤ nilradical Rₚ := hnot_nil (Finset.mem_filter.1 hq₁M₁).1 hq₁p
      (fun _ hq'M₂ heq ↦ Finset.notMem_empty q₁ (hinter ▸ Finset.mem_inter.2 ⟨hq₁M₁, heq ▸ hq'M₂⟩))
      (fun _ hq' ↦ (Finset.mem_filter.1 hq').1)
    have hdepth_lt : ¬ 2 ≤ depth (ModuleCat.of Rₚ Rₚ) := fun h2 ↦
      (le_nilradical_or_le_nilradical_of_two_le_depth h2 hinf_p hsup_rad_p).elim hnot_I₁ₚ hnot_J₁ₚ
    have hp_ht : p.height ≤ 1 := by
      have hcm_eq : (depth (ModuleCat.of Rₚ Rₚ) : WithBot ℕ∞) = ringKrullDim Rₚ := by
        simpa only [Module.supportDim_self_eq_ringKrullDim] using hCM_p.depth_eq
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p Rₚ] at hcm_eq
      rw [← WithBot.coe_inj.1 hcm_eq]
      by_contra! hgt; exact hdepth_lt (Order.add_one_le_of_lt hgt)
    exact (Ideal.height_mono (hIJ_le_₁)).trans
      (((I₁ ⊔ J₁).height_eq_inf_minimalPrimes ▸ iInf₂_le p hp).trans hp_ht)

/-- **Hartshorne's codimension-one connectedness (dimension bound).** Over a Cohen–Macaulay local
ring, `I ⊓ J ≤ nilradical R`, `¬ I ≤ nilradical R`, and `¬ J ≤ nilradical R` imply
`ringKrullDim R ≤ ringKrullDim (R ⧸ (I ⊔ J)) + 1`. -/
theorem ringKrullDim_le_ringKrullDim_quotient_sup_add_one (hCM : Module.IsCohenMacaulay R R)
    {I J : Ideal R} (hIJ : I ⊓ J ≤ nilradical R) (hI : ¬ I ≤ nilradical R)
    (hJ : ¬ J ≤ nilradical R) : ringKrullDim R ≤ ringKrullDim (R ⧸ (I ⊔ J)) + 1 := by
  have hht : ((I ⊔ J).height : WithBot ℕ∞) ≤ 1 :=
    WithBot.coe_le_coe.2 (hCM.height_sup_le_one hIJ hI hJ)
  calc ringKrullDim R = ((I ⊔ J).height : WithBot ℕ∞) + ringKrullDim (R ⧸ (I ⊔ J)) :=
        (ideal_height_add_ringKrullDim_quotient hCM
          (sup_ne_top_of_inf_le_nilradical hIJ hI hJ)).symm
    _ ≤ 1 + ringKrullDim (R ⧸ (I ⊔ J)) := by gcongr
    _ = ringKrullDim (R ⧸ (I ⊔ J)) + 1 := add_comm _ _
end CodimensionOne
end Module.IsCohenMacaulay
namespace TauCeti.Ring.IsCohenMacaulay
variable {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]
/-- Punctured-spectrum connectedness for `[TauCeti.Ring.IsCohenMacaulay R]` with `2 ≤ dim R`. -/
theorem isConnected_compl_closedPoint (hdim : 2 ≤ ringKrullDim R) :
    IsConnected ({closedPoint R}ᶜ : Set (PrimeSpectrum R)) :=
  (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.1 inferInstance).isConnected_compl_closedPoint
    hdim

/-- Typeclass specialization of `Module.IsCohenMacaulay.height_sup_le_one`. -/
theorem height_sup_le_one {I J : Ideal R} (hIJ : I ⊓ J ≤ nilradical R)
    (hI : ¬ I ≤ nilradical R) (hJ : ¬ J ≤ nilradical R) : (I ⊔ J).height ≤ 1 :=
  (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.1 inferInstance).height_sup_le_one hIJ hI hJ

/-- Codimension-one quotient dimension bound for `[TauCeti.Ring.IsCohenMacaulay R]`. -/
theorem ringKrullDim_le_ringKrullDim_quotient_sup_add_one {I J : Ideal R}
    (hIJ : I ⊓ J ≤ nilradical R) (hI : ¬ I ≤ nilradical R) (hJ : ¬ J ≤ nilradical R) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ (I ⊔ J)) + 1 :=
  (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.1
    inferInstance).ringKrullDim_le_ringKrullDim_quotient_sup_add_one hIJ hI hJ
end TauCeti.Ring.IsCohenMacaulay

namespace PrimeSpectrum
section CodimensionOneClosedCover
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
/-- Closed-cover form of `Module.IsCohenMacaulay.height_sup_le_one` when `V(I) ∪ V(J) = Spec(R)`
with `V(I) ≠ Spec(R)` and `V(J) ≠ Spec(R)`. -/
theorem height_sup_le_one_of_zeroLocus_union_eq_univ (hCM : Module.IsCohenMacaulay R R)
    {I J : Ideal R} (hcov : zeroLocus (I : Set R) ∪ zeroLocus (J : Set R) = Set.univ)
    (hI : zeroLocus (I : Set R) ≠ Set.univ) (hJ : zeroLocus (J : Set R) ≠ Set.univ) :
    (I ⊔ J).height ≤ 1 :=
  hCM.height_sup_le_one (inf_le_nilradical_of_zeroLocus_union_eq_univ hcov)
    (not_le_nilradical_of_zeroLocus_ne_univ hI) (not_le_nilradical_of_zeroLocus_ne_univ hJ)

/-- Closed-cover form of `Module.IsCohenMacaulay.ringKrullDim_le_ringKrullDim_quotient_sup_add_one`
when `V(I) ∪ V(J) = Spec(R)` with `V(I) ≠ Spec(R)` and `V(J) ≠ Spec(R)`. -/
theorem ringKrullDim_le_ringKrullDim_quotient_sup_add_one_of_zeroLocus_union_eq_univ
    (hCM : Module.IsCohenMacaulay R R) {I J : Ideal R}
    (hcov : zeroLocus (I : Set R) ∪ zeroLocus (J : Set R) = Set.univ)
    (hI : zeroLocus (I : Set R) ≠ Set.univ) (hJ : zeroLocus (J : Set R) ≠ Set.univ) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ (I ⊔ J)) + 1 :=
  hCM.ringKrullDim_le_ringKrullDim_quotient_sup_add_one
    (inf_le_nilradical_of_zeroLocus_union_eq_univ hcov)
    (not_le_nilradical_of_zeroLocus_ne_univ hI) (not_le_nilradical_of_zeroLocus_ne_univ hJ)
end CodimensionOneClosedCover
end PrimeSpectrum
/-! ### Disconnected punctured-spectrum witness: two planes meeting at a point in `𝔸^4_k` -/
namespace IsLocalRing
noncomputable section TwoPlanesWitness
open MvPolynomial
variable (k : Type u) [Field k]
/-- The affine coordinate ring `k[X₀, X₁, X₂, X₃] ⧸ ((X₀, X₁) ⊓ (X₂, X₃))` of two planes in
`𝔸^4_k` meeting transversally at the origin. -/
abbrev TwoPlanesAlgebra : Type u :=
  MvPolynomial (Fin 4) k ⧸
    (Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k)) ⊓
      Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k)))

/-- Definitional unfolding of `TwoPlanesAlgebra`. -/
theorem twoPlanesAlgebra_def : TwoPlanesAlgebra k = (MvPolynomial (Fin 4) k ⧸
    (Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k)) ⊓
      Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k)))) := rfl

/-- The maximal ideal `(X̄₀, X̄₁, X̄₂, X̄₃)` at the intersection point of `TwoPlanesAlgebra k`. -/
def twoPlanesOriginIdeal : Ideal (TwoPlanesAlgebra k) :=
  (MvPolynomial.idealOfVars (Fin 4) k).map (Ideal.Quotient.mk _)

/-- Definitional unfolding of `twoPlanesOriginIdeal`. -/
theorem twoPlanesOriginIdeal_def :
    twoPlanesOriginIdeal k = (MvPolynomial.idealOfVars (Fin 4) k).map (Ideal.Quotient.mk _) := rfl

private lemma span_pair_vars_isPrime (i j : Fin 4) :
    (Ideal.span ({X i, X j} : Set (MvPolynomial (Fin 4) k))).IsPrime := by
  have h : Ideal.span ({X i, X j} : Set (MvPolynomial (Fin 4) k)) =
      Ideal.span (X '' ({i, j} : Set (Fin 4))) := by congr 1; ext; simp
  rw [h]; exact MvPolynomial.span_X_image_isPrime _

private lemma span_pair_le_idealOfVars (i j : Fin 4) :
    Ideal.span ({X i, X j} : Set (MvPolynomial (Fin 4) k)) ≤ MvPolynomial.idealOfVars (Fin 4) k :=
  Ideal.span_le.2 (Set.pair_subset_iff.2 ⟨Ideal.subset_span ⟨i, rfl⟩, Ideal.subset_span ⟨j, rfl⟩⟩)

private lemma inf_le_idealOfVars :
    Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k)) ⊓
      Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k)) ≤
        MvPolynomial.idealOfVars (Fin 4) k :=
  inf_le_left.trans (span_pair_le_idealOfVars k 0 1)

/-- The preimage of `twoPlanesOriginIdeal k` along `Ideal.Quotient.mk` is the origin ideal
`MvPolynomial.idealOfVars (Fin 4) k`. -/
@[simp, grind =] theorem comap_mk_twoPlanesOriginIdeal :
    (twoPlanesOriginIdeal k).comap (Ideal.Quotient.mk _) = MvPolynomial.idealOfVars (Fin 4) k := by
  let K := Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k)) ⊓
    Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k))
  rw [twoPlanesOriginIdeal_def, Ideal.comap_map_of_surjective (Ideal.Quotient.mk K)
    Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.2 (inf_le_idealOfVars k)]

/-- The origin ideal `(X̄₀, X̄₁, X̄₂, X̄₃)` of `TwoPlanesAlgebra k` is maximal. -/
scoped instance instIsMaximalTwoPlanesOriginIdeal : (twoPlanesOriginIdeal k).IsMaximal :=
  Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
    (Ideal.mk_ker.trans_le (inf_le_idealOfVars k))

/-- The coordinate ring `TwoPlanesAlgebra k` of two planes meeting at a point is reduced. -/
scoped instance instIsReducedTwoPlanesAlgebra : IsReduced (TwoPlanesAlgebra k) := by
  rw [← Ideal.isRadical_iff_quotient_reduced]
  exact (span_pair_vars_isPrime k 0 1).isRadical.inf (span_pair_vars_isPrime k 2 3).isRadical

/-- The coordinate ring `TwoPlanesAlgebra k` is nontrivial. -/
scoped instance instNontrivialTwoPlanesAlgebra : Nontrivial (TwoPlanesAlgebra k) :=
  Ideal.Quotient.nontrivial_iff.2 fun htop ↦
    (MvPolynomial.isMaximal_idealOfVars (Fin 4) k).ne_top
      (top_le_iff.1 (htop ▸ inf_le_idealOfVars k))

/-- Hartshorne's local ring `(k[W, X, Y, Z] ⧸ ((W, X) ⊓ (Y, Z)))_(W, X, Y, Z)` at the intersection
point of two planes in `𝔸^4_k`. -/
abbrev TwoPlanesLocalRing : Type u := Localization.AtPrime (twoPlanesOriginIdeal k)

/-- Definitional unfolding of `TwoPlanesLocalRing`. -/
theorem twoPlanesLocalRing_def :
    TwoPlanesLocalRing k = Localization.AtPrime (twoPlanesOriginIdeal k) := rfl

/-- Shortcut `CommRing` instance on `TwoPlanesLocalRing k` enabling quotient ring synthesis. -/
scoped instance instCommRingTwoPlanesLocalRing : CommRing (TwoPlanesLocalRing k) :=
  OreLocalization.instCommRing

/-- `TwoPlanesLocalRing k` is a Noetherian commutative ring. -/
scoped instance instIsNoetherianRingTwoPlanesLocalRing :
    IsNoetherianRing (TwoPlanesLocalRing k) :=
  IsLocalization.isNoetherianRing (twoPlanesOriginIdeal k).primeCompl _ inferInstance

/-- The prime ideal `I = (W̄, X̄) R` cutting out the first plane in `TwoPlanesLocalRing k`. -/
def twoPlanesLeftIdeal : Ideal (TwoPlanesLocalRing k) :=
  ((Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k))).map
    (Ideal.Quotient.mk _)).map (algebraMap (TwoPlanesAlgebra k) (TwoPlanesLocalRing k))

/-- Definitional unfolding of `twoPlanesLeftIdeal`. -/
theorem twoPlanesLeftIdeal_def : twoPlanesLeftIdeal k =
    ((Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k))).map
      (Ideal.Quotient.mk _)).map (algebraMap (TwoPlanesAlgebra k) (TwoPlanesLocalRing k)) := rfl

/-- The prime ideal `J = (Ȳ, Z̄) R` cutting out the second plane in `TwoPlanesLocalRing k`. -/
def twoPlanesRightIdeal : Ideal (TwoPlanesLocalRing k) :=
  ((Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k))).map
    (Ideal.Quotient.mk _)).map (algebraMap (TwoPlanesAlgebra k) (TwoPlanesLocalRing k))

/-- Definitional unfolding of `twoPlanesRightIdeal`. -/
theorem twoPlanesRightIdeal_def : twoPlanesRightIdeal k =
    ((Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k))).map
      (Ideal.Quotient.mk _)).map (algebraMap (TwoPlanesAlgebra k) (TwoPlanesLocalRing k)) := rfl

private lemma isPrime_map_twoPlanesPlane (i j : Fin 4)
    (hle : Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k)) ⊓
      Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k)) ≤
        Ideal.span ({X i, X j} : Set (MvPolynomial (Fin 4) k))) :
    (((Ideal.span ({X i, X j} : Set (MvPolynomial (Fin 4) k))).map (Ideal.Quotient.mk _)).map
      (algebraMap (TwoPlanesAlgebra k) (TwoPlanesLocalRing k))).IsPrime := by
  let K := Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k)) ⊓
    Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k))
  let P_bar : Ideal (TwoPlanesAlgebra k) :=
    (Ideal.span ({X i, X j} : Set (MvPolynomial (Fin 4) k))).map (Ideal.Quotient.mk K)
  have : (Ideal.span ({X i, X j} : Set (MvPolynomial (Fin 4) k))).IsPrime :=
    span_pair_vars_isPrime k i j
  have hP_bar_pr : P_bar.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      ((Ideal.mk_ker (I := K)).trans_le hle)
  have hdisj : Disjoint ((twoPlanesOriginIdeal k).primeCompl : Set (TwoPlanesAlgebra k)) P_bar :=
    Set.disjoint_left.2 fun _ ha haP ↦ ha (Ideal.map_mono (span_pair_le_idealOfVars k i j) haP)
  exact IsLocalization.isPrime_of_isPrime_disjoint (twoPlanesOriginIdeal k).primeCompl
    (TwoPlanesLocalRing k) P_bar hP_bar_pr hdisj

/-- The plane ideal `twoPlanesLeftIdeal k` is a prime ideal of `TwoPlanesLocalRing k`. -/
scoped instance instIsPrimeTwoPlanesLeftIdeal : (twoPlanesLeftIdeal k).IsPrime :=
  isPrime_map_twoPlanesPlane k 0 1 inf_le_left

/-- The plane ideal `twoPlanesRightIdeal k` is a prime ideal of `TwoPlanesLocalRing k`. -/
scoped instance instIsPrimeTwoPlanesRightIdeal : (twoPlanesRightIdeal k).IsPrime :=
  isPrime_map_twoPlanesPlane k 2 3 inf_le_right

private lemma ringKrullDim_localization_idealOfVars_fin_two :
    ringKrullDim (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) k)) = 2 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (MvPolynomial.idealOfVars (Fin 2) k)]
  have hm : MvPolynomial.idealOfVars (Fin 2) k =
      (maximalIdeal k).comap (constantCoeff : MvPolynomial (Fin 2) k →+* k) := by
    rw [← MvPolynomial.ker_constantCoeff, RingHom.ker_eq_comap_bot, maximalIdeal_eq_bot]
  have hht : (MvPolynomial.idealOfVars (Fin 2) k).height = 2 := by
    rw [hm, Ideal.height_comap_mvPolynomial_constantCoeff, (WithBot.coe_eq_zero.1
      (maximalIdeal_height_eq_ringKrullDim.trans (ringKrullDim_eq_zero_of_field k))), zero_add,
      Nat.card_fin]; rfl
  rw [hht]; rfl

private lemma ringKrullDim_quotient_twoPlanesCoord (v : Fin 4 → MvPolynomial (Fin 2) k)
    (u : Fin 2 → Fin 4) (s : Set (MvPolynomial (Fin 4) k)) (hs_ker : ∀ g ∈ s, aeval v g = 0)
    (huv : ∀ j : Fin 2, v (u j) = X j)
    (hstep : ∀ i : Fin 4, v i = 0 ∧ X i ∈ Ideal.span s ∨ rename u (v i) = X i)
    (hv : ∀ i, constantCoeff (v i) = 0)
    (hle : Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k)) ⊓
      Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k)) ≤ Ideal.span s)
    (I : Ideal (TwoPlanesLocalRing k))
    (hI : I = ((Ideal.span s).map (Ideal.Quotient.mk _)).map
      (algebraMap (TwoPlanesAlgebra k) (TwoPlanesLocalRing k))) :
    ringKrullDim (TwoPlanesLocalRing k ⧸ I) = 2 := by
  let K := Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k)) ⊓
    Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k))
  let P_bar : Ideal (TwoPlanesAlgebra k) := (Ideal.span s).map (Ideal.Quotient.mk K)
  let ev : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k := aeval v
  have hs_sub : Ideal.span s ≤ RingHom.ker ev.toRingHom := Ideal.span_le.2 hs_ker
  let φ : TwoPlanesAlgebra k →ₐ[k] MvPolynomial (Fin 2) k :=
    Ideal.Quotient.liftₐ K ev fun _ hf ↦ hs_sub (hle hf)
  have hsurj : Function.Surjective φ := fun g ↦ ⟨Ideal.Quotient.mk K (rename u g),
    DFunLike.congr_fun (algHom_ext fun j ↦ by simp [ev, huv j] :
      ev.comp (rename u) = AlgHom.id k _) g⟩
  have hker_v : RingHom.ker ev.toRingHom = Ideal.span s := by
    let ψ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 4) k := rename u
    have hsub : ∀ f : MvPolynomial (Fin 4) k, f - ψ (ev f) ∈ Ideal.span s := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C c => simp [ev, ψ]
      | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hp hq
      | mul_X p i ih =>
        rw [map_mul, map_mul]
        rcases hstep i with ⟨hv0, hXi⟩ | hfix
        · rw [show ψ (ev (X i)) = 0 by simp [ev, ψ, hv0], mul_zero, sub_zero]
          exact Ideal.mul_mem_left _ _ hXi
        · rw [show ψ (ev (X i)) = X i by simpa [ev, ψ] using hfix, ← sub_mul]
          exact Ideal.mul_mem_right _ _ ih
    refine le_antisymm (fun f hf ↦ ?_) hs_sub
    have hf' : ev f = 0 := hf; have hmem := hsub f; rwa [hf', map_zero, sub_zero] at hmem
  have hker : RingHom.ker φ.toRingHom = P_bar := by
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
    have h1 : (RingHom.ker φ.toRingHom).comap (Ideal.Quotient.mk K) = RingHom.ker ev.toRingHom :=
      Ideal.ext fun _ ↦ Iff.rfl
    rw [h1, hker_v, Ideal.comap_map_of_surjective (Ideal.Quotient.mk K)
      Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hle]
  have hcomap : (MvPolynomial.idealOfVars (Fin 2) k).comap φ.toRingHom =
      twoPlanesOriginIdeal k := by
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
    rw [comap_mk_twoPlanesOriginIdeal k, Ideal.comap_comap,
      ← MvPolynomial.ker_constantCoeff, ← MvPolynomial.ker_constantCoeff]
    have hcc : constantCoeff.comp ev.toRingHom = (constantCoeff : MvPolynomial (Fin 4) k →+* k) :=
      ringHom_ext (fun _ ↦ by simp [ev]) (fun i ↦ by simp [ev, hv i])
    ext f; exact iff_of_eq (congrArg (· = 0) (RingHom.congr_fun hcc f))
  let _ : CommRing (TwoPlanesAlgebra k ⧸ P_bar) := Ideal.Quotient.commRing P_bar
  let Q := TwoPlanesLocalRing k ⧸ P_bar.map (algebraMap (TwoPlanesAlgebra k) (TwoPlanesLocalRing k))
  let _ : CommRing Q := Ideal.Quotient.commRing _
  let eA : (TwoPlanesAlgebra k ⧸ P_bar) ≃+* MvPolynomial (Fin 2) k :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hsurj)
  have hsub : (Algebra.algebraMapSubmonoid (TwoPlanesAlgebra k ⧸ P_bar)
        (twoPlanesOriginIdeal k).primeCompl).map eA.toMonoidHom =
      (MvPolynomial.idealOfVars (Fin 2) k).primeCompl := by
    ext g; simp only [Submonoid.mem_map, Algebra.algebraMapSubmonoid, Ideal.mem_primeCompl_iff]
    refine ⟨?_, fun hg ↦ ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩ hg; exact ha (hcomap ▸ hg)
    obtain ⟨a, rfl⟩ := hsurj g
    exact ⟨Ideal.Quotient.mk P_bar a, ⟨a, fun ha ↦ hg (by rwa [← hcomap] at ha), rfl⟩, rfl⟩
  rw [ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hI).trans
    (IsLocalization.ringEquivOfRingEquiv Q
      (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) k)) eA hsub)),
    ringKrullDim_localization_idealOfVars_fin_two k]

/-- The quotient `TwoPlanesLocalRing k ⧸ twoPlanesLeftIdeal k` has Krull dimension `2`. -/
theorem ringKrullDim_quotient_twoPlanesLeftIdeal :
    ringKrullDim (TwoPlanesLocalRing k ⧸ twoPlanesLeftIdeal k) = 2 :=
  ringKrullDim_quotient_twoPlanesCoord k ![0, 0, X 0, X 1] ![2, 3] {X 0, X 1}
    (by rintro _ (rfl | rfl) <;> simp) (fun j ↦ by fin_cases j <;> simp)
    (fun i ↦ by fin_cases i <;>
      [exact Or.inl ⟨rfl, Ideal.subset_span (Set.mem_insert _ _)⟩;
       exact Or.inl ⟨rfl, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩;
       exact Or.inr (by simp); exact Or.inr (by simp)])
    (fun i ↦ by fin_cases i <;> simp) inf_le_left (twoPlanesLeftIdeal k) rfl

/-- The quotient `TwoPlanesLocalRing k ⧸ twoPlanesRightIdeal k` has Krull dimension `2`. -/
theorem ringKrullDim_quotient_twoPlanesRightIdeal :
    ringKrullDim (TwoPlanesLocalRing k ⧸ twoPlanesRightIdeal k) = 2 :=
  ringKrullDim_quotient_twoPlanesCoord k ![X 0, X 1, 0, 0] ![0, 1] {X 2, X 3}
    (by rintro _ (rfl | rfl) <;> simp) (fun j ↦ by fin_cases j <;> simp)
    (fun i ↦ by fin_cases i <;>
      [exact Or.inr (by simp); exact Or.inr (by simp);
       exact Or.inl ⟨rfl, Ideal.subset_span (Set.mem_insert _ _)⟩;
       exact Or.inl ⟨rfl, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩])
    (fun i ↦ by fin_cases i <;> simp) inf_le_right (twoPlanesRightIdeal k) rfl

/-- The two coordinate-plane ideals `twoPlanesLeftIdeal k` and `twoPlanesRightIdeal k` intersect
in `⊥`. -/
@[simp, grind =] theorem twoPlanesLeftIdeal_inf_twoPlanesRightIdeal :
    twoPlanesLeftIdeal k ⊓ twoPlanesRightIdeal k = ⊥ := by
  rw [twoPlanesLeftIdeal_def, twoPlanesRightIdeal_def,
    ← IsLocalization.map_inf (twoPlanesOriginIdeal k).primeCompl (TwoPlanesLocalRing k)]
  have hmap_inf :
      (Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k))).map
        (Ideal.Quotient.mk _) ⊓
      (Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k))).map
        (Ideal.Quotient.mk _) = (⊥ : Ideal (TwoPlanesAlgebra k)) := by
    let K := Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k)) ⊓
      Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k))
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
    rw [Ideal.comap_inf, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 inf_le_left, sup_eq_left.2 inf_le_right]
  rw [hmap_inf, Ideal.map_bot]

/-- The sum of `twoPlanesLeftIdeal k` and `twoPlanesRightIdeal k` is the maximal ideal of
`TwoPlanesLocalRing k`. -/
@[simp, grind =] theorem twoPlanesLeftIdeal_sup_twoPlanesRightIdeal :
    twoPlanesLeftIdeal k ⊔ twoPlanesRightIdeal k = maximalIdeal (TwoPlanesLocalRing k) := by
  have hspan :
      Ideal.span ({X (0 : Fin 4), X 1} : Set (MvPolynomial (Fin 4) k)) ⊔
        Ideal.span ({X (2 : Fin 4), X 3} : Set (MvPolynomial (Fin 4) k)) =
      MvPolynomial.idealOfVars (Fin 4) k := by
    rw [← Ideal.span_union, MvPolynomial.idealOfVars]; congr 1; ext f
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨by rintro ((rfl | rfl) | (rfl | rfl)) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩;
      exact ⟨2, rfl⟩; exact ⟨3, rfl⟩], fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
  rw [twoPlanesLeftIdeal_def, twoPlanesRightIdeal_def, ← Ideal.map_sup, ← Ideal.map_sup, hspan]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal (twoPlanesOriginIdeal k) (TwoPlanesLocalRing k)

private lemma plane_ne_maximalIdeal {P : Ideal (TwoPlanesLocalRing k)}
    (hdim : ringKrullDim (TwoPlanesLocalRing k ⧸ P) = 2) :
    P ≠ maximalIdeal (TwoPlanesLocalRing k) := fun hm ↦ by
  rw [hm, ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (R := TwoPlanesLocalRing k) _).1
      (maximalIdeal.isMaximal _))] at hdim
  norm_cast at hdim

private lemma not_twoPlanesLeftIdeal_le_twoPlanesRightIdeal :
    ¬ twoPlanesLeftIdeal k ≤ twoPlanesRightIdeal k := fun hle ↦
  plane_ne_maximalIdeal k (ringKrullDim_quotient_twoPlanesRightIdeal k)
    ((sup_eq_right.2 hle).symm.trans (twoPlanesLeftIdeal_sup_twoPlanesRightIdeal k))

private lemma not_twoPlanesRightIdeal_le_twoPlanesLeftIdeal :
    ¬ twoPlanesRightIdeal k ≤ twoPlanesLeftIdeal k := fun hle ↦
  plane_ne_maximalIdeal k (ringKrullDim_quotient_twoPlanesLeftIdeal k)
    ((sup_eq_left.2 hle).symm.trans (twoPlanesLeftIdeal_sup_twoPlanesRightIdeal k))

/-- In `TwoPlanesLocalRing k`, `twoPlanesLeftIdeal k ≠ ⊥`. -/
theorem twoPlanesLeftIdeal_ne_bot : twoPlanesLeftIdeal k ≠ ⊥ := fun hbot ↦
  not_twoPlanesLeftIdeal_le_twoPlanesRightIdeal k (hbot ▸ bot_le)

/-- In `TwoPlanesLocalRing k`, `twoPlanesRightIdeal k ≠ ⊥`. -/
theorem twoPlanesRightIdeal_ne_bot : twoPlanesRightIdeal k ≠ ⊥ := fun hbot ↦
  not_twoPlanesRightIdeal_le_twoPlanesLeftIdeal k (hbot ▸ bot_le)

/-- The minimal primes of `TwoPlanesLocalRing k` are `twoPlanesLeftIdeal k` and
`twoPlanesRightIdeal k`. -/
theorem minimalPrimes_twoPlanesLocalRing :
    minimalPrimes (TwoPlanesLocalRing k) = {twoPlanesLeftIdeal k, twoPlanesRightIdeal k} := by
  have hinf := twoPlanesLeftIdeal_inf_twoPlanesRightIdeal k
  ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hq ↦ (hq.isPrime.inf_le.1 (hinf ▸ bot_le)).imp
    (fun hLq ↦ le_antisymm (hq.2 ⟨inferInstance, bot_le⟩ hLq) hLq)
    (fun hRq ↦ le_antisymm (hq.2 ⟨inferInstance, bot_le⟩ hRq) hRq), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨⟨inferInstance, bot_le⟩, fun q ⟨hq, _⟩ hqL ↦ (hq.inf_le.1 (hinf ▸ bot_le)).resolve_right
      fun hRq ↦ not_twoPlanesRightIdeal_le_twoPlanesLeftIdeal k (hRq.trans hqL)⟩
  · exact ⟨⟨inferInstance, bot_le⟩, fun q ⟨hq, _⟩ hqR ↦ (hq.inf_le.1 (hinf ▸ bot_le)).resolve_left
      fun hLq ↦ not_twoPlanesLeftIdeal_le_twoPlanesRightIdeal k (hLq.trans hqR)⟩

/-- `TwoPlanesLocalRing k` satisfies Serre's regularity-in-codimension-zero condition `(R_0)`. -/
theorem satisfiesSerreR_zero_twoPlanesLocalRing : Ring.SatisfiesSerreR 0 (TwoPlanesLocalRing k) :=
  (TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.1 inferInstance).1

/-- `TwoPlanesLocalRing k` satisfies Serre's unmixedness condition `(S_1)`. -/
theorem satisfiesSerreS_one_twoPlanesLocalRing :
    Module.SatisfiesSerreS 1 (TwoPlanesLocalRing k) (TwoPlanesLocalRing k) :=
  (TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.1 inferInstance).2

private lemma ltSeries_length_le_quotient {R₀ : Type u} [CommRing R₀]
    (z : LTSeries (PrimeSpectrum R₀)) {q : Ideal R₀} (hq_le : q ≤ z.head.asIdeal) :
    (z.length : WithBot ℕ∞) ≤ ringKrullDim (R₀ ⧸ q) := by
  let zQ : LTSeries (PrimeSpectrum (R₀ ⧸ q)) :=
    { length := z.length
      toFun := fun i ↦ ⟨(z i).asIdeal.map (Ideal.Quotient.mk q),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (Ideal.mk_ker.trans_le (hq_le.trans (z.monotone (Fin.zero_le i))))⟩
      step := fun i ↦ by
        have hlt : (z i.castSucc).asIdeal < (z i.succ).asIdeal := z.step i
        change (z i.castSucc).asIdeal.map (Ideal.Quotient.mk q) <
          (z i.succ).asIdeal.map (Ideal.Quotient.mk q)
        refine lt_of_le_not_ge (Ideal.map_mono hlt.le) fun hle ↦ hlt.not_ge ?_
        have hle' := Ideal.comap_mono (f := Ideal.Quotient.mk q) hle
        rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
          sup_eq_left.2 (hq_le.trans (z.monotone (Fin.zero_le _))),
          sup_eq_left.2 (hq_le.trans (z.monotone (Fin.zero_le _)))] at hle' }
  exact Order.LTSeries.length_le_krullDim zQ

/-- `TwoPlanesLocalRing k` has Krull dimension `2`. -/
theorem ringKrullDim_twoPlanesLocalRing : ringKrullDim (TwoPlanesLocalRing k) = 2 := by
  refine le_antisymm ?_ ((ringKrullDim_quotient_twoPlanesLeftIdeal k).symm.trans_le
    (ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective))
  rw [ringKrullDim, Order.krullDim_eq_iSup_length]
  refine WithBot.coe_le_coe.2 (iSup_le fun z ↦ ?_)
  obtain ⟨q, hq, hq_le⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ z.head.asIdeal)
  have hq' : q ∈ minimalPrimes (TwoPlanesLocalRing k) := hq
  rw [minimalPrimes_twoPlanesLocalRing k, Set.mem_insert_iff, Set.mem_singleton_iff] at hq'
  rcases hq' with rfl | rfl
  · exact WithBot.coe_le_coe.1 ((ltSeries_length_le_quotient z hq_le).trans_eq
      (ringKrullDim_quotient_twoPlanesLeftIdeal k))
  · exact WithBot.coe_le_coe.1 ((ltSeries_length_le_quotient z hq_le).trans_eq
      (ringKrullDim_quotient_twoPlanesRightIdeal k))

/-- In `TwoPlanesLocalRing k`, `twoPlanesLeftIdeal k ⊔ twoPlanesRightIdeal k` has height `2`. -/
theorem height_twoPlanesLeftIdeal_sup_twoPlanesRightIdeal :
    (twoPlanesLeftIdeal k ⊔ twoPlanesRightIdeal k).height = 2 := by
  rw [twoPlanesLeftIdeal_sup_twoPlanesRightIdeal k]
  have h := maximalIdeal_height_eq_ringKrullDim (R := TwoPlanesLocalRing k)
  rw [ringKrullDim_twoPlanesLocalRing k] at h; exact WithBot.coe_inj.1 h

/-- In `TwoPlanesLocalRing k`, the quotient modulo `twoPlanesLeftIdeal k ⊔ twoPlanesRightIdeal k`
has Krull dimension `0`. -/
theorem ringKrullDim_quotient_twoPlanesLeftIdeal_sup_twoPlanesRightIdeal :
    ringKrullDim (TwoPlanesLocalRing k ⧸ (twoPlanesLeftIdeal k ⊔ twoPlanesRightIdeal k)) = 0 := by
  rw [twoPlanesLeftIdeal_sup_twoPlanesRightIdeal k]
  exact ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (R := TwoPlanesLocalRing k) _).1
      (maximalIdeal.isMaximal _))

/-- The punctured spectrum `{closedPoint (TwoPlanesLocalRing k)}ᶜ` is not preconnected. -/
theorem not_isPreconnected_compl_closedPoint_twoPlanesLocalRing :
    ¬ IsPreconnected
      ({closedPoint (TwoPlanesLocalRing k)}ᶜ : Set (PrimeSpectrum (TwoPlanesLocalRing k))) := by
  intro hpre; rw [isPreconnected_iff_subset_of_disjoint_closed] at hpre
  let u := PrimeSpectrum.zeroLocus (twoPlanesLeftIdeal k : Set (TwoPlanesLocalRing k))
  let v := PrimeSpectrum.zeroLocus (twoPlanesRightIdeal k : Set (TwoPlanesLocalRing k))
  have hcov : ({closedPoint (TwoPlanesLocalRing k)}ᶜ :
      Set (PrimeSpectrum (TwoPlanesLocalRing k))) ⊆ u ∪ v := fun p _ ↦ by
    rw [← PrimeSpectrum.zeroLocus_inf, twoPlanesLeftIdeal_inf_twoPlanesRightIdeal k,
      PrimeSpectrum.zeroLocus_bot]; exact Set.mem_univ p
  have hdisj : ({closedPoint (TwoPlanesLocalRing k)}ᶜ :
      Set (PrimeSpectrum (TwoPlanesLocalRing k))) ∩ (u ∩ v) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro p ⟨hp_ne, hp_uv⟩
    rw [← PrimeSpectrum.zeroLocus_sup, twoPlanesLeftIdeal_sup_twoPlanesRightIdeal k] at hp_uv
    exact hp_ne (PrimeSpectrum.ext (le_antisymm (le_maximalIdeal p.isPrime.ne_top) hp_uv))
  rcases hpre u v (PrimeSpectrum.isClosed_zeroLocus _) (PrimeSpectrum.isClosed_zeroLocus _)
    hcov hdisj with hsub_u | hsub_v
  · exact not_twoPlanesLeftIdeal_le_twoPlanesRightIdeal k
      (@hsub_u ⟨twoPlanesRightIdeal k, inferInstance⟩ fun heq ↦
        plane_ne_maximalIdeal k (ringKrullDim_quotient_twoPlanesRightIdeal k)
          (congrArg PrimeSpectrum.asIdeal heq))
  · exact not_twoPlanesRightIdeal_le_twoPlanesLeftIdeal k
      (@hsub_v ⟨twoPlanesLeftIdeal k, inferInstance⟩ fun heq ↦
        plane_ne_maximalIdeal k (ringKrullDim_quotient_twoPlanesLeftIdeal k)
          (congrArg PrimeSpectrum.asIdeal heq))

/-- The punctured spectrum `{closedPoint (TwoPlanesLocalRing k)}ᶜ` is disconnected. -/
theorem not_isConnected_compl_closedPoint_twoPlanesLocalRing :
    ¬ IsConnected
      ({closedPoint (TwoPlanesLocalRing k)}ᶜ : Set (PrimeSpectrum (TwoPlanesLocalRing k))) :=
  fun hconn ↦ not_isPreconnected_compl_closedPoint_twoPlanesLocalRing k hconn.isPreconnected

/-- The local ring `TwoPlanesLocalRing k` has depth `1`. -/
theorem depth_twoPlanesLocalRing :
    depth (ModuleCat.of (TwoPlanesLocalRing k) (TwoPlanesLocalRing k)) = 1 := by
  have hlt_two : ¬ 2 ≤ depth (ModuleCat.of (TwoPlanesLocalRing k) (TwoPlanesLocalRing k)) :=
    fun h2 ↦ not_isPreconnected_compl_closedPoint_twoPlanesLocalRing k
      (isPreconnected_compl_closedPoint_of_two_le_depth h2)
  have hne_zero : depth (ModuleCat.of (TwoPlanesLocalRing k) (TwoPlanesLocalRing k)) ≠ 0 := by
    rw [Ne, depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes]
    have hass : associatedPrimes (TwoPlanesLocalRing k) (TwoPlanesLocalRing k) =
        minimalPrimes (TwoPlanesLocalRing k) := by
      have h := (Module.satisfiesSerreS_one_iff (R := TwoPlanesLocalRing k)
        (M := TwoPlanesLocalRing k)).1 (satisfiesSerreS_one_twoPlanesLocalRing k)
      rwa [Module.annihilator_eq_bot.2 inferInstance] at h
    rw [hass, minimalPrimes_twoPlanesLocalRing k, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact fun h ↦ h.elim
      (fun hmL ↦ plane_ne_maximalIdeal k (ringKrullDim_quotient_twoPlanesLeftIdeal k) hmL.symm)
      (fun hmR ↦ plane_ne_maximalIdeal k (ringKrullDim_quotient_twoPlanesRightIdeal k) hmR.symm)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1
    (mt (depth_eq_top_iff (ModuleCat.of (TwoPlanesLocalRing k) (TwoPlanesLocalRing k))).1
      (not_subsingleton _))
  rw [← hn] at hlt_two hne_zero ⊢
  have hn_lt : n < 2 := by exact_mod_cast not_le.1 hlt_two
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hne_zero (by simp [h0])
  simp [show n = 1 by omega]

/-- `TwoPlanesLocalRing k` is not Cohen–Macaulay as a module over itself. -/
theorem not_isCohenMacaulay_self_twoPlanesLocalRing :
    ¬ Module.IsCohenMacaulay (TwoPlanesLocalRing k) (TwoPlanesLocalRing k) := fun hCM ↦ by
  have heq := hCM.depth_eq
  rw [Module.supportDim_self_eq_ringKrullDim, depth_twoPlanesLocalRing k,
    ringKrullDim_twoPlanesLocalRing k] at heq; norm_cast at heq

/-- `TwoPlanesLocalRing k` is not a Cohen–Macaulay ring. -/
theorem not_isCohenMacaulay_twoPlanesLocalRing :
    ¬ TauCeti.Ring.IsCohenMacaulay (TwoPlanesLocalRing k) :=
  fun hCM ↦ not_isCohenMacaulay_self_twoPlanesLocalRing k
    (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.1 hCM)

/-! ### Positive `[Nontrivial]` witness: local ring at the origin of `𝔸^2_k` -/

/-- The `2`-dimensional regular local ring `k[X₀, X₁]_(X₀, X₁)` at the origin of `𝔸^2_k`. -/
abbrev AffinePlaneLocalRing : Type u := Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) k)

/-- Definitional unfolding of `AffinePlaneLocalRing`. -/
theorem affinePlaneLocalRing_def :
    AffinePlaneLocalRing k = Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) k) := rfl

/-- `AffinePlaneLocalRing k` is a regular local ring. -/
scoped instance instIsRegularLocalRingAffinePlaneLocalRing :
    IsRegularLocalRing (AffinePlaneLocalRing k) :=
  inferInstanceAs (IsRegularLocalRing (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) k)))

/-- `AffinePlaneLocalRing k` is a Cohen–Macaulay ring. -/
scoped instance instIsCohenMacaulayAffinePlaneLocalRing :
    TauCeti.Ring.IsCohenMacaulay (AffinePlaneLocalRing k) :=
  TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.2 TauCeti.IsRegularLocalRing.isCohenMacaulay

/-- `AffinePlaneLocalRing k` has Krull dimension `2`. -/
theorem ringKrullDim_affinePlaneLocalRing : ringKrullDim (AffinePlaneLocalRing k) = 2 :=
  ringKrullDim_localization_idealOfVars_fin_two k

/-- `AffinePlaneLocalRing k` has depth `2`. -/
theorem depth_affinePlaneLocalRing :
    depth (ModuleCat.of (AffinePlaneLocalRing k) (AffinePlaneLocalRing k)) = 2 := by
  have heq := TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim (R := AffinePlaneLocalRing k)
  rw [ringKrullDim_affinePlaneLocalRing k] at heq; exact WithBot.coe_inj.1 heq

/-- Positive `[Nontrivial]` witness: `{closedPoint (AffinePlaneLocalRing k)}ᶜ` is connected. -/
theorem isConnected_compl_closedPoint_affinePlaneLocalRing : IsConnected
    ({closedPoint (AffinePlaneLocalRing k)}ᶜ : Set (PrimeSpectrum (AffinePlaneLocalRing k))) :=
  isConnected_compl_closedPoint_of_two_le_depth (depth_affinePlaneLocalRing k).ge
end TwoPlanesWitness
end IsLocalRing
