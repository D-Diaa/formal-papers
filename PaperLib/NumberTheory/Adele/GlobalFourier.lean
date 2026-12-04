/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Adele.GlobalFourier.Archimedean
public import PaperLib.NumberTheory.Adele.GlobalFourier.FourierCompat
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Global Adelic Schwartz--Bruhat Space, Directional Derivatives, and Fourier Compatibility

This module constructs the global adelic Schwartz--Bruhat space on the adele ring `𝔸[K]` of a
number field `K`, defines the intrinsic archimedean multiplicative directional derivative and the
global adelic Fourier transform, and proves their intertwining identity and Dirac evaluation at
zero under standard Lean axioms.

## Main definitions

* `PaperLib.NumberField.AdelicTheta.adelicPureTensor`: pure tensor `fInf ⊗ fFin` on `𝔸[K]` from an
  archimedean Schwartz function on `mixedSpace K` and a function on the finite adele ring.
* `PaperLib.NumberField.AdelicTheta.adelicSchwartzBruhat`: the `ℂ`-submodule of `𝔸[K] → ℂ`
  spanned by pure tensors `fInf ⊗ fFin` with `fFin` locally constant and compactly supported.
* `PaperLib.NumberField.AdelicTheta.adelicScaleOfArch`: archimedean-concentrated multiplicative
  scaling on `𝔸[K]`.
* `PaperLib.NumberField.AdelicTheta.adelicDirectionalDeriv`: intrinsic multiplicative directional
  derivative `∂_v F(a) = d/dt|_{t=1} F(s_{1 + (t - 1) v}(a))` on `𝔸[K] → ℂ`.
* `PaperLib.NumberField.AdelicTheta.adelicFourierTransform`: global adelic Fourier transform on
  `𝔸[K] = K_∞ × 𝔸_K^f` against Lebesgue measure at infinity and a measure `μFin` on finite adeles.

## Main results

* `PaperLib.NumberField.AdelicTheta.adelicPureTensor_mem_adelicSchwartzBruhat`,
  `PaperLib.NumberField.AdelicTheta.isLocallyConstant_indicator_integralAdeles`, and
  `PaperLib.NumberField.AdelicTheta.hasCompactSupport_indicator_integralAdeles`: membership of pure
  tensors and regularity of the integral-adele indicator `1_{𝒪̂_K}`.
* `PaperLib.NumberField.AdelicTheta.adelicDirectionalDeriv_pureTensor`,
  `PaperLib.NumberField.AdelicTheta.adelicDirectionalDeriv_mem_adelicSchwartzBruhat`, and
  `PaperLib.NumberField.AdelicTheta.eval_zero_adelicDirectionalDeriv`: action of `∂_v` on pure
  tensors, invariance of `adelicSchwartzBruhat K`, and vanishing `(∂_v F)(0) = 0`.
* `PaperLib.NumberField.AdelicTheta.adelicFourierTransform_pureTensor` and
  `PaperLib.NumberField.AdelicTheta.integrable_fin_of_isLocallyConstant_hasCompactSupport`:
  factorization of the global Fourier transform on pure tensors and finite-adele integrability.
* `PaperLib.NumberField.AdelicTheta.adelicFourier_directionalDeriv_eq_tendsto`: global adelic
  Fourier--directional derivative compatibility along `C¹` archimedean paths near `t = 1`.
* `PaperLib.NumberField.AdelicTheta.hat_eval_zero_adelicDirectionalDeriv`: global Dirac evaluation
  at zero, `ℱ(∂_{γ'(1)} F)(0) = -α * ℱ(F)(0)`.

## References

* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in
  Mathematics, vol. 186, Springer, New York, 1999. DOI: `10.1007/978-1-4757-3085-2`.
* A. Weil, *Basic Number Theory*, Grundlehren der mathematischen Wissenschaften, vol. 144,
  Springer-Verlag, Berlin, 1967. DOI: `10.1007/978-1-4612-9834-2`.
* F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes p-adiques*, Bull. Soc. Math. France **89** (1961), 43–75.
  DOI: `10.24033/bsmf.1559`.
* A. Connes, *Trace formula in noncommutative geometry and the zeros of the Riemann zeta function*,
  Selecta Math. (N.S.) **5** (1999), 29–106. DOI: `10.1007/s000290050042`.
* R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. **127** (2005), 519–595. DOI: `10.1215/s0012-7094-04-12734-4`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Measure NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set Topology
open scoped NNReal NumberField.AdeleRing Real SchwartzMap

namespace PaperLib.NumberField.AdelicTheta

/-- Classical `Fintype` instance on real infinite places of `K`. -/
noncomputable local instance instFintypeIsRealGlobal
    {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // IsReal w} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `K`. -/
noncomputable local instance instFintypeIsComplexGlobal
    {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // IsComplex w} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

variable {K : Type*} [Field K] [NumberField K]

section GlobalAdelic

/-- A pure tensor element `f_∞ ⊗ f_f` of the global adelic Schwartz--Bruhat space on `𝔸[K]`,
built from an archimedean Schwartz function on `mixedSpace K` and a function on the finite adele
ring `IsDedekindDomain.FiniteAdeleRing (𝓞 K) K`. -/
@[expose] def adelicPureTensor (fInf : 𝓢(mixedSpace K, ℂ))
    (fFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K → ℂ) (a : 𝔸[K]) : ℂ :=
  fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) * fFin a.2

/-- Pointwise evaluation formula for `adelicPureTensor`. -/
@[simp, grind =]
theorem adelicPureTensor_apply (fInf : 𝓢(mixedSpace K, ℂ))
    (fFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K → ℂ) (a : 𝔸[K]) :
    adelicPureTensor fInf fFin a =
      fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) * fFin a.2 := rfl

variable (K) in
/-- The global adelic Schwartz--Bruhat space `𝒮(𝔸_K)`: the `ℂ`-linear span inside `𝔸[K] → ℂ`
of pure tensors `f_∞ ⊗ f_f` with `f_∞ ∈ 𝓢(mixedSpace K, ℂ)` and `f_f` locally constant and
compactly supported on the finite adele ring. -/
@[expose] def adelicSchwartzBruhat : Submodule ℂ (𝔸[K] → ℂ) :=
  Submodule.span ℂ
    {F : 𝔸[K] → ℂ | ∃ (fInf : 𝓢(mixedSpace K, ℂ))
      (fFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K → ℂ),
      IsLocallyConstant fFin ∧ HasCompactSupport fFin ∧
      F = adelicPureTensor fInf fFin}

/-- Every pure tensor `f_∞ ⊗ f_f` with `f_f` locally constant and compactly supported belongs to
`adelicSchwartzBruhat K`. -/
theorem adelicPureTensor_mem_adelicSchwartzBruhat (fInf : 𝓢(mixedSpace K, ℂ))
    {fFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K → ℂ}
    (hlc : IsLocallyConstant fFin) (hcpt : HasCompactSupport fFin) :
    adelicPureTensor fInf fFin ∈ adelicSchwartzBruhat K :=
  Submodule.subset_span ⟨fInf, fFin, hlc, hcpt, rfl⟩

/-- The finite-adele indicator of the integral finite adeles `1_{𝒪̂_K}` is locally constant. -/
theorem isLocallyConstant_indicator_integralAdeles :
    IsLocallyConstant
      ((IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K :
        Set (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)).indicator (fun _ ↦ (1 : ℂ))) := by
  classical
  have hclopen : IsClopen
      (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K :
        Set (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)) :=
    ⟨IsDedekindDomain.FiniteAdeleRing.isClosed_integralAdeles (𝓞 K) K,
      IsDedekindDomain.FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K⟩
  exact IsLocallyConstant.iff_isOpen_fiber.mpr fun c ↦ by
    by_cases hc1 : c = 1
    · subst hc1
      have : ((IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K :
          Set (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)).indicator (fun _ ↦ (1 : ℂ))) ⁻¹' {1} =
          (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K :
            Set (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)) := by
        ext a
        by_cases ha : a ∈ IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K <;> simp [ha]
      rw [this]; exact hclopen.2
    · by_cases hc0 : c = 0
      · subst hc0
        have : ((IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K :
            Set (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)).indicator (fun _ ↦ (1 : ℂ))) ⁻¹' {0} =
            (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K :
              Set (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))ᶜ := by
          ext a
          by_cases ha : a ∈ IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K <;> simp [ha]
        rw [this]; exact hclopen.1.isOpen_compl
      · have : ((IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K :
            Set (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)).indicator (fun _ ↦ (1 : ℂ))) ⁻¹' {c} =
            ∅ := by
          ext a
          by_cases ha : a ∈ IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K <;>
            simp [ha, Ne.symm hc1, Ne.symm hc0]
        rw [this]; exact isOpen_empty

private lemma exists_int_sub_le_pow (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (n : ℕ)
    {x : K} (hx : v.valuation K x ≤ 1) :
    ∃ q : 𝓞 K, v.valuation K (x - algebraMap (𝓞 K) K q) ≤ WithZero.exp (-(n : ℤ)) := by
  obtain ⟨r, s, hs0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hs0' : s ≠ 0 := nonZeroDivisors.ne_zero hs0
  have hs_ne : v.intValuation s ≠ 0 := v.intValuation_ne_zero s hs0'
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hs_ne
  set m : ℤ := Multiplicative.toAdd u
  have hs_eq : v.intValuation s = WithZero.exp m := by
    rw [← hu]; rfl
  have hm_le : m ≤ 0 := by
    have h1 : WithZero.exp m ≤ WithZero.exp (0 : ℤ) := by
      simpa [hs_eq] using v.intValuation_le_one s
    exact WithZero.exp_le_exp.mp h1
  set k : ℕ := (-m).toNat
  have hk : (-(k : ℤ)) = m := by
    dsimp [k]; omega
  rw [← hk] at hs_eq
  have hle : v.intValuation r ≤ v.intValuation s := by
    rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap] at hx
    exact (div_le_one₀ (zero_lt_iff.mpr hs_ne)).mp hx
  have hs_mem : s ∈ v.asIdeal ^ k :=
    (v.intValuation_le_pow_iff_mem s k).mp hs_eq.le
  have hs_not_mem : s ∉ v.asIdeal ^ (k + 1) := by
    rw [← v.intValuation_le_pow_iff_mem, hs_eq, WithZero.exp_le_exp]
    omega
  have hr_mem : r ∈ v.asIdeal ^ k :=
    (v.intValuation_le_pow_iff_mem r k).mp (hle.trans hs_eq.le)
  have hdvd : v.asIdeal ^ k ∣ Ideal.span ({s} : Set (𝓞 K)) :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs_mem))
  obtain ⟨J, hJ⟩ := hdvd
  have hJ_not_le : ¬ J ≤ v.asIdeal := by
    intro hleJ
    apply hs_not_mem
    have h1 : Ideal.span ({s} : Set (𝓞 K)) ≤ v.asIdeal ^ (k + 1) := by
      rw [hJ, pow_succ]
      exact Ideal.mul_mono_right hleJ
    exact h1 (Ideal.subset_span (Set.mem_singleton s))
  obtain ⟨t, htJ, ht_not⟩ := IsConcreteLE.not_le_iff_exists.mp hJ_not_le
  have hrt : r * t ∈ Ideal.span ({s} : Set (𝓞 K)) := by
    rw [hJ]; exact Ideal.mul_mem_mul hr_mem htJ
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hrt
  have hcop : Ideal.span ({t} : Set (𝓞 K)) ⊔ v.asIdeal ^ n = ⊤ := by
    by_contra hne
    obtain ⟨M, hMmax, hleM⟩ := Ideal.exists_le_maximal _ hne
    have hv_le : v.asIdeal ≤ M :=
      hMmax.isPrime.le_of_pow_le (le_sup_right.trans hleM)
    have hv_eq : v.asIdeal = M := v.isMaximal.eq_of_le hMmax.ne_top hv_le
    rw [← hv_eq] at hleM
    exact ht_not (hleM ((le_sup_left : Ideal.span ({t} : Set (𝓞 K)) ≤ _)
      (Ideal.subset_span (Set.mem_singleton t))))
  have h1mem : (1 : 𝓞 K) ∈ Ideal.span ({t} : Set (𝓞 K)) ⊔ v.asIdeal ^ n := by
    rw [hcop]; trivial
  obtain ⟨x1, hx1, w, hw, hsum⟩ := Submodule.mem_sup.mp h1mem
  obtain ⟨u', hu'⟩ := Ideal.mem_span_singleton.mp hx1
  refine ⟨u' * a, ?_⟩
  have ht_val : v.intValuation t = 1 := v.intValuation_eq_one_iff.mpr ht_not
  have hs_neK : algebraMap (𝓞 K) K s ≠ 0 := by
    intro h0
    exact hs0' ((FaithfulSMul.algebraMap_injective (𝓞 K) K) (by simpa using h0))
  have hident : algebraMap (𝓞 K) K t *
      (algebraMap (𝓞 K) K r / algebraMap (𝓞 K) K s - algebraMap (𝓞 K) K (u' * a)) =
      algebraMap (𝓞 K) K (a * w) := by
    have haK : algebraMap (𝓞 K) K r * algebraMap (𝓞 K) K t =
        algebraMap (𝓞 K) K s * algebraMap (𝓞 K) K a := by
      simpa [map_mul] using congrArg (algebraMap (𝓞 K) K) ha
    have hsumK : algebraMap (𝓞 K) K t * algebraMap (𝓞 K) K u' +
        algebraMap (𝓞 K) K w = 1 := by
      have : t * u' + w = 1 := by rw [← hu']; exact hsum
      simpa [map_add, map_mul] using congrArg (algebraMap (𝓞 K) K) this
    simp only [map_mul]
    field_simp [hs_neK]
    linear_combination haK - algebraMap (𝓞 K) K a * algebraMap (𝓞 K) K s * hsumK
  have hmul_val := congrArg (v.valuation K) hident
  rw [map_mul, v.valuation_of_algebraMap, ht_val, one_mul, v.valuation_of_algebraMap] at hmul_val
  rw [hmul_val, map_mul]
  calc v.intValuation a * v.intValuation w
      ≤ 1 * WithZero.exp (-(n : ℤ)) :=
        mul_le_mul' (v.intValuation_le_one a) ((v.intValuation_le_pow_iff_mem w n).mpr hw)
    _ = WithZero.exp (-(n : ℤ)) := one_mul _

private lemma compactSpace_adicCompletionIntegers
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    CompactSpace (v.adicCompletionIntegers K) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hclosed : IsClosed (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.isClosed_valuationSubring (v.adicCompletion K)
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, hclosed.isComplete⟩
  intro d hd
  rw [(Valued.hasBasis_uniformity (v.adicCompletion K) (WithZero (Multiplicative ℤ))).mem_iff]
    at hd
  rcases hd with ⟨γ, _, hγ⟩
  set γ_val : WithZero (Multiplicative ℤ) :=
    MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have hγ_ne : γ_val ≠ 0 := by
    dsimp [γ_val]
    exact (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr
      γ.ne_zero
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hγ_ne
  set m : ℤ := Multiplicative.toAdd u
  have hγ_eq : γ_val = WithZero.exp m := by
    rw [← hu]; rfl
  set n : ℕ := (-m).toNat + 1
  have hn_lt : WithZero.exp (-(n : ℤ)) < γ_val := by
    rw [hγ_eq, WithZero.exp_lt_exp]
    dsimp [n]; omega
  have hn_le_one : WithZero.exp (-(n : ℤ)) ≤ 1 := by
    change WithZero.exp (-(n : ℤ)) ≤ WithZero.exp (0 : ℤ)
    rw [WithZero.exp_le_exp]; omega
  obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
  set r_n := (Valued.v : Valuation (v.adicCompletion K) _).restrict
    (algebraMap (𝓞 K) (v.adicCompletion K) (ϖ ^ n))
  have hr_n_emb : MonoidWithZeroHom.ValueGroup₀.embedding r_n = WithZero.exp (-(n : ℤ)) := by
    rw [Valuation.embedding_restrict,
      IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
    have hval : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (ϖ ^ n))) =
        v.valuation K (algebraMap (𝓞 K) K (ϖ ^ n)) :=
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
    rw [hval, v.valuation_of_algebraMap, map_pow, hϖ, ← WithZero.exp_nsmul]
    simp
  have hfin : Finite (𝓞 K ⧸ v.asIdeal ^ n) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero n v.ne_bot)
  let sec : (𝓞 K ⧸ v.asIdeal ^ n) → 𝓞 K := Function.surjInv Ideal.Quotient.mk_surjective
  let S : Set (v.adicCompletion K) :=
    Set.range (fun q : 𝓞 K ⧸ v.asIdeal ^ n ↦ algebraMap (𝓞 K) (v.adicCompletion K) (sec q))
  refine ⟨S, Set.finite_range _, fun y hy ↦ ?_⟩
  have hy_le : Valued.v y ≤ 1 := (v.mem_adicCompletionIntegers (𝓞 K) K).mp hy
  have hopen : IsOpen {z : v.adicCompletion K | Valued.v.restrict (z - y) < r_n} :=
    (Valued.isOpen_ball (v.adicCompletion K) r_n).preimage (continuous_id.sub continuous_const)
  have hdense : DenseRange (algebraMap K (v.adicCompletion K)) :=
    IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap K v
  obtain ⟨x, hx_near⟩ : ∃ x : K,
      Valued.v (algebraMap K (v.adicCompletion K) x - y) < WithZero.exp (-(n : ℤ)) := by
    have hne : ({z : v.adicCompletion K | Valued.v.restrict (z - y) < r_n}).Nonempty := by
      refine ⟨y, ?_⟩
      simp only [Set.mem_ofPred_eq, sub_self, Valuation.restrict_lt_iff_lt_embedding, hr_n_emb,
        map_zero]
      exact WithZero.exp_pos
    obtain ⟨w, hw, x, hwx⟩ := hdense.inter_open_nonempty _ hopen hne
    rw [← hwx, Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, hr_n_emb] at hw
    exact ⟨x, hw⟩
  have hx_val : v.valuation K x ≤ 1 := by
    have hxv : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1 := by
      calc Valued.v (algebraMap K (v.adicCompletion K) x)
          = Valued.v ((algebraMap K (v.adicCompletion K) x - y) + y) := by ring_nf
        _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) x - y)) (Valued.v y) :=
            Valuation.map_add _ _ _
        _ ≤ 1 := max_le (hx_near.le.trans hn_le_one) hy_le
    have hval : Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
    rwa [hval] at hxv
  obtain ⟨q, hq⟩ := exists_int_sub_le_pow v n hx_val
  let q₀ : 𝓞 K := sec (Ideal.Quotient.mk (v.asIdeal ^ n) q)
  have hdiff_mem : q - q₀ ∈ v.asIdeal ^ n := by
    rw [← Ideal.Quotient.eq]
    exact (Function.surjInv_eq Ideal.Quotient.mk_surjective _).symm
  have hdiff_val : v.intValuation (q - q₀) ≤ WithZero.exp (-(n : ℤ)) :=
    (v.intValuation_le_pow_iff_mem (q - q₀) n).mpr hdiff_mem
  refine Set.mem_iUnion₂.mpr ⟨algebraMap (𝓞 K) (v.adicCompletion K) q₀,
    ⟨Ideal.Quotient.mk (v.asIdeal ^ n) q, rfl⟩, ?_⟩
  apply hγ
  change Valued.v.restrict (algebraMap (𝓞 K) (v.adicCompletion K) q₀ - y) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding, ← Valuation.map_neg, neg_sub]
  have hdecomp : y - algebraMap (𝓞 K) (v.adicCompletion K) q₀ =
      (y - algebraMap K (v.adicCompletion K) x) +
        algebraMap K (v.adicCompletion K) (x - algebraMap (𝓞 K) K q) +
        algebraMap (𝓞 K) (v.adicCompletion K) (q - q₀) := by
    simp only [map_sub, IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
    ring
  rw [hdecomp]
  have h1 : Valued.v (y - algebraMap K (v.adicCompletion K) x) ≤ WithZero.exp (-(n : ℤ)) := by
    rw [← Valuation.map_neg, neg_sub]; exact hx_near.le
  have h2 : Valued.v (algebraMap K (v.adicCompletion K) (x - algebraMap (𝓞 K) K q)) ≤
      WithZero.exp (-(n : ℤ)) := by
    have hval : Valued.v (algebraMap K (v.adicCompletion K) (x - algebraMap (𝓞 K) K q)) =
        v.valuation K (x - algebraMap (𝓞 K) K q) :=
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
    rwa [hval]
  have h3 : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (q - q₀)) ≤
      WithZero.exp (-(n : ℤ)) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
    have hval : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (q - q₀))) =
        v.valuation K (algebraMap (𝓞 K) K (q - q₀)) :=
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
    rw [hval, v.valuation_of_algebraMap]
    exact hdiff_val
  calc Valued.v ((y - algebraMap K (v.adicCompletion K) x) +
        algebraMap K (v.adicCompletion K) (x - algebraMap (𝓞 K) K q) +
        algebraMap (𝓞 K) (v.adicCompletion K) (q - q₀))
      ≤ max (max (Valued.v (y - algebraMap K (v.adicCompletion K) x))
          (Valued.v (algebraMap K (v.adicCompletion K) (x - algebraMap (𝓞 K) K q))))
          (Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (q - q₀))) :=
        (Valuation.map_add _ _ _).trans (max_le_max_right _ (Valuation.map_add _ _ _))
    _ ≤ WithZero.exp (-(n : ℤ)) := max_le (max_le h1 h2) h3
    _ < γ_val := hn_lt

/-- The finite-adele indicator `1_{𝒪̂_K}` has compact support. -/
theorem hasCompactSupport_indicator_integralAdeles :
    HasCompactSupport
      ((IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K :
        Set (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)).indicator (fun _ ↦ (1 : ℂ))) := by
  have : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      CompactSpace (v.adicCompletionIntegers K) :=
    compactSpace_adicCompletionIntegers
  exact HasCompactSupport.of_support_subset_isCompact
    IsDedekindDomain.FiniteAdeleRing.isCompact_integralAdeles
    Set.support_indicator_subset

/-- Archimedean-concentrated multiplicative scaling on `𝔸[K]` (trivial on the finite component)
attached to `g : mixedSpace K`. -/
@[expose] def adelicScaleOfArch (g : mixedSpace K) (a : 𝔸[K]) : 𝔸[K] :=
  ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm g * a.1, a.2)

/-- Infinite component of `adelicScaleOfArch g a`. -/
@[simp, grind =]
theorem adelicScaleOfArch_fst (g : mixedSpace K) (a : 𝔸[K]) :
    (adelicScaleOfArch g a).1 = (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm g * a.1 := rfl

/-- Finite component of `adelicScaleOfArch g a`. -/
@[simp, grind =]
theorem adelicScaleOfArch_snd (g : mixedSpace K) (a : 𝔸[K]) :
    (adelicScaleOfArch g a).2 = a.2 := rfl

/-- The intrinsic global multiplicative directional derivative
`∂_v F(a) = d/dt|_{t=1} F(((1 + (t - 1) • v) * a_∞, a_f))` on functions `F : 𝔸[K] → ℂ`. -/
@[expose] def adelicDirectionalDeriv (v : mixedSpace K) (F : 𝔸[K] → ℂ) (a : 𝔸[K]) : ℂ :=
  deriv (fun t : ℝ ↦ F (adelicScaleOfArch (1 + (t - 1) • v) a)) 1

/-- Definitional formula for `adelicDirectionalDeriv`. -/
theorem adelicDirectionalDeriv_def (v : mixedSpace K) (F : 𝔸[K] → ℂ) (a : 𝔸[K]) :
    adelicDirectionalDeriv v F a =
      deriv (fun t : ℝ ↦ F (adelicScaleOfArch (1 + (t - 1) • v) a)) 1 := rfl

private lemma hasDerivAt_pureTensor_scale (v : mixedSpace K) (fInf : 𝓢(mixedSpace K, ℂ))
    (fFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K → ℂ) (a : 𝔸[K]) :
    HasDerivAt
      (fun t : ℝ ↦ adelicPureTensor fInf fFin (adelicScaleOfArch (1 + (t - 1) • v) a))
      (adelicPureTensor (archDirectionalDerivCLM v fInf) fFin a) 1 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ (1 : mixedSpace K) + (t - 1) • v) v 1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - 1) • v) ((1 : ℝ) • v) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const v
    simpa [one_smul] using h1.const_add (1 : mixedSpace K)
  have h1val : (1 : mixedSpace K) + ((1 : ℝ) - 1) • v = 1 := by simp
  have hd := (hasDerivAt_schwartz_comp_path_one h1val hpath fInf
    (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1)).mul_const (fFin a.2)
  have hfun : (fun t : ℝ ↦ adelicPureTensor fInf fFin (adelicScaleOfArch (1 + (t - 1) • v) a)) =
      fun t : ℝ ↦ fInf ((1 + (t - 1) • v) * InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) *
        fFin a.2 := by
    funext t
    rw [adelicPureTensor_apply, adelicScaleOfArch_fst, adelicScaleOfArch_snd, map_mul,
      RingEquiv.apply_symm_apply]
  rw [hfun, adelicPureTensor_apply]
  exact hd

/-- On a pure tensor `f_∞ ⊗ f_f`, `adelicDirectionalDeriv v` equals `(∂_v f_∞) ⊗ f_f`. -/
theorem adelicDirectionalDeriv_pureTensor (v : mixedSpace K) (fInf : 𝓢(mixedSpace K, ℂ))
    (fFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K → ℂ) (a : 𝔸[K]) :
    adelicDirectionalDeriv v (adelicPureTensor fInf fFin) a =
      adelicPureTensor (archDirectionalDerivCLM v fInf) fFin a :=
  (hasDerivAt_pureTensor_scale v fInf fFin a).deriv

private lemma differentiableAt_adelicSchwartzBruhat_scale (v : mixedSpace K)
    {G : 𝔸[K] → ℂ} (hG : G ∈ adelicSchwartzBruhat K) (a : 𝔸[K]) :
    DifferentiableAt ℝ (fun t : ℝ ↦ G (adelicScaleOfArch (1 + (t - 1) • v) a)) 1 := by
  induction hG using Submodule.span_induction with
  | mem G hG =>
    rcases hG with ⟨fInf, fFin, _, _, rfl⟩
    exact (hasDerivAt_pureTensor_scale v fInf fFin a).differentiableAt
  | zero => exact differentiableAt_const (0 : ℂ)
  | add _ _ _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | smul c _ _ ih => exact ih.const_mul c

/-- `adelicDirectionalDeriv v` preserves `adelicSchwartzBruhat K`. -/
theorem adelicDirectionalDeriv_mem_adelicSchwartzBruhat (v : mixedSpace K)
    {F : 𝔸[K] → ℂ} (hF : F ∈ adelicSchwartzBruhat K) :
    adelicDirectionalDeriv v F ∈ adelicSchwartzBruhat K := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    rcases hF with ⟨fInf, fFin, hlc, hcpt, rfl⟩
    have heq : adelicDirectionalDeriv v (adelicPureTensor fInf fFin) =
        adelicPureTensor (archDirectionalDerivCLM v fInf) fFin :=
      funext (adelicDirectionalDeriv_pureTensor v fInf fFin)
    rw [heq]
    exact adelicPureTensor_mem_adelicSchwartzBruhat _ hlc hcpt
  | zero =>
    have heq : adelicDirectionalDeriv v (0 : 𝔸[K] → ℂ) = 0 := by
      funext a; simp [adelicDirectionalDeriv_def]
    rw [heq]; exact zero_mem _
  | add F₁ F₂ hF₁ hF₂ ih₁ ih₂ =>
    have heq : adelicDirectionalDeriv v (F₁ + F₂) =
        adelicDirectionalDeriv v F₁ + adelicDirectionalDeriv v F₂ := by
      funext a
      simp only [adelicDirectionalDeriv_def, Pi.add_apply]
      exact deriv_add (differentiableAt_adelicSchwartzBruhat_scale v hF₁ a)
        (differentiableAt_adelicSchwartzBruhat_scale v hF₂ a)
    rw [heq]; exact add_mem ih₁ ih₂
  | smul c F hF ih =>
    have heq : adelicDirectionalDeriv v (c • F) = c • adelicDirectionalDeriv v F := by
      funext a
      simp only [adelicDirectionalDeriv_def, Pi.smul_apply, smul_eq_mul]
      exact deriv_const_mul c (differentiableAt_adelicSchwartzBruhat_scale v hF a)
    rw [heq]; exact Submodule.smul_mem _ c ih

/-- Vanishing at zero of `adelicDirectionalDeriv`: for every `F : 𝔸[K] → ℂ`, `(∂_v F)(0) = 0`. -/
theorem eval_zero_adelicDirectionalDeriv (v : mixedSpace K) {F : 𝔸[K] → ℂ} :
    adelicDirectionalDeriv v F 0 = 0 := by
  have hconst : (fun t : ℝ ↦ F (adelicScaleOfArch (1 + (t - 1) • v) (0 : 𝔸[K]))) =
      fun _ ↦ F 0 := by
    funext t
    have h0 : adelicScaleOfArch (1 + (t - 1) • v) (0 : 𝔸[K]) = 0 :=
      Prod.ext (mul_zero _) rfl
    rw [h0]
  rw [adelicDirectionalDeriv_def, hconst, deriv_const]

/-- The global adelic Fourier transform on `𝔸[K] = K_∞ × 𝔸_K^f` with respect to Lebesgue measure
on `mixedSpace K`, a finite-adele measure `μFin`, and the product additive character
`ψ(a) = archAddChar Λ (ι_∞ a_∞) * ψFin a_f`. -/
@[expose] def adelicFourierTransform
    [MeasurableSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)]
    (Λ : mixedSpace K →L[ℝ] ℝ)
    (ψFin : AddChar (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) ℂ)
    (μFin : Measure (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))
    (F : 𝔸[K] → ℂ) (x : 𝔸[K]) : ℂ :=
  ∫ yFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K,
    (∫ yInf : mixedSpace K,
      F ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
        archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1 * yInf)) *
    ψFin (x.2 * yFin) ∂μFin

/-- Definitional formula for `adelicFourierTransform`. -/
theorem adelicFourierTransform_def
    [MeasurableSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)]
    (Λ : mixedSpace K →L[ℝ] ℝ)
    (ψFin : AddChar (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) ℂ)
    (μFin : Measure (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))
    (F : 𝔸[K] → ℂ) (x : 𝔸[K]) :
    adelicFourierTransform Λ ψFin μFin F x =
      ∫ yFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K,
        (∫ yInf : mixedSpace K,
          F ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
            archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1 * yInf)) *
        ψFin (x.2 * yFin) ∂μFin := rfl

/-- Factorization of the global adelic Fourier transform on pure tensors `f_∞ ⊗ f_f`. -/
theorem adelicFourierTransform_pureTensor
    [MeasurableSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)]
    (Λ : mixedSpace K →L[ℝ] ℝ)
    (ψFin : AddChar (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) ℂ)
    (μFin : Measure (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))
    (fInf : 𝓢(mixedSpace K, ℂ))
    (fFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K → ℂ)
    (x : 𝔸[K]) :
    adelicFourierTransform Λ ψFin μFin (adelicPureTensor fInf fFin) x =
      archFourierTransform Λ fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
        ∫ yFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K,
          fFin yFin * ψFin (x.2 * yFin) ∂μFin := by
  rw [adelicFourierTransform_def, archFourierTransform_def]
  have hinner (yFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) :
      (∫ yInf : mixedSpace K,
        adelicPureTensor fInf fFin ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
          archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1 * yInf)) *
        ψFin (x.2 * yFin) =
      (∫ yInf : mixedSpace K,
        fInf yInf * archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1 * yInf)) *
      (fFin yFin * ψFin (x.2 * yFin)) := by
    simp only [adelicPureTensor_apply, RingEquiv.apply_symm_apply]
    have hmul : (fun yInf : mixedSpace K ↦
        fInf yInf * fFin yFin *
          archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1 * yInf)) =
        fun yInf : mixedSpace K ↦
          fFin yFin * (fInf yInf *
            archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1 * yInf)) := by
      funext yInf; ring
    rw [hmul, integral_const_mul]
    ring
  simp_rw [hinner]
  rw [integral_const_mul]

/-- Every locally constant compactly supported function on the finite adele ring, twisted by a
continuous finite-adele character `ψFin`, is integrable with respect to any locally finite Borel
measure `μFin`. -/
theorem integrable_fin_of_isLocallyConstant_hasCompactSupport
    [MeasurableSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)]
    [BorelSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)]
    (ψFin : AddChar (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) ℂ)
    (hψFin_cont : Continuous ψFin)
    (μFin : Measure (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))
    [IsLocallyFiniteMeasure μFin]
    {fFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K → ℂ}
    (hlc : IsLocallyConstant fFin) (hcpt : HasCompactSupport fFin)
    (xFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) :
    Integrable (fun yFin ↦ fFin yFin * ψFin (xFin * yFin)) μFin := by
  have hcont : Continuous (fun yFin ↦ fFin yFin * ψFin (xFin * yFin)) :=
    hlc.continuous.mul (hψFin_cont.comp (continuous_const.mul continuous_id))
  have hsupp : HasCompactSupport (fun yFin ↦ fFin yFin * ψFin (xFin * yFin)) :=
    hcpt.mul_right
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma integrable_adelic_fourier_slices
    [MeasurableSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)]
    [BorelSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)]
    (Λ : mixedSpace K →L[ℝ] ℝ)
    (ψFin : AddChar (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) ℂ)
    (hψFin_cont : Continuous ψFin)
    (μFin : Measure (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))
    [IsLocallyFiniteMeasure μFin]
    {G : 𝔸[K] → ℂ} (hG : G ∈ adelicSchwartzBruhat K) (z : 𝔸[K]) :
    (∀ yFin, Integrable (fun yInf : mixedSpace K ↦
      G ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
        archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf))) ∧
    Integrable (fun yFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K ↦
      (∫ yInf : mixedSpace K,
        G ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
          archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf)) *
      ψFin (z.2 * yFin)) μFin := by
  induction hG using Submodule.span_induction with
  | mem G hG =>
    rcases hG with ⟨fInf, fFin, hlc, hcpt, rfl⟩
    refine ⟨fun yFin ↦ ?_, ?_⟩
    · have h := (integrable_schwartz_mul_archAddChar Λ fInf
        (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1)).const_mul (fFin yFin)
      refine h.congr (Filter.Eventually.of_forall fun yInf ↦ ?_)
      simp only [adelicPureTensor_apply, RingEquiv.apply_symm_apply]; ring
    · have hfin := (integrable_fin_of_isLocallyConstant_hasCompactSupport
        ψFin hψFin_cont μFin hlc hcpt z.2).const_mul
        (archFourierTransform Λ fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1))
      refine hfin.congr (Filter.Eventually.of_forall fun yFin ↦ ?_)
      simp only [adelicPureTensor_apply, RingEquiv.apply_symm_apply, archFourierTransform_def]
      have hmul : (fun yInf : mixedSpace K ↦
          fInf yInf * fFin yFin *
            archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf)) =
          fun yInf : mixedSpace K ↦
            fFin yFin * (fInf yInf *
              archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf)) := by
        funext yInf; ring
      rw [hmul, integral_const_mul]; ring
  | zero =>
    exact ⟨fun _ ↦ by simp, by simp⟩
  | add G₁ G₂ _ _ ih₁ ih₂ =>
    refine ⟨fun yFin ↦ ?_, ?_⟩
    · exact ((ih₁.1 yFin).add (ih₂.1 yFin)).congr
        (Filter.Eventually.of_forall fun yInf ↦ by simp [add_mul])
    · have hfun : (fun yFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K ↦
          (∫ yInf : mixedSpace K,
            (G₁ + G₂) ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
              archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf)) *
            ψFin (z.2 * yFin)) =
          fun yFin ↦
            (∫ yInf : mixedSpace K,
              G₁ ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
                archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf)) *
              ψFin (z.2 * yFin) +
            (∫ yInf : mixedSpace K,
              G₂ ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
                archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf)) *
              ψFin (z.2 * yFin) := by
        funext yFin
        simp only [Pi.add_apply, add_mul]
        rw [integral_add (ih₁.1 yFin) (ih₂.1 yFin), add_mul]
      rw [hfun]
      exact ih₁.2.add ih₂.2
  | smul c G _ ih =>
    refine ⟨fun yFin ↦ ?_, ?_⟩
    · exact ((ih.1 yFin).const_mul c).congr
        (Filter.Eventually.of_forall fun yInf ↦ by simp [mul_assoc])
    · have hfun : (fun yFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K ↦
          (∫ yInf : mixedSpace K,
            (c • G) ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
              archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf)) *
            ψFin (z.2 * yFin)) =
          fun yFin ↦
            c * ((∫ yInf : mixedSpace K,
              G ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
                archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf)) *
              ψFin (z.2 * yFin)) := by
        funext yFin
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_const_mul, mul_assoc]
      rw [hfun]
      exact ih.2.const_mul c

/-- Global adelic Fourier--directional derivative compatibility theorem: for every
`F ∈ adelicSchwartzBruhat K`, every `x : 𝔸[K]`, every continuous finite-adele character `ψFin`,
every locally finite Borel measure `μFin` on finite adeles, and every `C¹` archimedean path `γ`
near `1` with `γ 1 = 1`, `γ t * γ t⁻¹ = 1` near `1`, and `HasDerivAt (norm ∘ γ) α 1`,
`(|γ(t)|_∞⁻¹ * ℱ(F)(s_{γ(t⁻¹)}(x)) - ℱ(F)(x)) / (t - 1) → ℱ(∂_{γ'(1)} F)(x)` as
`t → 1`, `t ≠ 1`. -/
theorem adelicFourier_directionalDeriv_eq_tendsto
    [MeasurableSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)]
    [BorelSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)]
    (Λ : mixedSpace K →L[ℝ] ℝ)
    (ψFin : AddChar (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) ℂ)
    (hψFin_cont : Continuous ψFin)
    (μFin : Measure (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))
    [IsLocallyFiniteMeasure μFin]
    {γ γ' : ℝ → mixedSpace K} {α : ℝ}
    (hγ1 : γ 1 = 1)
    (hγ_mul_inv : ∀ᶠ t in 𝓝 (1 : ℝ), γ t * γ t⁻¹ = 1)
    (hγ_deriv : ∀ᶠ u in 𝓝 (1 : ℝ), HasDerivAt γ (γ' u) u)
    (hγ'_cont : ContinuousAt γ' 1)
    (hnorm_deriv : HasDerivAt (fun t : ℝ ↦ mixedEmbedding.norm (γ t)) α 1)
    {F : 𝔸[K] → ℂ} (hF : F ∈ adelicSchwartzBruhat K) (x : 𝔸[K]) :
    Tendsto
      (fun t : ℝ ↦
        (((mixedEmbedding.norm (γ t))⁻¹ : ℝ) *
            adelicFourierTransform Λ ψFin μFin F (adelicScaleOfArch (γ t⁻¹) x) -
          adelicFourierTransform Λ ψFin μFin F x) / ((t - 1 : ℝ) : ℂ))
      (𝓝[≠] (1 : ℝ))
      (𝓝 (adelicFourierTransform Λ ψFin μFin (adelicDirectionalDeriv (γ' 1) F) x)) := by
  have hF_add : ∀ G₁ ∈ adelicSchwartzBruhat K, ∀ G₂ ∈ adelicSchwartzBruhat K, ∀ z : 𝔸[K],
      adelicFourierTransform Λ ψFin μFin (G₁ + G₂) z =
        adelicFourierTransform Λ ψFin μFin G₁ z + adelicFourierTransform Λ ψFin μFin G₂ z := by
    intro G₁ hG₁ G₂ hG₂ z
    have h1 := integrable_adelic_fourier_slices Λ ψFin hψFin_cont μFin hG₁ z
    have h2 := integrable_adelic_fourier_slices Λ ψFin hψFin_cont μFin hG₂ z
    rw [adelicFourierTransform_def, adelicFourierTransform_def, adelicFourierTransform_def]
    have hfun : (fun yFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K ↦
        (∫ yInf : mixedSpace K,
          (G₁ + G₂) ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
            archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf)) *
          ψFin (z.2 * yFin)) =
        fun yFin ↦
          (∫ yInf : mixedSpace K,
            G₁ ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
              archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf)) *
            ψFin (z.2 * yFin) +
          (∫ yInf : mixedSpace K,
            G₂ ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm yInf, yFin) *
              archAddChar Λ (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 * yInf)) *
            ψFin (z.2 * yFin) := by
      funext yFin
      simp only [Pi.add_apply, add_mul]
      rw [integral_add (h1.1 yFin) (h2.1 yFin), add_mul]
    rw [hfun, integral_add h1.2 h2.2]
  have hF_smul : ∀ (c : ℂ), ∀ G ∈ adelicSchwartzBruhat K, ∀ z : 𝔸[K],
      adelicFourierTransform Λ ψFin μFin (c • G) z =
        c * adelicFourierTransform Λ ψFin μFin G z := by
    intro c G _ z
    rw [adelicFourierTransform_def, adelicFourierTransform_def, ← integral_const_mul]
    congr 1; funext yFin
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, mul_assoc]
  induction hF using Submodule.span_induction with
  | mem F hF =>
    rcases hF with ⟨fInf, fFin, _, _, rfl⟩
    have hderiv_eq : adelicDirectionalDeriv (γ' 1) (adelicPureTensor fInf fFin) =
        adelicPureTensor (archDirectionalDerivCLM (γ' 1) fInf) fFin :=
      funext (adelicDirectionalDeriv_pureTensor (γ' 1) fInf fFin)
    rw [hderiv_eq]
    rw [adelicFourierTransform_pureTensor Λ ψFin μFin
      (archDirectionalDerivCLM (γ' 1) fInf) fFin x]
    have harch := archFourier_archDirectionalDeriv_eq_tendsto Λ hγ1 hγ_mul_inv
      hγ_deriv hγ'_cont hnorm_deriv fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1)
    have hmul := harch.mul_const (∫ yFin : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K,
      fFin yFin * ψFin (x.2 * yFin) ∂μFin)
    refine hmul.congr fun t ↦ ?_
    rw [adelicFourierTransform_pureTensor, adelicFourierTransform_pureTensor]
    rw [adelicScaleOfArch_fst, adelicScaleOfArch_snd, map_mul, RingEquiv.apply_symm_apply]
    ring
  | zero =>
    have h0 : adelicDirectionalDeriv (γ' 1) (0 : 𝔸[K] → ℂ) = 0 := by
      funext a; simp [adelicDirectionalDeriv_def]
    have hF0 : ∀ z : 𝔸[K], adelicFourierTransform Λ ψFin μFin (0 : 𝔸[K] → ℂ) z = 0 := by
      intro z; simp [adelicFourierTransform_def]
    simp [h0, hF0]
  | add F₁ F₂ hF₁ hF₂ ih₁ ih₂ =>
    have hd_add : adelicDirectionalDeriv (γ' 1) (F₁ + F₂) =
        adelicDirectionalDeriv (γ' 1) F₁ + adelicDirectionalDeriv (γ' 1) F₂ := by
      funext a
      simp only [adelicDirectionalDeriv_def, Pi.add_apply]
      exact deriv_add (differentiableAt_adelicSchwartzBruhat_scale (γ' 1) hF₁ a)
        (differentiableAt_adelicSchwartzBruhat_scale (γ' 1) hF₂ a)
    rw [hd_add, hF_add _ (adelicDirectionalDeriv_mem_adelicSchwartzBruhat _ hF₁)
      _ (adelicDirectionalDeriv_mem_adelicSchwartzBruhat _ hF₂)]
    refine (ih₁.add ih₂).congr fun t ↦ ?_
    rw [hF_add F₁ hF₁ F₂ hF₂, hF_add F₁ hF₁ F₂ hF₂]
    ring
  | smul c F hF ih =>
    have hd_smul : adelicDirectionalDeriv (γ' 1) (c • F) =
        c • adelicDirectionalDeriv (γ' 1) F := by
      funext a
      simp only [adelicDirectionalDeriv_def, Pi.smul_apply, smul_eq_mul]
      exact deriv_const_mul c (differentiableAt_adelicSchwartzBruhat_scale (γ' 1) hF a)
    rw [hd_smul, hF_smul c _ (adelicDirectionalDeriv_mem_adelicSchwartzBruhat _ hF)]
    refine (ih.const_mul c).congr fun t ↦ ?_
    rw [hF_smul c F hF, hF_smul c F hF]
    ring

/-- Global Dirac evaluation at zero of the adelic Fourier transform: for every
`F ∈ adelicSchwartzBruhat K`, `ℱ(∂_{γ'(1)} F)(0) = -α * ℱ(F)(0)`. -/
theorem hat_eval_zero_adelicDirectionalDeriv
    [MeasurableSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)]
    [BorelSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)]
    (Λ : mixedSpace K →L[ℝ] ℝ)
    (ψFin : AddChar (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) ℂ)
    (hψFin_cont : Continuous ψFin)
    (μFin : Measure (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))
    [IsLocallyFiniteMeasure μFin]
    {γ γ' : ℝ → mixedSpace K} {α : ℝ}
    (hγ1 : γ 1 = 1)
    (hγ_mul_inv : ∀ᶠ t in 𝓝 (1 : ℝ), γ t * γ t⁻¹ = 1)
    (hγ_deriv : ∀ᶠ u in 𝓝 (1 : ℝ), HasDerivAt γ (γ' u) u)
    (hγ'_cont : ContinuousAt γ' 1)
    (hnorm_deriv : HasDerivAt (fun t : ℝ ↦ mixedEmbedding.norm (γ t)) α 1)
    {F : 𝔸[K] → ℂ} (hF : F ∈ adelicSchwartzBruhat K) :
    adelicFourierTransform Λ ψFin μFin (adelicDirectionalDeriv (γ' 1) F) 0 =
      ((-α : ℝ) : ℂ) * adelicFourierTransform Λ ψFin μFin F 0 := by
  have hlim := adelicFourier_directionalDeriv_eq_tendsto Λ ψFin hψFin_cont μFin
    hγ1 hγ_mul_inv hγ_deriv hγ'_cont hnorm_deriv hF 0
  have hzero : ∀ t : ℝ, adelicScaleOfArch (γ t⁻¹) (0 : 𝔸[K]) = 0 := fun t ↦
    Prod.ext (mul_zero _) rfl
  simp_rw [hzero] at hlim
  have hlim2 :
      Tendsto
        (fun t : ℝ ↦
          (((mixedEmbedding.norm (γ t))⁻¹ : ℝ) * adelicFourierTransform Λ ψFin μFin F 0 -
            adelicFourierTransform Λ ψFin μFin F 0) / ((t - 1 : ℝ) : ℂ))
        (𝓝[≠] (1 : ℝ))
        (𝓝 (((-α : ℝ) : ℂ) * adelicFourierTransform Λ ψFin μFin F 0)) := by
    have hnorm1 : mixedEmbedding.norm (γ 1) = 1 := by
      rw [hγ1, map_one]
    have hnorm1_ne : mixedEmbedding.norm (γ 1) ≠ 0 := by
      rw [hnorm1]; exact one_ne_zero
    have hinv :
        HasDerivAt (fun t : ℝ ↦ (((mixedEmbedding.norm (γ t))⁻¹ : ℝ) : ℂ)) (((-α : ℝ) : ℂ)) 1 := by
      have h := (hnorm_deriv.inv hnorm1_ne).ofReal_comp
      rwa [hnorm1, one_pow, div_one] at h
    have hshift : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ ↦ t - 1) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
          tendsto_id.sub tendsto_const_nhds
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_ne_zero.mpr ht
    have hslope := (hinv.tendsto_slope_zero.comp hshift).mul_const
      (adelicFourierTransform Λ ψFin μFin F 0)
    refine hslope.congr fun t ↦ ?_
    simp only [Function.comp_apply, add_sub_cancel, hnorm1, inv_one, Complex.ofReal_one,
      Complex.real_smul]
    rw [div_eq_inv_mul, Complex.ofReal_inv]
    ring
  exact tendsto_nhds_unique hlim hlim2

end GlobalAdelic

end PaperLib.NumberField.AdelicTheta
