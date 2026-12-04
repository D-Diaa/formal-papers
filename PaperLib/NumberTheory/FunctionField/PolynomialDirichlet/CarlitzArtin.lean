module

public import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.CarlitzGalois

import PaperLib.NumberTheory.ExponentialSum.MonicEuler
import PaperLib.NumberTheory.MulChar.Orthogonality
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# General Weil Riemann Hypothesis and Character-Sum Bounds via Carlitz--Artin Euler Products

Using the polynomial Dirichlet $L$-polynomials, Carlitz prime congruences, Carlitz--Artin
cyclotomic Galois isomorphism, and exactness of the constant field $F$ in
`PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.CarlitzGalois`, this module proves the
general Weil Riemann Hypothesis bound for arbitrary monic moduli $Q \in F[X]$ ($\deg Q \ge 1$) over
any finite field $F$ ($q = |F|$) and every non-principal character $\chi \ne 1$ modulo $Q$:

1. **Global Euler-product comparison**: multiplying the monic Dirichlet $L$-series across all
   $\chi \in \mathcal{X}(Q)$, matching unramified local Euler factors with the places of
   $E = \mathrm{SplittingField}(C_Q^{F(X)})$, and clearing denominators yields the exact polynomial
   identity in $\mathbb{C}[u]$:
   $$(1 - u) \Bigl(\prod_{P \mid Q} (1 - u^{\deg P})\Bigr) \prod_{\chi \ne 1} L(u, \chi)
     = L_{E/F}(u) \prod_{\mathfrak{P} \mid Q\infty} (1 - u^{\deg \mathfrak{P}}).$$
2. **Riemann Hypothesis and reciprocal-root factorization**: by Bombieri--Weil's Riemann Hypothesis
   (`CurveRiemannHypothesis`) for $E / F$, every nonzero reciprocal root $\alpha$ of $L(u, \chi)$
   satisfies $\|\alpha\| \in \{1, \sqrt{q}\}$, hence $\|\alpha\| \le \sqrt{q}$.
3. **Binomial character-sum bound**: Vieta's elementary symmetric expansion on
   $L(u, \chi) = \prod_{\alpha \in R} (1 - \alpha u)$ yields
   $\bigl\|\sum_{f \in \mathcal{M}_{n, q}} \chi(f \bmod Q)\bigr\| \le \binom{\deg Q - 1}{n} q^{n/2}$
   for every $n \in \mathbb{N}$.

## Main declarations

* `PaperLib.Polynomial.exists_reciprocalRoots_dirichletLPoly`: reciprocal-root factorization of
  $L(u, \chi)$ with $\|\alpha\| \le \sqrt{|F|}$ and at most $\deg Q - 1$ factors.
* `PaperLib.Polynomial.norm_coeff_dirichletLPoly_le`: binomial bound
  $\|[u^n] L(u, \chi)\| \le \binom{\deg Q - 1}{n} |F|^{n/2}$.
* `PaperLib.Polynomial.norm_sum_monicOfDegreeFinset_mulChar_le`: general character-sum bound
  $\|\sum_{f \in \mathcal{M}_{n, q}} \chi(f \bmod Q)\| \le \binom{\deg Q - 1}{n} |F|^{n/2}$.
-/

public section

open scoped BigOperators PowerSeries

namespace PaperLib.Polynomial

open _root_.Polynomial

section FieldHelpers

variable {F : Type*} [Field F]

private lemma isUnit_quotient_mk_iff_not_dvd {Q R : F[X]} (hR : Irreducible R) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {Q}) R) ↔ ¬ (R ∣ Q) := by
  refine ⟨fun ⟨u, hu⟩ hdvd ↦ ?_, fun hndvd ↦ (unitOfIrreducibleNotDvd hR hndvd).isUnit⟩
  have h1 : Ideal.Quotient.mk (Ideal.span {Q}) R * ((u⁻¹ : _) : F[X] ⧸ Ideal.span {Q}) = 1 := by
    rw [← hu, Units.mul_inv]
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : _) : F[X] ⧸ Ideal.span {Q})
  rw [← hv, ← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {Q})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  obtain ⟨m, rfl⟩ := hdvd
  exact hR.not_isUnit (isUnit_of_dvd_one ⟨v - m * c, by linear_combination -hc⟩)

private lemma algebraMap_poly_ratFunc_injective :
    Function.Injective (algebraMap F[X] (RatFunc F)) :=
  IsFractionRing.injective F[X] (RatFunc F)

end FieldHelpers

private lemma coe_prod_poly {ι : Type*} (s : Finset ι) (g : ι → ℂ[X]) :
    (((∏ i ∈ s, g i : ℂ[X]) : PowerSeries ℂ)) = ∏ i ∈ s, (g i : PowerSeries ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Polynomial.coe_mul, ih, Finset.prod_insert ha]

section FiniteHelpers

variable {F : Type*} [Field F] [Finite F]

private lemma finite_quotient_span {Q : F[X]} (hQ : Q.Monic) :
    Finite (F[X] ⧸ Ideal.span {Q}) := by
  have _ : Module.Finite F (AdjoinRoot Q) := (AdjoinRoot.powerBasis hQ.ne_zero).finite
  have _ : Finite (AdjoinRoot Q) := Module.finite_of_finite F
  exact Finite.of_equiv (AdjoinRoot Q) (Ideal.quotEquivOfEq rfl).toEquiv

private lemma local_euler_factor_unramified_eq {Q R : F[X]} (hQ : Q.Monic)
    (hRm : R.Monic) (hR : Irreducible R) (hRQ : ¬ (R ∣ Q)) (k : ℕ) (hk : 0 < k)
    [Fintype (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ)]
    [DecidablePred fun 𝔓 : TauCeti.Place F (carlitzPolyMap F (RatFunc F) Q).SplittingField ↦
      𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hR] :
    let hE_ff : TauCeti.IsFunctionField F (carlitzPolyMap F (RatFunc F) Q).SplittingField :=
      (TauCeti.IsFunctionField.ratFunc F).finite_extension
    (∑ 𝔓 ∈ (TauCeti.Place.finite_setOf_degree_le hE_ff k).toFinset.filter
          (fun 𝔓 ↦ 𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hR),
        if 𝔓.degree ∣ k then (𝔓.degree : ℂ) else 0) =
      ∑ χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ,
        if R.natDegree ∣ k then
          (R.natDegree : ℂ) * (χ (Ideal.Quotient.mk (Ideal.span {Q}) R)) ^ (k / R.natDegree)
        else 0 := by
  have _ : Finite (F[X] ⧸ Ideal.span {Q}) := finite_quotient_span hQ
  let _ : NeZero (Monoid.exponent (F[X] ⧸ Ideal.span {Q})ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (F[X] ⧸ Ideal.span {Q})ˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  let K := RatFunc F
  let E := (carlitzPolyMap F K Q).SplittingField
  let _ := isScalarTower_carlitzSplittingField (F := F) Q
  have hsep : (carlitzPolyMap F K Q).Separable :=
    separable_carlitzPolyMap algebraMap_poly_ratFunc_injective hQ.ne_zero
  have _ : IsGalois K E := IsGalois.of_separable_splitting_field hsep
  have _ : FiniteDimensional K E :=
    Polynomial.IsSplittingField.finiteDimensional E (carlitzPolyMap F K Q)
  have hK_ff : TauCeti.IsFunctionField F K := TauCeti.IsFunctionField.ratFunc F
  have hE_ff : TauCeti.IsFunctionField F E := hK_ff.finite_extension
  obtain ⟨𝔓₀, h𝔓₀⟩ :=
    TauCeti.Place.restrict_surjective_of_finiteDimensional (k' := F) hK_ff hE_ff
      (TauCeti.Place.adicOfIrreducible hR)
  dsimp only at h𝔓₀
  obtain ⟨he1, hf_eq⟩ := unramified_and_relativeDegree_eq_orderOf_carlitz hQ hRm hR hRQ h𝔓₀
  set uR := unitOfIrreducibleNotDvd hR hRQ
  have huR_mk : (uR : F[X] ⧸ Ideal.span {Q}) = Ideal.Quotient.mk (Ideal.span {Q}) R := rfl
  have hdeg_each : ∀ 𝔓 : TauCeti.Place F E,
      𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hR →
      𝔓.degree = R.natDegree * orderOf uR := fun 𝔓 h𝔓 ↦ by
    have hrel : TauCeti.Place.relativeDegree F K 𝔓 = TauCeti.Place.relativeDegree F K 𝔓₀ :=
      TauCeti.Place.relativeDegree_eq_of_restrict_eq (h𝔓.trans h𝔓₀.symm)
    rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree F K 𝔓, h𝔓,
      TauCeti.Place.degree_adicOfIrreducible hR, hrel, hf_eq]
  have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := F)
    (F := K) 𝔓₀
  rw [h𝔓₀, he1, hf_eq, one_mul] at hfund
  have hgal_card : Nat.card (F[X] ⧸ Ideal.span {Q})ˣ = Module.finrank K E :=
    (Nat.card_congr (carlitzCyclotomicGalEquiv hQ).symm.toEquiv).trans
      (IsGalois.card_aut_eq_finrank K E)
  rw [← hgal_card] at hfund
  have hfib_fin := TauCeti.Place.finite_setOf_restrict_eq (k' := F) (F' := E) F (RatFunc F)
    (TauCeti.Place.adicOfIrreducible hR)
  by_cases hdvd : R.natDegree ∣ k
  · let _ := Classical.dec (R.natDegree ∣ k)
    simp_rw [ite_eq_left hdvd]
    let _ := Classical.dec (uR ^ (k / R.natDegree) = 1)
    have hsum_pow :
        (∑ χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ,
          (χ (Ideal.Quotient.mk (Ideal.span {Q}) R)) ^ (k / R.natDegree)) =
        if uR ^ (k / R.natDegree) = 1 then (Nat.card (F[X] ⧸ Ideal.span {Q})ˣ : ℂ) else 0 := by
      let _ := Classical.decEq (F[X] ⧸ Ideal.span {Q})
      have hrew : (∑ χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ,
            (χ (Ideal.Quotient.mk (Ideal.span {Q}) R)) ^ (k / R.natDegree)) =
          ∑ χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ, χ (((uR ^ (k / R.natDegree) : _) : _)) :=
        Finset.sum_congr rfl fun χ _ ↦ by rw [← map_pow, Units.val_pow_eq_pow_val, huR_mk]
      rw [hrew, MulChar.sum_apply_eq_ite]
      have hiff :
          (((uR ^ (k / R.natDegree) : (F[X] ⧸ Ideal.span {Q})ˣ) : F[X] ⧸ Ideal.span {Q}) = 1) ↔
          uR ^ (k / R.natDegree) = 1 := Units.val_eq_one
      by_cases hu1 : uR ^ (k / R.natDegree) = 1
      · rw [ite_eq_left (hiff.mpr hu1), ite_eq_left hu1]
      · rw [ite_eq_right (mt hiff.mp hu1), ite_eq_right hu1]
    rw [← Finset.mul_sum, hsum_pow]
    by_cases hord : uR ^ (k / R.natDegree) = 1
    · rw [ite_eq_left hord]
      have hord_dvd : orderOf uR ∣ k / R.natDegree := orderOf_dvd_iff_pow_eq_one.mpr hord
      have hdeg_dvd : R.natDegree * orderOf uR ∣ k := by
        obtain ⟨t, ht⟩ := hord_dvd
        refine ⟨t, ?_⟩
        calc k = R.natDegree * (k / R.natDegree) := (Nat.mul_div_cancel' hdvd).symm
          _ = R.natDegree * (orderOf uR * t) := by rw [ht]
          _ = R.natDegree * orderOf uR * t := by ring
      have hfilt_eq : ((TauCeti.Place.finite_setOf_degree_le hE_ff k).toFinset.filter
          fun 𝔓 ↦ 𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hR) =
            hfib_fin.toFinset := by
        ext 𝔓
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdeg_each 𝔓 h ▸ Nat.le_of_dvd hk hdeg_dvd, h⟩⟩
      rw [hfilt_eq]
      have hterm : ∀ 𝔓 ∈ hfib_fin.toFinset,
          (if 𝔓.degree ∣ k then (𝔓.degree : ℂ) else 0) =
            ((R.natDegree * orderOf uR : ℕ) : ℂ) := fun 𝔓 h𝔓 ↦ by
        rw [hdeg_each 𝔓 (hfib_fin.mem_toFinset.mp h𝔓), ite_eq_left hdeg_dvd]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card _ hfib_fin]
      push_cast
      calc ({Q_1 : TauCeti.Place F E |
                Q_1.restrict F K = TauCeti.Place.adicOfIrreducible hR}.ncard : ℂ) *
              ((R.natDegree : ℂ) * (orderOf uR : ℂ))
          = (R.natDegree : ℂ) *
              (({Q_1 : TauCeti.Place F E |
                Q_1.restrict F K = TauCeti.Place.adicOfIrreducible hR}.ncard *
                  orderOf uR : ℕ) : ℂ) := by push_cast; ring
        _ = (R.natDegree : ℂ) * (Nat.card (F[X] ⧸ Ideal.span {Q})ˣ : ℂ) := by rw [hfund]
    · rw [ite_eq_right hord, mul_zero]
      have hord_ndvd : ¬ (orderOf uR ∣ k / R.natDegree) :=
        fun h ↦ hord (orderOf_dvd_iff_pow_eq_one.mp h)
      have hdeg_ndvd : ¬ (R.natDegree * orderOf uR ∣ k) := by
        intro ⟨t, ht⟩
        exact hord_ndvd ⟨t, Nat.mul_left_cancel hR.natDegree_pos
          (by rw [Nat.mul_div_cancel' hdvd, ht]; ring)⟩
      refine Finset.sum_eq_zero fun 𝔓 h𝔓 ↦ ?_
      rw [hdeg_each 𝔓 (Finset.mem_filter.mp h𝔓).2, ite_eq_right hdeg_ndvd]
  · simp_rw [ite_eq_right hdvd]
    rw [Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun 𝔓 h𝔓 ↦ ?_
    have hnd : ¬ (𝔓.degree ∣ k) := fun h ↦ by
      rw [hdeg_each 𝔓 (Finset.mem_filter.mp h𝔓).2] at h
      exact hdvd ((dvd_mul_right R.natDegree (orderOf uR)).trans h)
    rw [ite_eq_right hnd]

end FiniteHelpers

section WeilRH

variable {F : Type*} [Field F] [Fintype F]

private noncomputable def monicPrimeFactors (Q : F[X]) : Finset F[X] :=
  let _ := Classical.decEq F
  let _ := Classical.propDecidable
  (ExponentialSum.monicIrredsLe F Q.natDegree).filter (· ∣ Q)

private lemma mem_monicPrimeFactors {Q P : F[X]} (hQ0 : Q ≠ 0) :
    P ∈ monicPrimeFactors Q ↔ P.Monic ∧ Irreducible P ∧ P ∣ Q := by
  classical
  simp only [monicPrimeFactors, Finset.mem_filter, ExponentialSum.mem_monicIrredsLe]
  exact ⟨fun ⟨⟨hm, hi, _⟩, hdvd⟩ ↦ ⟨hm, hi, hdvd⟩,
    fun ⟨hm, hi, hdvd⟩ ↦ ⟨⟨hm, hi, natDegree_le_of_dvd hdvd hQ0⟩, hdvd⟩⟩

private lemma map_ratCast_seqZeta (c : ℕ → ℚ) :
    PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c) =
      PowerSeries.seqZeta (fun n ↦ (c n : ℂ)) := by
  have hc1 : PowerSeries.constantCoeff
      (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_seqZeta, map_one]
  refine (PowerSeries.logOf_inj hc1 (PowerSeries.constantCoeff_seqZeta _)).mp ?_
  rw [PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hc1]
  have hode := congrArg (PowerSeries.map (Rat.castHom ℂ)) (PowerSeries.mk_succ_mul_seqZeta c)
  rw [map_mul] at hode
  have hderiv : PowerSeries.map (Rat.castHom ℂ) (PowerSeries.derivative (PowerSeries.seqZeta c)) =
      PowerSeries.derivative (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) := by
    ext k; simp [PowerSeries.coeff_derivative]
  have hmk : PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk fun n ↦ c (n + 1)) =
      PowerSeries.mk fun n ↦ (c (n + 1) : ℂ) := by ext k; simp
  rwa [hderiv, hmk] at hode

private lemma monicLSeries_principal_mul_one_sub {Q : F[X]} (hQ : Q.Monic) :
    ExponentialSum.monicLSeries (fun f ↦
        (1 : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (Ideal.Quotient.mk (Ideal.span {Q}) f)) *
      (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) =
      ∏ P ∈ monicPrimeFactors Q, (1 - PowerSeries.X ^ P.natDegree) := by
  classical
  let w₁ : F[X] → ℂ := fun f ↦
    (1 : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (Ideal.Quotient.mk (Ideal.span {Q}) f)
  let w₀ : F[X] → ℂ := fun _ ↦ 1
  have hw₀_mul : ExponentialSum.monicLSeries w₀ *
      (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) = 1 := by
    ext n
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, ExponentialSum.coeff_monicLSeries,
      show ExponentialSum.monicLSeries w₀ *
          (PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) =
        PowerSeries.X * (PowerSeries.C (Fintype.card F : ℂ) * ExponentialSum.monicLSeries w₀)
        by ring]
    cases n with
    | zero => simp [w₀]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
        ExponentialSum.coeff_monicLSeries]
      simp [w₀, ExponentialSum.card_monicPolys, pow_succ', sub_self]
  have hw₀_seq : ExponentialSum.monicLSeries w₀ =
      PowerSeries.seqZeta (ExponentialSum.monicTraceSum w₀) :=
    ExponentialSum.monicLSeries_eq_seqZeta rfl fun _ _ _ _ ↦ (mul_one 1).symm
  have hw₁_seq : ExponentialSum.monicLSeries w₁ =
      PowerSeries.seqZeta (ExponentialSum.monicTraceSum w₁) :=
    ExponentialSum.monicLSeries_eq_seqZeta (by simp [w₁]) fun _ _ _ _ ↦ by simp [w₁]
  have htrace_split : ∀ k : ℕ, k ≠ 0 →
      ExponentialSum.monicTraceSum w₀ k =
        ExponentialSum.monicTraceSum w₁ k +
          ∑ P ∈ monicPrimeFactors Q, if P.natDegree ∣ k then (P.natDegree : ℂ) else 0 := by
    intro k hk0
    have hk : 0 < k := Nat.pos_of_ne_zero hk0
    rw [ExponentialSum.monicTraceSum_def, ExponentialSum.monicTraceSum_def,
      ← Finset.sum_filter_add_sum_filter_not (ExponentialSum.monicIrredsLe F k) (fun R ↦ ¬ (R ∣ Q))
        (fun R ↦ if R.natDegree ∣ k then (R.natDegree : ℂ) * (w₀ R) ^ (k / R.natDegree) else 0)]
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not (ExponentialSum.monicIrredsLe F k)
        (fun R ↦ ¬ (R ∣ Q))
        (fun R ↦ if R.natDegree ∣ k then (R.natDegree : ℂ) * (w₁ R) ^ (k / R.natDegree) else 0)]
      have h2_zero : (∑ R ∈ (ExponentialSum.monicIrredsLe F k).filter (fun R ↦ ¬ ¬ (R ∣ Q)),
          if R.natDegree ∣ k then (R.natDegree : ℂ) * (w₁ R) ^ (k / R.natDegree) else 0) = 0 := by
        refine Finset.sum_eq_zero fun R hR ↦ ?_
        obtain ⟨hR_mem, hRQ⟩ := Finset.mem_filter.mp hR
        rw [Classical.not_not] at hRQ
        obtain ⟨_, hRi, _⟩ := ExponentialSum.mem_monicIrredsLe.mp hR_mem
        have hnu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {Q}) R) :=
          mt (isUnit_quotient_mk_iff_not_dvd hRi).mp (Classical.not_not.mpr hRQ)
        split_ifs with hdvd_k
        · have hdiv_ne : k / R.natDegree ≠ 0 :=
            (Nat.div_pos (Nat.le_of_dvd hk hdvd_k) hRi.natDegree_pos).ne'
          simp [w₁, MulChar.map_nonunit _ hnu, zero_pow hdiv_ne]
        · rfl
      rw [h2_zero, add_zero]
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      obtain ⟨hR_mem, hRQ⟩ := Finset.mem_filter.mp hR
      obtain ⟨_, hRi, _⟩ := ExponentialSum.mem_monicIrredsLe.mp hR_mem
      have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {Q}) R) :=
        (isUnit_quotient_mk_iff_not_dvd hRi).mpr hRQ
      simp [w₀, w₁, MulChar.one_apply hu]
    · have hfilt_sub : (ExponentialSum.monicIrredsLe F k).filter (fun R ↦ ¬ ¬ (R ∣ Q)) ⊆
          monicPrimeFactors Q := fun R hR ↦ by
        obtain ⟨hR_mem, hRQ⟩ := Finset.mem_filter.mp hR
        rw [Classical.not_not] at hRQ
        obtain ⟨hRm, hRi, _⟩ := ExponentialSum.mem_monicIrredsLe.mp hR_mem
        exact (mem_monicPrimeFactors hQ.ne_zero).mpr ⟨hRm, hRi, hRQ⟩
      simp_rw [w₀, one_pow, mul_one]
      refine Finset.sum_subset hfilt_sub fun P hPM hnot ↦ ?_
      obtain ⟨hPm, hPi, hPQ⟩ := (mem_monicPrimeFactors hQ.ne_zero).mp hPM
      have hndvd : ¬ (P.natDegree ∣ k) := fun hdvd_k ↦ hnot <| Finset.mem_filter.mpr
        ⟨ExponentialSum.mem_monicIrredsLe.mpr ⟨hPm, hPi, Nat.le_of_dvd hk hdvd_k⟩,
          Classical.not_not.mpr hPQ⟩
      simp [hndvd]
  have hprod_eul : (∏ P ∈ monicPrimeFactors Q, ExponentialSum.twistedEulerFactor P.natDegree 1) =
      PowerSeries.seqZeta (fun k ↦
        ∑ P ∈ monicPrimeFactors Q, if P.natDegree ∣ k then (P.natDegree : ℂ) else 0) := by
    rw [PowerSeries.seqZeta_sum]
    refine Finset.prod_congr rfl fun P hPM ↦ ?_
    have hP_pos := ((mem_monicPrimeFactors hQ.ne_zero).mp hPM).2.1.natDegree_pos
    simpa using ExponentialSum.twistedEulerFactor_eq_seqZeta hP_pos 1
  have hseq_eq : ExponentialSum.monicLSeries w₀ =
      ExponentialSum.monicLSeries w₁ *
        ∏ P ∈ monicPrimeFactors Q, ExponentialSum.twistedEulerFactor P.natDegree 1 := by
    rw [hw₀_seq, hw₁_seq, hprod_eul, ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr htrace_split
  have hinv_eul : (∏ P ∈ monicPrimeFactors Q, ExponentialSum.twistedEulerFactor P.natDegree 1) *
      (∏ P ∈ monicPrimeFactors Q, (1 - PowerSeries.X ^ P.natDegree)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun P hPM ↦ ?_
    have hP_pos := ((mem_monicPrimeFactors hQ.ne_zero).mp hPM).2.1.natDegree_pos
    simpa using ExponentialSum.twistedEulerFactor_mul_one_sub hP_pos 1
  calc ExponentialSum.monicLSeries w₁ *
          (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X)
      = ExponentialSum.monicLSeries w₁ * 1 *
          (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) := by rw [mul_one]
    _ = ExponentialSum.monicLSeries w₁ *
          ((∏ P ∈ monicPrimeFactors Q, ExponentialSum.twistedEulerFactor P.natDegree 1) *
            (∏ P ∈ monicPrimeFactors Q, (1 - PowerSeries.X ^ P.natDegree))) *
          (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) := by rw [hinv_eul]
    _ = ((ExponentialSum.monicLSeries w₁ *
            (∏ P ∈ monicPrimeFactors Q, ExponentialSum.twistedEulerFactor P.natDegree 1)) *
          (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X)) *
          (∏ P ∈ monicPrimeFactors Q, (1 - PowerSeries.X ^ P.natDegree)) := by ring
    _ = ∏ P ∈ monicPrimeFactors Q, (1 - PowerSeries.X ^ P.natDegree) := by
          rw [← hseq_eq, hw₀_mul, one_mul]

private lemma global_dirichlet_zeta_cancel {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    [Fintype (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ)]
    [DecidableEq (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ)] :
    let E := (carlitzPolyMap F (RatFunc F) Q).SplittingField
    ∃ (S_bad : Finset (TauCeti.Place F E)),
      (∀ 𝔓 ∈ S_bad, 0 < 𝔓.degree) ∧
      (1 - Polynomial.X) *
        (∏ P ∈ monicPrimeFactors Q, (1 - Polynomial.X ^ P.natDegree)) *
        (∏ χ ∈ Finset.univ.erase (1 : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ), dirichletLPoly Q χ) =
        ((TauCeti.zetaPolynomial F E).map (Int.castRingHom ℂ)) *
          (∏ 𝔓 ∈ S_bad, (1 - Polynomial.X ^ 𝔓.degree)) := by
  classical
  let K := RatFunc F
  let E := (carlitzPolyMap F K Q).SplittingField
  let _ := isScalarTower_carlitzSplittingField (F := F) Q
  have hK_ff : TauCeti.IsFunctionField F K := TauCeti.IsFunctionField.ratFunc F
  have hE_ff : TauCeti.IsFunctionField F E := hK_ff.finite_extension
  have hexE : IsIntegrallyClosedIn F E := isIntegrallyClosedIn_carlitzSplittingField hQ
  have hD₁ := TauCeti.exists_divisor_degree_eq_one hE_ff hexE
  let S_inf : Finset (TauCeti.Place F E) :=
    (TauCeti.Place.finite_setOf_restrict_eq (k' := F) (F' := E) F K
      (TauCeti.Place.infty F)).toFinset
  let S_Q : Finset (TauCeti.Place F E) :=
    (monicPrimeFactors Q).biUnion fun P ↦
      if hP : Irreducible P then
        (TauCeti.Place.finite_setOf_restrict_eq (k' := F) (F' := E) F K
          (TauCeti.Place.adicOfIrreducible hP)).toFinset
      else ∅
  let S_bad : Finset (TauCeti.Place F E) := S_inf ∪ S_Q
  have hS_bad_pos : ∀ 𝔓 ∈ S_bad, 0 < 𝔓.degree :=
    fun 𝔓 _ ↦ 𝔓.one_le_degree_of_isFunctionField hE_ff
  refine ⟨S_bad, hS_bad_pos, ?_⟩
  have hmem_bad : ∀ 𝔓 : TauCeti.Place F E,
      𝔓 ∈ S_bad ↔ 𝔓.restrict F K = TauCeti.Place.infty F ∨
        ∃ P ∈ monicPrimeFactors Q, ∃ hP : Irreducible P,
          𝔓.restrict F K = TauCeti.Place.adicOfIrreducible hP := fun 𝔓 ↦ by
    simp only [S_bad, S_inf, S_Q, Finset.mem_union, Finset.mem_biUnion, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    refine ⟨Or.imp_right ?_, Or.imp_right ?_⟩
    · rintro ⟨P, hPM, hmem⟩
      by_cases hP : Irreducible P
      · rw [dite_eq_left hP, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem
        exact ⟨P, hPM, hP, hmem⟩
      · rw [dite_eq_right hP] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
    · rintro ⟨P, hPM, hP, hres⟩
      refine ⟨P, hPM, ?_⟩
      rw [dite_eq_left hP, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact hres
  let w : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ → F[X] → ℂ :=
    fun χ f ↦ χ (Ideal.Quotient.mk (Ideal.span {Q}) f)
  have htrace_eq : ∀ k : ℕ, k ≠ 0 →
      (TauCeti.placeDegreeDivSum F E k : ℂ) =
        (∑ χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ, ExponentialSum.monicTraceSum (w χ) k) +
          ∑ 𝔓 ∈ S_bad, if 𝔓.degree ∣ k then (𝔓.degree : ℂ) else 0 := by
    intro k hk0
    have hk : 0 < k := Nat.pos_of_ne_zero hk0
    set T_E : Finset (TauCeti.Place F E) :=
      (TauCeti.Place.finite_setOf_degree_le hE_ff k).toFinset
    have hsuppE : (Function.support fun 𝔓 : TauCeti.Place F E ↦
        if 𝔓.degree ∣ k then 𝔓.degree else 0) ⊆ (T_E : Set (TauCeti.Place F E)) := by
      intro 𝔓 h𝔓
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at h𝔓
      exact (TauCeti.Place.finite_setOf_degree_le hE_ff k).mem_toFinset.mpr (Nat.le_of_dvd hk h𝔓.1)
    rw [TauCeti.placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsuppE, Nat.cast_sum]
    have hcast_ite : ∀ 𝔓 : TauCeti.Place F E,
        ((if 𝔓.degree ∣ k then 𝔓.degree else 0 : ℕ) : ℂ) =
          if 𝔓.degree ∣ k then (𝔓.degree : ℂ) else 0 := fun _ ↦ by split_ifs <;> simp
    simp_rw [hcast_ite]
    rw [← Finset.sum_filter_add_sum_filter_not T_E (· ∈ S_bad)
      (fun 𝔓 ↦ if 𝔓.degree ∣ k then (𝔓.degree : ℂ) else 0), add_comm]
    congr 1
    · set T_good := T_E.filter (fun 𝔓 ↦ 𝔓 ∉ S_bad)
      set I_good := (ExponentialSum.monicIrredsLe F k).filter (fun R ↦ ¬ (R ∣ Q))
      have hgood_fib : ∀ 𝔓 ∈ T_good,
          ∃! R : F[X], R ∈ I_good ∧ ∃ hR : Irreducible R,
            𝔓.restrict F K = TauCeti.Place.adicOfIrreducible hR := by
        intro 𝔓 h𝔓
        obtain ⟨h𝔓_deg, h𝔓_nbad⟩ := Finset.mem_filter.mp h𝔓
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h𝔓_deg
        rcases o : (TauCeti.Place.ratFuncEquivMonicIrreducible F).symm (𝔓.restrict F K) with
          _ | ⟨R, hRm, hRi⟩
        · exfalso
          have hinf : 𝔓.restrict F K = TauCeti.Place.infty F := by
            simpa using congrArg (TauCeti.Place.ratFuncEquivMonicIrreducible F) o
          exact h𝔓_nbad ((hmem_bad 𝔓).mpr (Or.inl hinf))
        · have hres : 𝔓.restrict F K = TauCeti.Place.adicOfIrreducible hRi := by
            simpa using congrArg (TauCeti.Place.ratFuncEquivMonicIrreducible F) o
          have hndvd : ¬ (R ∣ Q) := fun hdvd ↦
            h𝔓_nbad ((hmem_bad 𝔓).mpr (Or.inr
              ⟨R, (mem_monicPrimeFactors hQ.ne_zero).mpr ⟨hRm, hRi, hdvd⟩, hRi, hres⟩))
          have hR_le : R.natDegree ≤ k := by
            rw [← TauCeti.Place.degree_adicOfIrreducible hRi, ← hres]
            exact (TauCeti.Place.degree_restrict_le F K 𝔓).trans h𝔓_deg
          have hR_mem : R ∈ I_good := Finset.mem_filter.mpr
            ⟨ExponentialSum.mem_monicIrredsLe.mpr ⟨hRm, hRi, hR_le⟩, hndvd⟩
          refine ⟨R, ⟨hR_mem, hRi, hres⟩, fun R' ⟨hR'_mem, hR'i, hres'⟩ ↦ ?_⟩
          have hR'm := (ExponentialSum.mem_monicIrredsLe.mp (Finset.mem_filter.mp hR'_mem).1).1
          exact eq_of_monic_of_associated hR'm hRm
            ((TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hR'i hRi).mp
              (hres'.symm.trans hres))
      choose mapG hmapG_mem hmapG_uniq using fun 𝔓 : T_good ↦ hgood_fib 𝔓.1 𝔓.2
      let proj : TauCeti.Place F E → F[X] :=
        fun 𝔓 ↦ if h : 𝔓 ∈ T_good then mapG ⟨𝔓, h⟩ else 0
      have hmaps : ∀ 𝔓 ∈ T_good, proj 𝔓 ∈ I_good := fun 𝔓 h𝔓 ↦ by
        simp only [proj, dite_eq_left h𝔓]; exact (hmapG_mem ⟨𝔓, h𝔓⟩).1
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hsum_R : (∑ R ∈ I_good,
            ∑ 𝔓 ∈ T_good with proj 𝔓 = R,
              if 𝔓.degree ∣ k then (𝔓.degree : ℂ) else 0) =
          ∑ R ∈ I_good,
            ∑ χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ,
              if R.natDegree ∣ k then
                (R.natDegree : ℂ) * (w χ R) ^ (k / R.natDegree)
              else 0 := by
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        obtain ⟨hR_irred_le, hRQ⟩ := Finset.mem_filter.mp hR
        obtain ⟨hRm, hRi, _⟩ := ExponentialSum.mem_monicIrredsLe.mp hR_irred_le
        have hfib_same : (T_good.filter fun 𝔓 ↦ proj 𝔓 = R) =
            T_E.filter (fun 𝔓 ↦ 𝔓.restrict F K = TauCeti.Place.adicOfIrreducible hRi) := by
          ext 𝔓
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨hgood_mem, hp⟩ := Finset.mem_filter.mp h
            obtain ⟨hT, _⟩ := Finset.mem_filter.mp hgood_mem
            refine Finset.mem_filter.mpr ⟨hT, ?_⟩
            simp only [proj, dite_eq_left hgood_mem] at hp
            obtain ⟨_, hres'⟩ := (hmapG_mem ⟨𝔓, hgood_mem⟩).2
            subst hp
            exact hres'
          · obtain ⟨hT, hres⟩ := Finset.mem_filter.mp h
            have hnbad : 𝔓 ∉ S_bad := by
              rw [hmem_bad]; rintro (hinf | ⟨P, hPM, hPi, hP_res⟩)
              · exact TauCeti.Place.adicOfIrreducible_ne_infty hRi (hres.symm.trans hinf)
              · obtain ⟨hPm, -, hPQ⟩ := (mem_monicPrimeFactors hQ.ne_zero).mp hPM
                have heqRP := eq_of_monic_of_associated hRm hPm
                  ((TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hRi hPi).mp
                    (hres.symm.trans hP_res))
                exact hRQ (heqRP ▸ hPQ)
            have hgood_mem : 𝔓 ∈ T_good := Finset.mem_filter.mpr ⟨hT, hnbad⟩
            refine Finset.mem_filter.mpr ⟨hgood_mem, ?_⟩
            simp only [proj, dite_eq_left hgood_mem]
            exact (hmapG_uniq ⟨𝔓, hgood_mem⟩ R ⟨hR, hRi, hres⟩).symm
        rw [hfib_same]
        exact local_euler_factor_unramified_eq hQ hRm hRi hRQ k hk
      rw [hsum_R, Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [ExponentialSum.monicTraceSum_def]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun R hR hR_not ↦ ?_
      have hRQ : R ∣ Q := by
        by_contra hnd; exact hR_not (Finset.mem_filter.mpr ⟨hR, hnd⟩)
      obtain ⟨_, hRi, _⟩ := ExponentialSum.mem_monicIrredsLe.mp hR
      have hnu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {Q}) R) :=
        mt (isUnit_quotient_mk_iff_not_dvd hRi).mp (Classical.not_not.mpr hRQ)
      split_ifs with hdvd_k
      · have hdiv_ne : k / R.natDegree ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hk hdvd_k) hRi.natDegree_pos).ne'
        simp [w, MulChar.map_nonunit χ hnu, zero_pow hdiv_ne]
      · rfl
    · refine (Finset.sum_subset (fun 𝔓 h𝔓 ↦ (Finset.mem_filter.mp h𝔓).2)
        fun 𝔓 h𝔓 hnot ↦ ?_)
      have hndvd : ¬ (𝔓.degree ∣ k) := fun hdvd_k ↦ hnot (Finset.mem_filter.mpr
        ⟨(TauCeti.Place.finite_setOf_degree_le hE_ff k).mem_toFinset.mpr
          (Nat.le_of_dvd hk hdvd_k), h𝔓⟩)
      simp [hndvd]
  have hbad_eul : (∏ 𝔓 ∈ S_bad, ExponentialSum.twistedEulerFactor 𝔓.degree 1) =
      PowerSeries.seqZeta (fun k ↦ ∑ 𝔓 ∈ S_bad, if 𝔓.degree ∣ k then (𝔓.degree : ℂ) else 0) := by
    rw [PowerSeries.seqZeta_sum]
    refine Finset.prod_congr rfl fun 𝔓 h𝔓 ↦ ?_
    simpa using ExponentialSum.twistedEulerFactor_eq_seqZeta (hS_bad_pos 𝔓 h𝔓) 1
  have hbad_inv : (∏ 𝔓 ∈ S_bad, ExponentialSum.twistedEulerFactor 𝔓.degree 1) *
      (∏ 𝔓 ∈ S_bad, (1 - PowerSeries.X ^ 𝔓.degree)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun 𝔓 h𝔓 ↦ by
      simpa using ExponentialSum.twistedEulerFactor_mul_one_sub (hS_bad_pos 𝔓 h𝔓) 1
  have hmonic_set : ∀ n : ℕ, ExponentialSum.monicPolys F n = monicOfDegreeFinset F n := fun n ↦ by
    ext f; rw [ExponentialSum.mem_monicPolys, mem_monicOfDegreeFinset]
  have hdir_prod : PowerSeries.seqZeta (fun k ↦
        ∑ χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ, ExponentialSum.monicTraceSum (w χ) k) =
      ExponentialSum.monicLSeries (w 1) *
        ∏ χ ∈ Finset.univ.erase (1 : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ),
          (dirichletLPoly Q χ : PowerSeries ℂ) := by
    rw [PowerSeries.seqZeta_sum]
    have hl : ∀ χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ,
        PowerSeries.seqZeta (ExponentialSum.monicTraceSum (w χ)) =
          ExponentialSum.monicLSeries (w χ) := fun χ ↦
      (ExponentialSum.monicLSeries_eq_seqZeta (by simp [w]) fun _ _ _ _ ↦ by simp [w]).symm
    simp_rw [hl]
    rw [← Finset.mul_prod_erase Finset.univ (fun χ ↦ ExponentialSum.monicLSeries (w χ))
      (Finset.mem_univ 1)]
    congr 1
    refine Finset.prod_congr rfl fun χ hχ ↦ ?_
    have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    ext n
    rw [ExponentialSum.coeff_monicLSeries, coeff_coe,
      coeff_dirichletLPoly_eq_sum_monicOfDegreeFinset hQ hd hχ1 n, hmonic_set]
  have hZ_E : (((TauCeti.zetaPolynomial F E).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) *
        PowerSeries.seqZeta (fun k ↦ (TauCeti.placeDegreeDivSum F E k : ℂ)) := by
    have hz := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (TauCeti.coe_zetaPolynomial hE_ff hD₁)
    rw [TauCeti.clearedZetaSeries_def] at hz
    have hlhs : PowerSeries.map (Int.castRingHom ℂ)
        ((TauCeti.zetaPolynomial F E : ℤ[X]) : PowerSeries ℤ) =
        (((TauCeti.zetaPolynomial F E).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) := by
      ext m; simp
    have hZ_C : PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries F E) =
        PowerSeries.seqZeta (fun m ↦ (TauCeti.placeDegreeDivSum F E m : ℂ)) := by
      have hcomp : PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries F E) =
          PowerSeries.map (Rat.castHom ℂ)
            (PowerSeries.map (Int.castRingHom ℚ) (TauCeti.zetaSeries F E)) := by
        ext m; simp
      rw [hcomp, TauCeti.map_zetaSeries_eq_seqZeta hE_ff, map_ratCast_seqZeta]
      exact PowerSeries.seqZeta_congr fun m _ ↦ by simp
    rw [hlhs, map_mul, map_mul, map_sub, map_sub, map_one, map_mul, PowerSeries.map_X,
      PowerSeries.map_C, hZ_C, Nat.card_eq_fintype_card] at hz
    simpa using hz
  have hseq_all : PowerSeries.seqZeta (fun k ↦ (TauCeti.placeDegreeDivSum F E k : ℂ)) =
      (ExponentialSum.monicLSeries (w 1) *
        ∏ χ ∈ Finset.univ.erase (1 : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ),
          (dirichletLPoly Q χ : PowerSeries ℂ)) *
        ∏ 𝔓 ∈ S_bad, ExponentialSum.twistedEulerFactor 𝔓.degree 1 := by
    rw [← hdir_prod, hbad_eul, ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr htrace_eq
  have hps_eq :
      (((1 - Polynomial.X) *
        (∏ P ∈ monicPrimeFactors Q, (1 - Polynomial.X ^ P.natDegree)) *
        (∏ χ ∈ Finset.univ.erase (1 : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ), dirichletLPoly Q χ) :
          ℂ[X]) : PowerSeries ℂ) =
      ((((TauCeti.zetaPolynomial F E).map (Int.castRingHom ℂ)) *
        (∏ 𝔓 ∈ S_bad, (1 - Polynomial.X ^ 𝔓.degree)) : ℂ[X]) : PowerSeries ℂ) := by
    have hprinc : ExponentialSum.monicLSeries (w 1) *
        (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) =
        (((∏ P ∈ monicPrimeFactors Q, (1 - Polynomial.X ^ P.natDegree)) : ℂ[X]) :
          PowerSeries ℂ) := by
      rw [coe_prod_poly]
      simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using
        monicLSeries_principal_mul_one_sub hQ
    have hbad_inv' : (∏ 𝔓 ∈ S_bad, ExponentialSum.twistedEulerFactor 𝔓.degree 1) *
        (((∏ 𝔓 ∈ S_bad, (1 - Polynomial.X ^ 𝔓.degree)) : ℂ[X]) : PowerSeries ℂ) = 1 := by
      rw [coe_prod_poly]
      simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using
        hbad_inv
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, Polynomial.coe_mul, hZ_E, hseq_all, ← hprinc,
      coe_prod_poly (Finset.univ.erase 1)]
    calc (1 - PowerSeries.X) *
            (ExponentialSum.monicLSeries (w 1) *
              (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X)) *
            (∏ χ ∈ Finset.univ.erase 1, (dirichletLPoly Q χ : PowerSeries ℂ))
        = (1 - PowerSeries.X) *
            (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) *
            (ExponentialSum.monicLSeries (w 1) *
              ∏ χ ∈ Finset.univ.erase 1, (dirichletLPoly Q χ : PowerSeries ℂ)) * 1 := by ring
      _ = (1 - PowerSeries.X) *
            (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) *
            (ExponentialSum.monicLSeries (w 1) *
              ∏ χ ∈ Finset.univ.erase 1, (dirichletLPoly Q χ : PowerSeries ℂ)) *
            ((∏ 𝔓 ∈ S_bad, ExponentialSum.twistedEulerFactor 𝔓.degree 1) *
              (((∏ 𝔓 ∈ S_bad, (1 - Polynomial.X ^ 𝔓.degree)) : ℂ[X]) : PowerSeries ℂ)) := by
            rw [hbad_inv']
      _ = (1 - PowerSeries.X) *
            (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) *
            (ExponentialSum.monicLSeries (w 1) *
              (∏ χ ∈ Finset.univ.erase 1, (dirichletLPoly Q χ : PowerSeries ℂ)) *
              ∏ 𝔓 ∈ S_bad, ExponentialSum.twistedEulerFactor 𝔓.degree 1) *
            (((∏ 𝔓 ∈ S_bad, (1 - Polynomial.X ^ 𝔓.degree)) : ℂ[X]) : PowerSeries ℂ) := by ring
  exact Polynomial.coe_inj.mp hps_eq

/-- **General Weil Riemann Hypothesis reciprocal-root factorization for polynomial Dirichlet
$L$-polynomials**: for any monic polynomial $Q \in F[X]$ of degree $d \ge 1$ over a finite field
$F$ and any non-principal multiplicative character $\chi \ne 1$ modulo $Q$, there exists a multiset
$R$ of at most $d - 1$ nonzero complex numbers with $\|\alpha\| \le \sqrt{|F|}$ such that
$$L(u, \chi) = \prod_{\alpha \in R} (1 - \alpha u) \quad \text{in } \mathbb{C}[u].$$ -/
theorem exists_reciprocalRoots_dirichletLPoly {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1) :
    ∃ R : Multiset ℂ, R.card ≤ Q.natDegree - 1 ∧
      (∀ α ∈ R, α ≠ 0 ∧ ‖α‖ ≤ Real.sqrt (Fintype.card F)) ∧
      dirichletLPoly Q χ = (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod := by
  classical
  have _ : Finite (F[X] ⧸ Ideal.span {Q}) := finite_quotient_span hQ
  let _ := Fintype.ofFinite (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ)
  have hL0 : (dirichletLPoly Q χ).coeff 0 = 1 := coeff_zero_dirichletLPoly hd χ
  obtain ⟨R, hR_card, hR_ne, hR_prod⟩ := TauCeti.exists_multiset_one_sub_mul_X_eq hL0
  refine ⟨R, hR_card.trans_le (natDegree_dirichletLPoly_le hd χ),
    fun α hα ↦ ⟨hR_ne α hα, ?_⟩, hR_prod⟩
  let E := (carlitzPolyMap F (RatFunc F) Q).SplittingField
  let _ := isScalarTower_carlitzSplittingField (F := F) Q
  have hE_ff : TauCeti.IsFunctionField F E := (TauCeti.IsFunctionField.ratFunc F).finite_extension
  have hexE : IsIntegrallyClosedIn F E := isIntegrallyClosedIn_carlitzSplittingField hQ
  obtain ⟨S_bad, hS_bad_pos, hpoly_eq⟩ := global_dirichlet_zeta_cancel hQ hd
  have hα0 : α ≠ 0 := hR_ne α hα
  have hrootL : (dirichletLPoly Q χ).eval α⁻¹ = 0 := by
    rw [hR_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.mpr ⟨1 - Polynomial.C α * Polynomial.X, Multiset.mem_map_of_mem _ hα,
      by simp [mul_inv_cancel₀ hα0]⟩
  have hev := congrArg (Polynomial.eval α⁻¹) hpoly_eq
  have hlhs0 : (∏ ψ ∈ Finset.univ.erase (1 : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ),
        (dirichletLPoly Q ψ).eval α⁻¹) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hχ, Finset.mem_univ χ⟩) hrootL
  have hrhs0 : ((TauCeti.zetaPolynomial F E).map (Int.castRingHom ℂ)).eval α⁻¹ *
      (∏ 𝔓 ∈ S_bad, (1 - (Polynomial.X : ℂ[X]) ^ 𝔓.degree).eval α⁻¹) = 0 := by
    simpa [Polynomial.eval_mul, Polynomial.eval_prod, hlhs0] using hev.symm
  have hq_ge : 1 ≤ Real.sqrt (Fintype.card F) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos)
  rcases mul_eq_zero.mp hrhs0 with hzeta | hbad
  · rw [Polynomial.eval_map] at hzeta
    have haev : Polynomial.aeval α⁻¹ (TauCeti.zetaPolynomial F E) = 0 := by
      simpa [Polynomial.aeval_def] using hzeta
    have hrh := TauCeti.norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hE_ff hexE haev
    rw [norm_inv, Nat.card_eq_fintype_card, inv_inj] at hrh
    exact hrh.le
  · rw [Finset.prod_eq_zero_iff] at hbad
    obtain ⟨𝔓, h𝔓_mem, h𝔓_eval⟩ := hbad
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero] at h𝔓_eval
    have hinv_norm : ‖α⁻¹‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one h𝔓_eval.symm (hS_bad_pos 𝔓 h𝔓_mem).ne'
    rw [norm_inv, inv_eq_one] at hinv_norm
    rw [hinv_norm]; exact hq_ge

/-- **General Weil bound for $L$-polynomial coefficients**: for monic $Q \in F[X]$ ($\deg Q \ge 1$),
$\chi \ne 1$, and all $n \in \mathbb{N}$,
$$\|[u^n] L(u, \chi)\| \le \binom{\deg Q - 1}{n} |F|^{n / 2}.$$ -/
theorem norm_coeff_dirichletLPoly_le {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1) (n : ℕ) :
    ‖(dirichletLPoly Q χ).coeff n‖ ≤
      ((Q.natDegree - 1).choose n : ℝ) * (Real.sqrt (Fintype.card F)) ^ n := by
  obtain ⟨R, hR_card, hR_bound, hR_prod⟩ := exists_reciprocalRoots_dirichletLPoly hQ hd hχ
  have hcoeff_bound : ∀ (S : Multiset ℂ) (k : ℕ), (∀ α ∈ S, ‖α‖ ≤ Real.sqrt (Fintype.card F)) →
      ‖(S.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod.coeff k‖ ≤
        (S.card.choose k : ℝ) * (Real.sqrt (Fintype.card F)) ^ k := by
    intro S k hS
    induction S using Multiset.induction generalizing k with
    | empty =>
      cases k with
      | zero => simp
      | succ m =>
        simp [Polynomial.coeff_one]
    | cons α S ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, sub_mul, one_mul]
      have hα_le : ‖α‖ ≤ Real.sqrt (Fintype.card F) := hS α (Multiset.mem_cons_self α S)
      have hS_le : ∀ β ∈ S, ‖β‖ ≤ Real.sqrt (Fintype.card F) :=
        fun β hβ ↦ hS β (Multiset.mem_cons_of_mem hβ)
      cases k with
      | zero =>
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, coeff_sub,
          show Polynomial.C α * Polynomial.X *
              (S.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod =
            Polynomial.C α *
              ((S.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod * Polynomial.X) by ring,
          coeff_C_mul, coeff_mul_X_zero, mul_zero, sub_zero]
        simpa using ih 0 hS_le
      | succ m =>
        rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, coeff_sub,
          show Polynomial.C α * Polynomial.X *
              (S.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod =
            Polynomial.C α *
              ((S.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod * Polynomial.X) by ring,
          coeff_C_mul, coeff_mul_X]
        have h1 := ih (m + 1) hS_le
        have h2 := ih m hS_le
        have hmul : ‖α‖ * ‖(S.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod.coeff m‖ ≤
            (S.card.choose m : ℝ) * (Real.sqrt (Fintype.card F)) ^ (m + 1) := by
          calc ‖α‖ * ‖(S.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod.coeff m‖
              ≤ Real.sqrt (Fintype.card F) *
                  ((S.card.choose m : ℝ) * (Real.sqrt (Fintype.card F)) ^ m) :=
                mul_le_mul hα_le h2 (norm_nonneg _) (Real.sqrt_nonneg _)
            _ = (S.card.choose m : ℝ) * (Real.sqrt (Fintype.card F)) ^ (m + 1) := by
                rw [pow_succ]; ring
        have htri :
            ‖(S.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod.coeff (m + 1) -
              α * (S.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod.coeff m‖ ≤
            ‖(S.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod.coeff (m + 1)‖ +
              ‖α‖ * ‖(S.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod.coeff m‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
        linarith
  rw [hR_prod]
  exact (hcoeff_bound R n fun α hα ↦ (hR_bound α hα).2).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose n hR_card))
      (pow_nonneg (Real.sqrt_nonneg _) n))

/-- **General Weil character-sum bound**: for every monic $Q \in F[X]$ of degree $d \ge 1$,
every non-principal character $\chi \ne 1$ modulo $Q$, and every $n \in \mathbb{N}$,
$$\Bigl\|\sum_{f \in \mathcal{M}_{n, q}} \chi(f \bmod Q)\Bigr\|
  \le \binom{d - 1}{n} |F|^{n / 2}.$$ -/
theorem norm_sum_monicOfDegreeFinset_mulChar_le {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ f ∈ monicOfDegreeFinset F n, χ (Ideal.Quotient.mk (Ideal.span {Q}) f)‖ ≤
      ((Q.natDegree - 1).choose n : ℝ) * (Real.sqrt (Fintype.card F)) ^ n := by
  rw [← coeff_dirichletLPoly_eq_sum_monicOfDegreeFinset hQ hd hχ n]
  exact norm_coeff_dirichletLPoly_le hQ hd hχ n

end WeilRH

end PaperLib.Polynomial
