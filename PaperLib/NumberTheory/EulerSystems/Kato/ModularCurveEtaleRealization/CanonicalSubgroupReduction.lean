module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeCorrespondences
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.KroneckerModularPolynomial
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CurveExports
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.VeluQuotientMap
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.OrdinaryIsogenyReduction
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction

/-!
# Valuation Reduction, Going Down, and Canonical Subgroup `j`-Invariant Reduction

For level `L ≥ 4` and a prime `p` coprime to `L`, this module proves the algebraic and
valuation-theoretic inputs needed for the characteristic-`p` Eichler–Shimura congruence on the
Hecke splitting cover `xOneHeckeSplitScheme L p h4`:

1. **Valuation subrings and transcendental `j`-invariants**:
   * `isAlgClosed_residueField_valuationSubring`: the residue field of a valuation subring of an
     algebraically closed field is algebraically closed.
   * `isOrdinary_of_transcendental_j`: an elliptic curve over an algebraically closed field of
     characteristic `p` with `j`-invariant transcendental over `ZMod p` is ordinary.
   * `wFin_minimalPrime_j_transcendental` and `wInfT_notMem_minimalPrime`: by Going Down over
     `(AwayLevel L)[X]`, every minimal prime of `(p)` in `WFin L p h4` (resp. `WInf L p h4`)
     contracts to `(p)`, yielding a transcendental reduced `j`-invariant (resp. `wInfT ∉ 𝔓`).
2. **Integral Tate normal form and canonical subgroup `j`-invariant reduction**:
   * `tateNormalFormCoeffs_integral_reduction`: for a point `Q` on a good-reduction curve `W_O`
     with `2 • Q_k ≠ 0`, `tateNormalFormCoeffs (W_K, Q)` is integral over `O` and reduces to
     `tateNormalFormCoeffs (W_k, Q_k)`.
   * `exists_complex_embedding_heckeSplitClosure`: `AlgebraicClosure (HeckeSplitField L p h4)`
     embeds into `ℂ`.
   * `canonical_velu_j_reduction`: when `(W_O.map π).j` is transcendental over `ZMod p`, the
     canonical subgroup Vélu quotient `j`-invariant lies in `O` and reduces to `(W_O.map π).j ^ p`,
     via Kronecker's congruence `Φ_p(X, Y) ≡ (X^p - Y)(X - Y^p) [MOD p]`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open IsLocalRing Polynomial TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open scoped WeierstrassCurve

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

export PaperLib.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction (
  monic_and_natDegree_quadratic exists_factor_valuationSubring
  exists_root_lift_of_valuationSubring exists_point_lift_of_valuationSubring
  finite_supersingular_jInvariant natCard_torsionBy_pow_of_isOrdinary
  reductionHom_torsionBy_surjective canonical_and_noncanonical_ell_subgroups
)

export PaperLib.GaloisRepresentation.ModularNewform.OrdinaryIsogenyReduction (
  exists_five_points_weierstrass_det_ne_zero integralReductionHom
  veluCurve_noncanonical_reduction noncanonical_velu_tateNormalForm_reduction
  noncanonical_velu_tateNormalForm_reduction_twisted
)

/-- Reduction of the Vélu coordinate sums `(veluImageX, veluImageY)` (in the
`ModularCurveEtaleRealization` namespace) for a non-canonical subgroup `C` at any point `R`
whose reduction avoids `C_k`. -/
theorem veluImage_noncanonical_reduction {K Γ₀ : Type*} [Field K] [DecidableEq K]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [DecidableEq (ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (C : AddSubgroup (((W_O.baseChange K).toAffine)⁄K).toAffine.Point) [Fintype C]
    (C_k : AddSubgroup
      ((((integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)).toAffine)⁄(ResidueField v.valuationSubring)).toAffine.Point)
    [Fintype C_k]
    (hC_bij :
      let W := (W_O.baseChange K).toAffine
      let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
      Set.BijOn (integralReductionHom v W_O)
        ((C.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom :
          AddSubgroup W.Point) : Set W.Point)
        ((C_k.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k).toAddMonoidHom :
          AddSubgroup W_k.Point) : Set W_k.Point))
    (R : (W_O.baseChange K).toAffine.Point)
    (hR :
      let W := (W_O.baseChange K).toAffine
      let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
      WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k (integralReductionHom v W_O R) ∉ C_k) :
    let W := (W_O.baseChange K).toAffine
    let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
    ∃ (xO yO : v.valuationSubring),
      (xO : K) = veluImageX W C R ∧
      (yO : K) = veluImageY W C R ∧
      residue v.valuationSubring xO = veluImageX W_k C_k (integralReductionHom v W_O R) ∧
      residue v.valuationSubring yO = veluImageY W_k C_k (integralReductionHom v W_O R) := by
  intro W W_k
  obtain ⟨xO, yO, hxK, hyK, hxπ, hyπ⟩ :=
    GaloisRepresentation.ModularNewform.OrdinaryIsogenyReduction.veluImage_noncanonical_reduction
      v W_O C C_k hC_bij R hR
  refine ⟨xO, yO, ?_, ?_, ?_, ?_⟩
  · exact hxK.trans ((GaloisRepresentation.ModularNewform.ModularCurveVelu.veluImageX_eq_sum
      W C R).trans (veluImageX_def W C R).symm)
  · exact hyK.trans ((GaloisRepresentation.ModularNewform.ModularCurveVelu.veluImageY_eq_sum
      W C R).trans (veluImageY_def W C R).symm)
  · exact hxπ.trans ((GaloisRepresentation.ModularNewform.ModularCurveVelu.veluImageX_eq_sum
      W_k C_k (integralReductionHom v W_O R)).trans
        (veluImageX_def W_k C_k (integralReductionHom v W_O R)).symm)
  · exact hyπ.trans ((GaloisRepresentation.ModularNewform.ModularCurveVelu.veluImageY_eq_sum
      W_k C_k (integralReductionHom v W_O R)).trans
        (veluImageY_def W_k C_k (integralReductionHom v W_O R)).symm)

/-! ### Section 1: Valuation Subrings, Transcendental `j`-Invariants, and Going Down -/

section ValuationAndGoingDown

private lemma coeff_finset_sum_C_mul_X_pow {R : Type*} [Semiring R] (N : ℕ) (c : ℕ → R) (i : ℕ) :
    (∑ j ∈ Finset.range (N + 1), Polynomial.C (c j) * X ^ j).coeff i =
      if i < N + 1 then c i else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hi : i < N + 1
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji)
      (fun h ↦ absurd (Finset.mem_range.mpr hi) h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  · rw [Finset.sum_eq_zero fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ by have := Finset.mem_range.mp hj; omega,
      ite_eq_right_iff.mpr fun h ↦ absurd h hi]

/-- The residue field of any valuation subring of an algebraically closed field is algebraically
closed. -/
theorem isAlgClosed_residueField_valuationSubring {K Γ₀ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) :
    IsAlgClosed (ResidueField v.valuationSubring) := by
  let O := v.valuationSubring
  let π : O →+* ResidueField O := residue O
  refine IsAlgClosed.of_exists_root _ fun f hf hfirr ↦ ?_
  have hdeg : 0 < f.natDegree := hfirr.natDegree_pos
  let c : ℕ → O := fun i ↦
    if i = f.natDegree then 1
    else if i < f.natDegree then Classical.choose (residue_surjective (f.coeff i))
    else 0
  let F : O[X] := ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.C (c i) * X ^ i
  have hF_coeff (i : ℕ) : F.coeff i = c i := by
    rw [coeff_finset_sum_C_mul_X_pow]
    dsimp only [c]
    split_ifs <;> first | rfl | omega
  have hF_map : F.map π = f := by
    ext i
    rw [Polynomial.coeff_map, hF_coeff]
    dsimp only [c]
    split_ifs with h1 h2
    · rw [map_one, h1]; exact hf.leadingCoeff.symm
    · exact Classical.choose_spec (residue_surjective (f.coeff i))
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hF_deg_eq : F.natDegree = f.natDegree := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    · rw [hF_coeff]; dsimp only [c]; split_ifs <;> first | rfl | omega
    · rw [hF_coeff]; dsimp only [c]; simp
  have hF_monic : F.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hF_deg_eq, hF_coeff]
    dsimp only [c]; simp
  have hFK_deg : (F.map (algebraMap O K)).degree ≠ 0 := by
    rw [hF_monic.degree_map, Polynomial.degree_eq_natDegree hF_monic.ne_zero, hF_deg_eq]
    exact_mod_cast hdeg.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (F.map (algebraMap O K)) hFK_deg
  have hα_eval : Polynomial.eval₂ (algebraMap O K) α F = 0 := by
    have h1 : (F.map (algebraMap O K)).eval α = 0 := Polynomial.IsRoot.def.mp hα
    rwa [Polynomial.eval_map] at h1
  have hα_int : IsIntegral O α := ⟨F, hF_monic, hα_eval⟩
  have hα_mem : α ∈ O := by
    obtain ⟨β, hβ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hα_int
    exact hβ ▸ β.2
  refine ⟨π ⟨α, hα_mem⟩, ?_⟩
  rw [← hF_map, Polynomial.eval_map]
  have hval : Polynomial.eval₂ (RingHom.id O) ⟨α, hα_mem⟩ F = 0 := by
    apply Subtype.ext
    change algebraMap O K (Polynomial.eval₂ (RingHom.id O) ⟨α, hα_mem⟩ F) = 0
    rw [Polynomial.hom_eval₂, RingHom.comp_id]
    exact hα_eval
  have h1 := congrArg π hval
  rw [Polynomial.hom_eval₂, RingHom.comp_id, map_zero] at h1
  exact h1

/-- An elliptic curve over an algebraically closed field of characteristic `p` whose `j`-invariant
is transcendental over `ZMod p` is ordinary. -/
theorem isOrdinary_of_transcendental_j {k : Type*} [Field k] [IsAlgClosed k]
    {p : ℕ} [hp : Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (W : WeierstrassCurve k) [W.IsElliptic] (htr : Transcendental (ZMod p) W.j) :
    W.IsOrdinary p := by
  by_contra hnot
  have hss : W.IsSupersingular p := (WeierstrassCurve.not_isOrdinary).mp hnot
  have hss_map (n : ℕ) : (W.map (iterateFrobenius k p n)).IsSupersingular p := by
    rw [WeierstrassCurve.isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero]
      at hss ⊢
    rw [WeierstrassCurve.map_formalGroup, ← FormalGroup.map_invariantDifferential,
      PowerSeries.coeff_map, hss, map_zero]
  have hmem (n : ℕ) : W.j ^ (p ^ n) ∈
      {j : k | ∃ (E : WeierstrassCurve k) (_ : E.IsElliptic),
        E.IsSupersingular p ∧ E.j = j} := by
    refine ⟨W.map (iterateFrobenius k p n), inferInstance, hss_map n, ?_⟩
    rw [WeierstrassCurve.map_j, iterateFrobenius_def]
  have hfin := finite_supersingular_jInvariant k p
  have _ : Finite {j : k | ∃ (E : WeierstrassCurve k) (_ : E.IsElliptic),
      E.IsSupersingular p ∧ E.j = j} := hfin.to_subtype
  obtain ⟨m, n, hmn, heq_sub⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (⟨W.j ^ (p ^ n), hmem n⟩ :
      {j : k | ∃ (E : WeierstrassCurve k) (_ : E.IsElliptic), E.IsSupersingular p ∧ E.j = j}))
  have heq : W.j ^ (p ^ m) = W.j ^ (p ^ n) := congrArg Subtype.val heq_sub
  clear heq_sub
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
  apply htr
  refine ⟨X ^ (p ^ n) - X ^ (p ^ m), ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun P : (ZMod p)[X] ↦ P.coeff (p ^ n)) h0
    have hne : p ^ m ≠ p ^ n := (Nat.pow_lt_pow_right hp.out.one_lt hlt).ne
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  · simp [map_sub, map_pow, Polynomial.aeval_X, heq]

/-- In `(AwayLevel L)[X]` with `Nat.Coprime L p` (`p` prime), `Ideal.span {(p : R[X])}` is prime
and does not contain `X`. -/
private lemma isPrime_span_prime_awayLevel_poly {L p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime L p) :
    (Ideal.span {(p : (AwayLevel L)[X])}).IsPrime ∧
      (X : (AwayLevel L)[X]) ∉ Ideal.span {(p : (AwayLevel L)[X])} := by
  have : Fact p.Prime := ⟨hp⟩
  let R := AwayLevel L
  have hLu : IsUnit (Int.castRingHom (ZMod p) (L : ℤ)) := by
    change IsUnit ((L : ℤ) : ZMod p)
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hcop
  let toZMod : R →+* ZMod p :=
    IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom (ZMod p)) hLu
  let φ : R[X] →+* (ZMod p)[X] := Polynomial.mapRingHom toZMod
  have hker : RingHom.ker φ = Ideal.span {(p : R[X])} := by
    ext P
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hP
      have hcoeff : ∀ n, (p : R) ∣ P.coeff n := fun n ↦ by
        have hc : toZMod (P.coeff n) = 0 := by
          have := congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff n) hP
          simpa [φ] using this
        obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hmk⟩ :=
          IsLocalization.mk'_surjective (Submonoid.powers (L : ℤ)) (P.coeff n)
        rw [← hmk] at hc ⊢
        let lk : Submonoid.powers (L : ℤ) := ⟨(L : ℤ) ^ k, k, rfl⟩
        have ha : (p : ℤ) ∣ a := by
          have h1 := congrArg (· * toZMod (algebraMap ℤ R lk.1)) hc
          rw [zero_mul, ← map_mul,
            IsLocalization.mk'_spec (M := Submonoid.powers (L : ℤ)) R a lk] at h1
          have h2 : toZMod (algebraMap ℤ R a) = (a : ZMod p) :=
            IsLocalization.Away.lift_eq (L : ℤ) hLu a
          rw [h2, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
          exact h1
        rcases ha with ⟨b, rfl⟩
        refine ⟨IsLocalization.mk' R b lk, ?_⟩
        have hLk_u : IsUnit (algebraMap ℤ R lk.1) := IsLocalization.map_units R lk
        apply hLk_u.mul_right_cancel
        rw [mul_assoc,
          IsLocalization.mk'_spec (M := Submonoid.powers (L : ℤ)) R b lk,
          IsLocalization.mk'_spec (M := Submonoid.powers (L : ℤ)) R ((p : ℤ) * b) lk,
          map_mul, eq_intCast, Int.cast_natCast]
      choose q hq using hcoeff
      let Q : R[X] := ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (q i) * X ^ i
      refine ⟨Q, ?_⟩
      ext i
      rw [show (p : R[X]) = Polynomial.C (p : R) by simp, Polynomial.coeff_C_mul,
        coeff_finset_sum_C_mul_X_pow]
      by_cases hi : i < P.natDegree + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; exact hq i
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), mul_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rintro ⟨Q, rfl⟩
      rw [map_mul, show φ (p : R[X]) = 0 by simp [φ], zero_mul]
  constructor
  · rw [← hker]; exact RingHom.ker_isPrime φ
  · rw [← hker, RingHom.mem_ker]; simp [φ]

/-- **Going-Down contraction for minimal primes of `(p)`**: if `S` is a domain integral and
faithful over `(AwayLevel L)[X]` (`Nat.Coprime L p`), then every minimal prime `𝔓` of `(p)` in
`S` contracts to `(p)` in `(AwayLevel L)[X]`. -/
private lemma minimalPrime_under_awayLevel_poly {L p : ℕ} [NeZero L] (hp : p.Prime)
    (hcop : Nat.Coprime L p) {S : Type*} [CommRing S] [IsDomain S]
    [Algebra (AwayLevel L)[X] S] [FaithfulSMul (AwayLevel L)[X] S]
    [Algebra.IsIntegral (AwayLevel L)[X] S]
    (𝔓 : Ideal S) (h𝔓 : 𝔓 ∈ (Ideal.span {(p : S)}).minimalPrimes) :
    𝔓.under (AwayLevel L)[X] = Ideal.span {(p : (AwayLevel L)[X])} := by
  let R := AwayLevel L
  have _ : IsDomain R := isDomain_awayLevel L
  have _ : IsPrincipalIdealRing R :=
    isPrincipalIdealRing_of_isLocalization (Submonoid.powers (L : ℤ))
  have _ : UniqueFactorizationMonoid R[X] := inferInstance
  have _ : IsIntegrallyClosed R[X] := inferInstance
  have _ : Algebra.HasGoingDown R[X] S := inferInstance
  have _ : 𝔓.IsPrime := h𝔓.1.1
  have _ : (Ideal.span {(p : R[X])}).IsPrime := (isPrime_span_prime_awayLevel_poly hp hcop).1
  have hle : Ideal.span {(p : R[X])} ≤ 𝔓.under R[X] := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact h𝔓.1.2 (Ideal.subset_span (Set.mem_singleton _))
  by_contra hne
  have hlt : Ideal.span {(p : R[X])} < 𝔓.under R[X] := lt_of_le_of_ne hle (Ne.symm hne)
  have _ : 𝔓.LiesOver (𝔓.under R[X]) := ⟨rfl⟩
  obtain ⟨𝔔, h𝔔lt, h𝔔p, h𝔔over⟩ :=
    Ideal.exists_ideal_lt_liesOver_of_lt (R := R[X]) (S := S) 𝔓 hlt
  have hp𝔔 : Ideal.span {(p : S)} ≤ 𝔔 := by
    rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (p : R[X]) ∈ 𝔔.under R[X] := by
      rw [← h𝔔over.over]; exact Ideal.subset_span (Set.mem_singleton _)
    simpa [Ideal.mem_comap] using h1
  exact not_le_of_gt h𝔔lt (h𝔓.2 ⟨h𝔔p, hp𝔔⟩ h𝔔lt.le)

/-- Every minimal prime `𝔓` of `(p)` in `WFin L p h4` contracts to `(p)` in `(AwayLevel L)[j]`,
so the image of `wFinJ L p h4` under any homomorphism with kernel `𝔓` is transcendental over
`ZMod p`. -/
theorem wFin_minimalPrime_j_transcendental (L p : ℕ) [NeZero L] (h4 : 4 ≤ L) [hp : Fact p.Prime]
    (hcop : Nat.Coprime L p) (𝔓 : Ideal (WFin L p h4))
    (h𝔓 : 𝔓 ∈ (Ideal.span {(p : WFin L p h4)}).minimalPrimes)
    {k : Type*} [Field k] [Algebra (ZMod p) k]
    (φ : WFin L p h4 →+* k) (hker : RingHom.ker φ = 𝔓) :
    Transcendental (ZMod p) (φ (wFinJ L p h4)) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let R := AwayLevel L
  let fPoly : R[X] →+* WFin L p h4 :=
    (algebraMap (Y1CoordRing R L) (WFin L p h4)).comp (y1JAlgHom R L).toRingHom
  let _ : Algebra R[X] (WFin L p h4) := fPoly.toAlgebra
  have hfPoly_inj : Function.Injective fPoly := by
    intro P Q hPQ
    have hfield := congrArg (wFinToField L p h4) hPQ
    dsimp only [fPoly] at hfield
    rw [RingHom.comp_apply, RingHom.comp_apply, wFinToField_algebraMap, wFinToField_algebraMap,
      y1CoordAwayToSplitField_apply, y1CoordAwayToSplitField_apply] at hfield
    have hK₀ := (algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L p h4)).injective hfield
    have h1 : ∀ M : R[X], y1CoordAwayToFunctionField L h4 ((y1JAlgHom R L).toRingHom M) =
        Polynomial.aeval
          (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (y1JInvariant ℚ L))
          (M.map (localizationAwayIntToRat L)) := fun M ↦ by
      have h2 : (y1CoordAwayToFunctionField L h4).comp (y1JAlgHom R L).toRingHom =
          (Polynomial.aeval
            (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (y1JInvariant ℚ L))).toRingHom.comp
            (Polynomial.mapRingHom (localizationAwayIntToRat L)) := by
        apply Polynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.aeval_C]
          have hC : y1JAlgHom R L (Polynomial.C r) = algebraMap R (Y1CoordRing R L) r :=
            (y1JAlgHom R L).commutes r
          rw [hC, y1CoordAwayToFunctionField_apply, y1CoordRingMap_algebraMap,
            ← IsScalarTower.algebraMap_apply ℚ (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.aeval_X, y1JAlgHom_X,
            y1CoordAwayToFunctionField_apply]
          rw [y1CoordRingMap_y1JInvariant]
      exact RingHom.congr_fun h2 M
    rw [h1 P, h1 Q] at hK₀
    have hrat : P.map (localizationAwayIntToRat L) = Q.map (localizationAwayIntToRat L) := by
      by_contra hne
      apply transcendental_y1JInvariant_rat L h4
      refine ⟨P.map (localizationAwayIntToRat L) - Q.map (localizationAwayIntToRat L),
        sub_ne_zero.mpr hne, ?_⟩
      apply IsFractionRing.injective (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hcomp : ((algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)).comp
            (algebraMap ℚ (Y1CoordRing ℚ L))) = algebraMap ℚ (Y1FunctionField ℚ L) :=
        (IsScalarTower.algebraMap_eq ℚ (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)).symm
      rw [hcomp, ← Polynomial.aeval_def, map_sub, hK₀, sub_self]
    exact Polynomial.map_injective (localizationAwayIntToRat L)
      (localizationAwayIntToRat_injective L) hrat
  have _ : FaithfulSMul R[X] (WFin L p h4) :=
    (faithfulSMul_iff_algebraMap_injective R[X] (WFin L p h4)).mpr hfPoly_inj
  have _ : Algebra.IsIntegral R[X] (WFin L p h4) := by
    let _ : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L).toRingHom.toAlgebra
    have _ : IsScalarTower R[X] (Y1CoordRing R L) (WFin L p h4) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : Module.Finite R[X] (Y1CoordRing R L) :=
      RingHom.finite_algebraMap.mp (ringHomFinite_y1JAlgHom_away L h4)
    have _ : Module.Finite (Y1CoordRing R L) (WFin L p h4) := moduleFinite_wFin L p h4 hp.out
    have _ : Module.Finite R[X] (WFin L p h4) := Module.Finite.trans (Y1CoordRing R L) _
    exact Algebra.IsIntegral.of_finite R[X] (WFin L p h4)
  have hunder := minimalPrime_under_awayLevel_poly hp.out hcop 𝔓 h𝔓
  rintro ⟨Q, hQ0, hQeval⟩
  let P : R[X] := ∑ i ∈ Finset.range (Q.natDegree + 1),
    Polynomial.C ((Q.coeff i).val : R) * X ^ i
  have hP_eval : φ (fPoly P) = 0 := by
    have hX : φ (fPoly X) = φ (wFinJ L p h4) := by
      simp only [fPoly, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, y1JAlgHom_X]
      rw [wFinJ_eq]
    have hP_map : φ (fPoly P) = Polynomial.aeval (φ (wFinJ L p h4)) Q := by
      simp only [P, map_sum, map_mul, map_pow, hX]
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_congr rfl]
      intro i _
      have hC : φ (fPoly (Polynomial.C ((Q.coeff i).val : R))) =
          algebraMap (ZMod p) k (Q.coeff i) := by
        have h1 : fPoly (Polynomial.C ((Q.coeff i).val : R)) =
            (((Q.coeff i).val : ℕ) : WFin L p h4) := by
          simp only [fPoly, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          have hC0 : y1JAlgHom R L (Polynomial.C ((Q.coeff i).val : R)) =
              algebraMap R (Y1CoordRing R L) ((Q.coeff i).val : R) := (y1JAlgHom R L).commutes _
          rw [hC0, map_natCast, map_natCast]
        rw [h1, map_natCast, ← map_natCast (algebraMap (ZMod p) k), ZMod.natCast_zmod_val]
      rw [hC, Algebra.smul_def]
    rw [hP_map, hQeval]
  have hP_mem : P ∈ Ideal.span {(p : R[X])} := by
    rw [← hunder, Ideal.mem_comap]
    change fPoly P ∈ 𝔓
    rw [← hker, RingHom.mem_ker]
    exact hP_eval
  obtain ⟨S, hPS⟩ := Ideal.mem_span_singleton.mp hP_mem
  have hQ_zero : Q = 0 := by
    ext i
    have hPi := congrArg (fun M : R[X] ↦ M.coeff i) hPS
    rw [show (p : R[X]) = Polynomial.C (p : R) by simp, Polynomial.coeff_C_mul] at hPi
    by_cases hi : i < Q.natDegree + 1
    · have hcP : P.coeff i = ((Q.coeff i).val : R) := by
        rw [coeff_finset_sum_C_mul_X_pow]; simp [hi]
      rw [hcP] at hPi
      have hLu : IsUnit (Int.castRingHom (ZMod p) (L : ℤ)) := by
        change IsUnit ((L : ℤ) : ZMod p)
        rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]; exact hcop
      let toZMod : R →+* ZMod p :=
        IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom (ZMod p)) hLu
      have h1 := congrArg toZMod hPi
      rw [map_natCast, ZMod.natCast_zmod_val, map_mul, map_natCast, ZMod.natCast_self,
        zero_mul] at h1
      simpa using h1
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact hQ0 hQ_zero

/-- Every minimal prime `𝔓` of `(p)` in `WInf L p h4` does not contain `wInfT L p h4`. -/
theorem wInfT_notMem_minimalPrime (L p : ℕ) [NeZero L] (h4 : 4 ≤ L) [hp : Fact p.Prime]
    (hcop : Nat.Coprime L p) (𝔓 : Ideal (WInf L p h4))
    (h𝔓 : 𝔓 ∈ (Ideal.span {(p : WInf L p h4)}).minimalPrimes) :
    wInfT L p h4 ∉ 𝔓 := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let R := AwayLevel L
  let fPoly : R[X] →+* WInf L p h4 :=
    (algebraMap (Y1Inf L h4) (WInf L p h4)).comp (algebraMap R[X] (Y1Inf L h4))
  let _ : Algebra R[X] (WInf L p h4) := fPoly.toAlgebra
  have hcomm : ∀ M : R[X], y1InfToFunctionField L h4 (algebraMap R[X] (Y1Inf L h4) M) =
      y1InvJPolyHom L h4 M := fun M ↦ by
    rw [y1InfToFunctionField_apply]
    let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    exact (congrArg Subtype.val ((y1InfAlgEquivPoly L h4).commutes M))
  have hfPoly_inj : Function.Injective fPoly := by
    intro P Q hPQ
    have hfield := congrArg (wInfToField L p h4) hPQ
    dsimp only [fPoly] at hfield
    rw [RingHom.comp_apply, RingHom.comp_apply, wInfToField_algebraMap, wInfToField_algebraMap,
      y1InfToSplitField_apply, y1InfToSplitField_apply] at hfield
    have hK₀ := (algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L p h4)).injective hfield
    rw [hcomm P, hcomm Q] at hK₀
    -- `y1InvJPolyHom L h4` sends `P` to `(P.map rat).eval (j⁻¹)`, injective since `j` is trans.
    set jF : Y1FunctionField ℚ L :=
      algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (y1JInvariant ℚ L)
    have hinv_eval (M : R[X]) : y1InvJPolyHom L h4 M =
        Polynomial.aeval jF⁻¹ (M.map (localizationAwayIntToRat L)) := by
      have h2 : y1InvJPolyHom L h4 =
          (Polynomial.aeval jF⁻¹).toRingHom.comp
            (Polynomial.mapRingHom (localizationAwayIntToRat L)) := by
        apply Polynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.aeval_C]
          exact y1InvJPolyHom_C L h4 r
        · simp [y1InvJPolyHom_X, jF]
      exact RingHom.congr_fun h2 M
    rw [hinv_eval P, hinv_eval Q] at hK₀
    have hrat : P.map (localizationAwayIntToRat L) = Q.map (localizationAwayIntToRat L) := by
      by_contra hne
      have halg_inv : IsAlgebraic ℚ jF⁻¹ :=
        ⟨P.map (localizationAwayIntToRat L) - Q.map (localizationAwayIntToRat L),
          sub_ne_zero.mpr hne, by rw [map_sub, hK₀, sub_self]⟩
      have halg_j : IsAlgebraic ℚ jF := by simpa [inv_inv] using halg_inv.inv
      obtain ⟨M, hM0, hMeval⟩ := halg_j
      apply transcendental_y1JInvariant_rat L h4
      refine ⟨M, hM0, ?_⟩
      apply IsFractionRing.injective (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hcomp : ((algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)).comp
            (algebraMap ℚ (Y1CoordRing ℚ L))) = algebraMap ℚ (Y1FunctionField ℚ L) :=
        (IsScalarTower.algebraMap_eq ℚ (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)).symm
      rw [hcomp, ← Polynomial.aeval_def]
      exact hMeval
    exact Polynomial.map_injective (localizationAwayIntToRat L)
      (localizationAwayIntToRat_injective L) hrat
  have _ : FaithfulSMul R[X] (WInf L p h4) :=
    (faithfulSMul_iff_algebraMap_injective R[X] (WInf L p h4)).mpr hfPoly_inj
  have _ : Algebra.IsIntegral R[X] (WInf L p h4) := by
    have _ : IsScalarTower R[X] (Y1Inf L h4) (WInf L p h4) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : Module.Finite (Y1Inf L h4) (WInf L p h4) := moduleFinite_wInf L p h4 hp.out
    have _ : Module.Finite R[X] (WInf L p h4) := Module.Finite.trans (Y1Inf L h4) _
    exact Algebra.IsIntegral.of_finite R[X] (WInf L p h4)
  have hunder := minimalPrime_under_awayLevel_poly hp.out hcop 𝔓 h𝔓
  intro hmem
  have hX : (X : R[X]) ∈ Ideal.span {(p : R[X])} := by
    rw [← hunder, Ideal.mem_comap]
    change fPoly X ∈ 𝔓
    have hfx : fPoly X = wInfT L p h4 := by
      dsimp only [fPoly]
      rw [RingHom.comp_apply, wInfT_eq]
      congr 1
      apply injective_y1InfToFunctionField L h4
      rw [hcomm X, y1InfToFunctionField_y1InfT, y1InvJPolyHom_X, y1CoordAwayToFunctionField_apply,
        y1CoordRingMap_y1JInvariant]
    rwa [hfx]
  exact (isPrime_span_prime_awayLevel_poly hp.out hcop).2 hX

end ValuationAndGoingDown

/-! ### Section 2: Integral Tate Normal Form and Canonical `j`-Invariant Reduction -/

section CanonicalReduction

/-- **Integral reduction of `tateNormalFormCoeffs`**: for a good-reduction elliptic curve `W_O`
over `O = v.valuationSubring` and any point `Q ∈ W_K(K)` whose reduction `Q_k` satisfies
`2 • Q_k ≠ 0`, `tateNormalFormCoeffs (W_K, Q)` lifts to `(aO, bO) ∈ O × O` reducing modulo `π` to
`tateNormalFormCoeffs (W_k, Q_k)`. -/
theorem tateNormalFormCoeffs_integral_reduction {K Γ₀ : Type*} [Field K] [DecidableEq K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (Q : (W_O.baseChange K).toAffine.Point)
    (h2Qk : 2 • integralReductionHom v W_O Q ≠ 0) :
    let O := v.valuationSubring
    let π := residue O
    let W := (W_O.baseChange K).toAffine
    let W_k := (WeierstrassCurve.integralModel O W).map π
    ∃ aO bO : O,
      ((aO : K), (bO : K)) =
        (⟨W, Q⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs ∧
      (π aO, π bO) =
        (⟨W_k, integralReductionHom v W_O Q⟩ :
          PointedWeierstrassCurve (ResidueField O)).tateNormalFormCoeffs := by
  intro O π W W_k
  let ι : O →+* K := algebraMap O K
  have hmod : integralModel O W = W_O := integralModel_baseChange_self (R := O) W_O
  have _ : WeierstrassCurve.IsIntegral O W := ⟨W_O, rfl⟩
  have _ : (integralModel O W).IsElliptic := hmod.symm ▸ ‹W_O.IsElliptic›
  have hQk_ne : integralReductionHom v W_O Q ≠ 0 := fun h0 ↦ h2Qk (by rw [h0, smul_zero])
  have hnot_zero : ¬(Q = 0 ∨ 1 < v Q.xCoord) :=
    (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff v (W := W) Q).not.mp hQk_ne
  push Not at hnot_zero
  obtain ⟨x, y, hns, hQ_eq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hnot_zero.1
  have hx_le : v x ≤ 1 := by
    have := hnot_zero.2; rwa [hQ_eq, WeierstrassCurve.Affine.Point.xCoord_some] at this
  have hy_le : v y ≤ 1 :=
    WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hns.left hx_le
  let xO : O := ⟨x, (v.mem_valuationSubring_iff x).mpr hx_le⟩
  let yO : O := ⟨y, (v.mem_valuationSubring_iff y).mpr hy_le⟩
  have hns_k : W_k.toAffine.Nonsingular (π xO) (π yO) := by
    have hmem : Q ∈ W.nonsingularReduction v := by simp
    rw [hQ_eq] at hmem
    exact (WeierstrassCurve.Affine.some_mem_nonsingularReduction_iff v hns hx_le).mp hmem
  have hQk_some : integralReductionHom v W_O Q = .some (π xO) (π yO) hns_k := by
    change WeierstrassCurve.Affine.Point.reductionHom v (W := W) Q = _
    rw [hQ_eq]
    exact WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v hns hx_le hns_k
  have hψ₂_k : W_k.ψ₂.evalEval (π xO) (π yO) ≠ 0 :=
    (WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero _ hns_k).not.mpr (hQk_some ▸ h2Qk)
  let ψ₂O : O := W_O.ψ₂.evalEval xO yO
  let Ψ₃O : O := W_O.Ψ₃.eval xO
  have hWk_eq : W_O.map π = W_k := by simp only [W_k, hmod]
  have hWK_eq : W_O.map ι = W := rfl
  have hψ₂O_π : π ψ₂O = W_k.ψ₂.evalEval (π xO) (π yO) := by
    rw [← hWk_eq, WeierstrassCurve.map_ψ₂, Polynomial.map_mapRingHom_evalEval]
  have hΨ₃O_π : π Ψ₃O = W_k.Ψ₃.eval (π xO) := by
    rw [← hWk_eq, WeierstrassCurve.map_Ψ₃, Polynomial.eval_map_apply]
  have hψ₂O_unit : IsUnit ψ₂O := notMem_maximalIdeal.mp fun hm ↦
    hψ₂_k (hψ₂O_π.symm.trans ((residue_eq_zero_iff _).mpr hm))
  have hψ₂O_inv_π : π ((hψ₂O_unit.unit⁻¹ : Oˣ) : O) = (π ψ₂O)⁻¹ := by
    apply mul_left_cancel₀ (hψ₂O_π.symm ▸ hψ₂_k)
    rw [← map_mul, hψ₂O_unit.mul_val_inv, map_one, mul_inv_cancel₀ (hψ₂O_π.symm ▸ hψ₂_k)]
  have hψ₂O_inv_K : ι ((hψ₂O_unit.unit⁻¹ : Oˣ) : O) = (ι ψ₂O)⁻¹ := by
    have h0 : ι ψ₂O ≠ 0 := (hψ₂O_unit.map ι).ne_zero
    apply mul_left_cancel₀ h0
    rw [← map_mul, hψ₂O_unit.mul_val_inv, map_one, mul_inv_cancel₀ h0]
  let invψ₂ : O := (hψ₂O_unit.unit⁻¹ : Oˣ)
  let aO : O := Ψ₃O * invψ₂ ^ 3 *
    (W_O.a₁ + 2 * ((W_O.a₄ + 2 * xO * W_O.a₂ - yO * W_O.a₁ + 3 * xO ^ 2) * invψ₂))
  let bO : O := Ψ₃O ^ 3 * invψ₂ ^ 8
  have hψ₂O_K : ι ψ₂O = W.ψ₂.evalEval (xO : K) (yO : K) := by
    rw [← hWK_eq, WeierstrassCurve.map_ψ₂]
    change ι (W_O.ψ₂.evalEval xO yO) =
      (W_O.ψ₂.map (Polynomial.mapRingHom ι)).evalEval (ι xO) (ι yO)
    rw [Polynomial.map_mapRingHom_evalEval]
  have hΨ₃O_K : ι Ψ₃O = W.Ψ₃.eval (xO : K) := by
    rw [← hWK_eq, WeierstrassCurve.map_Ψ₃]; exact (Polynomial.eval_map_apply ι xO).symm
  refine ⟨aO, bO, ?_, ?_⟩
  · rw [hQ_eq, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    ext
    · change ι aO = _
      simp only [aO, invψ₂, map_mul, map_add, map_sub, map_pow, map_ofNat,
        hψ₂O_inv_K, hψ₂O_K, hΨ₃O_K]
      rfl
    · change ι bO = _
      simp only [bO, invψ₂, map_mul, map_pow, hψ₂O_inv_K, hψ₂O_K, hΨ₃O_K]
      rfl
  · rw [hQk_some, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    have ha1 : π W_O.a₁ = W_k.a₁ := by rw [← hWk_eq, WeierstrassCurve.map_a₁]
    have ha2 : π W_O.a₂ = W_k.a₂ := by rw [← hWk_eq, WeierstrassCurve.map_a₂]
    have ha4 : π W_O.a₄ = W_k.a₄ := by rw [← hWk_eq, WeierstrassCurve.map_a₄]
    ext
    · simp only [aO, invψ₂, map_mul, map_add, map_sub, map_pow, map_ofNat,
        hψ₂O_inv_π, hψ₂O_π, hΨ₃O_π, ha1, ha2, ha4]
    · simp only [bO, invψ₂, map_mul, map_pow, hψ₂O_inv_π, hψ₂O_π, hΨ₃O_π]


/-- **Canonical Vélu quotient `j`-invariant reduction**: for a good-reduction curve `W_O` over
`O = v.valuationSubring` (`CharZero K`, `IsAlgClosed K`, `ιC : K →+* ℂ`) whose reduced `j`-invariant
`W_k.j` is transcendental over `ZMod p`, the `j`-invariant of the Vélu quotient by the canonical
subgroup `C₀ = ker(red|_{W[p]})` lies in `O` and reduces to `W_k.j ^ p` modulo `π`. -/
theorem canonical_velu_j_reduction {K Γ₀ : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (ιC : K →+* ℂ) [DecidableEq (ResidueField v.valuationSubring)]
    {p : ℕ} [hp : Fact p.Prime] [CharP (ResidueField v.valuationSubring) p]
    [Algebra (ZMod p) (ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (htr : Transcendental (ZMod p) (W_O.map (residue v.valuationSubring)).j) :
    let O := v.valuationSubring
    let π := residue O
    let W := (W_O.baseChange K).toAffine
    let C₀ : AddSubgroup (W⁄K).toAffine.Point :=
      (AddSubgroup.torsionBy W.Point (p : ℤ) ⊓
        (integralReductionHom v W_O).ker).map
          (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom
    ∃ (hfin : Finite C₀) (j₀O : O),
      (j₀O : K) = (@WeierstrassCurve.Affine.veluCurve K _ _ W _ C₀ hfin).j ∧
      π j₀O = (W_O.map π).j ^ p := by
  classical
  intro O π W C₀
  have _ : IsAlgClosed (ResidueField O) := isAlgClosed_residueField_valuationSubring v
  have hord : (W_O.map π).IsOrdinary p := isOrdinary_of_transcendental_j (W_O.map π) htr
  have hmod : integralModel O W = W_O := integralModel_baseChange_self (R := O) W_O
  have _ : WeierstrassCurve.IsIntegral O W := ⟨W_O, rfl⟩
  have _ : (integralModel O W).IsElliptic := hmod.symm ▸ ‹W_O.IsElliptic›
  let eSelf := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W
  obtain ⟨_, hcardC₀_aff, hnoncan, hcard_all⟩ :=
    canonical_and_noncanonical_ell_subgroups v (ℓ := p) W_O hord
  let T := AddSubgroup.torsionBy W.Point (p : ℤ)
  let C₀_aff : AddSubgroup W.Point := T ⊓ (integralReductionHom v W_O).ker
  let α := {C : AddSubgroup W.Point // C ≤ T ∧ Nat.card C = p}
  have _ : Finite α := Nat.finite_of_card_ne_zero (by rw [hcard_all]; omega)
  let _ : Fintype α := Fintype.ofFinite α
  have hcard_α : Fintype.card α = p + 1 := by rw [← Nat.card_eq_fintype_card]; exact hcard_all
  let H : α → AddSubgroup (W⁄K).toAffine.Point := fun a ↦ a.1.map eSelf.toAddMonoidHom
  have hH_equiv (a : α) : a.1 ≃ H a :=
    { toFun := fun x ↦ ⟨eSelf x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨eSelf.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        rw [← hxy, AddEquiv.coe_toAddMonoidHom, eSelf.symm_apply_apply]; exact hx⟩
      left_inv := fun x ↦ Subtype.ext (eSelf.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eSelf.apply_symm_apply y.1) }
  have hH_card (a : α) : Nat.card (H a) = p :=
    (Nat.card_congr (hH_equiv a)).symm.trans a.2.2
  have hH_fin (a : α) : Finite (H a) :=
    Nat.finite_of_card_ne_zero (by rw [hH_card a]; exact hp.out.ne_zero)
  have hH_inj : Function.Injective H := fun a b hab ↦ Subtype.ext <| by
    ext x
    have := congrArg (fun G : AddSubgroup _ ↦ eSelf x ∈ G) hab
    simpa [H, AddSubgroup.mem_map, eSelf.injective.eq_iff] using this
  have hprodK := prod_X_sub_veluCurve_j_eq_modularPolynomial ιC hp.out (W_O.baseChange K) H
    hH_inj hH_card hcard_α
  have hφ_monic : ((modularPolynomial p hp.out).map
      (Polynomial.aeval (R := ℤ) W_O.j).toRingHom).Monic :=
    (monic_modularPolynomial hp.out).map _
  have hφ_mapK : ((modularPolynomial p hp.out).map
        (Polynomial.aeval (R := ℤ) W_O.j).toRingHom).map (algebraMap O K) =
      (modularPolynomial p hp.out).map
        (Polynomial.aeval (R := ℤ) (W_O.baseChange K).j).toRingHom := by
    rw [Polynomial.map_map]
    congr 1; apply Polynomial.ringHom_ext
    · intro n; simp
    · simp [WeierstrassCurve.map_j, WeierstrassCurve.baseChange]
  have hj_mem (a : α) : (WeierstrassCurve.Affine.veluCurve W (H a)).j ∈ O := by
    have hroot : Polynomial.eval (WeierstrassCurve.Affine.veluCurve W (H a)).j
        ((modularPolynomial p hp.out).map
          (Polynomial.aeval (R := ℤ) (W_O.baseChange K).j).toRingHom) = 0 := by
      rw [← hprodK, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [W])
    have hint : IsIntegral O (WeierstrassCurve.Affine.veluCurve W (H a)).j :=
      ⟨(modularPolynomial p hp.out).map (Polynomial.aeval (R := ℤ) W_O.j).toRingHom, hφ_monic,
        by rw [← Polynomial.eval_map, hφ_mapK]; exact hroot⟩
    obtain ⟨β, hβ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact hβ ▸ β.2
  let jO : α → O := fun a ↦ ⟨(WeierstrassCurve.Affine.veluCurve W (H a)).j, hj_mem a⟩
  have hprodO : ∏ a : α, (X - C (jO a)) =
      (modularPolynomial p hp.out).map (Polynomial.aeval (R := ℤ) W_O.j).toRingHom := by
    apply Polynomial.map_injective (algebraMap O K) Subtype.val_injective
    rw [Polynomial.map_prod, hφ_mapK, ← hprodK]
    exact Finset.prod_congr rfl fun a _ ↦ by simp [jO, W]
  have hprod_k : ∏ a : α, (X - C (π (jO a))) =
      (X - C ((W_O.map π).j ^ p)) * (X ^ p - C (W_O.map π).j) := by
    have h1 := congrArg (Polynomial.map π) hprodO
    rw [Polynomial.map_prod, Polynomial.map_map] at h1
    have hLHS : ∏ a : α, (X - C (jO a)).map π = ∏ a : α, (X - C (π (jO a))) :=
      Finset.prod_congr rfl fun _ _ ↦ by simp
    rw [hLHS] at h1
    have hcomp : π.comp (Polynomial.aeval (R := ℤ) W_O.j).toRingHom =
        (Polynomial.aeval (R := ZMod p) (W_O.map π).j).toRingHom.comp
          (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
      apply Polynomial.ringHom_ext
      · intro n; simp
      · simp [WeierstrassCurve.map_j]
    rw [hcomp, ← Polynomial.map_map, modularPolynomial_mod_prime hp.out] at h1
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_C] at h1
    have hX1 : (Polynomial.aeval (R := ZMod p) (W_O.map π).j).toRingHom (X : (ZMod p)[X]) =
        (W_O.map π).j := by simp
    have hXp : (Polynomial.aeval (R := ZMod p) (W_O.map π).j).toRingHom (X ^ p : (ZMod p)[X]) =
        (W_O.map π).j ^ p := by simp
    rw [hX1, hXp] at h1
    exact h1
  let a₀ : α := ⟨C₀_aff, inf_le_left, hcardC₀_aff⟩
  have hnoncan_j (a : α) (ha : a ≠ a₀) : π (jO a) ^ p = (W_O.map π).j := by
    let W_k_aff := ((integralModel O W).map π).toAffine
    let C_k := AddSubgroup.torsionBy (W_k_aff⁄(ResidueField O)).toAffine.Point (p : ℤ)
    let eK := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k_aff
    have hcomap_Ck : C_k.comap eK.toAddMonoidHom = AddSubgroup.torsionBy W_k_aff.Point (p : ℤ) := by
      ext Q
      simp only [C_k, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom,
        AddSubgroup.torsionBy.nsmul_iff]
      rw [← map_nsmul, map_eq_zero_iff eK eK.injective]
    have hbij : Set.BijOn (integralReductionHom v W_O)
        ((H a).comap eSelf.toAddMonoidHom : Set W.Point)
        (AddSubgroup.torsionBy W_k_aff.Point (p : ℤ) : Set W_k_aff.Point) := by
      have hcomap : (H a).comap eSelf.toAddMonoidHom = a.1 := by
        ext x; simp [H, AddSubgroup.mem_map, eSelf.injective.eq_iff]
      rw [hcomap]
      exact hnoncan a.1 a.2.1 a.2.2 (fun h ↦ ha (Subtype.ext h))
    have hbij_k : Set.BijOn (integralReductionHom v W_O)
        ((H a).comap eSelf.toAddMonoidHom : Set W.Point)
        ((C_k.comap eK.toAddMonoidHom : AddSubgroup W_k_aff.Point) : Set W_k_aff.Point) := by
      rwa [hcomap_Ck]
    have hWk_ord : ((integralModel O W).map π).IsOrdinary p := by rwa [hmod]
    have hCk_card : Nat.card C_k = p := by
      have h1 := natCard_torsionBy_pow_of_isOrdinary ((integralModel O W).map π) hWk_ord
        (r := 1) one_ne_zero
      have hbijC : AddSubgroup.torsionBy W_k_aff.Point (p : ℤ) ≃ C_k :=
        { toFun := fun Q ↦ ⟨eK Q.1, (hcomap_Ck.symm ▸ Q.2 : Q.1 ∈ C_k.comap eK.toAddMonoidHom)⟩
          invFun := fun Q ↦ ⟨eK.symm Q.1, by
            rw [← hcomap_Ck]; change eK (eK.symm Q.1) ∈ C_k; rw [eK.apply_symm_apply]; exact Q.2⟩
          left_inv := fun Q ↦ Subtype.ext (eK.symm_apply_apply Q.1)
          right_inv := fun Q ↦ Subtype.ext (eK.apply_symm_apply Q.1) }
      rw [← Nat.card_congr hbijC]
      simpa [W_k_aff, pow_one] using h1
    have _ : Finite C_k := Nat.finite_of_card_ne_zero (by rw [hCk_card]; exact hp.out.ne_zero)
    obtain ⟨W'_O, hW'_ell, hW'_K, hW'_k⟩ := veluCurve_noncanonical_reduction v W_O (H a) C_k hbij_k
    have hjO_eq : jO a = W'_O.j := Subtype.ext <| by
      change (W.veluCurve (H a)).j = (algebraMap O K) W'_O.j
      rw [← WeierstrassCurve.map_j]
      exact j_congr hW'_K.symm
    -- Identify `veluCurve W_k C_k` with `W_inv = W_k.map Frob⁻¹` via Verschiebung.
    let eF := frobeniusEquiv (ResidueField O) p
    let W_inv : WeierstrassCurve (ResidueField O) := (W_O.map π).map eF.symm.toRingHom
    have hWinv_frob : W_inv.map (frobenius (ResidueField O) p) = W_O.map π := by
      rw [WeierstrassCurve.map_map]
      have hid : (frobenius (ResidueField O) p).comp eF.symm.toRingHom = RingHom.id _ := by
        ext x; exact eF.apply_symm_apply x
      rw [hid, WeierstrassCurve.map_id]
    have hW_k_eq : W_k_aff = (W_O.map π).toAffine := by simp only [W_k_aff, hmod]
    have hvc1_eq : (1 : VariableChange (ResidueField O)) • W_k_aff =
        (W_inv.map (frobenius (ResidueField O) p)).toAffine := by
      rw [one_smul, hW_k_eq, hWinv_frob]
    let vc1 := TauCeti.Isogeny.variableChangeIsogeny (1 : VariableChange (ResidueField O)) hvc1_eq
    let V_k := (TauCeti.Isogeny.verschiebungIsogeny p W_inv.toAffine).comp vc1
    have hVk_deg : V_k.degree = p := by
      rw [TauCeti.Isogeny.degree_comp, TauCeti.Isogeny.degree_variableChangeIsogeny, mul_one,
        TauCeti.Isogeny.degree_verschiebungIsogeny]
    have hord_inv : W_inv.IsOrdinary p := by
      rw [← hWinv_frob, ← WeierstrassCurve.not_isSupersingular] at hord
      by_contra hnot
      have hss := (WeierstrassCurve.not_isOrdinary).mp hnot
      rw [WeierstrassCurve.isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero]
        at hss
      exact hord (by
        rw [WeierstrassCurve.isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero,
          WeierstrassCurve.map_formalGroup, ← FormalGroup.map_invariantDifferential,
          PowerSeries.coeff_map, hss, map_zero])
    have hV_sep := (WeierstrassCurve.isOrdinary_iff_isSeparable_verschiebungIsogeny p W_inv
      hp.out).mp hord_inv
    have hV_ins : (TauCeti.Isogeny.verschiebungIsogeny p W_inv.toAffine).inseparableDegree = 1 :=
      (TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable _).mpr hV_sep
    have hvc_ins : vc1.inseparableDegree = 1 := by
      have hm := vc1.separableDegree_mul_inseparableDegree
      rw [TauCeti.Isogeny.degree_variableChangeIsogeny] at hm
      exact Nat.eq_one_of_mul_eq_one_left hm
    have hVk_sep : Algebra.IsSeparable V_k.fieldPullback.fieldRange W_k_aff.FunctionField := by
      rw [← TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable,
        TauCeti.Isogeny.inseparableDegree_comp, hV_ins, hvc_ins, one_mul]
    have hVk_card : Nat.card V_k.ker = V_k.degree := TauCeti.Isogeny.card_ker_eq_degree V_k
    have hvc1_pt : ∀ Q : W_k_aff.Point,
        (TauCeti.Isogeny.Hom.ofIsogeny vc1).pointMap Q =
          Equiv.cast (congrArg (fun E : WeierstrassCurve (ResidueField O) ↦ E.toAffine.Point)
            (hW_k_eq.trans hWinv_frob.symm)) Q := fun Q ↦ by
      rw [pointMap_variableChangeIsogeny (1 : VariableChange (ResidueField O)) hvc1_eq]
      have h1 : (WeierstrassCurve.Affine.Point.equivVariableChange W_k_aff 1).symm Q =
          cast (congrArg (fun E : WeierstrassCurve (ResidueField O) ↦ E.toAffine.Point)
            (one_smul _ W_k_aff).symm) Q := by
        apply (WeierstrassCurve.Affine.Point.equivVariableChange W_k_aff 1).injective
        rw [Equiv.apply_symm_apply, WeierstrassCurve.Affine.Point.equivVariableChange_one,
          cast_cast]; rfl
      rw [h1]; exact cast_cast _ _ Q
    have hker_le : V_k.ker ≤ C_k := fun Q hQ ↦ by
      have hQ0 : (TauCeti.Isogeny.Hom.ofIsogeny V_k).pointMap (eK.symm Q) = 0 := by
        rw [TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
        exact (TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero V_k _).mp
          (by change eK (eK.symm Q) ∈ V_k.ker; rw [eK.apply_symm_apply]; exact hQ)
      have hFV_pt : (TauCeti.Isogeny.Hom.ofIsogeny
          (TauCeti.Isogeny.relativeFrobeniusIsogeny p W_inv.toAffine)).pointMap
          ((TauCeti.Isogeny.Hom.ofIsogeny V_k).pointMap (eK.symm Q)) =
          p • (TauCeti.Isogeny.Hom.ofIsogeny vc1).pointMap (eK.symm Q) := by
        dsimp only [V_k]
        rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap]
        exact TauCeti.Isogeny.pointMap_relativeFrobeniusIsogeny_pointMap_verschiebungIsogeny
          p W_inv.toAffine _
      rw [hQ0, TauCeti.Isogeny.Hom.pointMap_zero, hvc1_pt] at hFV_pt
      have hp0 : p • eK.symm Q = 0 := by
        have hWk_inv : (integralModel O W).map π = W_inv.map (frobenius (ResidueField O) p) := by
          rw [hmod, hWinv_frob]
        have hce : ∀ {E₁ E₂ : WeierstrassCurve (ResidueField O)} (hE : E₁ = E₂)
            (R : E₁.toAffine.Point),
            Equiv.cast (congrArg (fun E : WeierstrassCurve (ResidueField O) ↦ E.toAffine.Point) hE)
              (p • R) =
            p • Equiv.cast (congrArg (fun E : WeierstrassCurve (ResidueField O) ↦
              E.toAffine.Point) hE) R := fun hE _ ↦ by subst hE; rfl
        have hc0 : ∀ {E₁ E₂ : WeierstrassCurve (ResidueField O)} (hE : E₁ = E₂),
            Equiv.cast (congrArg (fun E : WeierstrassCurve (ResidueField O) ↦ E.toAffine.Point) hE)
              (0 : E₁.toAffine.Point) = 0 := fun hE ↦ by subst hE; rfl
        apply (Equiv.cast (congrArg (fun E : WeierstrassCurve (ResidueField O) ↦ E.toAffine.Point)
          hWk_inv)).injective
        rw [hce hWk_inv, hc0 hWk_inv, ← hFV_pt]
      have hmem : eK.symm Q ∈ C_k.comap eK.toAddMonoidHom := by
        rw [hcomap_Ck, AddSubgroup.torsionBy.nsmul_iff]; exact hp0
      change eK (eK.symm Q) ∈ C_k at hmem
      rwa [eK.apply_symm_apply] at hmem
    have hker_eq : (WeierstrassCurve.Affine.veluIsogeny W_k_aff C_k).ker = V_k.ker := by
      rw [WeierstrassCurve.Affine.ker_veluIsogeny]
      have hsub_eq : V_k.ker = C_k := by
        have _ : Finite V_k.ker :=
          Nat.finite_of_card_ne_zero (by rw [hVk_card, hVk_deg]; exact hp.out.ne_zero)
        let _ := Fintype.ofFinite V_k.ker
        let _ := Fintype.ofFinite C_k
        have hincl : Function.Injective (AddSubgroup.inclusion hker_le) :=
          AddSubgroup.inclusion_injective hker_le
        have hbij_in : Function.Bijective (AddSubgroup.inclusion hker_le) :=
          (Fintype.bijective_iff_injective_and_card _).mpr
            ⟨hincl, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              hVk_card, hVk_deg, hCk_card]⟩
        ext Q
        refine ⟨fun hQ ↦ hker_le hQ, fun hQ ↦ ?_⟩
        obtain ⟨⟨R, hR⟩, hRQ⟩ := hbij_in.2 ⟨Q, hQ⟩
        have hRQ' : R = Q := congrArg Subtype.val hRQ
        exact hRQ' ▸ hR
      exact hsub_eq.symm
    obtain ⟨C_vc, ⟨hC_vc, _⟩, _⟩ :=
      TauCeti.Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
        (φ := WeierstrassCurve.Affine.veluIsogeny W_k_aff C_k) (ψ := V_k)
        (by rw [WeierstrassCurve.Affine.ker_veluIsogeny,
          WeierstrassCurve.Affine.degree_veluIsogeny])
        hVk_card hker_eq
    have hj_k : π (jO a) = W_inv.j := by
      rw [hjO_eq, ← WeierstrassCurve.map_j W'_O π]
      exact (j_congr hW'_k).trans ((WeierstrassCurve.variableChange_j _ C_vc).symm.trans
        (j_congr hC_vc))
    rw [hj_k, ← frobenius_def (R := ResidueField O) p, ← WeierstrassCurve.map_j]
    exact j_congr hWinv_frob
  have hprod_noncan : ∏ a ∈ Finset.univ.erase a₀, (X - C (π (jO a))) =
      X ^ p - C (W_O.map π).j := by
    let r : ResidueField O := (frobeniusEquiv (ResidueField O) p).symm (W_O.map π).j
    have hrp : r ^ p = (W_O.map π).j := (frobeniusEquiv (ResidueField O) p).apply_symm_apply _
    have hterm (a : α) (ha : a ∈ Finset.univ.erase a₀) : π (jO a) = r := by
      apply (frobeniusEquiv (ResidueField O) p).injective
      change π (jO a) ^ p = r ^ p
      rw [hnoncan_j a (Finset.ne_of_mem_erase ha), hrp]
    rw [Finset.prod_congr rfl fun a ha ↦ by rw [hterm a ha], Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, hcard_α, Nat.add_sub_cancel,
      sub_pow_char, ← Polynomial.C_pow, hrp]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀), hprod_noncan] at hprod_k
  have hne0 : (X ^ p - C (W_O.map π).j : (ResidueField O)[X]) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun P : (ResidueField O)[X] ↦ P.coeff p) h0
    simp [Polynomial.coeff_C, hp.out.ne_zero] at hcoeff
  have hlin := mul_right_cancel₀ hne0 hprod_k
  have hj0_eq : π (jO a₀) = (W_O.map π).j ^ p := by
    have h0 := congrArg (fun P : (ResidueField O)[X] ↦ P.coeff 0) hlin
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
      zero_sub, neg_inj] at h0
    exact h0
  exact ⟨hH_fin a₀, jO a₀, rfl, hj0_eq⟩

end CanonicalReduction

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
