module

public import PaperLib.NumberTheory.NumberField.NormValuation
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.ClassNumber

import PaperLib.NumberTheory.NumberField.RootDiscriminant
import TauCeti.NumberTheory.EffectiveBounds.ClassNumber.Basic
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Splitting

/-!
# CM Infinite Places, Root-Discriminant Class Bounds, and Conjugate Prime Pairing

This module establishes the foundational number-field estimates for CM extensions needed in
splitting CM tower constructions:

1. **CM infinite-place counts**: for any CM number field $K$ of degree $[K : \mathbb{Q}] = 2 f$,
   there are no real places (`nrRealPlaces K = 0`, `IsEmpty {w : InfinitePlace K // IsReal w}`),
   precisely $f$ complex places (`nrComplexPlaces K = f`,
   `Nat.card {w : InfinitePlace K // IsComplex w} = f`), and $f$ infinite places in total
   (`Fintype.card (InfinitePlace K) = f`).
2. **Root-discriminant class-number bound**: combining `NumberField.classNumber_le_bound` with
   `NumberField.rootDiscr_pow_finrank`, every number field $K$ satisfies
   $h_K \le (4\,\mathrm{rd}(K))^{[K:\mathbb{Q}]}$; whenever $[K : \mathbb{Q}] = 2 f$ and
   $\mathrm{rd}(K) \le \rho$, this yields $h_K \le (16\,\rho^2)^f$ (and in particular for any CM
   number field with $f = r_2(K)$).
3. **Fixed-point-free conjugate prime pairing**: the CM complex conjugation
   `IsCMField.ringOfIntegersComplexConj K` induces an involutive equivalence
   `IsCMField.conjHeightOneSpectrum K` on `HeightOneSpectrum (𝓞 K)` preserving the fiber
   `primesOverNat K ℓ` over every rational prime $\ell$. Whenever $\ell$ splits completely in $K$,
   the Galois stabilizer over the maximal real subfield $K^+$ is trivial, so complex conjugation
   acts without fixed points on the primes above $(\ell)$, partitioning `primesOverNat K ℓ` into
   $f$ disjoint conjugate pairs $\{p_j, \bar{p}_j\}$ via `Fin f ⊕ Fin f ≃ primesOverNat K ℓ`.

## Main declarations

- `NumberField.IsCMField.nrRealPlaces_eq_zero`, `NumberField.IsCMField.nrComplexPlaces_eq`,
  `NumberField.IsCMField.card_infinitePlace_eq`, `NumberField.IsCMField.isEmpty_isReal`,
  `NumberField.IsCMField.card_isComplex_eq`, `NumberField.IsCMField.nrComplexPlaces_pos`:
  exact infinite-place counts for a CM number field of degree $2f$.
- `NumberField.classNumber_le_four_mul_rootDiscr_pow`,
  `NumberField.classNumber_le_of_rootDiscr_le`,
  `NumberField.IsCMField.classNumber_le_of_rootDiscr_le`,
  `NumberField.IsCMField.classNumber_le_rpow`: effective class-number upper bounds in terms of
  the root discriminant.
- `NumberField.IsCMField.ringOfIntegersComplexConj_apply_apply`,
  `NumberField.IsCMField.ringOfIntegersComplexConj_symm`,
  `NumberField.IsCMField.conjHeightOneSpectrum`, `NumberField.IsCMField.conjHeightOneSpectrum_def`,
  `NumberField.IsCMField.conjHeightOneSpectrum_asIdeal`,
  `NumberField.IsCMField.mem_conjHeightOneSpectrum_asIdeal_iff`,
  `NumberField.IsCMField.conjHeightOneSpectrum_conjHeightOneSpectrum`,
  `NumberField.IsCMField.conjHeightOneSpectrum_symm`,
  `NumberField.IsCMField.conjHeightOneSpectrum_involutive`,
  `NumberField.IsCMField.conjHeightOneSpectrum_mem_primesOverNat_iff`: complex conjugation on
  `HeightOneSpectrum (𝓞 K)` and its `@[simp]`/`@[grind =]` involution and fiber-invariance API.
- `NumberField.primesOverNatEquivPrimesOver`,
  `NumberField.ncard_primesOver_span_nat_eq_card_primesOverNat`: canonical bridge between
  `primesOverNat K ℓ` and `(Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 K)`.
- `NumberField.IsCMField.map_ringOfIntegersComplexConj_ne_self_of_primesOver`,
  `NumberField.IsCMField.conjHeightOneSpectrum_ne_self`,
  `NumberField.IsCMField.exists_equiv_sum_primesOverNat`,
  `NumberField.IsCMField.exists_conj_pair_primesOverNat`: fixed-point-freeness of complex
  conjugation over a totally split rational prime and the explicit $f$-pair decomposition of
  `primesOverNat K ℓ`.
- `NumberField.IsCMField.exists_cm_splitting_witness_cyclotomicField_four`: concrete
  `[Nontrivial]` witness on $\mathbb{Q}(i)$ at $\ell = 5$.
-/

public section

open IsDedekindDomain Module NumberField.InfinitePlace

open scoped Pointwise

namespace NumberField

/-! ### CM infinite-place counts -/

namespace IsCMField

section InfinitePlaces

/-- Every CM number field has zero real infinite places. -/
theorem nrRealPlaces_eq_zero (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    nrRealPlaces K = 0 :=
  IsTotallyComplex.nrRealPlaces_eq_zero K

/-- Every CM number field of degree $[K : \mathbb{Q}] = 2 f$ has $f$ complex infinite places. -/
theorem nrComplexPlaces_eq {K : Type*} [Field K] [NumberField K] [IsCMField K] {f : ℕ}
    (hf : finrank ℚ K = 2 * f) : nrComplexPlaces K = f := by
  have h : 2 * nrComplexPlaces K = 2 * f := (IsTotallyComplex.finrank K).symm.trans hf
  omega

/-- Every CM number field of degree $[K : \mathbb{Q}] = 2 f$ has $f$ infinite places in total. -/
theorem card_infinitePlace_eq {K : Type*} [Field K] [NumberField K] [IsCMField K] {f : ℕ}
    (hf : finrank ℚ K = 2 * f) : Fintype.card (InfinitePlace K) = f := by
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_eq_zero K, nrComplexPlaces_eq hf,
    zero_add]

/-- The subtype of real infinite places of a CM number field is empty. -/
theorem isEmpty_isReal (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    IsEmpty {w : InfinitePlace K // IsReal w} :=
  ⟨fun ⟨w, hw⟩ ↦ not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w) hw⟩

/-- The subtype of complex infinite places of a CM number field of degree $2 f$ has cardinality
$f$. -/
theorem card_isComplex_eq {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {f : ℕ} (hf : finrank ℚ K = 2 * f) :
    Nat.card {w : InfinitePlace K // IsComplex w} = f := by
  classical
  rw [Nat.card_eq_fintype_card]
  convert nrComplexPlaces_eq (K := K) hf

/-- Every CM number field has at least one complex infinite place. -/
theorem nrComplexPlaces_pos (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    0 < nrComplexPlaces K := by
  have hdeg : finrank ℚ (maximalRealSubfield K) * finrank (maximalRealSubfield K) K =
      finrank ℚ K := Module.finrank_mul_finrank ℚ (maximalRealSubfield K) K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two _ K, IsTotallyComplex.finrank K] at hdeg
  have hpos : 0 < finrank ℚ (maximalRealSubfield K) := Module.finrank_pos
  omega

end InfinitePlaces

end IsCMField

/-! ### Root-discriminant class-number upper bounds -/

section ClassNumberBounds

/-- For every number field $K$, the class number satisfies
$h_K \le (4\,\mathrm{rd}(K))^{[K:\mathbb{Q}]}$. -/
theorem classNumber_le_four_mul_rootDiscr_pow (K : Type*) [Field K] [NumberField K] :
    (classNumber K : ℝ) ≤ (4 * rootDiscr K) ^ finrank ℚ K := by
  calc
    (classNumber K : ℝ) ≤ |(discr K : ℝ)| * 4 ^ finrank ℚ K := classNumber_le_bound K
    _ = rootDiscr K ^ finrank ℚ K * 4 ^ finrank ℚ K := by rw [rootDiscr_pow_finrank]
    _ = (4 * rootDiscr K) ^ finrank ℚ K := by rw [mul_comm, ← mul_pow]

/-- If a number field $K$ has degree $[K : \mathbb{Q}] = 2 f$ and root discriminant
$\mathrm{rd}(K) \le \rho$, then $(h_K : \mathbb{R}) \le (16 \rho^2)^f$. -/
theorem classNumber_le_of_rootDiscr_le {K : Type*} [Field K] [NumberField K] {f : ℕ} {ρ : ℝ}
    (hf : finrank ℚ K = 2 * f) (hρ : rootDiscr K ≤ ρ) :
    (classNumber K : ℝ) ≤ (16 * ρ ^ 2) ^ f := by
  have hrd : 0 ≤ rootDiscr K := (rootDiscr_pos K).le
  calc
    (classNumber K : ℝ) ≤ (4 * rootDiscr K) ^ finrank ℚ K :=
      classNumber_le_four_mul_rootDiscr_pow K
    _ = (4 * rootDiscr K) ^ (2 * f) := by rw [hf]
    _ ≤ (4 * ρ) ^ (2 * f) := by gcongr
    _ = ((4 * ρ) ^ 2) ^ f := by rw [pow_mul]
    _ = (16 * ρ ^ 2) ^ f := by ring_nf

namespace IsCMField

/-- For any CM number field $K$ with $\mathrm{rd}(K) \le \rho$, the class number satisfies
$(h_K : \mathbb{R}) \le (16 \rho^2)^{r_2(K)}$. -/
theorem classNumber_le_of_rootDiscr_le {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {ρ : ℝ} (hρ : rootDiscr K ≤ ρ) :
    (classNumber K : ℝ) ≤ (16 * ρ ^ 2) ^ nrComplexPlaces K :=
  NumberField.classNumber_le_of_rootDiscr_le (IsTotallyComplex.finrank K) hρ

/-- Real-exponent form of `NumberField.IsCMField.classNumber_le_of_rootDiscr_le`: for any CM
number field $K$ with $\mathrm{rd}(K) \le \rho$,
$(h_K : \mathbb{R}) \le (16 \rho^2)^{(r_2(K) : \mathbb{R})}$. -/
theorem classNumber_le_rpow {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {ρ : ℝ} (hρ : rootDiscr K ≤ ρ) :
    (classNumber K : ℝ) ≤ (16 * ρ ^ 2) ^ (nrComplexPlaces K : ℝ) := by
  rw [Real.rpow_natCast]
  exact classNumber_le_of_rootDiscr_le hρ

end IsCMField

end ClassNumberBounds

/-! ### Conjugate prime action and fixed-point-free pairing over totally split primes -/

section PrimesOverBridge

/-- When $\ell$ is a rational prime, the finite set `NumberField.primesOverNat K ℓ` is in
canonical bijection with `(Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 K)`. -/
noncomputable def primesOverNatEquivPrimesOver (K : Type*) [Field K] [NumberField K]
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    primesOverNat K ℓ ≃ (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 K) where
  toFun v := ⟨v.1.asIdeal, v.1.isPrime, mem_primesOverNat_iff.mp v.2⟩
  invFun P :=
    ⟨⟨P.1, P.2.1, Ideal.ne_bot_of_mem_primesOver
        (by simpa [Ideal.span_singleton_eq_bot] using hℓ.ne_zero) P.2⟩,
      mem_primesOverNat_iff.mpr P.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem primesOverNatEquivPrimesOver_apply_coe {K : Type*} [Field K] [NumberField K]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (v : primesOverNat K ℓ) :
    ((primesOverNatEquivPrimesOver K hℓ v : Ideal (𝓞 K))) = v.1.asIdeal := by
  dsimp [primesOverNatEquivPrimesOver]

@[simp]
theorem primesOverNatEquivPrimesOver_symm_apply_asIdeal {K : Type*} [Field K] [NumberField K]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (P : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 K)) :
    ((primesOverNatEquivPrimesOver K hℓ).symm P).1.asIdeal = P.1 := by
  dsimp [primesOverNatEquivPrimesOver]

/-- When $\ell$ is prime, the `Set.ncard` of `(Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 K)` equals
`(primesOverNat K ℓ).card`. -/
theorem ncard_primesOver_span_nat_eq_card_primesOverNat (K : Type*) [Field K] [NumberField K]
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ((Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 K)).ncard = (primesOverNat K ℓ).card := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (primesOverNatEquivPrimesOver K hℓ).symm,
    Nat.card_eq_fintype_card, Fintype.card_coe]

end PrimesOverBridge

namespace IsCMField

section ConjHeightOneSpectrum

/-- Complex conjugation on `𝓞 K` is an involution. -/
theorem ringOfIntegersComplexConj_apply_apply {K : Type*} [Field K] [NumberField K]
    [IsCMField K] (x : 𝓞 K) :
    ringOfIntegersComplexConj K (ringOfIntegersComplexConj K x) = x :=
  RingOfIntegers.ext (complexConj_apply_apply K x)

/-- The inverse of `IsCMField.ringOfIntegersComplexConj K` equals itself. -/
theorem ringOfIntegersComplexConj_symm (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    (ringOfIntegersComplexConj K).symm = ringOfIntegersComplexConj K := by
  ext x
  calc
    ((ringOfIntegersComplexConj K).symm x : K)
        = (ringOfIntegersComplexConj K
            (ringOfIntegersComplexConj K ((ringOfIntegersComplexConj K).symm x)) : K) := by
          rw [ringOfIntegersComplexConj_apply_apply]
    _ = (ringOfIntegersComplexConj K x : K) := by rw [AlgEquiv.apply_symm_apply]

/-- The involution on `IsDedekindDomain.HeightOneSpectrum (𝓞 K)` induced by the CM complex
conjugation `IsCMField.ringOfIntegersComplexConj K`. -/
noncomputable def conjHeightOneSpectrum (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K) :=
  HeightOneSpectrum.equivOfRingEquiv (ringOfIntegersComplexConj K).toRingEquiv

/-- Unfolding lemma for `NumberField.IsCMField.conjHeightOneSpectrum`. -/
theorem conjHeightOneSpectrum_def (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    conjHeightOneSpectrum K =
      HeightOneSpectrum.equivOfRingEquiv (ringOfIntegersComplexConj K).toRingEquiv := by
  rw [conjHeightOneSpectrum]

@[simp, grind =]
theorem conjHeightOneSpectrum_asIdeal {K : Type*} [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (conjHeightOneSpectrum K v).asIdeal =
      Ideal.map (ringOfIntegersComplexConj K : 𝓞 K →+* 𝓞 K) v.asIdeal := by
  ext x
  rw [conjHeightOneSpectrum_def]
  have hsymm :
      ((ringOfIntegersComplexConj K).toRingEquiv.symm : 𝓞 K → 𝓞 K) x =
        ringOfIntegersComplexConj K x :=
    RingOfIntegers.ext (by
      change ((ringOfIntegersComplexConj K).symm x : K) = _
      rw [ringOfIntegersComplexConj_symm])
  change ((ringOfIntegersComplexConj K).toRingEquiv.symm : 𝓞 K → 𝓞 K) x ∈ v.asIdeal ↔
    x ∈ Ideal.map (ringOfIntegersComplexConj K : 𝓞 K →+* 𝓞 K) v.asIdeal
  rw [hsymm]
  constructor
  · intro hx
    exact (Ideal.mem_map_iff_of_surjective _ (ringOfIntegersComplexConj K).surjective).mpr
      ⟨ringOfIntegersComplexConj K x, hx, ringOfIntegersComplexConj_apply_apply x⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (ringOfIntegersComplexConj K).surjective).mp hx
    simpa [ringOfIntegersComplexConj_apply_apply] using hy

/-- Characterization of membership in `(conjHeightOneSpectrum K v).asIdeal`. -/
theorem mem_conjHeightOneSpectrum_asIdeal_iff {K : Type*} [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    x ∈ (conjHeightOneSpectrum K v).asIdeal ↔ ringOfIntegersComplexConj K x ∈ v.asIdeal := by
  rw [conjHeightOneSpectrum_asIdeal]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (ringOfIntegersComplexConj K).surjective).mp hx
    simpa [ringOfIntegersComplexConj_apply_apply] using hy
  · intro hx
    exact (Ideal.mem_map_iff_of_surjective _ (ringOfIntegersComplexConj K).surjective).mpr
      ⟨ringOfIntegersComplexConj K x, hx, ringOfIntegersComplexConj_apply_apply x⟩

@[simp, grind =]
theorem conjHeightOneSpectrum_conjHeightOneSpectrum {K : Type*} [Field K] [NumberField K]
    [IsCMField K] (v : HeightOneSpectrum (𝓞 K)) :
    conjHeightOneSpectrum K (conjHeightOneSpectrum K v) = v := by
  ext x
  rw [mem_conjHeightOneSpectrum_asIdeal_iff, mem_conjHeightOneSpectrum_asIdeal_iff,
    ringOfIntegersComplexConj_apply_apply]

@[simp]
theorem conjHeightOneSpectrum_symm (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    (conjHeightOneSpectrum K).symm = conjHeightOneSpectrum K := by
  ext1 v
  apply (conjHeightOneSpectrum K).injective
  simp

/-- `IsCMField.conjHeightOneSpectrum K` is an involution. -/
theorem conjHeightOneSpectrum_involutive (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    Function.Involutive (conjHeightOneSpectrum K) :=
  conjHeightOneSpectrum_conjHeightOneSpectrum

/-- Complex conjugation preserves `Ideal.LiesOver I` for every ideal `I : Ideal ℤ`. -/
theorem liesOver_map_ringOfIntegersComplexConj_iff {K : Type*} [Field K] [NumberField K]
    [IsCMField K] (P : Ideal (𝓞 K)) (I : Ideal ℤ) :
    (Ideal.map (ringOfIntegersComplexConj K : 𝓞 K →+* 𝓞 K) P).LiesOver I ↔ P.LiesOver I := by
  have heq : (Ideal.map (ringOfIntegersComplexConj K : 𝓞 K →+* 𝓞 K) P).under ℤ = P.under ℤ := by
    ext z
    simp only [Ideal.mem_under]
    have hcomm :
        ringOfIntegersComplexConj K (algebraMap ℤ (𝓞 K) z) = algebraMap ℤ (𝓞 K) z := by
      simp [map_intCast]
    constructor
    · intro hz
      obtain ⟨y, hy, hyz⟩ :=
        (Ideal.mem_map_iff_of_surjective _ (ringOfIntegersComplexConj K).surjective).mp hz
      have hy' : y = algebraMap ℤ (𝓞 K) z := by
        calc
          y = ringOfIntegersComplexConj K (ringOfIntegersComplexConj K y) :=
            (ringOfIntegersComplexConj_apply_apply y).symm
          _ = ringOfIntegersComplexConj K (algebraMap ℤ (𝓞 K) z) := by rw [hyz]
          _ = algebraMap ℤ (𝓞 K) z := hcomm
      exact hy' ▸ hy
    · intro hz
      exact (Ideal.mem_map_iff_of_surjective _ (ringOfIntegersComplexConj K).surjective).mpr
        ⟨algebraMap ℤ (𝓞 K) z, hz, hcomm⟩
  exact ⟨fun h ↦ ⟨h.over.trans heq⟩, fun h ↦ ⟨h.over.trans heq.symm⟩⟩

/-- Complex conjugation preserves the prime fiber `NumberField.primesOverNat K ℓ`. -/
@[grind =]
theorem conjHeightOneSpectrum_mem_primesOverNat_iff {K : Type*} [Field K] [NumberField K]
    [IsCMField K] {ℓ : ℕ} {v : HeightOneSpectrum (𝓞 K)} :
    conjHeightOneSpectrum K v ∈ primesOverNat K ℓ ↔ v ∈ primesOverNat K ℓ := by
  simp only [mem_primesOverNat_iff, conjHeightOneSpectrum_asIdeal,
    liesOver_map_ringOfIntegersComplexConj_iff]

end ConjHeightOneSpectrum

section FixedPointFreeSplitting

private lemma complexConj_toRingHom_eq_ringOfIntegersComplexConj (K : Type*) [Field K]
    [NumberField K] [IsCMField K] :
    MulSemiringAction.toRingHom (K ≃ₐ[maximalRealSubfield K] K) (𝓞 K) (complexConj K) =
      (ringOfIntegersComplexConj K : 𝓞 K →+* 𝓞 K) := by
  ext1 x
  apply RingOfIntegers.ext
  change ((complexConj K • x : 𝓞 K) : K) = (ringOfIntegersComplexConj K x : K)
  rw [coe_ringOfIntegersComplexConj]
  exact integralClosure.coe_smul (complexConj K) x

private lemma stabilizer_complexConj_eq_bot_of_ncard_primesOver_eq_finrank
    {K : Type*} [Field K] [NumberField K] [IsCMField K] {p : Ideal ℤ} {P : Ideal (𝓞 K)}
    [P.IsPrime] [P.LiesOver p] (hsplit : (p.primesOver (𝓞 K)).ncard = finrank ℚ K) :
    MulAction.stabilizer (K ≃ₐ[maximalRealSubfield K] K) P = ⊥ := by
  let Kplus := maximalRealSubfield K
  have hsplitZ : (p.primesOver (𝓞 K)).ncard = finrank ℤ (𝓞 K) := by
    rw [hsplit, RingOfIntegers.rank]
  obtain ⟨heZ, hfZ⟩ :=
    Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank p P hsplitZ
  let q : Ideal (𝓞 Kplus) := P.under (𝓞 Kplus)
  have : q.IsPrime := Ideal.IsPrime.under (𝓞 Kplus) P
  have : P.LiesOver q := ⟨rfl⟩
  have he_tower : P.ramificationIdx ℤ = q.ramificationIdx ℤ * P.ramificationIdx (𝓞 Kplus) :=
    Ideal.ramificationIdx_tower q P
  have hf_tower : P.inertiaDeg ℤ = q.inertiaDeg ℤ * P.inertiaDeg (𝓞 Kplus) :=
    Ideal.inertiaDeg_tower q P
  rw [heZ] at he_tower
  rw [hfZ] at hf_tower
  have he_plus : P.ramificationIdx (𝓞 Kplus) = 1 := (mul_eq_one.mp he_tower.symm).2
  have hf_plus : P.inertiaDeg (𝓞 Kplus) = 1 := (mul_eq_one.mp hf_tower.symm).2
  have : Module.Finite (𝓞 Kplus) (𝓞 K) := IsIntegralClosure.finite (𝓞 Kplus) Kplus K (𝓞 K)
  have : IsGaloisGroup (K ≃ₐ[Kplus] K) (𝓞 Kplus) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing (K ≃ₐ[Kplus] K) (𝓞 Kplus) (𝓞 K) Kplus K
  have hcard :
      Nat.card (MulAction.stabilizer (K ≃ₐ[Kplus] K) P) =
        P.ramificationIdx (𝓞 Kplus) * P.inertiaDeg (𝓞 Kplus) :=
    Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 Kplus) (G := K ≃ₐ[Kplus] K) P
  rw [he_plus, hf_plus, mul_one] at hcard
  exact Subgroup.card_eq_one.mp hcard

/-- If a rational prime $\ell$ splits completely in a CM number field $K$, then the CM complex
conjugation `IsCMField.ringOfIntegersComplexConj K` fixes no prime ideal of $\mathcal{O}_K$
lying over $(\ell)$. -/
theorem map_ringOfIntegersComplexConj_ne_self_of_primesOver
    {K : Type*} [Field K] [NumberField K] [IsCMField K] {ℓ : ℕ}
    (hsplit : ((Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 K)).ncard = finrank ℚ K)
    {P : Ideal (𝓞 K)} (hP : P ∈ (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 K)) :
    Ideal.map (ringOfIntegersComplexConj K : 𝓞 K →+* 𝓞 K) P ≠ P := by
  have : P.IsPrime := hP.1
  have : P.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) := hP.2
  have hstab := stabilizer_complexConj_eq_bot_of_ncard_primesOver_eq_finrank hsplit (P := P)
  intro heq
  have hmem : complexConj K ∈ MulAction.stabilizer (K ≃ₐ[maximalRealSubfield K] K) P := by
    rw [MulAction.mem_stabilizer_iff, Ideal.pointwise_smul_def,
      complexConj_toRingHom_eq_ringOfIntegersComplexConj]
    exact heq
  rw [hstab, Subgroup.mem_bot] at hmem
  exact complexConj_ne_one K hmem

/-- If a rational prime $\ell$ splits completely in a CM number field $K$, then
`IsCMField.conjHeightOneSpectrum K` acts without fixed points on `primesOverNat K ℓ`. -/
theorem conjHeightOneSpectrum_ne_self {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hsplit : (primesOverNat K ℓ).card = finrank ℚ K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ primesOverNat K ℓ) :
    conjHeightOneSpectrum K v ≠ v := by
  have hncard :
      ((Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 K)).ncard = finrank ℚ K := by
    rwa [ncard_primesOver_span_nat_eq_card_primesOverNat K hℓ]
  have hP : v.asIdeal ∈ (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 K) :=
    ⟨v.isPrime, mem_primesOverNat_iff.mp hv⟩
  intro heq
  have hideal :
      Ideal.map (ringOfIntegersComplexConj K : 𝓞 K →+* 𝓞 K) v.asIdeal = v.asIdeal := by
    rw [← conjHeightOneSpectrum_asIdeal, heq]
  exact map_ringOfIntegersComplexConj_ne_self_of_primesOver hncard hP hideal

private lemma exists_equiv_sum_of_involution {α : Type*} (τ : α → α) :
    ∀ (f : ℕ) (S : Finset α),
      S.card = 2 * f →
      (∀ x ∈ S, τ x ∈ S) →
      (∀ x ∈ S, τ (τ x) = x) →
      (∀ x ∈ S, τ x ≠ x) →
      ∃ e : Fin f ⊕ Fin f ≃ S, ∀ j : Fin f, (e (Sum.inr j) : α) = τ (e (Sum.inl j))
  | 0, S, hcard, _, _, _ => by
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS
    have : IsEmpty (Fin 0 ⊕ Fin 0) := inferInstance
    have : IsEmpty (∅ : Finset α) := ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, fun j ↦ Fin.elim0 j⟩
  | f + 1, S, hcard, hmem, hinv, hne => by
    classical
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let b : α := τ a
    have hb : b ∈ S := hmem a ha
    have hba : b ≠ a := hne a ha
    have hτb : τ b = a := hinv a ha
    let S' : Finset α := (S.erase a).erase b
    have hS'_sub : ∀ {x : α}, x ∈ S' → x ∈ S :=
      fun hx ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hb_erase : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
    have hcard' : S'.card = 2 * f := by
      rw [Finset.card_erase_of_mem hb_erase, Finset.card_erase_of_mem ha]
      omega
    have hmem' : ∀ x ∈ S', τ x ∈ S' := by
      intro x hx
      have hx_ne_b : x ≠ b := (Finset.mem_erase.mp hx).1
      have hx_erase : x ∈ S.erase a := (Finset.mem_erase.mp hx).2
      have hx_ne_a : x ≠ a := (Finset.mem_erase.mp hx_erase).1
      have hxS : x ∈ S := (Finset.mem_erase.mp hx_erase).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxS⟩⟩
      · intro heq
        exact hx_ne_a (by rw [← hinv x hxS, heq, hτb])
      · intro heq
        exact hx_ne_b (by rw [← hinv x hxS, heq])
    obtain ⟨e', he'⟩ := exists_equiv_sum_of_involution τ f S' hcard' hmem'
      (fun x hx ↦ hinv x (hS'_sub hx)) (fun x hx ↦ hne x (hS'_sub hx))
    let g : Fin (f + 1) ⊕ Fin (f + 1) → S := fun
      | Sum.inl i => Fin.cases ⟨a, ha⟩ (fun j ↦ ⟨(e' (Sum.inl j)).1, hS'_sub (e' _).2⟩) i
      | Sum.inr i => Fin.cases ⟨b, hb⟩ (fun j ↦ ⟨(e' (Sum.inr j)).1, hS'_sub (e' _).2⟩) i
    have h_ne_a : ∀ y : S', (y : α) ≠ a :=
      fun y ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp y.2).2).1
    have h_ne_b : ∀ y : S', (y : α) ≠ b :=
      fun y ↦ (Finset.mem_erase.mp y.2).1
    have hg_inj : Function.Injective g := by
      intro u v huv
      have huv' : (g u : α) = (g v : α) := congrArg Subtype.val huv
      rcases u with i | i <;> rcases v with k | k
      · refine congrArg Sum.inl ?_
        induction i using Fin.cases with
        | zero =>
          induction k using Fin.cases with
          | zero => rfl
          | succ k' => exact False.elim ((h_ne_a (e' (Sum.inl k'))).symm huv')
        | succ i' =>
          induction k using Fin.cases with
          | zero => exact False.elim (h_ne_a (e' (Sum.inl i')) huv')
          | succ k' =>
            have hsub : e' (Sum.inl i') = e' (Sum.inl k') := Subtype.ext huv'
            exact congrArg Fin.succ (Sum.inl.inj (e'.injective hsub))
      · induction i using Fin.cases with
        | zero =>
          induction k using Fin.cases with
          | zero => exact False.elim (hba.symm huv')
          | succ k' => exact False.elim ((h_ne_a (e' (Sum.inr k'))).symm huv')
        | succ i' =>
          induction k using Fin.cases with
          | zero => exact False.elim (h_ne_b (e' (Sum.inl i')) huv')
          | succ k' =>
            have hsub : e' (Sum.inl i') = e' (Sum.inr k') := Subtype.ext huv'
            exact False.elim (by cases e'.injective hsub)
      · induction i using Fin.cases with
        | zero =>
          induction k using Fin.cases with
          | zero => exact False.elim (hba huv')
          | succ k' => exact False.elim ((h_ne_b (e' (Sum.inl k'))).symm huv')
        | succ i' =>
          induction k using Fin.cases with
          | zero => exact False.elim (h_ne_a (e' (Sum.inr i')) huv')
          | succ k' =>
            have hsub : e' (Sum.inr i') = e' (Sum.inl k') := Subtype.ext huv'
            exact False.elim (by cases e'.injective hsub)
      · refine congrArg Sum.inr ?_
        induction i using Fin.cases with
        | zero =>
          induction k using Fin.cases with
          | zero => rfl
          | succ k' => exact False.elim ((h_ne_b (e' (Sum.inr k'))).symm huv')
        | succ i' =>
          induction k using Fin.cases with
          | zero => exact False.elim (h_ne_b (e' (Sum.inr i')) huv')
          | succ k' =>
            have hsub : e' (Sum.inr i') = e' (Sum.inr k') := Subtype.ext huv'
            exact congrArg Fin.succ (Sum.inr.inj (e'.injective hsub))
    have hcard_eq : Fintype.card (Fin (f + 1) ⊕ Fin (f + 1)) = Fintype.card S := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hcard]
      omega
    refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, hcard_eq⟩), fun j ↦ ?_⟩
    induction j using Fin.cases with
    | zero => rfl
    | succ j' => exact he' j'

/-- **Equivalence pairing of primes over a totally split prime in a CM field**: if $K$ is a CM
number field of degree $[K : \mathbb{Q}] = 2 f$ and $\ell$ splits completely in $K$, then there
is an equivalence `Fin f ⊕ Fin f ≃ primesOverNat K ℓ` pairing `Sum.inr j` with the complex
conjugate of `Sum.inl j`. -/
theorem exists_equiv_sum_primesOverNat {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {ℓ f : ℕ} (hℓ : ℓ.Prime) (hf : finrank ℚ K = 2 * f)
    (hsplit : (primesOverNat K ℓ).card = finrank ℚ K) :
    ∃ e : Fin f ⊕ Fin f ≃ primesOverNat K ℓ,
      ∀ j : Fin f,
        (e (Sum.inr j) : HeightOneSpectrum (𝓞 K)) = conjHeightOneSpectrum K (e (Sum.inl j)) :=
  exists_equiv_sum_of_involution (conjHeightOneSpectrum K) f (primesOverNat K ℓ)
    (hsplit.trans hf)
    (fun _ hv ↦ conjHeightOneSpectrum_mem_primesOverNat_iff.mpr hv)
    (fun v _ ↦ conjHeightOneSpectrum_conjHeightOneSpectrum v)
    (fun _ hv ↦ conjHeightOneSpectrum_ne_self hℓ hsplit hv)

/-- **Explicit $f$-pair decomposition of primes over a totally split prime in a CM field**: if $K$
is a CM number field of degree $[K : \mathbb{Q}] = 2 f$ and $\ell$ splits completely in $K$,
then `primesOverNat K ℓ` partitions into $f$ conjugate pairs `(p j, q j)` with
`q j = conjHeightOneSpectrum K (p j)`. -/
theorem exists_conj_pair_primesOverNat {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {ℓ f : ℕ} (hℓ : ℓ.Prime) (hf : finrank ℚ K = 2 * f)
    (hsplit : (primesOverNat K ℓ).card = finrank ℚ K) :
    ∃ p q : Fin f → HeightOneSpectrum (𝓞 K),
      (∀ j, p j ∈ primesOverNat K ℓ) ∧
      (∀ j, q j = conjHeightOneSpectrum K (p j)) ∧
      Function.Injective p ∧
      Function.Injective q ∧
      (∀ i j, p i ≠ q j) ∧
      (∀ v ∈ primesOverNat K ℓ, (∃ j, p j = v) ∨ (∃ j, q j = v)) := by
  obtain ⟨e, he⟩ := exists_equiv_sum_primesOverNat hℓ hf hsplit
  refine ⟨fun j ↦ (e (Sum.inl j)).1, fun j ↦ (e (Sum.inr j)).1,
    fun j ↦ (e (Sum.inl j)).2, fun j ↦ he j, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Sum.inl.inj (e.injective (Subtype.ext hij))
  · intro i j hij
    exact Sum.inr.inj (e.injective (Subtype.ext hij))
  · intro i j hij
    exact False.elim (by cases e.injective (Subtype.ext hij))
  · intro v hv
    rcases e.surjective ⟨v, hv⟩ with ⟨u, hu⟩
    rcases u with j | j
    · exact Or.inl ⟨j, congrArg Subtype.val hu⟩
    · exact Or.inr ⟨j, congrArg Subtype.val hu⟩

end FixedPointFreeSplitting

/-! ### Concrete `[Nontrivial]` witness on `CyclotomicField 4 ℚ` -/

section Witness

/-- Concrete `[Nontrivial]` witness on the CM field $K = \mathbb{Q}(i)$ ($f = 1$):
$K$ has $0$ real places, $1$ complex place, $h_K \le 64$, and at the split prime $\ell = 5$ the two
primes above $5$ form a single non-fixed conjugate pair under `conjHeightOneSpectrum K`. -/
theorem exists_cm_splitting_witness_cyclotomicField_four :
    ∃ (hcm : IsCMField (CyclotomicField 4 ℚ)),
      nrRealPlaces (CyclotomicField 4 ℚ) = 0 ∧
      nrComplexPlaces (CyclotomicField 4 ℚ) = 1 ∧
      Fintype.card (InfinitePlace (CyclotomicField 4 ℚ)) = 1 ∧
      (classNumber (CyclotomicField 4 ℚ) : ℝ) ≤ 64 ∧
      ∃ v ∈ primesOverNat (CyclotomicField 4 ℚ) 5,
        @conjHeightOneSpectrum (CyclotomicField 4 ℚ) _ _ hcm v ≠ v ∧
        (primesOverNat (CyclotomicField 4 ℚ) 5).card = 2 ∧
        ∀ w ∈ primesOverNat (CyclotomicField 4 ℚ) 5,
          w = v ∨ w = @conjHeightOneSpectrum (CyclotomicField 4 ℚ) _ _ hcm v := by
  classical
  let K := CyclotomicField 4 ℚ
  have hcyc : IsCyclotomicExtension ({4} : Set ℕ) ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  have hcm : IsCMField K :=
    IsCyclotomicExtension.Rat.isCMField K ⟨4, Set.mem_singleton 4, by decide⟩
  have hdeg : finrank ℚ K = 2 * 1 := by
    rw [IsCyclotomicExtension.finrank K
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
    decide
  have hreal : nrRealPlaces K = 0 := nrRealPlaces_eq_zero K
  have hcmplx : nrComplexPlaces K = 1 := nrComplexPlaces_eq hdeg
  have hcard_inf : Fintype.card (InfinitePlace K) = 1 := card_infinitePlace_eq hdeg
  have hclass : (classNumber K : ℝ) ≤ 64 := by
    have hrd : rootDiscr K = 2 := rootDiscr_cyclotomicField_four.1
    have hbd := NumberField.classNumber_le_of_rootDiscr_le (K := K) (f := 1) (ρ := 2) hdeg hrd.le
    norm_num at hbd
    exact_mod_cast hbd
  let ζ : K := IsCyclotomicExtension.zeta 4 ℚ K
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hζsq : ζ ^ 2 = -1 := by
    rcases mul_eq_zero.mp (show (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 by linear_combination hζ.pow_eq_one)
      with h | h
    · exact absurd (sub_eq_zero.mp h) (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
    · exact eq_neg_of_add_eq_zero_left h
  have hconjζ : complexConj K ζ = -ζ := by
    let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
    apply φ.injective
    have hφ2 : (φ ζ) ^ 2 = -1 := by rw [← map_pow, hζsq, map_neg, map_one]
    have hpm : φ ζ = Complex.I ∨ φ ζ = -Complex.I := by
      have hfac : (φ ζ - Complex.I) * (φ ζ + Complex.I) = 0 := by
        calc
          (φ ζ - Complex.I) * (φ ζ + Complex.I) = (φ ζ) ^ 2 - Complex.I ^ 2 := by ring
          _ = -1 - (-1) := by rw [hφ2, Complex.I_sq]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rw [complexEmbedding_complexConj, map_neg]
    rcases hpm with h | h <;> simp [h]
  let ζO : 𝓞 K := hζ.toInteger
  have hζO_coe : (ζO : K) = ζ := rfl
  have hζO_sq : ζO ^ 2 = -1 := RingOfIntegers.ext (by
    simp only [map_pow, map_neg, map_one, hζO_coe, hζsq])
  have hconj_ζO : ringOfIntegersComplexConj K ζO = -ζO := RingOfIntegers.ext (by
    simp only [coe_ringOfIntegersComplexConj, RingOfIntegers.coe_eq_algebraMap, map_neg,
      hζO_coe, hconjζ])
  let a : 𝓞 K := 2 + ζO
  let b : 𝓞 K := 2 - ζO
  have hconj_a : ringOfIntegersComplexConj K a = b := by
    change ringOfIntegersComplexConj K (2 + ζO) = 2 - ζO
    rw [map_add, map_ofNat, hconj_ζO, sub_eq_add_neg]
  have hab : a * b = 5 := by
    change (2 + ζO) * (2 - ζO) = 5
    linear_combination -hζO_sq
  have hnorm_ab_rat : Algebra.norm ℚ (a : K) * Algebra.norm ℚ (b : K) = 25 := by
    have h1 : (a : K) * (b : K) = (5 : K) := by
      simpa only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_ofNat] using
        congrArg (algebraMap (𝓞 K) K) hab
    rw [← map_mul, h1, show (5 : K) = algebraMap ℚ K 5 by norm_num, Algebra.norm_algebraMap,
      hdeg]
    norm_num
  have hnorm_eq : Algebra.norm ℚ (b : K) = Algebra.norm ℚ (a : K) := by
    have hb_eq : (b : K) = (complexConj K).restrictScalars ℚ (a : K) := by
      simpa [coe_ringOfIntegersComplexConj] using congrArg (algebraMap (𝓞 K) K) hconj_a.symm
    rw [hb_eq, Algebra.norm_eq_of_algEquiv ((complexConj K).restrictScalars ℚ) (a : K)]
  have hnorm_a_sq : Algebra.norm ℤ a ^ 2 = 25 := by
    apply RingHom.injective_int (algebraMap ℤ ℚ)
    rw [map_pow, ← Algebra.norm_localization (Sₘ := K) ℤ (nonZeroDivisors ℤ),
      show algebraMap (𝓞 K) K a = (a : K) from rfl]
    calc
      Algebra.norm ℚ (a : K) ^ 2 = Algebra.norm ℚ (a : K) * Algebra.norm ℚ (b : K) := by
        rw [sq, hnorm_eq]
      _ = 25 := hnorm_ab_rat
      _ = algebraMap ℤ ℚ 25 := by norm_num
  have hnorm_a : (Algebra.norm ℤ a).natAbs = 5 := by
    have hsq_nat : (Algebra.norm ℤ a).natAbs ^ 2 = 5 ^ 2 := by
      zify
      simpa [sq_abs] using hnorm_a_sq
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq_nat
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    rw [h0, Algebra.norm_zero, Int.natAbs_zero] at hnorm_a
    norm_num at hnorm_a
  have ha_absNorm : Ideal.absNorm (Ideal.span ({a} : Set (𝓞 K))) = 5 := by
    rw [Ideal.absNorm_span_singleton, hnorm_a]
  have h5_prime : Nat.Prime 5 := by decide
  let v₁ : HeightOneSpectrum (𝓞 K) :=
    ⟨Ideal.span ({a} : Set (𝓞 K)),
      Ideal.isPrime_of_irreducible_absNorm (ha_absNorm ▸ h5_prime),
      by simpa [Ideal.span_singleton_eq_bot] using ha_ne⟩
  have hv₁_mem : v₁ ∈ primesOverNat K 5 := by
    rw [mem_primesOverNat_iff]
    refine ⟨?_⟩
    change Ideal.span ({(5 : ℤ)} : Set ℤ) = v₁.asIdeal.comap (algebraMap ℤ (𝓞 K))
    simpa [v₁, ha_absNorm] using
      Ideal.span_singleton_absNorm (I := v₁.asIdeal) (by simpa [v₁, ha_absNorm] using h5_prime)
  let v₂ : HeightOneSpectrum (𝓞 K) := conjHeightOneSpectrum K v₁
  have hv₂_mem : v₂ ∈ primesOverNat K 5 := conjHeightOneSpectrum_mem_primesOverNat_iff.mpr hv₁_mem
  have hv₂_asIdeal : v₂.asIdeal = Ideal.span ({b} : Set (𝓞 K)) := by
    rw [show v₂ = conjHeightOneSpectrum K v₁ from rfl, conjHeightOneSpectrum_asIdeal,
      show v₁.asIdeal = Ideal.span ({a} : Set (𝓞 K)) from rfl,
      Ideal.map_span, Set.image_singleton]
    simp [hconj_a]
  have hv₂_ne : v₂ ≠ v₁ := by
    intro heq
    have hb_mem : b ∈ Ideal.span ({a} : Set (𝓞 K)) := by
      have hid : v₂.asIdeal = v₁.asIdeal := congrArg HeightOneSpectrum.asIdeal heq
      rw [hv₂_asIdeal, show v₁.asIdeal = Ideal.span ({a} : Set (𝓞 K)) from rfl] at hid
      rw [← hid]
      exact Ideal.subset_span rfl
    have h2z : 2 * ζO ∈ Ideal.span ({a} : Set (𝓞 K)) := by
      have hdiff : a - b ∈ Ideal.span ({a} : Set (𝓞 K)) :=
        Ideal.sub_mem _ (Ideal.subset_span rfl) hb_mem
      have hdiff_eq : a - b = 2 * ζO := by
        change (2 + ζO) - (2 - ζO) = 2 * ζO
        ring
      rwa [hdiff_eq] at hdiff
    have h2_mem : (2 : 𝓞 K) ∈ Ideal.span ({a} : Set (𝓞 K)) := by
      have hmul : (2 * ζO) * (-ζO) ∈ Ideal.span ({a} : Set (𝓞 K)) :=
        Ideal.mul_mem_right _ _ h2z
      have hmul_eq : (2 * ζO) * (-ζO) = 2 := by
        calc
          (2 * ζO) * (-ζO) = -(2 * ζO ^ 2) := by ring
          _ = 2 := by rw [hζO_sq]; ring
      rwa [hmul_eq] at hmul
    have hdvd : Ideal.absNorm (Ideal.span ({a} : Set (𝓞 K))) ∣
        Ideal.absNorm (Ideal.span ({(2 : 𝓞 K)} : Set (𝓞 K))) :=
      Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2_mem))
    have hnorm2 : Ideal.absNorm (Ideal.span ({(2 : 𝓞 K)} : Set (𝓞 K))) = 4 := by
      rw [Ideal.absNorm_span_singleton]
      have h2_int : Algebra.norm ℤ (2 : 𝓞 K) = 4 := by
        apply RingHom.injective_int (algebraMap ℤ ℚ)
        rw [← Algebra.norm_localization (Sₘ := K) ℤ (nonZeroDivisors ℤ),
          show algebraMap (𝓞 K) K (2 : 𝓞 K) = algebraMap ℚ K 2 by rw [map_ofNat, map_ofNat],
          Algebra.norm_algebraMap, hdeg]
        norm_num
      rw [h2_int]
      decide
    rw [ha_absNorm, hnorm2] at hdvd
    exact absurd hdvd (by decide)
  have h5_fact : Fact (Nat.Prime 5) := ⟨h5_prime⟩
  have hcard_le : (primesOverNat K 5).card ≤ 2 := by
    have hsum := sum_ramificationIdxNat_mul_inertiaDegNat K 5
    rw [hdeg] at hsum
    have hle : ∑ w ∈ primesOverNat K 5, 1 ≤
        ∑ w ∈ primesOverNat K 5, ramificationIdxNat K 5 w * inertiaDegNat K 5 w :=
      Finset.sum_le_sum fun w hw ↦
        Nat.succ_le_of_lt (Nat.mul_pos (ramificationIdxNat_pos hw) (inertiaDegNat_pos hw))
    simpa using hle.trans hsum.le
  have hsub : {v₁, v₂} ⊆ primesOverNat K 5 := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hpair_card : ({v₁, v₂} : Finset (HeightOneSpectrum (𝓞 K))).card = 2 :=
    Finset.card_pair hv₂_ne.symm
  have hcard_eq : (primesOverNat K 5).card = 2 :=
    le_antisymm hcard_le (hpair_card ▸ Finset.card_le_card hsub)
  have hset_eq : primesOverNat K 5 = {v₁, v₂} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨hcm, hreal, hcmplx, hcard_inf, hclass, v₁, hv₁_mem, hv₂_ne, hcard_eq, fun w hw ↦ ?_⟩
  rw [hset_eq, Finset.mem_insert, Finset.mem_singleton] at hw
  exact hw

end Witness

end IsCMField

end NumberField
