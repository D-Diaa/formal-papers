module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CanonicalBasepointFree
public import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
public import TauCeti.FieldTheory.FunctionField.Consequences.StrongApproximation
public import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Canonical Divisor Pushforward under Constant-Field Base Change

This file proves that along any genus-preserving, linearly disjoint constant-field extension
`F₁ / L → F' / L'` preserving the pole degree of a transcendental element `x₁`, any effective
canonical divisor `K₁` supported on finite places (where `x₁ ∈ 𝒪_P`) pushes forward to a
canonical divisor `K'` of `F' / L'` with `ι(L(K₁)) ⊆ L(K')`.

## Main results

* `AlgebraicGeometry.mem_riemannRochSpace_nsmul_poles_iff`: characterization of `L(m • poles x)`
  via the two holomorphy rings at `x` and `x⁻¹`.
* `AlgebraicGeometry.exists_canonical_baseChange`: canonical divisor pushforward along a
  genus-preserving linearly disjoint constant-field extension.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace AlgebraicGeometry

section CanonicalBaseChange

/-- Surjectivity of the CRT map from `holomorphyRing {P | x ∈ P.integers}` to the product of local
Artinian quotients `P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ n P)`. -/
private theorem finrank_holomorphyRing_quot_ge {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x : F}
    (hx_tr : ¬ IsAlgebraic k x) (s : Finset (Place k F))
    (hs_fin : ∀ P ∈ s, x ∈ P.integers) (n : Place k F → ℕ)
    (I : Ideal (holomorphyRing {P : Place k F | x ∈ P.integers}))
    (hI_le : ∀ f ∈ I, ∀ P ∈ s, f.1 = 0 ∨ (n P : ℤ) ≤ P.ord f.1) :
    let R := holomorphyRing {P : Place k F | x ∈ P.integers}
    FiniteDimensional k (R ⧸ I) →
      ∑ P ∈ s, n P * P.degree ≤ Module.finrank k (R ⧸ I) := by
  classical
  intro R hfd
  let _ : ∀ P : Place k F, Algebra k (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ (n P))) :=
    fun _ ↦ Ideal.Quotient.algebra k
  have _ : ∀ P : Place k F,
      FiniteDimensional k (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ (n P))) :=
    fun P ↦ (placeQuot_finrank_general hF P (n P)).1
  let A_s := ∀ P : s, P.1.integers ⧸ (IsLocalRing.maximalIdeal P.1.integers ^ (n P.1))
  let φ : R →ₗ[k] A_s :=
    { toFun := fun f P ↦
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.1.integers ^ (n P.1))
          ⟨f.1, (mem_holomorphyRing_iff.mp f.2) P.1 (hs_fin P.1 P.2)⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun c f ↦ funext fun P ↦ by
        have hcf : (c • f).1 ∈ P.1.integers :=
          (mem_holomorphyRing_iff.mp (c • f).2) P.1 (hs_fin P.1 P.2)
        have hfP : f.1 ∈ P.1.integers := (mem_holomorphyRing_iff.mp f.2) P.1 (hs_fin P.1 P.2)
        have h1 : (⟨(c • f).1, hcf⟩ : P.1.integers) =
            algebraMap k P.1.integers c * ⟨f.1, hfP⟩ := Subtype.ext (Algebra.smul_def c f.1)
        change Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.1.integers ^ (n P.1)) _ =
          c • Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.1.integers ^ (n P.1)) _
        rw [h1, map_mul]; rfl }
  have hker : I.restrictScalars k ≤ LinearMap.ker φ := by
    intro f hf
    rw [LinearMap.mem_ker]
    funext ⟨P, hPs⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((mem_maximalIdeal_pow_iff P (n P) _).mpr (hI_le f hf P hPs))
  let φBar : (R ⧸ I) →ₗ[k] A_s := Submodule.liftQ (I.restrictScalars k) φ hker
  have hS_ne_univ : {P : Place k F | x ∈ P.integers} ≠ Set.univ := by
    intro huniv
    have hx_alg : x ∈ algebraicClosure k F :=
      (Place.mem_algebraicClosure_iff_forall_mem_integers hF).mpr fun P ↦ by
        have : P ∈ ({P : Place k F | x ∈ P.integers} : Set (Place k F)) := by rw [huniv]; trivial
        exact this
    exact hx_tr (mem_algebraicClosure_iff.mp hx_alg)
  have hsurj : Function.Surjective φBar := by
    intro target
    choose rep hrep using fun P : s ↦ Ideal.Quotient.mk_surjective (target P)
    let f_tgt : Place k F → F := fun P ↦ if hP : P ∈ s then (rep ⟨P, hP⟩).1 else 0
    let r_tgt : Place k F → ℤ := fun P ↦ (n P : ℤ)
    obtain ⟨z, hz_approx, hz_int⟩ :=
      Place.exists_forall_mem_valuation_sub_le_and_forall_mem_integers hF hex hS_ne_univ
        (fun P hP ↦ hs_fin P hP) f_tgt r_tgt
    have hzR : z ∈ R := mem_holomorphyRing_iff.mpr fun P hPx ↦ by
      by_cases hPs : P ∈ s
      · have hrep_int : f_tgt P ∈ P.integers := by
          simp only [f_tgt, hPs, ↓reduceDIte]; exact (rep ⟨P, hPs⟩).2
        have hdiff_int : z - f_tgt P ∈ P.integers := by
          rw [P.mem_integers_iff]
          exact le_trans (hz_approx P hPs) (by
            rw [← WithZero.exp_zero, WithZero.exp_le_exp]
            simp only [r_tgt]; omega)
        have : z = (z - f_tgt P) + f_tgt P := by ring
        rw [this]
        exact add_mem hdiff_int hrep_int
      · exact hz_int P hPx hPs
    refine ⟨Ideal.Quotient.mk I ⟨z, hzR⟩, ?_⟩
    funext ⟨P, hPs⟩
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.integers ^ (n P))
      ⟨z, (mem_holomorphyRing_iff.mp hzR) P (hs_fin P hPs)⟩ = target ⟨P, hPs⟩
    rw [← hrep ⟨P, hPs⟩, Ideal.Quotient.eq, mem_maximalIdeal_pow_iff]
    by_cases h0 : z - (rep ⟨P, hPs⟩).1 = 0
    · exact Or.inl h0
    · right
      have hb := hz_approx P hPs
      simp only [f_tgt, hPs, ↓reduceDIte, r_tgt] at hb
      rw [P.valuation_eq_exp_neg_ord h0, WithZero.exp_le_exp] at hb
      change (n P : ℤ) ≤ P.ord (z - (rep ⟨P, hPs⟩).1)
      omega
  have hfr_As : Module.finrank k A_s = ∑ P ∈ s, n P * P.degree := by
    rw [Module.finrank_pi_fintype k]
    trans ∑ P : s, n P.1 * P.1.degree
    · exact Finset.sum_congr rfl fun P _ ↦ (placeQuot_finrank_general hF P.1 (n P.1)).2
    · exact Finset.sum_coe_sort s fun P ↦ n P * P.degree
  rw [← hfr_As]
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

/-- Exact finrank of `R ⧸ I` when `I` is the exact vanishing ideal of an effective finite divisor
`K`. -/
private theorem finrank_holomorphyRing_quot_eq {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x : F}
    (hx_tr : ¬ IsAlgebraic k x) {K : Divisor k F} (hK0 : 0 ≤ K)
    (hKfin : ∀ P ∈ K.support, x ∈ P.integers) :
    let R := holomorphyRing {P : Place k F | x ∈ P.integers}
    let I : Ideal R :=
      { carrier := {f : R | ∀ P ∈ K.support, f.1 = 0 ∨ K.coeff P ≤ P.ord f.1}
        add_mem' := fun {f g} hf hg P hP ↦ by
          by_cases h0 : f.1 + g.1 = 0
          · exact Or.inl h0
          · right
            rcases hf P hP with hf0 | hfo
            · have hg_ne : g.1 ≠ 0 := by rw [hf0, zero_add] at h0; exact h0
              change K.coeff P ≤ P.ord (f.1 + g.1)
              rw [hf0, zero_add]; exact (hg P hP).resolve_left hg_ne
            · rcases hg P hP with hg0 | hgo
              · change K.coeff P ≤ P.ord (f.1 + g.1)
                rw [hg0, add_zero]; exact hfo
              · exact le_trans (le_min hfo hgo) (P.min_ord_le_ord_add h0)
        zero_mem' := fun _ _ ↦ Or.inl rfl
        smul_mem' := fun r {f} hf P hP ↦ by
          by_cases h0 : r.1 * f.1 = 0
          · exact Or.inl h0
          · right
            have hr0 : r.1 ≠ 0 := left_ne_zero_of_mul h0
            have hf0 : f.1 ≠ 0 := right_ne_zero_of_mul h0
            change K.coeff P ≤ P.ord (r.1 * f.1)
            rw [P.ord_mul hr0 hf0]
            have hro : 0 ≤ P.ord r.1 :=
              P.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp r.2) P (hKfin P hP))
            have hfo : K.coeff P ≤ P.ord f.1 := (hf P hP).resolve_left hf0
            omega }
    FiniteDimensional k (R ⧸ I) ∧ Module.finrank k (R ⧸ I) = K.degree.toNat := by
  classical
  intro R I
  let n : Place k F → ℕ := fun P ↦ (K.coeff P).toNat
  have hn_cast : ∀ P, (n P : ℤ) = K.coeff P := fun P ↦ Int.toNat_of_nonneg (hK0 P)
  let _ : ∀ P : Place k F, Algebra k (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ (n P))) :=
    fun _ ↦ Ideal.Quotient.algebra k
  have _ : ∀ P : Place k F,
      FiniteDimensional k (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ (n P))) :=
    fun P ↦ (placeQuot_finrank_general hF P (n P)).1
  let A_s := ∀ P : K.support, P.1.integers ⧸ (IsLocalRing.maximalIdeal P.1.integers ^ (n P.1))
  let φ : R →ₗ[k] A_s :=
    { toFun := fun f P ↦
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.1.integers ^ (n P.1))
          ⟨f.1, (mem_holomorphyRing_iff.mp f.2) P.1 (hKfin P.1 P.2)⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun c f ↦ funext fun P ↦ by
        have hcf : (c • f).1 ∈ P.1.integers :=
          (mem_holomorphyRing_iff.mp (c • f).2) P.1 (hKfin P.1 P.2)
        have hfP : f.1 ∈ P.1.integers := (mem_holomorphyRing_iff.mp f.2) P.1 (hKfin P.1 P.2)
        have h1 : (⟨(c • f).1, hcf⟩ : P.1.integers) =
            algebraMap k P.1.integers c * ⟨f.1, hfP⟩ := Subtype.ext (Algebra.smul_def c f.1)
        change Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.1.integers ^ (n P.1)) _ =
          c • Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.1.integers ^ (n P.1)) _
        rw [h1, map_mul]; rfl }
  have hker_eq : LinearMap.ker φ = I.restrictScalars k := by
    ext f
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    constructor
    · intro h0 P hP
      have hP0 := (mem_maximalIdeal_pow_iff P (n P) _).mp
        (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h0 ⟨P, hP⟩))
      rwa [hn_cast P] at hP0
    · intro hf
      funext ⟨P, hP⟩
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_maximalIdeal_pow_iff P (n P) _).mpr ?_)
      rw [hn_cast P]; exact hf P hP
  let φBar : (R ⧸ I) →ₗ[k] A_s := Submodule.liftQ (I.restrictScalars k) φ (le_of_eq hker_eq.symm)
  have hinj : Function.Injective φBar := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker] at hq
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    change f ∈ I.restrictScalars k
    rw [← hker_eq]
    exact hq
  have hfd_quot : FiniteDimensional k (R ⧸ I) := FiniteDimensional.of_injective φBar hinj
  have hle : Module.finrank k (R ⧸ I) ≤ Module.finrank k A_s :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hfr_As : Module.finrank k A_s = ∑ P ∈ K.support, n P * P.degree := by
    rw [Module.finrank_pi_fintype k]
    trans ∑ P : K.support, n P.1 * P.1.degree
    · exact Finset.sum_congr rfl fun P _ ↦ (placeQuot_finrank_general hF P.1 (n P.1)).2
    · exact Finset.sum_coe_sort K.support fun P ↦ n P * P.degree
  have hge : ∑ P ∈ K.support, n P * P.degree ≤ Module.finrank k (R ⧸ I) :=
    finrank_holomorphyRing_quot_ge hF hex hx_tr K.support hKfin n I
      (fun f hf P hP ↦ by rw [hn_cast P]; exact hf P hP) hfd_quot
  have hdeg_eq : (∑ P ∈ K.support, n P * P.degree : ℕ) = K.degree.toNat := by
    have hZ : ((∑ P ∈ K.support, n P * P.degree : ℕ) : ℤ) = K.degree := by
      rw [Divisor.degree_eq_sum_support, Nat.cast_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Nat.cast_mul, hn_cast P]; rfl
    rw [← hZ, Int.toNat_natCast]
  exact ⟨hfd_quot, by omega⟩

/-- Characterization of `riemannRochSpace (m • poles x)` via the two holomorphy rings at `x` and
`x⁻¹`. -/
theorem mem_riemannRochSpace_nsmul_poles_iff {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (m : ℕ) (f : F) :
    f ∈ riemannRochSpace (m • Divisor.poles hF (Units.mk0 x hx)) ↔
      f ∈ integralClosure (Algebra.adjoin k {x}) F ∧
        x⁻¹ ^ m * f ∈ integralClosure (Algebra.adjoin k {x⁻¹}) F := by
  rw [mem_integralClosure_adjoin_iff hF, mem_integralClosure_adjoin_iff hF]
  constructor
  · intro hf
    refine ⟨fun P hPx ↦ ?_, fun P hPinv ↦ ?_⟩
    · by_cases hf0 : f = 0
      · rw [hf0]; exact P.integers.zero_mem
      · rw [P.mem_integers_iff_ord_nonneg]
        have hord := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
        have hx0 : 0 ≤ P.ord x := P.mem_integers_iff_ord_nonneg.mp hPx
        rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles, Units.val_mk0,
          max_eq_right (by omega : -P.ord x ≤ 0), mul_zero, neg_zero] at hord
        exact hord
    · by_cases hf0 : f = 0
      · rw [hf0, mul_zero]; exact P.integers.zero_mem
      · rw [P.mem_integers_iff_ord_nonneg,
          P.ord_mul (pow_ne_zero m (inv_ne_zero hx)) hf0, P.ord_pow, P.ord_inv]
        have hord := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
        have hxinv0 : 0 ≤ P.ord x⁻¹ := P.mem_integers_iff_ord_nonneg.mp hPinv
        rw [P.ord_inv] at hxinv0
        rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles, Units.val_mk0,
          max_eq_left hxinv0] at hord
        nlinarith
  · rintro ⟨hfin, hinf⟩
    by_cases hf0 : f = 0
    · rw [hf0]; exact (riemannRochSpace _).zero_mem
    · rw [mem_riemannRochSpace_iff_neg_le_ord hf0]
      intro P
      rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles, Units.val_mk0]
      by_cases hx0 : 0 ≤ P.ord x
      · rw [max_eq_right (by omega : -P.ord x ≤ 0), mul_zero, neg_zero]
        exact P.mem_integers_iff_ord_nonneg.mp (hfin P (P.mem_integers_iff_ord_nonneg.mpr hx0))
      · have hinv0 : 0 ≤ P.ord x⁻¹ := by rw [P.ord_inv]; omega
        have hord := P.mem_integers_iff_ord_nonneg.mp
          (hinf P (P.mem_integers_iff_ord_nonneg.mpr hinv0))
        rw [P.ord_mul (pow_ne_zero m (inv_ne_zero hx)) hf0, P.ord_pow, P.ord_inv] at hord
        rw [max_eq_left (by omega : 0 ≤ -P.ord x)]
        nlinarith

/-- Evaluating a monic polynomial `p` of degree `d` at an element `x` with `Q.ord x < 0` yields
order `d * Q.ord x`. -/
private theorem ord_aeval_monic_of_ord_neg {k F : Type*} [Field k] [Field F] [Algebra k F]
    (Q : Place k F) {x : F} (hx_neg : Q.ord x < 0) {p : Polynomial k} (hp : p.Monic) :
    Polynomial.aeval x p ≠ 0 ∧ Q.ord (Polynomial.aeval x p) = (p.natDegree : ℤ) * Q.ord x := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hx_neg; omega
  let d := p.natDegree
  have hsplit : Polynomial.aeval x p =
      x ^ d + ∑ i ∈ Finset.range d, algebraMap k F (p.coeff i) * x ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      hp.coeff_natDegree, map_one, one_mul, add_comm]
  have htail_ge : ∀ s : Finset ℕ, (∀ i ∈ s, i < d) →
      (∑ i ∈ s, algebraMap k F (p.coeff i) * x ^ i) = 0 ∨
        ((d : ℤ) - 1) * Q.ord x ≤ Q.ord (∑ i ∈ s, algebraMap k F (p.coeff i) * x ^ i) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => left; simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have ha_lt : a < d := hs a (Finset.mem_cons_self a s)
      have ha_term : algebraMap k F (p.coeff a) * x ^ a = 0 ∨
          ((d : ℤ) - 1) * Q.ord x ≤ Q.ord (algebraMap k F (p.coeff a) * x ^ a) := by
        by_cases hc0 : p.coeff a = 0
        · left; simp [hc0]
        · right
          rw [Q.ord_mul ((map_ne_zero (algebraMap k F)).mpr hc0) (pow_ne_zero a hx_ne),
            Q.ord_algebraMap (p.coeff a), zero_add, Q.ord_pow]
          have : (a : ℤ) ≤ (d : ℤ) - 1 := by omega
          nlinarith
      rcases ha_term with ha0 | hao
      · rw [ha0, zero_add]; exact ih fun i hi ↦ hs i (Finset.mem_cons_of_mem hi)
      · rcases ih (fun i hi ↦ hs i (Finset.mem_cons_of_mem hi)) with hs0 | hso
        · rw [hs0, add_zero]; exact Or.inr hao
        · by_cases hsum0 : algebraMap k F (p.coeff a) * x ^ a +
              ∑ i ∈ s, algebraMap k F (p.coeff i) * x ^ i = 0
          · exact Or.inl hsum0
          · exact Or.inr (le_trans (le_min hao hso) (Q.min_ord_le_ord_add hsum0))
  have hlead_ne : x ^ d ≠ 0 := pow_ne_zero d hx_ne
  have hlead_ord : Q.ord (x ^ d) = (d : ℤ) * Q.ord x := Q.ord_pow x d
  rcases htail_ge (Finset.range d) (fun _ hi ↦ Finset.mem_range.mp hi) with h0 | htail_ord
  · rw [hsplit, h0, add_zero]; exact ⟨hlead_ne, hlead_ord⟩
  · by_cases ht0 : ∑ i ∈ Finset.range d, algebraMap k F (p.coeff i) * x ^ i = 0
    · rw [hsplit, ht0, add_zero]; exact ⟨hlead_ne, hlead_ord⟩
    · have hlt : Q.ord (x ^ d) <
          Q.ord (∑ i ∈ Finset.range d, algebraMap k F (p.coeff i) * x ^ i) := by
        rw [hlead_ord]; linarith
      have hsum_ne : Polynomial.aeval x p ≠ 0 := by
        intro h0
        have heq : x ^ d = -(∑ i ∈ Finset.range d, algebraMap k F (p.coeff i) * x ^ i) :=
          eq_neg_of_add_eq_zero_left (hsplit ▸ h0)
        have hord_eq : Q.ord (x ^ d) =
            Q.ord (∑ i ∈ Finset.range d, algebraMap k F (p.coeff i) * x ^ i) := by
          rw [heq, Q.ord_neg]
        omega
      refine ⟨hsum_ne, ?_⟩
      rw [hsplit, Q.ord_add_eq_min_of_ord_ne hlead_ne ht0 hlt.ne, min_eq_left hlt.le, hlead_ord]

/-- Evaluating any polynomial over `k` at `x ∈ P.integers` lands in `P.integers`. -/
private theorem aeval_mem_integers {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) {x : F} (hx : x ∈ P.integers) (p : Polynomial k) :
    Polynomial.aeval x p ∈ P.integers := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (P.algebraMap_mem_integers c) (pow_mem hx n)

/-- Given an effective finite divisor `K₁` (supported where `x₁ ∈ P.integers`), there exists a
monic polynomial `qPoly ∈ L[X]` whose evaluation at `x₁` vanishes at every `P ∈ K₁.support` to
order at least `K₁.coeff P`. -/
private theorem exists_monic_poly_vanishing_on_divisor {L F₁ : Type*} [Field L] [Field F₁]
    [Algebra L F₁] (hF₁ : IsFunctionField L F₁) {x₁ : F₁} (hx₁_tr : ¬ IsAlgebraic L x₁)
    {K₁ : Divisor L F₁} (hK₁0 : 0 ≤ K₁) (hK₁fin : ∀ P ∈ K₁.support, x₁ ∈ P.integers) :
    ∃ qPoly : Polynomial L, qPoly.Monic ∧
      ∀ P ∈ K₁.support, K₁.coeff P ≤ P.ord (Polynomial.aeval x₁ qPoly) := by
  classical
  have hP_minpoly : ∀ P : Place L F₁, x₁ ∈ P.integers →
      ∃ p : Polynomial L, p.Monic ∧ 1 ≤ P.ord (Polynomial.aeval x₁ p) := by
    intro P hPx
    have _ : FiniteDimensional L P.ResidueField := P.finiteDimensional_residueField hF₁
    let 𝔪P := IsLocalRing.maximalIdeal P.integers
    let resX : P.ResidueField := Ideal.Quotient.mk 𝔪P ⟨x₁, hPx⟩
    let p : Polynomial L := minpoly L resX
    have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral resX)
    have hne : Polynomial.aeval x₁ p ≠ 0 := fun h0 ↦ hx₁_tr ⟨p, hp_monic.ne_zero, h0⟩
    have hres0 : Ideal.Quotient.mk 𝔪P ⟨Polynomial.aeval x₁ p, aeval_mem_integers P hPx p⟩ = 0 := by
      have hcomm : ∀ q : Polynomial L,
          Ideal.Quotient.mk 𝔪P ⟨Polynomial.aeval x₁ q, aeval_mem_integers P hPx q⟩ =
            Polynomial.aeval resX q := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
          have h1 : (⟨Polynomial.aeval x₁ (q₁ + q₂), aeval_mem_integers P hPx (q₁ + q₂)⟩ :
              P.integers) =
              ⟨Polynomial.aeval x₁ q₁, aeval_mem_integers P hPx q₁⟩ +
              ⟨Polynomial.aeval x₁ q₂, aeval_mem_integers P hPx q₂⟩ := by
            apply Subtype.ext; exact map_add (Polynomial.aeval x₁) q₁ q₂
          rw [h1, map_add, ih₁, ih₂, map_add]; rfl
        | monomial n c =>
          have h1 : (⟨Polynomial.aeval x₁ (Polynomial.monomial n c),
              aeval_mem_integers P hPx _⟩ : P.integers) =
              algebraMap L P.integers c * (⟨x₁, hPx⟩ : P.integers) ^ n := by
            apply Subtype.ext; simp [Polynomial.aeval_monomial]
          rw [h1, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
      rw [hcomm p]; exact minpoly.aeval L resX
    exact ⟨p, hp_monic,
      ((mem_maximalIdeal_iff_ord_pos P _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hres0)).resolve_left
        hne⟩
  let p_at : Place L F₁ → Polynomial L := fun P ↦
    if hP : x₁ ∈ P.integers then Classical.choose (hP_minpoly P hP) else 1
  have hp_at_monic : ∀ P ∈ K₁.support, (p_at P).Monic := fun P hP ↦ by
    simp only [p_at, hK₁fin P hP, ↓reduceDIte]
    exact (Classical.choose_spec (hP_minpoly P (hK₁fin P hP))).1
  have hp_at_ord : ∀ P ∈ K₁.support, 1 ≤ P.ord (Polynomial.aeval x₁ (p_at P)) := fun P hP ↦ by
    simp only [p_at, hK₁fin P hP, ↓reduceDIte]
    exact (Classical.choose_spec (hP_minpoly P (hK₁fin P hP))).2
  let qPoly : Polynomial L := ∏ P ∈ K₁.support, p_at P ^ (K₁.coeff P).toNat
  refine ⟨qPoly, Polynomial.monic_prod_of_monic _ _ fun P hP ↦ (hp_at_monic P hP).pow _, ?_⟩
  intro P hP
  have hprod_ne : ∀ Q ∈ K₁.support, Polynomial.aeval x₁ (p_at Q ^ (K₁.coeff Q).toNat) ≠ 0 := by
    intro Q hQ h0
    exact hx₁_tr ⟨_, ((hp_at_monic Q hQ).pow _).ne_zero, h0⟩
  have hord_prod : ∀ s : Finset (Place L F₁), s ⊆ K₁.support →
      P.ord (Polynomial.aeval x₁ (∏ Q ∈ s, p_at Q ^ (K₁.coeff Q).toNat)) =
        ∑ Q ∈ s, P.ord (Polynomial.aeval x₁ (p_at Q ^ (K₁.coeff Q).toNat)) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons Q s hQs ih =>
      rw [Finset.prod_cons, map_mul, Finset.sum_cons]
      have hQne := hprod_ne Q (hs (Finset.mem_cons_self Q s))
      have hsne : Polynomial.aeval x₁ (∏ Q' ∈ s, p_at Q' ^ (K₁.coeff Q').toNat) ≠ 0 := by
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun Q' hQ' ↦ hprod_ne Q' (hs (Finset.mem_cons_of_mem hQ'))
      rw [P.ord_mul hQne hsne, ih fun Q' hQ' ↦ hs (Finset.mem_cons_of_mem hQ')]
  rw [hord_prod K₁.support (Finset.Subset.refl _)]
  have hterm_nn : ∀ Q ∈ K₁.support,
      0 ≤ P.ord (Polynomial.aeval x₁ (p_at Q ^ (K₁.coeff Q).toNat)) := fun Q _ ↦
    P.mem_integers_iff_ord_nonneg.mp (aeval_mem_integers P (hK₁fin P hP) _)
  have hsingle : P.ord (Polynomial.aeval x₁ (p_at P ^ (K₁.coeff P).toNat)) ≤
      ∑ Q ∈ K₁.support, P.ord (Polynomial.aeval x₁ (p_at Q ^ (K₁.coeff Q).toNat)) :=
    Finset.single_le_sum hterm_nn hP
  have hP_ge : K₁.coeff P ≤ P.ord (Polynomial.aeval x₁ (p_at P ^ (K₁.coeff P).toNat)) := by
    rw [map_pow, P.ord_pow]
    have h1 := hp_at_ord P hP
    have h2 : ((K₁.coeff P).toNat : ℤ) = K₁.coeff P := Int.toNat_of_nonneg (hK₁0 P)
    nlinarith
  omega

/-- Along a genus-preserving linearly disjoint extension with equal pole degree for `x₁`, the
finite coordinate ring `R'` is spanned over `L'` by `ι '' R₁`. -/
private theorem holomorphyRing_span_of_equal_genus {L F₁ L' F' : Type*} [Field L] [Field F₁]
    [Algebra L F₁] [Field L'] [Field F'] [Algebra L' F']
    (hF₁ : IsFunctionField L F₁) (hex₁ : IsIntegrallyClosedIn L F₁)
    (hF' : IsFunctionField L' F') (hex' : IsIntegrallyClosedIn L' F')
    {g : ℕ} (hg₁ : genus L F₁ = g) (hg' : genus L' F' = g)
    (φ : L →+* L') (ι : F₁ →+* F')
    (hι_alg : ∀ c : L, ι (algebraMap L F₁ c) = algebraMap L' F' (φ c))
    (hdisj : ∀ {n : ℕ} {b : Fin n → F₁}, LinearIndependent L b →
      LinearIndependent L' (fun i ↦ ι (b i)))
    {x₁ : F₁} (hx₁_tr : ¬ IsAlgebraic L x₁)
    (hdeg_eq : (Divisor.poles hF' (Units.mk0 (ι x₁)
        ((map_ne_zero ι).mpr fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)))).degree =
      (Divisor.poles hF₁ (Units.mk0 x₁ fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero))).degree) :
    let R₁ := holomorphyRing {P : Place L F₁ | x₁ ∈ P.integers}
    let R' := holomorphyRing {Q : Place L' F' | ι x₁ ∈ Q.integers}
    (∀ f : F₁, f ∈ R₁ → ι f ∈ R') ∧
    (∀ (m : ℕ) (f : F₁),
      f ∈ riemannRochSpace (m • Divisor.poles hF₁
        (Units.mk0 x₁ fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero))) →
      ι f ∈ riemannRochSpace (m • Divisor.poles hF'
        (Units.mk0 (ι x₁) ((map_ne_zero ι).mpr fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero))))) ∧
    (∀ z ∈ R', z ∈ Submodule.span L' (ι '' (R₁ : Set F₁))) := by
  classical
  intro R₁ R'
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)
  have hx'_ne : ι x₁ ≠ 0 := (map_ne_zero ι).mpr hx₁_ne
  have hι_R : ∀ f : F₁, f ∈ R₁ → ι f ∈ R' := by
    intro f hf
    change ι f ∈ holomorphyRing {Q : Place L' F' | ι x₁ ∈ Q.integers}
    rw [← restrictScalars_integralClosure_adjoin_eq_holomorphyRing hF' (ι x₁)]
    exact isIntegral_map_holomorphyRing_setOf_mem hF₁
      (R := Algebra.adjoin L' {ι x₁}) (S := F') (ι.comp R₁.val.toRingHom)
      (fun c ↦ by
        change IsIntegral (Algebra.adjoin L' {ι x₁}) (ι (algebraMap L F₁ c))
        rw [hι_alg c]
        exact isIntegral_algebraMap (x := algebraMap L' (Algebra.adjoin L' {ι x₁}) (φ c)))
      (by
        change IsIntegral (Algebra.adjoin L' {ι x₁}) (ι x₁)
        exact isIntegral_algebraMap
          (x := (⟨ι x₁, Algebra.subset_adjoin (Set.mem_singleton (ι x₁))⟩ :
            Algebra.adjoin L' {ι x₁})))
      ⟨f, hf⟩
  have hι_Rinv : ∀ f : F₁, f ∈ integralClosure (Algebra.adjoin L {x₁⁻¹}) F₁ →
      ι f ∈ integralClosure (Algebra.adjoin L' {(ι x₁)⁻¹}) F' := by
    intro f hf
    exact isIntegral_map_holomorphyRing_setOf_mem hF₁
      (R := Algebra.adjoin L' {(ι x₁)⁻¹}) (S := F')
      (ι.comp (holomorphyRing {P : Place L F₁ | x₁⁻¹ ∈ P.integers}).val.toRingHom)
      (fun c ↦ by
        change IsIntegral (Algebra.adjoin L' {(ι x₁)⁻¹}) (ι (algebraMap L F₁ c))
        rw [hι_alg c]
        exact isIntegral_algebraMap (x := algebraMap L' (Algebra.adjoin L' {(ι x₁)⁻¹}) (φ c)))
      (by
        change IsIntegral (Algebra.adjoin L' {(ι x₁)⁻¹}) (ι x₁⁻¹)
        rw [map_inv₀]
        exact isIntegral_algebraMap
          (x := (⟨(ι x₁)⁻¹, Algebra.subset_adjoin (Set.mem_singleton (ι x₁)⁻¹)⟩ :
            Algebra.adjoin L' {(ι x₁)⁻¹})))
      ⟨f, mem_holomorphyRing_iff.mpr ((mem_integralClosure_adjoin_iff hF₁).mp hf)⟩
  have hι_poles : ∀ (m : ℕ) (f : F₁),
      f ∈ riemannRochSpace (m • Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)) →
      ι f ∈ riemannRochSpace (m • Divisor.poles hF' (Units.mk0 (ι x₁) hx'_ne)) := by
    intro m f hf
    rw [mem_riemannRochSpace_nsmul_poles_iff hF₁ hx₁_ne] at hf
    rw [mem_riemannRochSpace_nsmul_poles_iff hF' hx'_ne]
    refine ⟨?_, ?_⟩
    · rw [mem_integralClosure_adjoin_iff hF']
      exact mem_holomorphyRing_iff.mp
        (hι_R f (mem_holomorphyRing_iff.mpr ((mem_integralClosure_adjoin_iff hF₁).mp hf.1)))
    · have hinv := hι_Rinv (x₁⁻¹ ^ m * f) hf.2
      rwa [map_mul, map_pow, map_inv₀] at hinv
  refine ⟨hι_R, hι_poles, fun z hz ↦ ?_⟩
  have h_ex_m : ∃ m : ℕ, 2 * g ≤ m ∧
      z ∈ riemannRochSpace (m • Divisor.poles hF' (Units.mk0 (ι x₁) hx'_ne)) := by
    let poles_supp := (Divisor.poles hF' (Units.mk0 (ι x₁) hx'_ne)).support
    let m : ℕ := max (2 * g) (poles_supp.sup fun Q ↦ (-Q.ord z).toNat)
    refine ⟨m, le_max_left _ _, ?_⟩
    by_cases hz0 : z = 0
    · rw [hz0]; exact (riemannRochSpace _).zero_mem
    · rw [mem_riemannRochSpace_iff_neg_le_ord hz0]
      intro Q
      by_cases hQx : ι x₁ ∈ Q.integers
      · have h0 := Q.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp hz) Q hQx)
        have hx0 := Q.mem_integers_iff_ord_nonneg.mp hQx
        rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles, Units.val_mk0,
          max_eq_right (by omega : -Q.ord (ι x₁) ≤ 0), mul_zero, neg_zero]
        exact h0
      · have hxneg : Q.ord (ι x₁) < 0 := by
          by_contra hge; exact hQx (Q.mem_integers_iff_ord_nonneg.mpr (by omega))
        have hQmem : Q ∈ poles_supp := by
          rw [WeilDivisor.mem_support_iff, Divisor.coeff_poles, Units.val_mk0]
          have : 0 < -Q.ord (ι x₁) := by omega
          rw [max_eq_left (le_of_lt this)]; omega
        have hle_m : (-Q.ord z).toNat ≤ m :=
          le_trans (Finset.le_sup (f := fun Q ↦ (-Q.ord z).toNat) hQmem) (le_max_right _ _)
        rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles, Units.val_mk0,
          max_eq_left (by omega : 0 ≤ -Q.ord (ι x₁))]
        have h1 : (1 : ℤ) ≤ -Q.ord (ι x₁) := by omega
        have h2 : (m : ℤ) ≤ (m : ℤ) * (-Q.ord (ι x₁)) :=
          le_mul_of_one_le_right (Nat.cast_nonneg m) h1
        omega
  obtain ⟨m, hm2g, hzm⟩ := h_ex_m
  let D₁ := m • Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)
  let D' := m • Divisor.poles hF' (Units.mk0 (ι x₁) hx'_ne)
  have hdeg_pos : 1 ≤ (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree := by
    rw [Divisor.degree_poles hF₁ (Units.mk0 x₁ hx₁_ne) hx₁_tr]
    have _ : FiniteDimensional L⟮x₁⟯ F₁ := hF₁.finiteDimensional_adjoin hx₁_tr
    exact_mod_cast Module.finrank_pos (R := L⟮x₁⟯) (M := F₁)
  have hdeg1_big : 2 * (g : ℤ) - 2 < D₁.degree := by
    change 2 * (g : ℤ) - 2 < Divisor.degree (m • Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne))
    rw [map_nsmul, nsmul_eq_mul]
    have : (m : ℤ) ≤ (m : ℤ) * (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hdeg_pos
    omega
  have hdeg'_eq : D'.degree = D₁.degree := by
    change Divisor.degree (m • _) = Divisor.degree (m • _)
    rw [map_nsmul, map_nsmul, hdeg_eq]
  have hdim_eq : Divisor.dim D' = Divisor.dim D₁ := by
    obtain ⟨W₁, hW₁⟩ := exists_isRiemannRochDivisor hF₁ hex₁
    obtain ⟨W', hW'⟩ := exists_isRiemannRochDivisor hF' hex'
    rw [hg₁] at hW₁; rw [hg'] at hW'
    have h1 := Divisor.isRiemannRochDivisor_iff.mp hW₁ D₁
    have h2 := Divisor.isRiemannRochDivisor_iff.mp hW' D'
    have hz1 : Divisor.dim (W₁ - D₁) = 0 :=
      dim_eq_zero_of_degree_lt_zero hF₁ (by
        rw [Divisor.degree_sub, hW₁.degree_eq hF₁ hex₁]; omega)
    have hz2 : Divisor.dim (W' - D') = 0 :=
      dim_eq_zero_of_degree_lt_zero hF' (by
        rw [Divisor.degree_sub, hW'.degree_eq hF' hex', hdeg'_eq]; omega)
    rw [hz1] at h1
    rw [hz2, hdeg'_eq] at h2
    omega
  have _ : FiniteDimensional L ↥(riemannRochSpace D₁) := finiteDimensional_riemannRochSpace hF₁ D₁
  have _ : FiniteDimensional L' ↥(riemannRochSpace D') := finiteDimensional_riemannRochSpace hF' D'
  let b₁ := Module.finBasis L ↥(riemannRochSpace D₁)
  let N := Module.finrank L ↥(riemannRochSpace D₁)
  have hli_b₁ : LinearIndependent L (fun j : Fin N ↦ (b₁ j : F₁)) :=
    b₁.linearIndependent.map' (riemannRochSpace D₁).subtype (Submodule.ker_subtype _)
  have hli_ι : LinearIndependent L' (fun j : Fin N ↦ ι (b₁ j : F₁)) := hdisj hli_b₁
  let S_span : Submodule L' F' := Submodule.span L' (Set.range fun j : Fin N ↦ ι (b₁ j : F₁))
  have hS_le : S_span ≤ riemannRochSpace D' := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact hι_poles m (b₁ j).1 (b₁ j).2
  have hS_eq : S_span = riemannRochSpace D' := by
    refine Submodule.eq_of_le_of_finrank_eq hS_le ?_
    rw [finrank_span_eq_card hli_ι, Fintype.card_fin]
    change Module.finrank L ↥(riemannRochSpace D₁) = Module.finrank L' ↥(riemannRochSpace D')
    rw [← Divisor.dim_def, ← Divisor.dim_def]
    exact hdim_eq.symm
  have hzS : z ∈ S_span := hS_eq.symm ▸ hzm
  refine Submodule.span_mono ?_ hzS
  rintro _ ⟨j, rfl⟩
  refine ⟨(b₁ j).1, ?_, rfl⟩
  exact mem_holomorphyRing_iff.mpr ((mem_integralClosure_adjoin_iff hF₁).mp
    ((mem_riemannRochSpace_nsmul_poles_iff hF₁ hx₁_ne m (b₁ j).1).mp (b₁ j).2).1)

/-- Bounding the dimension of the pushed-forward quotient ring `R' ⧸ Ideal.span (ιR '' I₁)` when
`R'` is spanned over `L'` by `ι '' R₁`. -/
private theorem finrank_quot_pushforward_le {L F₁ L' F' : Type*} [Field L] [Field F₁]
    [Algebra L F₁] [Field L'] [Field F'] [Algebra L' F']
    (φ : L →+* L') (ι : F₁ →+* F')
    (hι_alg : ∀ c : L, ι (algebraMap L F₁ c) = algebraMap L' F' (φ c))
    (R₁ : Subalgebra L F₁) (R' : Subalgebra L' F')
    (hι_R : ∀ f : F₁, f ∈ R₁ → ι f ∈ R')
    (hR'_span : ∀ z ∈ R', z ∈ Submodule.span L' (ι '' (R₁ : Set F₁)))
    (I₁ : Ideal R₁) [FiniteDimensional L (R₁ ⧸ I₁)] :
    let ιR : R₁ →+* R' :=
      { toFun := fun f ↦ ⟨ι f.1, hι_R f.1 f.2⟩
        map_one' := Subtype.ext (map_one ι)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
        map_zero' := Subtype.ext (map_zero ι)
        map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _) }
    let I' : Ideal R' := Ideal.span (ιR '' (I₁ : Set R₁))
    FiniteDimensional L' (R' ⧸ I') ∧
      Module.finrank L' (R' ⧸ I') ≤ Module.finrank L (R₁ ⧸ I₁) := by
  classical
  intro ιR I'
  let bQ := Module.finBasis L (R₁ ⧸ I₁)
  let NQ := Module.finrank L (R₁ ⧸ I₁)
  choose repQ hrepQ using fun j : Fin NQ ↦ Ideal.Quotient.mk_surjective (bQ j)
  have hmem_R' : ∀ y ∈ Submodule.span L' (ι '' (R₁ : Set F₁)), y ∈ R' := fun y hy ↦ by
    refine Submodule.span_induction (fun _ ⟨f, hf, h⟩ ↦ h ▸ hι_R f hf) R'.zero_mem
      (fun _ _ _ _ ha hb ↦ R'.add_mem ha hb) (fun c _ _ ha ↦ R'.smul_mem ha c) hy
  let lc : (Fin NQ → L') →ₗ[L'] (R' ⧸ I') :=
    Fintype.linearCombination L' fun j : Fin NQ ↦ Ideal.Quotient.mk I' (ιR (repQ j))
  have hsurj : Function.Surjective lc := by
    intro q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hind : ∀ y (hy : y ∈ Submodule.span L' (ι '' (R₁ : Set F₁))),
        Ideal.Quotient.mk I' ⟨y, hmem_R' y hy⟩ ∈ LinearMap.range lc := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨f, hfR, rfl⟩ := hy
        have hdecomp : Ideal.Quotient.mk I₁ ⟨f, hfR⟩ =
            ∑ j : Fin NQ, bQ.repr (Ideal.Quotient.mk I₁ ⟨f, hfR⟩) j • bQ j :=
          (bQ.sum_repr _).symm
        have hdiff : (⟨f, hfR⟩ : R₁) -
            ∑ j : Fin NQ, algebraMap L R₁ (bQ.repr (Ideal.Quotient.mk I₁ ⟨f, hfR⟩) j) * repQ j ∈
            I₁ := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
          have hterms : ∀ j : Fin NQ,
              Ideal.Quotient.mk I₁
                (algebraMap L R₁ (bQ.repr (Ideal.Quotient.mk I₁ ⟨f, hfR⟩) j) * repQ j) =
              bQ.repr (Ideal.Quotient.mk I₁ ⟨f, hfR⟩) j • bQ j := fun j ↦ by
            rw [map_mul, hrepQ j, Algebra.smul_def]; rfl
          rw [Finset.sum_congr rfl fun j _ ↦ hterms j, ← hdecomp, sub_self]
        have hι_diff : ιR ⟨f, hfR⟩ -
            ∑ j : Fin NQ, algebraMap L' R' (φ (bQ.repr (Ideal.Quotient.mk I₁ ⟨f, hfR⟩) j)) *
              ιR (repQ j) ∈ I' := by
          have hmem : ιR ((⟨f, hfR⟩ : R₁) -
              ∑ j : Fin NQ, algebraMap L R₁ (bQ.repr (Ideal.Quotient.mk I₁ ⟨f, hfR⟩) j) * repQ j) ∈
              I' := Ideal.subset_span ⟨_, hdiff, rfl⟩
          have heq : ιR ((⟨f, hfR⟩ : R₁) -
              ∑ j : Fin NQ, algebraMap L R₁ (bQ.repr (Ideal.Quotient.mk I₁ ⟨f, hfR⟩) j) * repQ j) =
              ιR ⟨f, hfR⟩ -
              ∑ j : Fin NQ, algebraMap L' R' (φ (bQ.repr (Ideal.Quotient.mk I₁ ⟨f, hfR⟩) j)) *
                ιR (repQ j) := by
            rw [map_sub, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul]
            congr 1
            apply Subtype.ext
            exact hι_alg _
          rwa [heq] at hmem
        refine ⟨fun j ↦ φ (bQ.repr (Ideal.Quotient.mk I₁ ⟨f, hfR⟩) j), ?_⟩
        rw [Fintype.linearCombination_apply]
        symm
        rw [← sub_eq_zero]
        have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hι_diff
        rw [map_sub, map_sum] at h0
        refine (congrArg (Ideal.Quotient.mk I' (⟨ι f, hι_R f hfR⟩ : R') - ·)
          (Finset.sum_congr rfl fun j _ ↦ ?_)).symm.trans h0
        rw [map_mul, Algebra.smul_def]; rfl
      | zero =>
        have : (⟨0, hmem_R' 0 (Submodule.zero_mem _)⟩ : R') = 0 := rfl
        rw [this, map_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
        have : (⟨y₁ + y₂, hmem_R' _ (Submodule.add_mem _ hy₁ hy₂)⟩ : R') =
            ⟨y₁, hmem_R' y₁ hy₁⟩ + ⟨y₂, hmem_R' y₂ hy₂⟩ := rfl
        rw [this, map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c y hy ih =>
        have h1 : (⟨c • y, hmem_R' _ (Submodule.smul_mem _ c hy)⟩ : R') =
            algebraMap L' R' c * ⟨y, hmem_R' y hy⟩ := Subtype.ext (Algebra.smul_def c y)
        rw [h1, map_mul]
        have hsm : Ideal.Quotient.mk I' (algebraMap L' R' c) *
              Ideal.Quotient.mk I' ⟨y, hmem_R' y hy⟩ =
            c • Ideal.Quotient.mk I' ⟨y, hmem_R' y hy⟩ := (Algebra.smul_def c _).symm
        rw [hsm]
        exact Submodule.smul_mem _ c ih
    exact hind z.1 (hR'_span z.1 z.2)
  have hfd_quot' : FiniteDimensional L' (R' ⧸ I') := Module.Finite.of_surjective lc hsurj
  have hle : Module.finrank L' (R' ⧸ I') ≤ NQ := by
    have h1 := LinearMap.finrank_le_finrank_of_surjective hsurj
    rwa [Module.finrank_fin_fun] at h1
  exact ⟨hfd_quot', hle⟩

/-- **Canonical divisor pushforward along a genus-preserving, linearly disjoint base change**:
if `F₁ / L` and `F' / L'` both have genus `g ≥ 1` with exact constants, `ι : F₁ →+* F'` extends
`φ : L →+* L'` linearly disjointly, `x₁` is transcendental with `deg(poles(ι x₁)) = deg(poles x₁)`,
and `K₁` is an effective canonical divisor of `F₁ / L` supported on finite places (for `x₁`), then
there exists a canonical divisor `K'` of `F' / L'` containing `ι ω` for every `ω ∈ L(K₁)`. -/
theorem exists_canonical_baseChange {L F₁ L' F' : Type*} [Field L] [Field F₁] [Algebra L F₁]
    [Field L'] [Field F'] [Algebra L' F']
    (hF₁ : IsFunctionField L F₁) (hex₁ : IsIntegrallyClosedIn L F₁)
    (hF' : IsFunctionField L' F') (hex' : IsIntegrallyClosedIn L' F')
    {g : ℕ} (hg₁ : genus L F₁ = g) (hg' : genus L' F' = g) (hg1 : 1 ≤ g)
    (φ : L →+* L') (ι : F₁ →+* F')
    (hι_alg : ∀ c : L, ι (algebraMap L F₁ c) = algebraMap L' F' (φ c))
    (hdisj : ∀ {n : ℕ} {b : Fin n → F₁}, LinearIndependent L b →
      LinearIndependent L' (fun i ↦ ι (b i)))
    {x₁ : F₁} (hx₁_tr : ¬ IsAlgebraic L x₁)
    (hdeg_eq : (Divisor.poles hF' (Units.mk0 (ι x₁)
        ((map_ne_zero ι).mpr fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)))).degree =
      (Divisor.poles hF₁ (Units.mk0 x₁ fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero))).degree)
    {K₁ : Divisor L F₁} (hK₁ : K₁.IsRiemannRochDivisor g) (hK₁0 : 0 ≤ K₁)
    (hK₁fin : ∀ P ∈ K₁.support, x₁ ∈ P.integers) :
    ∃ K' : Divisor L' F', K'.IsRiemannRochDivisor g ∧
      ∀ ω ∈ riemannRochSpace K₁, ι ω ∈ riemannRochSpace K' := by
  classical
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)
  have hx'_ne : ι x₁ ≠ 0 := (map_ne_zero ι).mpr hx₁_ne
  have hx'_tr : ¬ IsAlgebraic L' (ι x₁) := by
    intro halg
    have hdeg0 : (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree = 0 := by
      rw [← hdeg_eq]
      have hfin : ∀ P : Place L' F', ι x₁ ∈ P.integers :=
        (Place.mem_algebraicClosure_iff_forall_mem_integers hF').mp
          (mem_algebraicClosure_iff.mpr halg)
      have hemp : (Divisor.poles hF' (Units.mk0 (ι x₁) hx'_ne)).support = ∅ := by
        ext P
        simp only [WeilDivisor.mem_support_iff, Divisor.coeff_poles, Units.val_mk0,
          Finset.notMem_empty, iff_false, not_not]
        have h0 := P.mem_integers_iff_ord_nonneg.mp (hfin P)
        exact max_eq_right (by omega)
      rw [Divisor.degree_eq_sum_support, hemp, Finset.sum_empty]
    rw [Divisor.degree_poles hF₁ (Units.mk0 x₁ hx₁_ne) hx₁_tr] at hdeg0
    have _ : FiniteDimensional L⟮x₁⟯ F₁ := hF₁.finiteDimensional_adjoin hx₁_tr
    have hpos : 0 < Module.finrank L⟮x₁⟯ F₁ := Module.finrank_pos
    exact absurd (Int.ofNat_eq_zero.mp hdeg0) (Nat.ne_of_gt hpos)
  obtain ⟨hι_R, hι_poles, hR'_span⟩ :=
    holomorphyRing_span_of_equal_genus hF₁ hex₁ hF' hex' hg₁ hg' φ ι hι_alg hdisj hx₁_tr hdeg_eq
  let R₁ := holomorphyRing {P : Place L F₁ | x₁ ∈ P.integers}
  let R' := holomorphyRing {Q : Place L' F' | ι x₁ ∈ Q.integers}
  let I₁ : Ideal R₁ :=
    { carrier := {f : R₁ | ∀ P ∈ K₁.support, f.1 = 0 ∨ K₁.coeff P ≤ P.ord f.1}
      add_mem' := fun {f g} hf hg P hP ↦ by
        by_cases h0 : f.1 + g.1 = 0
        · exact Or.inl h0
        · right
          rcases hf P hP with hf0 | hfo
          · have hg_ne : g.1 ≠ 0 := by rw [hf0, zero_add] at h0; exact h0
            change K₁.coeff P ≤ P.ord (f.1 + g.1)
            rw [hf0, zero_add]; exact (hg P hP).resolve_left hg_ne
          · rcases hg P hP with hg0 | hgo
            · change K₁.coeff P ≤ P.ord (f.1 + g.1)
              rw [hg0, add_zero]; exact hfo
            · exact le_trans (le_min hfo hgo) (P.min_ord_le_ord_add h0)
      zero_mem' := fun _ _ ↦ Or.inl rfl
      smul_mem' := fun r {f} hf P hP ↦ by
        by_cases h0 : r.1 * f.1 = 0
        · exact Or.inl h0
        · right
          have hr0 : r.1 ≠ 0 := left_ne_zero_of_mul h0
          have hf0 : f.1 ≠ 0 := right_ne_zero_of_mul h0
          change K₁.coeff P ≤ P.ord (r.1 * f.1)
          rw [P.ord_mul hr0 hf0]
          have hro : 0 ≤ P.ord r.1 :=
            P.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp r.2) P (hK₁fin P hP))
          have hfo : K₁.coeff P ≤ P.ord f.1 := (hf P hP).resolve_left hf0
          omega }
  obtain ⟨hfd_I₁, hfr_I₁⟩ := finrank_holomorphyRing_quot_eq hF₁ hex₁ hx₁_tr hK₁0 hK₁fin
  have _ : FiniteDimensional L (R₁ ⧸ I₁) := hfd_I₁
  have hdegK₁ : K₁.degree = 2 * (g : ℤ) - 2 := hK₁.degree_eq hF₁ hex₁
  have hfr_I₁_eq : Module.finrank L (R₁ ⧸ I₁) = 2 * g - 2 := by
    rw [hfr_I₁, hdegK₁]; omega
  let ιR : R₁ →+* R' :=
    { toFun := fun f ↦ ⟨ι f.1, hι_R f.1 f.2⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _) }
  let I' : Ideal R' := Ideal.span (ιR '' (I₁ : Set R₁))
  obtain ⟨hfd_quot', hfr_quot'_le'⟩ :=
    finrank_quot_pushforward_le φ ι hι_alg R₁ R' hι_R hR'_span I₁
  have hfr_quot'_le : Module.finrank L' (R' ⧸ I') ≤ 2 * g - 2 :=
    le_trans hfr_quot'_le' (le_of_eq hfr_I₁_eq)
  obtain ⟨qPoly, hqPoly_monic, hqPoly_ord⟩ :=
    exists_monic_poly_vanishing_on_divisor hF₁ hx₁_tr hK₁0 hK₁fin
  have hqPoly_eval_ne : Polynomial.aeval x₁ qPoly ≠ 0 :=
    fun h0 ↦ hx₁_tr ⟨qPoly, hqPoly_monic.ne_zero, h0⟩
  have hqPoly_R : Polynomial.aeval x₁ qPoly ∈ R₁ :=
    mem_holomorphyRing_iff.mpr fun P hPx ↦ aeval_mem_integers P hPx qPoly
  let h₀ : R₁ := ⟨Polynomial.aeval x₁ qPoly, hqPoly_R⟩
  have hqPoly_I₁ : h₀ ∈ I₁ := fun P hP ↦ Or.inr (hqPoly_ord P hP)
  have hιh₀_ne : ι h₀.1 ≠ 0 := (map_ne_zero ι).mpr hqPoly_eval_ne
  have hιh₀_I' : ιR h₀ ∈ I' := Ideal.subset_span ⟨h₀, hqPoly_I₁, rfl⟩
  let S' : Finset (Place L' F') :=
    (Divisor.principal hF' (Units.mk0 (ι h₀.1) hιh₀_ne)).support.filter fun Q ↦ ι x₁ ∈ Q.integers
  have hS'_fin : ∀ Q ∈ S', ι x₁ ∈ Q.integers := fun Q hQ ↦ (Finset.mem_filter.mp hQ).2
  let k' : Place L' F' → ℕ := fun Q ↦
    sInf {m : ℕ | ∃ f : R', f ∈ I' ∧ f.1 ≠ 0 ∧ (m : ℤ) = Q.ord f.1}
  have hk'_ne : ∀ Q ∈ S',
      ({m : ℕ | ∃ f : R', f ∈ I' ∧ f.1 ≠ 0 ∧ (m : ℤ) = Q.ord f.1}).Nonempty := by
    intro Q hQ
    have hord0 : 0 ≤ Q.ord (ι h₀.1) :=
      Q.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp (ιR h₀).2) Q (hS'_fin Q hQ))
    exact ⟨(Q.ord (ι h₀.1)).toNat, ιR h₀, hιh₀_I', hιh₀_ne, Int.toNat_of_nonneg hord0⟩
  have hk'_le : ∀ f ∈ I', ∀ Q ∈ S', f.1 = 0 ∨ (k' Q : ℤ) ≤ Q.ord f.1 := by
    intro f hf Q hQ
    by_cases hf0 : f.1 = 0
    · exact Or.inl hf0
    · right
      have hord0 : 0 ≤ Q.ord f.1 :=
        Q.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp f.2) Q (hS'_fin Q hQ))
      have hmem : (Q.ord f.1).toNat ∈
          {m : ℕ | ∃ f : R', f ∈ I' ∧ f.1 ≠ 0 ∧ (m : ℤ) = Q.ord f.1} :=
        ⟨f, hf, hf0, Int.toNat_of_nonneg hord0⟩
      have hle : k' Q ≤ (Q.ord f.1).toNat := Nat.sInf_le hmem
      have hcast : ((Q.ord f.1).toNat : ℤ) = Q.ord f.1 := Int.toNat_of_nonneg hord0
      omega
  let K' : Divisor L' F' := ∑ Q ∈ S', (k' Q : ℤ) • WeilDivisor.ofPoint Q
  have hdegK'_le : K'.degree ≤ 2 * (g : ℤ) - 2 := by
    have hdeg_eq' : K'.degree = ∑ Q ∈ S', (k' Q : ℤ) * (Q.degree : ℤ) := by
      simp only [K', map_sum, map_zsmul, Divisor.degree_ofPoint, smul_eq_mul]
    have hsum_le := finrank_holomorphyRing_quot_ge hF' hex' hx'_tr S' hS'_fin k' I' hk'_le hfd_quot'
    rw [hdeg_eq']
    have hcast : ((∑ Q ∈ S', k' Q * Q.degree : ℕ) : ℤ) =
        ∑ Q ∈ S', (k' Q : ℤ) * (Q.degree : ℤ) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun Q _ ↦ by rw [Nat.cast_mul]
    have hle_nat : ∑ Q ∈ S', k' Q * Q.degree ≤ 2 * g - 2 := le_trans hsum_le hfr_quot'_le
    have h2g : ((2 * g - 2 : ℕ) : ℤ) = 2 * (g : ℤ) - 2 := by omega
    rw [← hcast, ← h2g]
    exact_mod_cast hle_nat
  have hι_aeval : ∀ p : Polynomial L,
      ι (Polynomial.aeval x₁ p) = Polynomial.aeval (ι x₁) (p.map φ) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.map_add, ih₁, ih₂]
    | monomial n a =>
      simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow, hι_alg]
  have hω_mem : ∀ ω ∈ riemannRochSpace K₁, ι ω ∈ riemannRochSpace K' := by
    intro ω hω
    by_cases hιω0 : ι ω = 0
    · rw [hιω0]; exact (riemannRochSpace _).zero_mem
    · rw [mem_riemannRochSpace_iff_neg_le_ord hιω0]
      intro Q
      have hω0 : ω ≠ 0 := fun h0 ↦ hιω0 (by rw [h0, map_zero])
      have hK'_coeff : K'.coeff Q = if Q ∈ S' then (k' Q : ℤ) else 0 := by
        have hsum_coeff : ∀ s : Finset (Place L' F'),
            (∑ Q' ∈ s, (k' Q' : ℤ) • WeilDivisor.ofPoint Q').coeff Q =
              ∑ Q' ∈ s, ((k' Q' : ℤ) • WeilDivisor.ofPoint Q').coeff Q := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, WeilDivisor.coeff_add, ih]
        rw [show K'.coeff Q = ∑ Q' ∈ S', ((k' Q' : ℤ) • WeilDivisor.ofPoint Q').coeff Q from
          hsum_coeff S']
        by_cases hQS : Q ∈ S'
        · simp only [hQS, ↓reduceIte]
          rw [Finset.sum_eq_single Q]
          · simp [WeilDivisor.coeff_ofPoint_self]
          · intro Q' _ hne
            simp [WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hne)]
          · intro hnot; exact absurd hQS hnot
        · simp only [hQS, ↓reduceIte]
          refine Finset.sum_eq_zero fun Q' hQ' ↦ ?_
          have hne : Q ≠ Q' := fun h ↦ hQS (h ▸ hQ')
          simp [WeilDivisor.coeff_ofPoint_of_ne hne]
      rw [hK'_coeff]
      have hω_mul_I₁ : ∀ h : R₁, h ∈ I₁ → ω * h.1 ∈ R₁ := fun h hh ↦
        mem_holomorphyRing_iff.mpr fun P hPx ↦ by
          by_cases hprod0 : ω * h.1 = 0
          · rw [hprod0]; exact P.integers.zero_mem
          · have hh0 : h.1 ≠ 0 := right_ne_zero_of_mul hprod0
            rw [P.mem_integers_iff_ord_nonneg, P.ord_mul hω0 hh0]
            by_cases hPK : P ∈ K₁.support
            · have h1 := (mem_riemannRochSpace_iff_neg_le_ord hω0).mp hω P
              have h2 := (hh P hPK).resolve_left hh0
              omega
            · rw [WeilDivisor.mem_support_iff, not_not] at hPK
              have h1 := (mem_riemannRochSpace_iff_neg_le_ord hω0).mp hω P
              rw [hPK, neg_zero] at h1
              have h2 := P.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp h.2) P hPx)
              omega
      have hιω_mul_I' : ∀ f : R', f ∈ I' → ι ω * f.1 ∈ R' := by
        intro f hf
        refine Submodule.span_induction (fun y hy ↦ ?_)
          (by rw [ZeroMemClass.coe_zero, mul_zero]; exact R'.zero_mem)
          (fun a b _ _ ha hb ↦ by
            change ι ω * (a.1 + b.1) ∈ R'; rw [mul_add]; exact R'.add_mem ha hb)
          (fun r a _ ha ↦ by
            change ι ω * (r.1 * a.1) ∈ R'
            have : ι ω * (r.1 * a.1) = r.1 * (ι ω * a.1) := by ring
            rw [this]; exact R'.mul_mem r.2 ha) hf
        obtain ⟨h, hh, rfl⟩ := hy
        change ι ω * ι h.1 ∈ R'
        rw [← map_mul]
        exact hι_R _ (hω_mul_I₁ h hh)
      by_cases hQx : ι x₁ ∈ Q.integers
      · by_cases hQS : Q ∈ S'
        · simp only [hQS, ↓reduceIte]
          obtain ⟨f, hfI', hf0, hford⟩ := Nat.sInf_mem (hk'_ne Q hQS)
          have hord := Q.mem_integers_iff_ord_nonneg.mp
            ((mem_holomorphyRing_iff.mp (hιω_mul_I' f hfI')) Q hQx)
          rw [Q.ord_mul hιω0 hf0] at hord
          have hk'eq : (k' Q : ℤ) = Q.ord f.1 := hford
          omega
        · simp only [hQS, ↓reduceIte, neg_zero]
          have hord_h0 : Q.ord (ι h₀.1) = 0 := by
            by_contra hne
            refine hQS (Finset.mem_filter.mpr ⟨?_, hQx⟩)
            rw [WeilDivisor.mem_support_iff]
            simpa [Divisor.coeff_principal] using hne
          have hord := Q.mem_integers_iff_ord_nonneg.mp
            ((mem_holomorphyRing_iff.mp (hιω_mul_I' (ιR h₀) hιh₀_I')) Q hQx)
          change 0 ≤ Q.ord (ι ω * ι h₀.1) at hord
          rw [Q.ord_mul hιω0 hιh₀_ne, hord_h0, add_zero] at hord
          exact hord
      · have hnotS : Q ∉ S' := fun hQS ↦ hQx (hS'_fin Q hQS)
        simp only [hnotS, ↓reduceIte, neg_zero]
        let Nq : ℕ := qPoly.natDegree
        have hprod_mem : h₀.1 * ω ∈
            riemannRochSpace (Nq • Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)) := by
          rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hqPoly_eval_ne hω0)]
          intro P
          rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles, Units.val_mk0]
          by_cases hPx : x₁ ∈ P.integers
          · have hx0 := P.mem_integers_iff_ord_nonneg.mp hPx
            rw [max_eq_right (by omega : -P.ord x₁ ≤ 0), mul_zero, neg_zero]
            have hmem : ω * h₀.1 ∈ R₁ := hω_mul_I₁ h₀ hqPoly_I₁
            rw [mul_comm]
            exact P.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp hmem) P hPx)
          · have hx_neg : P.ord x₁ < 0 := by
              by_contra hge; exact hPx (P.mem_integers_iff_ord_nonneg.mpr (by omega))
            have hnotK : P ∉ K₁.support := fun hPK ↦ hPx (hK₁fin P hPK)
            rw [WeilDivisor.mem_support_iff, not_not] at hnotK
            have hω_ord : 0 ≤ P.ord ω := by
              have := (mem_riemannRochSpace_iff_neg_le_ord hω0).mp hω P
              rw [hnotK, neg_zero] at this; exact this
            have hq_ord := (ord_aeval_monic_of_ord_neg P hx_neg hqPoly_monic).2
            rw [P.ord_mul hqPoly_eval_ne hω0, max_eq_left (by omega : 0 ≤ -P.ord x₁)]
            change -((Nq : ℤ) * -P.ord x₁) ≤ P.ord (Polynomial.aeval x₁ qPoly) + P.ord ω
            rw [hq_ord]
            linarith
        have hprod' := hι_poles Nq (h₀.1 * ω) hprod_mem
        have hι_qPoly : ι h₀.1 = Polynomial.aeval (ι x₁) (qPoly.map φ) := hι_aeval qPoly
        have hQx_neg : Q.ord (ι x₁) < 0 := by
          by_contra hge; exact hQx (Q.mem_integers_iff_ord_nonneg.mpr (by omega))
        have hqmap_monic : (qPoly.map φ).Monic := hqPoly_monic.map φ
        have hqmap_deg : (qPoly.map φ).natDegree = Nq := hqPoly_monic.natDegree_map φ
        have hq'_ord := (ord_aeval_monic_of_ord_neg Q hQx_neg hqmap_monic).2
        rw [hqmap_deg, ← hι_qPoly] at hq'_ord
        have hprod'_ord :=
          (mem_riemannRochSpace_iff_neg_le_ord (by rw [map_mul]; exact mul_ne_zero hιh₀_ne hιω0)).mp
            hprod' Q
        rw [map_mul, Q.ord_mul hιh₀_ne hιω0, hq'_ord, WeilDivisor.coeff_nsmul, Divisor.coeff_poles,
          Units.val_mk0, max_eq_left (by omega : 0 ≤ -Q.ord (ι x₁))] at hprod'_ord
        linarith
  have _ : FiniteDimensional L ↥(riemannRochSpace K₁) := finiteDimensional_riemannRochSpace hF₁ K₁
  have _ : FiniteDimensional L' ↥(riemannRochSpace K') := finiteDimensional_riemannRochSpace hF' K'
  have hK₁g : K₁.IsRiemannRochDivisor (genus L F₁) := hg₁.symm ▸ hK₁
  have hdimK₁ : Module.finrank L ↥(riemannRochSpace K₁) = g := by
    rw [← Divisor.dim_def, hK₁g.dim_eq hF₁ hex₁, hg₁]
  let bK₁ := Module.finBasis L ↥(riemannRochSpace K₁)
  have hli_bK₁ : LinearIndependent L (fun a : Fin (Module.finrank L ↥(riemannRochSpace K₁)) ↦
      (bK₁ a : F₁)) :=
    bK₁.linearIndependent.map' (riemannRochSpace K₁).subtype (Submodule.ker_subtype _)
  have hli_ιK₁ : LinearIndependent L' (fun a : Fin (Module.finrank L ↥(riemannRochSpace K₁)) ↦
      ι (bK₁ a : F₁)) := hdisj hli_bK₁
  have hdimK'_ge : g ≤ Divisor.dim K' := by
    have hle : Submodule.span L' (Set.range fun a ↦ ι (bK₁ a : F₁)) ≤ riemannRochSpace K' := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      exact hω_mem (bK₁ a).1 (bK₁ a).2
    have hfr := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli_ιK₁, Fintype.card_fin, hdimK₁, ← Divisor.dim_def] at hfr
    exact hfr
  exact ⟨K', (isRiemannRochDivisor_of_le_deg_of_ge_dim hF' hex' hg' hg1 hdegK'_le hdimK'_ge).1,
    hω_mem⟩

end CanonicalBaseChange

end AlgebraicGeometry
