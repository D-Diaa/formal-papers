module

public import PaperLib.NumberTheory.Pretentious.Basic
public import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwill
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Major-Arc Reduction for Twisted Short-Interval Averages

Proves Pillar 2C of the pretentious short-interval framework: reducing the additive-character
twisted short-interval $L^2$ average at a major-arc frequency $|\alpha - a/q| \le K / L$ to
untwisted short-interval $L^2$ averages of the $1$-bounded multiplicative character twists
$f \cdot \chi$ ($\chi \bmod q$), together with the exact pretentious distance identity
$\mathbb{D}(f \chi, n^{it}; Y) = \mathbb{D}(f, \chi^{-1} n^{it}; Y)$.

## Main declarations

* `PaperLib.Pretentious.arithTwist`: pointwise product $n \mapsto f(n)\chi(n)$ as an
  `ArithmeticFunction ℂ`, with `arithTwist_apply`, `isMultiplicative_arithTwist`,
  `norm_arithTwist_le_one`, and `distance_arithTwist_archTwist_eq`.
* `PaperLib.Pretentious.addChar`: additive character $e(\theta) = \exp(2\pi i \theta)$ with
  `addChar_def`.
* `PaperLib.Pretentious.twistedShortIntervalL2`: dyadic $L^2$ average of additive-character
  twisted short-interval sums with `twistedShortIntervalL2_def`.
* `PaperLib.Pretentious.exists_majorArc_twistedShortIntervalL2_le`: major-arc reduction from
  `twistedShortIntervalL2 f X L α` to untwisted `Pretentious.shortIntervalAvg (arithTwist f χ)`
  averages over subintervals of length $H_{\mathrm{sub}} / d$.
-/

public section

open _root_.Pretentious
open scoped BigOperators

namespace PaperLib.Pretentious

/-! ### Section 1: Multiplicative character twist and exact distance identity -/

section CharacterTwist

/-- Pointwise twist of an arithmetic function `f : ArithmeticFunction ℂ` by a Dirichlet character
`χ : DirichletCharacter ℂ q`, sending `n ↦ f n * χ n`. -/
def arithTwist (f : ArithmeticFunction ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ where
  toFun n := f n * χ (n : ZMod q)
  map_zero' := by simp

/-- Evaluation formula for `arithTwist`. -/
@[simp]
theorem arithTwist_apply (f : ArithmeticFunction ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    arithTwist f χ n = f n * χ (n : ZMod q) := by rfl

/-- Twisting a multiplicative arithmetic function by a Dirichlet character preserves
multiplicativity. -/
theorem isMultiplicative_arithTwist {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    {q : ℕ} (χ : DirichletCharacter ℂ q) : (arithTwist f χ).IsMultiplicative := by
  refine ⟨by simp [arithTwist, hf.1], fun {m n} hmn ↦ ?_⟩
  simp only [arithTwist_apply, hf.2 hmn, Nat.cast_mul, map_mul]
  ring

/-- Twisting a `1`-bounded arithmetic function by a Dirichlet character preserves `1`-boundedness.
-/
theorem norm_arithTwist_le_one {f : ArithmeticFunction ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖arithTwist f χ n‖ ≤ 1 := by
  rw [arithTwist_apply, norm_mul]
  simpa only [mul_one] using mul_le_mul (hf n) (χ.norm_le_one (n : ZMod q)) (norm_nonneg _)
    zero_le_one

private lemma star_dirichletChar_eq_inv {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    starRingEnd ℂ (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · have hnorm : ‖χ a‖ = 1 := by simpa only [IsUnit.unit_spec] using χ.unit_norm_eq_one ha.unit
    have hne : χ a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hmul : starRingEnd ℂ (χ a) * χ a = 1 := by
      rw [Complex.conj_mul', hnorm]; norm_num
    rw [MulChar.inv_apply_eq_inv']; exact inv_eq_of_mul_eq_one_left hmul |>.symm
  · rw [χ.map_nonunit ha, χ⁻¹.map_nonunit ha, map_zero]

/-- Exact pretentious distance identity: twisting `f` by `χ` shifts the target `archTwist t` to
`dirichletTwist χ⁻¹ t`. -/
theorem distance_arithTwist_archTwist_eq (f : ArithmeticFunction ℂ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t Y : ℝ) :
    _root_.Pretentious.distance (arithTwist f χ) (_root_.Pretentious.archTwist t) Y =
      _root_.Pretentious.distance f (_root_.Pretentious.dirichletTwist χ⁻¹ t) Y := by
  rw [distance_def, distance_def, distanceOn_def, distanceOn_def, distanceSqOn_def,
    distanceSqOn_def]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp0 : p ≠ 0 := (mem_primesInRange.mp hp).1.ne_zero
  have hprod : arithTwist f χ p * starRingEnd ℂ (archTwist t p) =
      f p * starRingEnd ℂ (dirichletTwist χ⁻¹ t p) := by
    rw [arithTwist_apply, dirichletTwist_apply_of_ne_zero _ _ hp0, archTwist_apply_of_ne_zero _ hp0,
      map_mul, star_dirichletChar_eq_inv χ⁻¹ (p : ZMod q), inv_inv]
    ring
  rw [hprod]

end CharacterTwist

/-! ### Section 2: Additive character and twisted short-interval $L^2$ average -/

section AdditiveCharacter

/-- The standard additive character $e(\theta) = \exp(2\pi i \theta)$ on $\mathbb{R}$. -/
noncomputable def addChar (θ : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))

/-- Definitional unfolding of `addChar`. -/
theorem addChar_def (θ : ℝ) :
    addChar θ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) := by rfl

private lemma norm_addChar (θ : ℝ) : ‖addChar θ‖ = 1 := by
  rw [addChar_def, show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
    ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma addChar_add (θ₁ θ₂ : ℝ) : addChar (θ₁ + θ₂) = addChar θ₁ * addChar θ₂ := by
  rw [addChar_def, addChar_def, addChar_def, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma addChar_int (k : ℤ) : addChar (k : ℝ) = 1 := by
  rw [addChar_def, show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
    (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma norm_addChar_sub_le (θ₁ θ₂ : ℝ) :
    ‖addChar θ₁ - addChar θ₂‖ ≤ 2 * Real.pi * |θ₁ - θ₂| := by
  have hfac : addChar θ₁ - addChar θ₂ = addChar θ₂ * (addChar (θ₁ - θ₂) - 1) := by
    rw [mul_sub, mul_one, ← addChar_add, add_sub_cancel]
  rw [hfac, norm_mul, norm_addChar, one_mul, addChar_def,
    show 2 * (Real.pi : ℂ) * Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (θ₁ - θ₂) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  calc 2 * |Real.sin (2 * Real.pi * (θ₁ - θ₂) / 2)|
      ≤ 2 * |2 * Real.pi * (θ₁ - θ₂) / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = 2 * Real.pi * |θ₁ - θ₂| := by
        rw [show 2 * Real.pi * (θ₁ - θ₂) / 2 = Real.pi * (θ₁ - θ₂) by ring, abs_mul,
          abs_of_pos Real.pi_pos]; ring

private lemma addChar_neg_mul_eq (α : ℝ) (n : ℕ) :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ)) =
      addChar (-(α * (n : ℝ))) := by
  rw [addChar_def]; congr 1; push_cast; ring

/-- Dyadic $L^2$ average of additive-character twisted short-interval sums of length `L`:
`(1 / X) * ∑_{X < m ≤ 2X} ‖(1 / L) * ∑_{m < n ≤ m + L} f(n) e(-α n)‖^2`. -/
noncomputable def twistedShortIntervalL2 (f : ℕ → ℂ) (X : ℝ) (L : ℕ) (α : ℝ) : ℝ :=
  (1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
    ‖(1 / (L : ℂ)) * ∑ n ∈ Finset.Ioc m (m + L),
      f n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ^ 2

/-- Definitional unfolding of `twistedShortIntervalL2`. -/
theorem twistedShortIntervalL2_def (f : ℕ → ℂ) (X : ℝ) (L : ℕ) (α : ℝ) :
    twistedShortIntervalL2 f X L α =
      (1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        ‖(1 / (L : ℂ)) * ∑ n ∈ Finset.Ioc m (m + L),
          f n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ^ 2 := by
  rfl

end AdditiveCharacter

/-! ### Section 3: `q`-smooth factorization and Euler-product tail bound -/

section SmoothFactorization

private def qPart (q n : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors, p ^ (n.factorization p)

private def qCoprimePart (q n : ℕ) : ℕ :=
  n / qPart q n

private lemma qPart_pos (q n : ℕ) : 0 < qPart q n :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private lemma qPart_dvd (q n : ℕ) : qPart q n ∣ n := by
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p ^ (n.factorization p)) ∣ n := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.prod_cons]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (Nat.ordProj_dvd n a)
        (ih fun p hp ↦ hs p (Finset.mem_cons_of_mem hp))
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact ((Nat.coprime_primes (hs a (Finset.mem_cons_self a t))
        (hs p (Finset.mem_cons_of_mem hp))).mpr (fun heq ↦ ha (heq ▸ hp))).pow _ _
  exact haux q.primeFactors fun _ hp ↦ Nat.prime_of_mem_primeFactors hp

private lemma qPart_mul_qCoprimePart (q n : ℕ) : qPart q n * qCoprimePart q n = n :=
  Nat.mul_div_cancel' (qPart_dvd q n)

private lemma qPart_primeFactors_subset (q n : ℕ) : (qPart q n).primeFactors ⊆ q.primeFactors := by
  intro r hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrdvd : r ∣ ∏ p ∈ q.primeFactors, p ^ (n.factorization p) := Nat.dvd_of_mem_primeFactors hr
  have haux : ∀ s : Finset ℕ, r ∣ (∏ p ∈ s, p ^ (n.factorization p)) →
      ∃ p ∈ s, r ∣ p ^ (n.factorization p) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.prod_empty] at hs; exact absurd hs hrp.not_dvd_one
    | cons a t ha ih =>
      rw [Finset.prod_cons] at hs
      rcases hrp.dvd_mul.mp hs with h1 | h2
      · exact ⟨a, Finset.mem_cons_self a t, h1⟩
      · rcases ih h2 with ⟨p, hp, hdp⟩; exact ⟨p, Finset.mem_cons_of_mem hp, hdp⟩
  obtain ⟨p, hp, hrp_dvd⟩ := haux q.primeFactors hrdvd
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hr_eq : r = p := (hpp.dvd_iff_eq hrp.ne_one).mp (hrp.dvd_of_dvd_pow hrp_dvd) |>.symm
  exact hr_eq ▸ hp

private lemma qCoprimePart_coprime {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (qCoprimePart q n).Coprime q := by
  by_contra hnc
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hnc
  have hp1 : p ∣ qCoprimePart q n := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ q := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp2, by omega⟩
  have hpow_dvd : p ^ (n.factorization p) ∣ qPart q n :=
    Finset.dvd_prod_of_mem (fun r ↦ r ^ (n.factorization r)) hp_mem
  have hmul_dvd : p ^ (n.factorization p + 1) ∣ n := by
    have h1 : p ^ (n.factorization p + 1) ∣ qPart q n * qCoprimePart q n := by
      rw [pow_succ]; exact mul_dvd_mul hpow_dvd hp1
    rwa [qPart_mul_qCoprimePart q n] at h1
  have hle := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hmul_dvd
  omega

private lemma qPart_mul_of_smooth_coprime {q d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hds : d.primeFactors ⊆ q.primeFactors) (hkc : k.Coprime q) :
    qPart q (d * k) = d := by
  have hdk_cop : d.Coprime k := by
    by_contra hnc
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hnc
    have hpd : p ∣ d := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpk : p ∣ k := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors
      (hds (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩))
    exact hp.not_dvd_one (hkc.gcd_eq_one ▸ Nat.dvd_gcd hpk hpq)
  have hfac_eq : ∀ p ∈ q.primeFactors, (d * k).factorization p = d.factorization p := fun p hp ↦ by
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have hkp : ¬ (p ∣ k) := fun hpk ↦ (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hkc.gcd_eq_one ▸ Nat.dvd_gcd hpk (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_eq_zero_of_not_dvd hkp, add_zero]
  unfold qPart
  have hprod_eq : ∏ p ∈ q.primeFactors, p ^ ((d * k).factorization p) =
      ∏ p ∈ q.primeFactors, p ^ (d.factorization p) :=
    Finset.prod_congr rfl fun p hp ↦ by rw [hfac_eq p hp]
  have hprod_sub : ∏ p ∈ q.primeFactors, p ^ (d.factorization p) =
      ∏ p ∈ d.primeFactors, p ^ (d.factorization p) :=
    (Finset.prod_subset hds fun p _ hp_not ↦ by
      have h0 : d.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [h0, pow_zero]).symm
  exact hprod_eq.trans
    (hprod_sub.trans (Nat.prod_primeFactors_pow_factorization (by omega : d ≠ 0)).symm)

private lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) :
    ∀ e : ℕ, Real.sqrt (x ^ e) = Real.sqrt x ^ e
  | 0 => by simp
  | e + 1 => by rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx e), sqrt_pow_nat hx e]

private lemma sum_smooth_inv_sqrt_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ S),
      (1 : ℝ) / Real.sqrt (d : ℝ) ≤ (4 : ℝ) ^ S.card := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [Finset.card_empty, pow_zero]
    have hsub : (Finset.Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ ∅) ⊆ {1} := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdI, hpf⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hpf0 : d.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have hd_eq : d = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
        rw [hpf0] at this; exact Finset.notMem_empty p this
      exact Finset.mem_singleton.mpr hd_eq
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq (by simp)
  | cons p T hpT ih =>
    have hpp : p.Prime := hS p (Finset.mem_cons_self p T)
    have hT : ∀ r ∈ T, r.Prime := fun r hr ↦ hS r (Finset.mem_cons_of_mem hr)
    let A := (Finset.Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ Finset.cons p T hpT)
    let B := (Finset.Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ T)
    let φ : ℕ → ℕ × ℕ := fun d ↦ (d.factorization p, d / p ^ (d.factorization p))
    have hφ_mem : ∀ d ∈ A, φ d ∈ (Finset.range (N + 1)) ×ˢ B := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdI, hpf⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hdI).2
      have he_le : d.factorization p ≤ N := by
        have h1 : p ^ (d.factorization p) ≤ d := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)
        have h2 : d.factorization p < 2 ^ (d.factorization p) := Nat.lt_two_pow_self
        have h3 : 2 ^ (d.factorization p) ≤ p ^ (d.factorization p) :=
          Nat.pow_le_pow_left hpp.two_le _
        exact (h2.le.trans h3).trans (h1.trans hdN)
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he_le),
        Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · have hpos : 0 < d / p ^ (d.factorization p) :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)) (pow_pos hpp.pos _)
        exact Finset.mem_Icc.mpr ⟨hpos, (Nat.div_le_self _ _).trans hdN⟩
      · intro r hr
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hrd' : r ∣ d / p ^ (d.factorization p) := Nat.dvd_of_mem_primeFactors hr
        have hmul_eq : p ^ (d.factorization p) * (d / p ^ (d.factorization p)) = d :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
        have hdiv_d : d / p ^ (d.factorization p) ∣ d :=
          Nat.div_dvd_of_dvd (Nat.ordProj_dvd d p)
        have hrd : r ∣ d := dvd_trans hrd' hdiv_d
        have hrmem : r ∈ Finset.cons p T hpT := hpf (Nat.mem_primeFactors.mpr ⟨hrp, hrd, by omega⟩)
        rcases Finset.mem_cons.mp hrmem with rfl | hrT
        · have hpow : r ^ (d.factorization r + 1) ∣ d := by
            have h1 : r ^ (d.factorization r + 1) ∣
                r ^ (d.factorization r) * (d / r ^ (d.factorization r)) := by
              rw [pow_succ]; exact mul_dvd_mul_left _ hrd'
            rwa [hmul_eq] at h1
          have := (hrp.pow_dvd_iff_le_factorization (by omega : d ≠ 0)).mp hpow; omega
        · exact hrT
    have hφ_inj : Set.InjOn φ (A : Set ℕ) := fun d₁ hd₁ d₂ hd₂ heq ↦ by
      have h1 : d₁.factorization p = d₂.factorization p := congrArg Prod.fst heq
      have h2 : d₁ / p ^ (d₁.factorization p) = d₂ / p ^ (d₂.factorization p) :=
        congrArg Prod.snd heq
      calc d₁ = p ^ (d₁.factorization p) * (d₁ / p ^ (d₁.factorization p)) :=
            (Nat.mul_div_cancel' (Nat.ordProj_dvd d₁ p)).symm
        _ = p ^ (d₂.factorization p) * (d₂ / p ^ (d₂.factorization p)) := by rw [h2, h1]
        _ = d₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd d₂ p)
    have hterm : ∀ d ∈ A, (1 : ℝ) / Real.sqrt (d : ℝ) =
        ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ (φ d).1 * ((1 : ℝ) / Real.sqrt ((φ d).2 : ℝ)) :=
      fun d _ ↦ by
        have hmul : (d : ℝ) = ((p : ℝ) ^ (d.factorization p)) *
            ((d / p ^ (d.factorization p) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd d p)).symm
        rw [hmul, Real.sqrt_mul (by positivity), sqrt_pow_nat (Nat.cast_nonneg p)]
        dsimp only [φ]; rw [one_div_pow, one_div_mul_one_div]
    have hsum_le : ∑ d ∈ A, (1 : ℝ) / Real.sqrt (d : ℝ) ≤
        (∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ e) *
          (∑ d' ∈ B, (1 : ℝ) / Real.sqrt (d' : ℝ)) := by
      calc ∑ d ∈ A, (1 : ℝ) / Real.sqrt (d : ℝ)
          = ∑ d ∈ A, ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ (φ d).1 *
              ((1 : ℝ) / Real.sqrt ((φ d).2 : ℝ)) := Finset.sum_congr rfl hterm
        _ = ∑ z ∈ A.image φ, ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ z.1 *
              ((1 : ℝ) / Real.sqrt (z.2 : ℝ)) :=
            (Finset.sum_image (f := fun z : ℕ × ℕ ↦
              ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ z.1 * ((1 : ℝ) / Real.sqrt (z.2 : ℝ))) hφ_inj).symm
        _ ≤ ∑ z ∈ (Finset.range (N + 1)) ×ˢ B, ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ z.1 *
              ((1 : ℝ) / Real.sqrt (z.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hφ_mem) fun _ _ _ ↦ by positivity
        _ = (∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ e) *
              (∑ d' ∈ B, (1 : ℝ) / Real.sqrt (d' : ℝ)) := by
            rw [Finset.sum_product, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hr_le : (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 3 / 4 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hsq : (4 : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
        have h16 : (16 : ℝ) ≤ (3 * Real.sqrt (p : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
        exact (sq_le_sq₀ (by norm_num) (by positivity)).mp (by linarith)
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (by norm_num)]; linarith
    have hgeom : ∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ e ≤ 4 := by
      have h1 : ∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ e ≤
          ∑ e ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ e :=
        Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (by positivity) hr_le e
      refine h1.trans ?_
      rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
      have hpow_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (N + 1) := by positivity
      have hrew : ((3 / 4 : ℝ) ^ (N + 1) - 1) / (3 / 4 - 1) =
          4 * (1 - (3 / 4 : ℝ) ^ (N + 1)) := by ring
      linarith
    rw [Finset.card_cons, pow_succ']
    exact hsum_le.trans (mul_le_mul hgeom (ih hT) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by norm_num))

private lemma sum_smooth_tail_inv_le {q D : ℕ} (hq : 1 ≤ q) (hD : 1 ≤ D) (N : ℕ) :
    ∑ d ∈ (Finset.Ioc D N).filter (fun d ↦ d.primeFactors ⊆ q.primeFactors),
      (1 : ℝ) / (d : ℝ) ≤ (4 : ℝ) ^ q / Real.sqrt (D : ℝ) := by
  have hDpos : (0 : ℝ) < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)
  have hterm : ∀ d ∈ (Finset.Ioc D N).filter (fun d ↦ d.primeFactors ⊆ q.primeFactors),
      (1 : ℝ) / (d : ℝ) ≤ (1 / Real.sqrt (D : ℝ)) * ((1 : ℝ) / Real.sqrt (d : ℝ)) := fun d hd ↦ by
    have hDd : D < d := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1
    have hDle : Real.sqrt (D : ℝ) ≤ Real.sqrt (d : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hDd.le)
    have hdsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg d)
    have hdpos : (0 : ℝ) < Real.sqrt (d : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos hDpos hdpos)
      ((mul_le_mul_of_nonneg_right hDle hdpos.le).trans_eq hdsq)
  have hsub : (Finset.Ioc D N).filter (fun d ↦ d.primeFactors ⊆ q.primeFactors) ⊆
      (Finset.Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ q.primeFactors) :=
    Finset.filter_subset_filter _ fun d hd ↦ by
      rcases Finset.mem_Ioc.mp hd with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hcard : q.primeFactors.card ≤ q := by
    have hsub_q : q.primeFactors ⊆ Finset.Icc 1 q := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
        Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)⟩
    exact (Finset.card_le_card hsub_q).trans_eq (by rw [Nat.card_Icc]; omega)
  calc ∑ d ∈ (Finset.Ioc D N).filter (fun d ↦ d.primeFactors ⊆ q.primeFactors), (1 : ℝ) / (d : ℝ)
      ≤ (1 / Real.sqrt (D : ℝ)) *
          ∑ d ∈ (Finset.Ioc D N).filter (fun d ↦ d.primeFactors ⊆ q.primeFactors),
            (1 : ℝ) / Real.sqrt (d : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (1 / Real.sqrt (D : ℝ)) *
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ q.primeFactors),
            (1 : ℝ) / Real.sqrt (d : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ (1 / Real.sqrt (D : ℝ)) * (4 : ℝ) ^ q.primeFactors.card :=
        mul_le_mul_of_nonneg_left (sum_smooth_inv_sqrt_le q.primeFactors
          (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) N) (by positivity)
    _ ≤ (1 / Real.sqrt (D : ℝ)) * (4 : ℝ) ^ q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hcard) (by positivity)
    _ = (4 : ℝ) ^ q / Real.sqrt (D : ℝ) := by ring

end SmoothFactorization

/-! ### Section 4: Dirichlet character Fourier expansion on units modulo `q` -/

section CharacterFourier

private lemma card_dirichletCharacter_eq_totient (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq (n := q) ℂ isUnit_one (1 : ZMod q)
  have h1 : ∀ χ : DirichletCharacter ℂ q, χ (1 : ZMod q)⁻¹ * χ (1 : ZMod q) = 1 := fun χ ↦ by
    rw [← map_mul, ZMod.inv_mul_of_unit _ isUnit_one, map_one]
  simp_rw [h1] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte] at h
  exact_mod_cast h

private lemma fourier_expand_coprime {q : ℕ} [NeZero q] (g : ZMod q → ℂ) {x : ZMod q}
    (hx : IsUnit x) :
    g x = (1 / (q.totient : ℂ)) *
      ∑ χ : DirichletCharacter ℂ q, χ x * (∑ b : ZMod q, χ⁻¹ b * g b) := by
  have hφ0 : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hsum : ∑ χ : DirichletCharacter ℂ q, χ x * (∑ b : ZMod q, χ⁻¹ b * g b) =
      (q.totient : ℂ) * g x := by
    calc ∑ χ : DirichletCharacter ℂ q, χ x * (∑ b : ZMod q, χ⁻¹ b * g b)
        = ∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * (∑ b : ZMod q, χ b * g b) :=
          (Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q))
            (fun χ : DirichletCharacter ℂ q ↦ χ x * ∑ b : ZMod q, χ⁻¹ b * g b)).symm.trans
            (Finset.sum_congr rfl fun χ _ ↦ by simp)
      _ = ∑ b : ZMod q, g b * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ b := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          exact Finset.sum_congr rfl fun χ _ ↦ by ring
      _ = ∑ b : ZMod q, g b * (if x = b then (q.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hinv (χ : DirichletCharacter ℂ q) : χ⁻¹ x = χ x⁻¹ := by
            have h1 : χ x⁻¹ * χ x = 1 := by
              rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hx x).mpr rfl, map_one]
            rw [MulChar.inv_apply_eq_inv']; exact inv_eq_of_mul_eq_one_left h1
          simp_rw [hinv, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx b]
      _ = (q.totient : ℂ) * g x := by simp [mul_comm]
  rw [hsum]; field_simp [hφ0]

private lemma norm_fourier_coeff_div_totient_le_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (g : ZMod q → ℂ) (hg : ∀ b, ‖g b‖ ≤ 1) :
    ‖(1 / (q.totient : ℂ)) * ∑ b : ZMod q, χ⁻¹ b * g b‖ ≤ 1 := by
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hsum_units : ∑ b : ZMod q, χ⁻¹ b * g b =
      ∑ u : (ZMod q)ˣ, χ⁻¹ (u : ZMod q) * g (u : ZMod q) := by
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : ZMod q ↦ IsUnit b)]
    have hzero : ∑ b ∈ Finset.univ.filter (fun b : ZMod q ↦ ¬ IsUnit b), χ⁻¹ b * g b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        rw [χ⁻¹.map_nonunit (Finset.mem_filter.mp hb).2, zero_mul]
    rw [hzero, add_zero]
    exact (Finset.sum_nbij (fun u : (ZMod q)ˣ ↦ (u : ZMod q))
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun b hb ↦ ⟨(Finset.mem_filter.mp hb).2.unit, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum_units, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hbound : ‖∑ u : (ZMod q)ˣ, χ⁻¹ (u : ZMod q) * g (u : ZMod q)‖ ≤ (q.totient : ℝ) := by
    calc ‖∑ u : (ZMod q)ˣ, χ⁻¹ (u : ZMod q) * g (u : ZMod q)‖
        ≤ ∑ u : (ZMod q)ˣ, ‖χ⁻¹ (u : ZMod q) * g (u : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _u : (ZMod q)ˣ, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ by
          rw [norm_mul]; simpa only [mul_one] using
            mul_le_mul (χ⁻¹.norm_le_one _) (hg _) (norm_nonneg _) zero_le_one
      _ = (q.totient : ℝ) := by simp [ZMod.card_units_eq_totient]
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (one_div_mul_cancel hφ_pos.ne')

private lemma addChar_rat_mod {q : ℕ} [NeZero q] (a : ℤ) (d k : ℕ) :
    addChar (-((a : ℝ) / (q : ℝ) * ((d * k : ℕ) : ℝ))) =
      addChar (-((a : ℝ) * (d : ℝ) * (((k : ZMod q).val : ℕ) : ℝ) / (q : ℝ))) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hdiv : (k : ℝ) = (q : ℝ) * ((k / q : ℕ) : ℝ) + (((k : ZMod q).val : ℕ) : ℝ) := by
    rw [ZMod.val_natCast]; exact_mod_cast (Nat.div_add_mod k q).symm
  have harg : -((a : ℝ) / (q : ℝ) * ((d * k : ℕ) : ℝ)) =
      -((a : ℝ) * (d : ℝ) * (((k : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) +
        ((-(a * (d : ℤ) * ((k / q : ℕ) : ℤ)) : ℤ) : ℝ) := by
    rw [Nat.cast_mul, hdiv, Int.cast_neg, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast]
    field_simp [hq0]; ring
  rw [harg, addChar_add, addChar_int, mul_one]

end CharacterFourier

/-! ### Section 5: Interval arithmetic and major-arc reduction -/

section MajorArcReduction

private lemma Ioc_card_le_two_mul {Y : ℝ} (hY : 1 ≤ Y) :
    ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) ≤ 2 * Y := by
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
  linarith [Nat.floor_le (by linarith : 0 ≤ 2 * Y), Nat.lt_floor_add_one Y]

private lemma shortIntervalAvg_eq_Ioc (g : ℕ → ℂ) (y : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    shortIntervalAvg g (y : ℝ) h =
      (1 / (h : ℂ)) * ∑ k ∈ Finset.Ioc y (y + ⌊h⌋₊), g k := by
  rw [shortIntervalAvg_def]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  have hfl : ⌊(y : ℝ) + h⌋₊ = y + ⌊h⌋₊ := by
    rw [add_comm, Nat.floor_add_natCast hh, add_comm]
  rw [hfl]
  constructor
  · rintro ⟨⟨_, hk2⟩, hk1⟩
    exact ⟨Nat.cast_lt.mp hk1, hk2⟩
  · rintro ⟨hk1, hk2⟩
    exact ⟨⟨by omega, hk2⟩, Nat.cast_lt.mpr hk1⟩

private lemma Ioc_div_iff {d m L k : ℕ} (hd : 1 ≤ d) :
    d * k ∈ Finset.Ioc m (m + L) ↔ k ∈ Finset.Ioc (m / d) ((m + L) / d) := by
  simp only [Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left d hle
    have := Nat.mul_div_le m d; omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by have := (Nat.le_div_iff_mul_le (by omega)).mp h2; linarith⟩
    have h1' : m / d + 1 ≤ k := h1
    have hmul : d * (m / d + 1) ≤ d * k := Nat.mul_le_mul_left d h1'
    have hdiv := Nat.div_add_mod m d
    have hmod := Nat.mod_lt m (by omega : 0 < d)
    rw [mul_add, mul_one] at hmul; omega

private lemma norm_sum_Ioc_sub_Ioc_le {g : ℕ → ℂ} (hg : ∀ k, ‖g k‖ ≤ 1)
    {a b₁ b₂ : ℕ} (h1 : b₁ ≤ b₂) (h2 : b₂ ≤ b₁ + 1) :
    ‖∑ k ∈ Finset.Ioc a b₂, g k‖ ≤ ‖∑ k ∈ Finset.Ioc a b₁, g k‖ + 1 := by
  by_cases heq : b₁ = b₂
  · subst heq; linarith
  · have hb2 : b₂ = b₁ + 1 := by omega
    subst hb2
    by_cases ha : a ≤ b₁
    · have hsplit : Finset.Ioc a (b₁ + 1) = insert (b₁ + 1) (Finset.Ioc a b₁) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htri := norm_add_le (g (b₁ + 1)) (∑ k ∈ Finset.Ioc a b₁, g k)
      linarith [hg (b₁ + 1)]
    · have hemp1 : Finset.Ioc a b₁ = ∅ := Finset.Ioc_eq_empty (by omega)
      have hemp2 : Finset.Ioc a (b₁ + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp1, hemp2]; simp

private lemma sum_Ioc_subinterval_split (m H_int M_sub L : ℕ) (hL : M_sub * H_int ≤ L)
    (G : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc m (m + L), G n =
      (∑ j ∈ Finset.range M_sub, ∑ n ∈ Finset.Ioc (m + j * H_int) (m + (j + 1) * H_int), G n) +
      ∑ n ∈ Finset.Ioc (m + M_sub * H_int) (m + L), G n := by
  have hpart : ∀ K : ℕ, Finset.Ioc m (m + K * H_int) =
      (Finset.range K).biUnion (fun j ↦ Finset.Ioc (m + j * H_int) (m + (j + 1) * H_int)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
      ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; constructor
      · intro ⟨h1, h2⟩
        rcases le_or_gt n (m + K * H_int) with hle | hgt
        · exact Or.inr ⟨h1, hle⟩
        · exact Or.inl ⟨hgt, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨h1, by
            have := Nat.mul_le_mul_right H_int (by omega : K ≤ K + 1); omega⟩
  have hdisj : (Finset.range M_sub : Set ℕ).PairwiseDisjoint
      (fun j ↦ Finset.Ioc (m + j * H_int) (m + (j + 1) * H_int)) := fun j₁ _ j₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * H_int ≤ j₂ * H_int := Nat.mul_le_mul_right H_int hlt; omega
    · have : (j₂ + 1) * H_int ≤ j₁ * H_int := Nat.mul_le_mul_right H_int hgt; omega
  have htop : Finset.Ioc m (m + L) =
      Finset.Ioc m (m + M_sub * H_int) ∪ Finset.Ioc (m + M_sub * H_int) (m + L) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj_top : Disjoint (Finset.Ioc m (m + M_sub * H_int))
      (Finset.Ioc (m + M_sub * H_int) (m + L)) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Ioc] at h1 h2; omega
  rw [htop, Finset.sum_union hdisj_top, hpart M_sub, Finset.sum_biUnion hdisj]

private lemma phase_freeze_single_m {f : ℕ → ℂ} (hb : ∀ n, ‖f n‖ ≤ 1)
    {q : ℕ} (a : ℤ) {α K : ℝ} {L M_sub : ℕ} (hM : 1 ≤ M_sub) (hL : 1 ≤ L)
    (harc : |α - (a : ℝ) / (q : ℝ)| ≤ K / (L : ℝ)) (m : ℕ) :
    let H_int := L / M_sub
    let H_sub := (L : ℝ) / (M_sub : ℝ)
    ‖(1 / (L : ℂ)) * ∑ n ∈ Finset.Ioc m (m + L),
        f n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ≤
      ((1 / (M_sub : ℝ)) * ∑ j ∈ Finset.range M_sub,
        (1 / H_sub) * ‖∑ n ∈ Finset.Ioc (m + j * H_int) (m + j * H_int + H_int),
          f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))‖) +
      2 * Real.pi * K / (M_sub : ℝ) + (M_sub : ℝ) / (L : ℝ) := by
  intro H_int H_sub
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hMpos : (0 : ℝ) < (M_sub : ℝ) := Nat.cast_pos.mpr hM
  have hMH_le : M_sub * H_int ≤ L := Nat.mul_div_le L M_sub
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  have hrew : ∀ n : ℕ, f n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ)) =
      f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) * addChar (-(β * (n : ℝ))) := fun n ↦ by
    rw [addChar_neg_mul_eq, mul_assoc, ← addChar_add]
    congr 2; dsimp only [β]; ring
  simp_rw [hrew]
  rw [sum_Ioc_subinterval_split m H_int M_sub L hMH_le, norm_mul, norm_div, norm_one,
    Complex.norm_natCast]
  have hrem : ‖∑ n ∈ Finset.Ioc (m + M_sub * H_int) (m + L),
      f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) * addChar (-(β * (n : ℝ)))‖ ≤
      (M_sub : ℝ) := by
    have hcard : (Finset.Ioc (m + M_sub * H_int) (m + L)).card ≤ M_sub := by
      rw [Nat.card_Ioc]
      have hdiv : M_sub * H_int + L % M_sub = L := Nat.div_add_mod L M_sub
      have hmod := Nat.mod_lt L (by omega : 0 < M_sub)
      omega
    calc ‖∑ n ∈ Finset.Ioc (m + M_sub * H_int) (m + L),
            f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) * addChar (-(β * (n : ℝ)))‖
        ≤ ∑ _n ∈ Finset.Ioc (m + M_sub * H_int) (m + L), (1 : ℝ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, norm_mul, norm_addChar, norm_addChar, mul_one, mul_one]; exact hb n)
      _ = ((Finset.Ioc (m + M_sub * H_int) (m + L)).card : ℝ) := by simp
      _ ≤ (M_sub : ℝ) := by exact_mod_cast hcard
  have hj_bound : ∀ j ∈ Finset.range M_sub,
      ‖∑ n ∈ Finset.Ioc (m + j * H_int) (m + (j + 1) * H_int),
        f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) * addChar (-(β * (n : ℝ)))‖ ≤
      ‖∑ n ∈ Finset.Ioc (m + j * H_int) (m + j * H_int + H_int),
        f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))‖ +
      H_sub * (2 * Real.pi * K / (M_sub : ℝ)) := fun j _ ↦ by
    have hInt_eq : m + (j + 1) * H_int = m + j * H_int + H_int := by ring
    rw [hInt_eq]
    set m₀ : ℕ := m + j * H_int
    have hsplit : ∑ n ∈ Finset.Ioc m₀ (m₀ + H_int),
        f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) * addChar (-(β * (n : ℝ))) =
        addChar (-(β * (m₀ : ℝ))) *
          (∑ n ∈ Finset.Ioc m₀ (m₀ + H_int), f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))) +
        ∑ n ∈ Finset.Ioc m₀ (m₀ + H_int),
          f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) *
            (addChar (-(β * (n : ℝ))) - addChar (-(β * (m₀ : ℝ)))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_addChar, one_mul]
    refine add_le_add le_rfl ?_
    have herr_pt : ∀ n ∈ Finset.Ioc m₀ (m₀ + H_int),
        ‖f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) *
          (addChar (-(β * (n : ℝ))) - addChar (-(β * (m₀ : ℝ))))‖ ≤
        2 * Real.pi * K / (M_sub : ℝ) := fun n hn ↦ by
      rw [norm_mul, norm_mul, norm_addChar, mul_one]
      have hdiff : |(n : ℝ) - (m₀ : ℝ)| ≤ H_sub := by
        rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩
        have hm0_le : (m₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m₀ ≤ n)
        rw [abs_of_nonneg (sub_nonneg.mpr hm0_le)]
        have hle1 : (n : ℝ) - (m₀ : ℝ) ≤ (H_int : ℝ) := by
          have : (n : ℝ) ≤ (m₀ : ℝ) + (H_int : ℝ) := by exact_mod_cast h2
          linarith
        have hle2 : (H_int : ℝ) ≤ H_sub := by
          dsimp only [H_int, H_sub]
          rw [le_div_iff₀ hMpos]; exact_mod_cast Nat.div_mul_le_self L M_sub
        linarith
      have h1 := norm_addChar_sub_le (-(β * (n : ℝ))) (-(β * (m₀ : ℝ)))
      rw [show -(β * (n : ℝ)) - -(β * (m₀ : ℝ)) = -(β * ((n : ℝ) - (m₀ : ℝ))) by ring,
        abs_neg, abs_mul] at h1
      have h2 : 2 * Real.pi * (|β| * |(n : ℝ) - (m₀ : ℝ)|) ≤
          2 * Real.pi * ((K / (L : ℝ)) * H_sub) :=
        mul_le_mul_of_nonneg_left (mul_le_mul harc hdiff (abs_nonneg _)
          (le_trans (abs_nonneg β) harc)) (by positivity)
      have h3 : 2 * Real.pi * ((K / (L : ℝ)) * H_sub) = 2 * Real.pi * K / (M_sub : ℝ) := by
        dsimp only [H_sub]; field_simp [hLpos.ne', hMpos.ne']
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb n)).trans (h1.trans (h2.trans_eq h3))
    have hK_nn : 0 ≤ K := by
      have hKL : 0 ≤ K / (L : ℝ) := (abs_nonneg β).trans harc
      have := mul_nonneg hKL hLpos.le
      rwa [div_mul_cancel₀ K hLpos.ne'] at this
    have hHi_le_Hs : (H_int : ℝ) ≤ H_sub := by
      dsimp only [H_int, H_sub]; rw [le_div_iff₀ hMpos]
      exact_mod_cast Nat.div_mul_le_self L M_sub
    calc ‖∑ n ∈ Finset.Ioc m₀ (m₀ + H_int),
            f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) *
              (addChar (-(β * (n : ℝ))) - addChar (-(β * (m₀ : ℝ))))‖
        ≤ ∑ _n ∈ Finset.Ioc m₀ (m₀ + H_int), (2 * Real.pi * K / (M_sub : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum herr_pt)
      _ = (H_int : ℝ) * (2 * Real.pi * K / (M_sub : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ ≤ H_sub * (2 * Real.pi * K / (M_sub : ℝ)) :=
          mul_le_mul_of_nonneg_right hHi_le_Hs (by positivity)
  have htot : ‖(∑ j ∈ Finset.range M_sub, ∑ n ∈ Finset.Ioc (m + j * H_int) (m + (j + 1) * H_int),
        f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) * addChar (-(β * (n : ℝ)))) +
      ∑ n ∈ Finset.Ioc (m + M_sub * H_int) (m + L),
        f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) * addChar (-(β * (n : ℝ)))‖ ≤
      (∑ j ∈ Finset.range M_sub,
        ‖∑ n ∈ Finset.Ioc (m + j * H_int) (m + j * H_int + H_int),
          f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))‖) +
      (M_sub : ℝ) * (H_sub * (2 * Real.pi * K / (M_sub : ℝ))) + (M_sub : ℝ) := by
    have hsum_j := (norm_sum_le _ _).trans (Finset.sum_le_sum hj_bound)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_j
    linarith [norm_add_le
      (∑ j ∈ Finset.range M_sub, ∑ n ∈ Finset.Ioc (m + j * H_int) (m + (j + 1) * H_int),
        f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) * addChar (-(β * (n : ℝ))))
      (∑ n ∈ Finset.Ioc (m + M_sub * H_int) (m + L),
        f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) * addChar (-(β * (n : ℝ))))]
  refine (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq ?_
  have h1 : (1 / (L : ℝ)) * ∑ j ∈ Finset.range M_sub,
      ‖∑ n ∈ Finset.Ioc (m + j * H_int) (m + j * H_int + H_int),
        f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))‖ =
      (1 / (M_sub : ℝ)) * ∑ j ∈ Finset.range M_sub, (1 / H_sub) *
        ‖∑ n ∈ Finset.Ioc (m + j * H_int) (m + j * H_int + H_int),
          f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))‖ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only [H_sub]; field_simp [hLpos.ne', hMpos.ne']
  rw [mul_add, mul_add, h1]; dsimp only [H_sub]; field_simp [hLpos.ne', hMpos.ne']

private lemma smooth_tail_dyadic_bound {q D H_int : ℕ} (hq : 1 ≤ q) (hD : 1 ≤ D)
    {Y₀ H_sub : ℝ} (hY₀ : 1 ≤ Y₀) (hH_pos : 0 < H_sub) (hHi_le_Hs : (H_int : ℝ) ≤ H_sub)
    (hHi_le_Y : (H_int : ℝ) ≤ Y₀) :
    (1 / Y₀) * ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊, (1 / H_sub) *
      (((Finset.Ioc m (m + H_int)).filter (fun n ↦ D < qPart q n)).card : ℝ) ≤
      3 * (4 : ℝ) ^ q / Real.sqrt (D : ℝ) := by
  have hY_pos : 0 < Y₀ := by linarith
  set N_max : ℕ := ⌊2 * Y₀⌋₊ + H_int
  have hN_le : (N_max : ℝ) ≤ 3 * Y₀ := by
    dsimp only [N_max]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ 2 * Y₀)]
  have hswap : ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊,
      (((Finset.Ioc m (m + H_int)).filter (fun n ↦ D < qPart q n)).card : ℝ) ≤
      (H_int : ℝ) * (((Finset.Icc 1 N_max).filter (fun n ↦ D < qPart q n)).card : ℝ) := by
    have hcast : ∀ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊,
        (((Finset.Ioc m (m + H_int)).filter (fun n ↦ D < qPart q n)).card : ℝ) =
        ∑ n ∈ (Finset.Icc 1 N_max).filter (fun n ↦ D < qPart q n),
          if m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊ ∧ n ∈ Finset.Ioc m (m + H_int) then (1 : ℝ) else 0 :=
      fun m hm ↦ by
        simp only [hm, true_and, Finset.sum_boole, Finset.filter_filter]
        congr 2; ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
        have hm1 : 1 ≤ m := by
          have := (Finset.mem_Ioc.mp hm).1; have := Nat.floor_pos.mpr hY₀; omega
        have hm2 : m ≤ ⌊2 * Y₀⌋₊ := (Finset.mem_Ioc.mp hm).2
        constructor
        · rintro ⟨⟨h1, h2⟩, hD'⟩; exact ⟨⟨by omega, by omega⟩, hD', h1, h2⟩
        · rintro ⟨_, hD', h1, h2⟩; exact ⟨⟨h1, h2⟩, hD'⟩
    calc ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊,
            (((Finset.Ioc m (m + H_int)).filter (fun n ↦ D < qPart q n)).card : ℝ)
        = ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊,
            ∑ n ∈ (Finset.Icc 1 N_max).filter (fun n ↦ D < qPart q n),
              if m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊ ∧ n ∈ Finset.Ioc m (m + H_int)
                then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl hcast
      _ = ∑ n ∈ (Finset.Icc 1 N_max).filter (fun n ↦ D < qPart q n),
            ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊,
              if m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊ ∧ n ∈ Finset.Ioc m (m + H_int)
                then (1 : ℝ) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ _n ∈ (Finset.Icc 1 N_max).filter (fun n ↦ D < qPart q n), (H_int : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [Finset.sum_boole]
          have hsub_m : (Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊).filter
              (fun m ↦ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊ ∧ n ∈ Finset.Ioc m (m + H_int)) ⊆
              Finset.Ico (n - H_int) n := fun m hm ↦ by
            have h := (Finset.mem_filter.mp hm).2.2
            simp only [Finset.mem_Ioc, Finset.mem_Ico] at h ⊢; omega
          exact_mod_cast (Finset.card_le_card hsub_m).trans (by rw [Nat.card_Ico]; omega)
      _ = (H_int : ℝ) * (((Finset.Icc 1 N_max).filter (fun n ↦ D < qPart q n)).card : ℝ) := by
          simp [nsmul_eq_mul, mul_comm]
  have hcount : (((Finset.Icc 1 N_max).filter (fun n ↦ D < qPart q n)).card : ℝ) ≤
      (N_max : ℝ) * ∑ d ∈ (Finset.Ioc D N_max).filter (fun d ↦ d.primeFactors ⊆ q.primeFactors),
        (1 : ℝ) / (d : ℝ) := by
    let Dset := (Finset.Ioc D N_max).filter (fun d ↦ d.primeFactors ⊆ q.primeFactors)
    have hcov : (Finset.Icc 1 N_max).filter (fun n ↦ D < qPart q n) ⊆
        Dset.biUnion (fun d ↦ (Finset.Icc 1 N_max).filter (d ∣ ·)) := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnI, hDn⟩
      have hd_le : qPart q n ≤ N_max :=
        (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 (qPart_dvd q n)).trans (Finset.mem_Icc.mp hnI).2
      exact Finset.mem_biUnion.mpr ⟨qPart q n, Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hDn, hd_le⟩, qPart_primeFactors_subset q n⟩,
        Finset.mem_filter.mpr ⟨hnI, qPart_dvd q n⟩⟩
    have hd_card : ∀ d ∈ Dset, (((Finset.Icc 1 N_max).filter (d ∣ ·)).card : ℝ) ≤
        (N_max : ℝ) * ((1 : ℝ) / (d : ℝ)) := fun d hd ↦ by
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hcard_le : ((Finset.Icc 1 N_max).filter (d ∣ ·)).card ≤ N_max / d := by
        have hsub : (Finset.Icc 1 N_max).filter (d ∣ ·) ⊆
            (Finset.Icc 1 (N_max / d)).image (fun k ↦ d * k) := fun n hn ↦ by
          rcases Finset.mem_filter.mp hn with ⟨hnI, k, rfl⟩
          have hnI' := Finset.mem_Icc.mp hnI
          exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
            ⟨Nat.pos_of_ne_zero (fun hk0 ↦ by simp [hk0] at hnI'),
              (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [hnI'.2])⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans (by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ _ |>.le))
      have hdiv_le : ((N_max / d : ℕ) : ℝ) ≤ (N_max : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
        rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr hd1)]
        exact_mod_cast Nat.div_mul_le_self N_max d
      exact (Nat.cast_le.mpr hcard_le).trans hdiv_le
    rw [Finset.mul_sum]
    calc (((Finset.Icc 1 N_max).filter (fun n ↦ D < qPart q n)).card : ℝ)
        ≤ ((Dset.biUnion (fun d ↦ (Finset.Icc 1 N_max).filter (d ∣ ·))).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hcov)
      _ ≤ ∑ d ∈ Dset, (((Finset.Icc 1 N_max).filter (d ∣ ·)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Dset, (N_max : ℝ) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hd_card
  rw [← Finset.mul_sum]
  calc (1 / Y₀) * ((1 / H_sub) * ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊,
          (((Finset.Ioc m (m + H_int)).filter (fun n ↦ D < qPart q n)).card : ℝ))
      ≤ (1 / Y₀) * ((1 / H_sub) *
          ((H_int : ℝ) * (((Finset.Icc 1 N_max).filter (fun n ↦ D < qPart q n)).card : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hswap (by positivity)) (by positivity)
    _ ≤ (1 / Y₀) * (((Finset.Icc 1 N_max).filter (fun n ↦ D < qPart q n)).card : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _)
          ((one_div_mul_eq_div _ _).trans_le ((div_le_one hH_pos).mpr hHi_le_Hs))
    _ ≤ (1 / Y₀) * ((3 * Y₀) * ((4 : ℝ) ^ q / Real.sqrt (D : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (hcount.trans (mul_le_mul hN_le (sum_smooth_tail_inv_le hq hD N_max)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by linarith))) (by positivity)
    _ = 3 * (4 : ℝ) ^ q / Real.sqrt (D : ℝ) := by field_simp [hY_pos.ne']

private lemma dyadic_rational_shift_bound
    {f : ArithmeticFunction ℂ} (hf_mult : f.IsMultiplicative) (hb : ∀ n, ‖f n‖ ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) (a : ℤ) {D M_sub L : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M_sub)
    (hL : 4 * D * M_sub ≤ L) {Y₀ : ℝ} (hLY : (L : ℝ) ≤ Y₀) {B_l2 : ℝ} (hB_nn : 0 ≤ B_l2)
    (hshort : ∀ (χ : DirichletCharacter ℂ q) (d : ℕ), 1 ≤ d → d ≤ D →
      (1 / (Y₀ / (d : ℝ))) * ∑ y ∈ Finset.Ioc ⌊Y₀ / (d : ℝ)⌋₊ ⌊2 * (Y₀ / (d : ℝ))⌋₊,
        ‖shortIntervalAvg (arithTwist f χ) (y : ℝ) (((L : ℝ) / (M_sub : ℝ)) / (d : ℝ))‖ ^ 2 ≤
          B_l2 ^ 2) :
    let H_int := L / M_sub
    let H_sub := (L : ℝ) / (M_sub : ℝ)
    (1 / Y₀) * ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊, (1 / H_sub) *
      ‖∑ n ∈ Finset.Ioc m (m + H_int), f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))‖ ≤
      3 * (4 : ℝ) ^ q / Real.sqrt (D : ℝ) +
        (D : ℝ) * (q.totient : ℝ) * (2 * B_l2 + 1 / Y₀ + 2 / H_sub) := by
  intro H_int H_sub
  have : NeZero q := ⟨by omega⟩
  have hL1 : 1 ≤ L := by nlinarith
  have hY1 : 1 ≤ Y₀ := le_trans (by exact_mod_cast hL1) hLY
  have hY_pos : 0 < Y₀ := by linarith
  have hMpos : (0 : ℝ) < (M_sub : ℝ) := Nat.cast_pos.mpr hM
  have hH_pos : 0 < H_sub := div_pos (Nat.cast_pos.mpr hL1) hMpos
  have hHi_le_Hs : (H_int : ℝ) ≤ H_sub := by
    dsimp only [H_int, H_sub]; rw [le_div_iff₀ hMpos]; exact_mod_cast Nat.div_mul_le_self L M_sub
  have hHi_le_Y : (H_int : ℝ) ≤ Y₀ :=
    hHi_le_Hs.trans ((div_le_self (Nat.cast_nonneg L) (by exact_mod_cast hM)).trans hLY)
  let Dsm := (Finset.Icc 1 D).filter (fun d ↦ d.primeFactors ⊆ q.primeFactors)
  have hsingle_m : ∀ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊,
      (1 / H_sub) *
        ‖∑ n ∈ Finset.Ioc m (m + H_int), f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))‖ ≤
      (1 / H_sub) * (((Finset.Ioc m (m + H_int)).filter (fun n ↦ D < qPart q n)).card : ℝ) +
      ∑ d ∈ Dsm, ∑ χ : DirichletCharacter ℂ q,
        ((1 / (d : ℝ)) *
          ‖shortIntervalAvg (arithTwist f χ) ((m / d : ℕ) : ℝ) (H_sub / (d : ℝ))‖ + 1 / H_sub) :=
    fun m hm ↦ by
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Ioc.mp hm).1; have := Nat.floor_pos.mpr hY1; omega
      have hsplit : ∑ n ∈ Finset.Ioc m (m + H_int),
            f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) =
          (∑ n ∈ (Finset.Ioc m (m + H_int)).filter (fun n ↦ D < qPart q n),
            f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))) +
          ∑ d ∈ Dsm, ∑ n ∈ (Finset.Ioc m (m + H_int)).filter (fun n ↦ qPart q n = d),
            f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc m (m + H_int))
          (fun n ↦ D < qPart q n)]
        congr 1
        have hle_eq : (Finset.Ioc m (m + H_int)).filter (fun n ↦ ¬ D < qPart q n) =
            Dsm.biUnion (fun d ↦ (Finset.Ioc m (m + H_int)).filter (fun n ↦ qPart q n = d)) := by
          ext n; simp only [Finset.mem_filter, Finset.mem_biUnion, Dsm, Finset.mem_Icc]
          constructor
          · rintro ⟨hnI, hnot⟩
            exact ⟨qPart q n, ⟨⟨qPart_pos q n, not_lt.mp hnot⟩, qPart_primeFactors_subset q n⟩,
              hnI, rfl⟩
          · rintro ⟨d, ⟨⟨_, hdD⟩, _⟩, hnI, rfl⟩; exact ⟨hnI, not_lt.mpr hdD⟩
        rw [hle_eq, Finset.sum_biUnion fun d₁ _ d₂ _ hne ↦ Finset.disjoint_left.mpr fun n h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
      have htail_m : ‖∑ n ∈ (Finset.Ioc m (m + H_int)).filter (fun n ↦ D < qPart q n),
            f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))‖ ≤
          (((Finset.Ioc m (m + H_int)).filter (fun n ↦ D < qPart q n)).card : ℝ) := by
        calc ‖∑ n ∈ (Finset.Ioc m (m + H_int)).filter (fun n ↦ D < qPart q n),
                f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))‖
            ≤ ∑ _n ∈ (Finset.Ioc m (m + H_int)).filter (fun n ↦ D < qPart q n), (1 : ℝ) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
                rw [norm_mul, norm_addChar, mul_one]; exact hb n)
          _ = _ := by simp
      have hd_term : ∀ d ∈ Dsm,
          (1 / H_sub) * ‖∑ n ∈ (Finset.Ioc m (m + H_int)).filter (fun n ↦ qPart q n = d),
              f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))‖ ≤
          ∑ χ : DirichletCharacter ℂ q,
            ((1 / (d : ℝ)) *
              ‖shortIntervalAvg (arithTwist f χ) ((m / d : ℕ) : ℝ) (H_sub / (d : ℝ))‖ +
              1 / H_sub) := fun d hd ↦ by
        rcases Finset.mem_filter.mp hd with ⟨hdI, hds⟩
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
        have hdD : d ≤ D := (Finset.mem_Icc.mp hdI).2
        have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        let gd : ZMod q → ℂ := fun b ↦
          addChar (-((a : ℝ) * (d : ℝ) * ((b.val : ℕ) : ℝ) / (q : ℝ)))
        have hgd : ∀ b, ‖gd b‖ ≤ 1 := fun b ↦ by rw [norm_addChar]
        have hbij : ∑ n ∈ (Finset.Ioc m (m + H_int)).filter (fun n ↦ qPart q n = d),
              f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ))) =
            f d * ∑ k ∈ (Finset.Ioc (m / d) ((m + H_int) / d)).filter (fun k ↦ k.Coprime q),
              f k * gd (k : ZMod q) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_nbij (fun k ↦ d * k) (fun k hk ↦ ?_)
            (fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_left hd1 heq)
            (fun n hn ↦ ?_) (fun k hk ↦ ?_)).symm
          · rcases Finset.mem_filter.mp hk with ⟨hkI, hkc⟩
            have hdkI : d * k ∈ Finset.Ioc m (m + H_int) := (Ioc_div_iff hd1).mpr hkI
            have hk1 : 1 ≤ k := by
              have h1 : m < d * k := (Finset.mem_Ioc.mp hdkI).1
              exact Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at h1
            exact Finset.mem_filter.mpr ⟨hdkI, qPart_mul_of_smooth_coprime hd1 hk1 hds hkc⟩
          · rcases Finset.mem_filter.mp hn with ⟨hnI, hqEq⟩
            have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hnI).1; omega
            refine ⟨qCoprimePart q n, Finset.mem_filter.mpr ⟨?_, qCoprimePart_coprime hq hn1⟩, ?_⟩
            · rw [← Ioc_div_iff hd1, ← hqEq, qPart_mul_qCoprimePart]; exact hnI
            · dsimp only; rw [← hqEq, qPart_mul_qCoprimePart]
          · rcases Finset.mem_filter.mp hk with ⟨hkI, hkc⟩
            have hdk_cop : d.Coprime k := by
              by_contra hnc
              obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hnc
              have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors (hds (Nat.mem_primeFactors.mpr
                ⟨hp, dvd_trans hpdvd (Nat.gcd_dvd_left _ _), by omega⟩))
              exact hp.not_dvd_one (hkc.gcd_eq_one ▸ Nat.dvd_gcd
                (dvd_trans hpdvd (Nat.gcd_dvd_right _ _)) hpq)
            rw [hf_mult.2 hdk_cop, addChar_rat_mod a d k]; ring
        have hchar_exp : ∑ k ∈ (Finset.Ioc (m / d) ((m + H_int) / d)).filter (fun k ↦ k.Coprime q),
              f k * gd (k : ZMod q) =
            ∑ χ : DirichletCharacter ℂ q,
              ((1 / (q.totient : ℂ)) * ∑ b : ZMod q, χ⁻¹ b * gd b) *
                ∑ k ∈ Finset.Ioc (m / d) ((m + H_int) / d), arithTwist f χ k := by
          have hterm_k : ∀ k ∈ (Finset.Ioc (m / d) ((m + H_int) / d)).filter (fun k ↦ k.Coprime q),
              f k * gd (k : ZMod q) =
                ∑ χ : DirichletCharacter ℂ q,
                  ((1 / (q.totient : ℂ)) * ∑ b : ZMod q, χ⁻¹ b * gd b) * arithTwist f χ k :=
            fun k hk ↦ by
              have hunit : IsUnit (k : ZMod q) :=
                (ZMod.isUnit_iff_coprime k q).mpr (Finset.mem_filter.mp hk).2
              rw [fourier_expand_coprime gd hunit, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun χ _ ↦ by rw [arithTwist_apply]; ring
          rw [Finset.sum_congr rfl hterm_k, Finset.sum_comm]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [Finset.mul_sum]
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_).trans
            (Finset.mul_sum _ _ _).symm
          have hnot_u : ¬ IsUnit (k : ZMod q) := fun hu ↦
            hk_not (Finset.mem_filter.mpr ⟨‹_›, (ZMod.isUnit_iff_coprime k q).mp hu⟩)
          rw [arithTwist_apply, χ.map_nonunit hnot_u, mul_zero, mul_zero]
        rw [hbij, hchar_exp, norm_mul]
        refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hb d))
          (by positivity)).trans ?_
        refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq
          (Finset.mul_sum _ _ _)).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
          (norm_fourier_coeff_div_totient_le_one χ gd hgd)) (by positivity)).trans ?_
        have hfl_eq : ⌊H_sub / (d : ℝ)⌋₊ = H_int / d := by
          have hdiv_eq : H_sub / (d : ℝ) = (L : ℝ) / ((M_sub * d : ℕ) : ℝ) := by
            dsimp only [H_sub]; push_cast; ring
          have hMd_pos : 0 < M_sub * d := Nat.mul_pos hM hd1
          have hMd_posR : (0 : ℝ) < ((M_sub * d : ℕ) : ℝ) := Nat.cast_pos.mpr hMd_pos
          have hfl_nat : ⌊(L : ℝ) / ((M_sub * d : ℕ) : ℝ)⌋₊ = L / (M_sub * d) := by
            rw [Nat.floor_eq_iff (by positivity)]
            refine ⟨(le_div_iff₀ hMd_posR).mpr
                (by exact_mod_cast Nat.div_mul_le_self L (M_sub * d)),
              (div_lt_iff₀ hMd_posR).mpr ?_⟩
            have hlt_n : L < (L / (M_sub * d) + 1) * (M_sub * d) := by
              have h1 := Nat.div_add_mod L (M_sub * d); have h2 := Nat.mod_lt L hMd_pos
              rw [add_mul, one_mul, mul_comm (L / (M_sub * d))]; omega
            exact_mod_cast hlt_n
          rw [hdiv_eq, hfl_nat, ← Nat.div_div_eq_div_mul]
        have hR1 : m / d + ⌊H_sub / (d : ℝ)⌋₊ ≤ (m + H_int) / d := by
          rw [hfl_eq]; exact Nat.div_add_div_le_add_div
        have hR2 : (m + H_int) / d ≤ m / d + ⌊H_sub / (d : ℝ)⌋₊ + 1 := by
          rw [hfl_eq]
          have hm_eq := Nat.div_add_mod m d; have hH_eq := Nat.div_add_mod H_int d
          have hm_lt := Nat.mod_lt m (by omega : 0 < d)
          have hH_lt := Nat.mod_lt H_int (by omega : 0 < d)
          have hlt : m + H_int < (m / d + H_int / d + 2) * d := by
            rw [mul_comm, mul_add, mul_add]; omega
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr hlt; omega
        have hsum_cmp := norm_sum_Ioc_sub_Ioc_le (a := m / d) (norm_arithTwist_le_one hb χ) hR1 hR2
        have havg_eq : (1 / (d : ℝ)) *
            ‖shortIntervalAvg (arithTwist f χ) ((m / d : ℕ) : ℝ) (H_sub / (d : ℝ))‖ =
            (1 / H_sub) * ‖∑ k ∈ Finset.Ioc (m / d) (m / d + ⌊H_sub / (d : ℝ)⌋₊),
              arithTwist f χ k‖ := by
          rw [shortIntervalAvg_eq_Ioc _ _ (by positivity), norm_mul, norm_div, norm_one,
            Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc]
          congr 1; field_simp [hdpos.ne', hH_pos.ne']
        rw [havg_eq]
        exact (mul_le_mul_of_nonneg_left hsum_cmp (by positivity)).trans_eq (by ring)
      rw [hsplit]
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add htail_m
        (norm_sum_le _ _))) (by positivity)).trans ?_
      rw [mul_add, Finset.mul_sum]
      exact add_le_add le_rfl (Finset.sum_le_sum hd_term)
  have hsum_all := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsingle_m)
    (by positivity : (0 : ℝ) ≤ 1 / Y₀)).trans_eq (by rw [Finset.sum_add_distrib, mul_add])
  refine hsum_all.trans (add_le_add (smooth_tail_dyadic_bound hq hD hY1 hH_pos hHi_le_Hs hHi_le_Y)
    ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  have hDsm_card : (Dsm.card : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Nat.card_Icc]; omega)
  have hper_d : ∀ d ∈ Dsm, (1 / Y₀) * ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊,
      ∑ χ : DirichletCharacter ℂ q,
        ((1 / (d : ℝ)) *
          ‖shortIntervalAvg (arithTwist f χ) ((m / d : ℕ) : ℝ) (H_sub / (d : ℝ))‖ + 1 / H_sub) ≤
      (q.totient : ℝ) * (2 * B_l2 + 1 / Y₀ + 2 / H_sub) := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hdI, _⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hdD : d ≤ D := (Finset.mem_Icc.mp hdI).2
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    set Y : ℝ := Y₀ / (d : ℝ)
    have hY_ge1 : 1 ≤ Y := by
      dsimp only [Y]; rw [one_le_div hdpos]
      have hd_le_L : (d : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by nlinarith : d ≤ L)
      linarith
    have hY_pos' : 0 < Y := by linarith
    rw [Finset.sum_comm, Finset.mul_sum]
    have hper_χ : ∀ χ : DirichletCharacter ℂ q,
        (1 / Y₀) * ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊,
          ((1 / (d : ℝ)) *
            ‖shortIntervalAvg (arithTwist f χ) ((m / d : ℕ) : ℝ) (H_sub / (d : ℝ))‖ + 1 / H_sub) ≤
        2 * B_l2 + 1 / Y₀ + 2 / H_sub := fun χ ↦ by
      rw [Finset.sum_add_distrib, mul_add]
      have herr_H : (1 / Y₀) * ∑ _m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊, (1 / H_sub) ≤ 2 / H_sub := by
        rw [Finset.sum_const, nsmul_eq_mul]
        calc (1 / Y₀) * (((Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊).card : ℝ) * (1 / H_sub))
            ≤ (1 / Y₀) * ((2 * Y₀) * (1 / H_sub)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Ioc_card_le_two_mul hY1)
                (by positivity)) (by positivity)
          _ = 2 / H_sub := by field_simp [hY_pos.ne']
      let G : ℕ → ℝ := fun y ↦ ‖shortIntervalAvg (arithTwist f χ) (y : ℝ) (H_sub / (d : ℝ))‖
      have hG1 : ∀ y : ℕ, G y ≤ 1 := fun y ↦ by
        dsimp only [G]
        rw [shortIntervalAvg_eq_Ioc _ _ (by positivity), norm_mul, norm_div, norm_one,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hsum_le : ‖∑ k ∈ Finset.Ioc y (y + ⌊H_sub / (d : ℝ)⌋₊), arithTwist f χ k‖ ≤
            H_sub / (d : ℝ) := by
          calc ‖∑ k ∈ Finset.Ioc y (y + ⌊H_sub / (d : ℝ)⌋₊), arithTwist f χ k‖
              ≤ ∑ _k ∈ Finset.Ioc y (y + ⌊H_sub / (d : ℝ)⌋₊), (1 : ℝ) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_arithTwist_le_one hb χ k)
            _ = (⌊H_sub / (d : ℝ)⌋₊ : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
            _ ≤ H_sub / (d : ℝ) := Nat.floor_le (by positivity)
        exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
          (one_div_mul_cancel (div_pos hH_pos hdpos).ne')
      have hfiber : ∀ y : ℕ, ((Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊).filter (fun m ↦ m / d = y)).card ≤ d :=
        fun y ↦ by
          have hsub : (Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊).filter (fun m ↦ m / d = y) ⊆
              Finset.Ico (d * y) (d * y + d) := fun m hm ↦ by
            have hdiv_eq : m / d = y := (Finset.mem_filter.mp hm).2
            have h1 := Nat.div_add_mod m d; have h2 := Nat.mod_lt m (by omega : 0 < d)
            rw [hdiv_eq] at h1; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Ico]; omega)
      have hmap_Icc : ∀ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊, m / d ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊ :=
        fun m hm ↦ by
          rcases Finset.mem_Ioc.mp hm with ⟨hm1, hm2⟩
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · rw [Nat.le_div_iff_mul_le (by omega)]
            have h1 : (d : ℝ) * (⌊Y⌋₊ : ℝ) ≤ Y₀ := by
              have := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ Y)) hdpos.le
              rwa [show (d : ℝ) * Y = Y₀ by dsimp only [Y]; field_simp [hdpos.ne']] at this
            have h2 : (⌊Y⌋₊ * d : ℕ) ≤ ⌊Y₀⌋₊ :=
              (Nat.le_floor_iff (by linarith)).mpr (by push_cast; linarith)
            omega
          · have h1 : (m : ℝ) ≤ 2 * Y₀ :=
              (Nat.cast_le.mpr hm2).trans (Nat.floor_le (by linarith))
            have h2 : ((m / d : ℕ) : ℝ) ≤ 2 * Y := by
              have hdiv_r : ((m / d : ℕ) : ℝ) * (d : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast Nat.div_mul_le_self m d
              dsimp only [Y]; rw [show 2 * (Y₀ / (d : ℝ)) = (2 * Y₀) / (d : ℝ) by ring,
                le_div_iff₀ hdpos]; linarith
            exact (Nat.le_floor_iff (by linarith)).mpr h2
      have hsum_m : ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊, (1 / (d : ℝ)) * G (m / d) ≤
          G ⌊Y⌋₊ + ∑ y ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, G y := by
        have hpart : Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊ = (Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊).biUnion
            (fun y ↦ (Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊).filter (fun m ↦ m / d = y)) := by
          ext m; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hm ↦ ⟨m / d, hmap_Icc m hm, hm, rfl⟩, fun ⟨_, _, hm, _⟩ ↦ hm⟩
        have hdisj : (Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊ : Set ℕ).PairwiseDisjoint
            (fun y ↦ (Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊).filter (fun m ↦ m / d = y)) :=
          fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun m h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hIcc_split : Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊ = insert ⌊Y⌋₊ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
          have := Nat.floor_mono (show Y ≤ 2 * Y by linarith); omega
        calc ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊, (1 / (d : ℝ)) * G (m / d)
            = ∑ y ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊,
                ∑ m ∈ (Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊).filter (fun m ↦ m / d = y),
                  (1 / (d : ℝ)) * G (m / d) := by
              conv_lhs => rw [hpart]
              rw [Finset.sum_biUnion hdisj]
          _ ≤ ∑ y ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊, G y := Finset.sum_le_sum fun y _ ↦ by
              calc ∑ m ∈ (Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊).filter (fun m ↦ m / d = y),
                      (1 / (d : ℝ)) * G (m / d)
                  = (((Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊).filter (fun m ↦ m / d = y)).card : ℝ) *
                      ((1 / (d : ℝ)) * G y) := by
                    rw [Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2],
                      Finset.sum_const, nsmul_eq_mul]
                _ ≤ (d : ℝ) * ((1 / (d : ℝ)) * G y) :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfiber y))
                      (mul_nonneg (by positivity) (norm_nonneg _))
                _ = G y := by field_simp [hdpos.ne']
          _ = G ⌊Y⌋₊ + ∑ y ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, G y := by
              rw [hIcc_split, Finset.sum_insert (by simp)]
      have hcs_l1 : (1 / Y) * ∑ y ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, G y ≤ 2 * B_l2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (fun _ ↦ (1 : ℝ)) G
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hsum_sq : ∑ y ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, G y ^ 2 ≤ Y * B_l2 ^ 2 := by
          have := mul_le_mul_of_nonneg_left (hshort χ d hd1 hdD) hY_pos'.le
          rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hY_pos'.ne', one_mul] at this
        have hsq : ((1 / Y) * ∑ y ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, G y) ^ 2 ≤ (2 * B_l2) ^ 2 := by
          rw [mul_pow, one_div_pow]
          have hnum : (∑ y ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, G y) ^ 2 ≤ 2 * Y ^ 2 * B_l2 ^ 2 :=
            (hcs.trans (mul_le_mul (Ioc_card_le_two_mul hY_ge1) hsum_sq
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))).trans_eq (by ring)
          calc (1 / Y ^ 2) * (∑ y ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, G y) ^ 2
              ≤ (1 / Y ^ 2) * (2 * Y ^ 2 * B_l2 ^ 2) :=
                mul_le_mul_of_nonneg_left hnum (by positivity)
            _ = 2 * B_l2 ^ 2 := by field_simp [hY_pos'.ne']
            _ ≤ (2 * B_l2) ^ 2 := by nlinarith [sq_nonneg B_l2]
        exact (sq_le_sq₀ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          (by positivity)).mp hsq
      have hmain_χ : (1 / Y₀) * ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊, (1 / (d : ℝ)) * G (m / d) ≤
          2 * B_l2 + 1 / Y₀ := by
        have h1 : (1 / Y₀) * (G ⌊Y⌋₊ + ∑ y ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, G y) =
            (1 / Y₀) * G ⌊Y⌋₊ +
              (1 / (d : ℝ)) * ((1 / Y) * ∑ y ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, G y) := by
          dsimp only [Y]; field_simp [hY_pos.ne', hdpos.ne']
        have h2 : (1 / Y₀) * G ⌊Y⌋₊ ≤ 1 / Y₀ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hG1 ⌊Y⌋₊) (by positivity)
        have h3 : (1 / (d : ℝ)) * ((1 / Y) * ∑ y ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, G y) ≤ 2 * B_l2 :=
          (mul_le_mul_of_nonneg_left hcs_l1 (by positivity)).trans
            (mul_le_of_le_one_left (by positivity)
              (div_le_one_of_le₀ (by exact_mod_cast hd1) hdpos.le))
        exact ((mul_le_mul_of_nonneg_left hsum_m (by positivity)).trans_eq h1).trans (by linarith)
      linarith
    exact (Finset.sum_le_sum fun χ _ ↦ hper_χ χ).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, card_dirichletCharacter_eq_totient q, nsmul_eq_mul])
  calc ∑ d ∈ Dsm, (1 / Y₀) * ∑ m ∈ Finset.Ioc ⌊Y₀⌋₊ ⌊2 * Y₀⌋₊, ∑ χ : DirichletCharacter ℂ q,
          ((1 / (d : ℝ)) *
            ‖shortIntervalAvg (arithTwist f χ) ((m / d : ℕ) : ℝ) (H_sub / (d : ℝ))‖ + 1 / H_sub)
      ≤ ∑ _d ∈ Dsm, ((q.totient : ℝ) * (2 * B_l2 + 1 / Y₀ + 2 / H_sub)) :=
        Finset.sum_le_sum hper_d
    _ = (Dsm.card : ℝ) * ((q.totient : ℝ) * (2 * B_l2 + 1 / Y₀ + 2 / H_sub)) := by
        simp [nsmul_eq_mul]
    _ ≤ (D : ℝ) * (q.totient : ℝ) * (2 * B_l2 + 1 / Y₀ + 2 / H_sub) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hDsm_card (mul_nonneg (Nat.cast_nonneg _) (by positivity))

/-- **Pillar 2C — Major-arc reduction to untwisted character-twisted short intervals**:
for every $\varepsilon > 0$, major-arc width $K \ge 1$, and modulus bound $Q \ge 1$, there exist
smooth-part cutoff $D \ge 1$, subinterval count $M_{\mathrm{sub}} \ge 1$, and minimum length
$L_0 \ge 4 D M_{\mathrm{sub}}$ such that for any $1$-bounded multiplicative function $f$, any
rational $a/q$ with $1 \le q \le Q$, any $|\alpha - a/q| \le K / L$, and any $L_0 \le L \le X$,
uniform $L^2$ bounds on `Pretentious.shortIntervalAvg (arithTwist f χ)` at scales
$H_{\mathrm{sub}} / d$ ($1 \le d \le D$, $Y \in [X/d, 2X/d]$) imply
`twistedShortIntervalL2 f X L α ≤ ε`. -/
theorem exists_majorArc_twistedShortIntervalL2_le :
    ∀ (ε K : ℝ) (Q : ℕ), 0 < ε → 1 ≤ K → 1 ≤ Q →
      ∃ (D M_sub : ℕ) (L₀ : ℝ), 1 ≤ D ∧ 1 ≤ M_sub ∧ (4 * (D : ℝ) * (M_sub : ℝ)) ≤ L₀ ∧
        ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
        ∀ (q : ℕ) (a : ℤ), 1 ≤ q → q ≤ Q →
        ∀ (α X : ℝ) (L : ℕ),
          |α - (a : ℝ) / (q : ℝ)| ≤ K / (L : ℝ) →
          L₀ ≤ (L : ℝ) →
          (L : ℝ) ≤ X →
          let H_sub : ℝ := (L : ℝ) / (M_sub : ℝ)
          (∀ (χ : DirichletCharacter ℂ q) (d : ℕ), 1 ≤ d → d ≤ D →
            ∀ (Y : ℝ), X / (d : ℝ) ≤ Y → Y ≤ 2 * X / (d : ℝ) →
              (1 / Y) * ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
                ‖_root_.Pretentious.shortIntervalAvg (arithTwist f χ) (m : ℝ)
                  (H_sub / (d : ℝ))‖ ^ 2 ≤
                  (ε / (1000 * ((Q : ℝ) + 1) * (D : ℝ))) ^ 2) →
          twistedShortIntervalL2 f X L α ≤ ε := by
  intro ε K Q hε hK hQ
  set M_sub : ℕ := ⌈32 * Real.pi * K / ε⌉₊ + 1
  set D : ℕ := ⌈(72 * (4 : ℝ) ^ Q / ε) ^ 2⌉₊ + 1
  set L₀ : ℝ := max (4 * (D : ℝ) * (M_sub : ℝ))
    (88 * (D : ℝ) * (Q : ℝ) * (M_sub : ℝ) / ε)
  have hD1 : 1 ≤ D := by omega
  have hM1 : 1 ≤ M_sub := by omega
  refine ⟨D, M_sub, L₀, hD1, hM1, le_max_left _ _,
    fun f hf_mult hb q a hq hqQ α X L harc hL0 hLX hshort ↦ ?_⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hMpos : (0 : ℝ) < (M_sub : ℝ) := Nat.cast_pos.mpr hM1
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have h4DM : 4 * D * M_sub ≤ L := by
    exact_mod_cast (le_max_left _ _).trans hL0
  have hL1 : 1 ≤ L := by nlinarith
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hX1 : 1 ≤ X := le_trans (by exact_mod_cast hL1) hLX
  have hXpos : 0 < X := by linarith
  set H_int : ℕ := L / M_sub
  set H_sub : ℝ := (L : ℝ) / (M_sub : ℝ)
  have hH_pos : 0 < H_sub := div_pos hLpos hMpos
  have hL2_le_L1 : twistedShortIntervalL2 f X L α ≤
      (1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        ‖(1 / (L : ℂ)) * ∑ n ∈ Finset.Ioc m (m + L),
          f n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ := by
    rw [twistedShortIntervalL2_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
    have hnorm1 : ‖(1 / (L : ℂ)) * ∑ n ∈ Finset.Ioc m (m + L),
        f n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hsum : ‖∑ n ∈ Finset.Ioc m (m + L),
          f n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ≤ (L : ℝ) := by
        calc ‖∑ n ∈ Finset.Ioc m (m + L),
                f n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖
            ≤ ∑ _n ∈ Finset.Ioc m (m + L), (1 : ℝ) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
                rw [norm_mul, addChar_neg_mul_eq, norm_addChar, mul_one]; exact hb n)
          _ = (L : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (one_div_mul_cancel hLpos.ne')
    nlinarith [norm_nonneg ((1 / (L : ℂ)) * ∑ n ∈ Finset.Ioc m (m + L),
      f n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ)))]
  let T : ℕ → ℝ := fun m ↦ (1 / H_sub) *
    ‖∑ n ∈ Finset.Ioc m (m + H_int), f n * addChar (-((a : ℝ) / (q : ℝ) * (n : ℝ)))‖
  have hT_nn : ∀ m, 0 ≤ T m := fun _ ↦ by positivity
  have hstep1 : (1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        ‖(1 / (L : ℂ)) * ∑ n ∈ Finset.Ioc m (m + L),
          f n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ≤
      ((1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, T m) +
      2 * ((1 / (2 * X)) * ∑ m ∈ Finset.Ioc ⌊2 * X⌋₊ ⌊2 * (2 * X)⌋₊, T m) +
      4 * Real.pi * K / (M_sub : ℝ) + 2 * (M_sub : ℝ) / (L : ℝ) := by
    have hpf := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) fun m _ ↦
        phase_freeze_single_m hb a hM1 hL1 harc m) (by positivity : (0 : ℝ) ≤ 1 / X)
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hpf
    have hshift_j : ∀ j ∈ Finset.range M_sub,
        ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, T (m + j * H_int) ≤
          (∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, T m) +
            ∑ m ∈ Finset.Ioc ⌊2 * X⌋₊ ⌊2 * (2 * X)⌋₊, T m := fun j hj ↦ by
      have hj_le : j * H_int ≤ L :=
        (Nat.mul_le_mul_right H_int (Finset.mem_range.mp hj).le).trans (Nat.mul_div_le L M_sub)
      have himg : ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, T (m + j * H_int) =
          ∑ m' ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).image (fun m ↦ m + j * H_int), T m' :=
        (Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)).symm
      rw [himg]
      have hsub : (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).image (fun m ↦ m + j * H_int) ⊆
          Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ∪ Finset.Ioc ⌊2 * X⌋₊ ⌊2 * (2 * X)⌋₊ := fun m' hm' ↦ by
        rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
        rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
        have hle4 : m + j * H_int ≤ ⌊2 * (2 * X)⌋₊ := by
          refine (Nat.le_floor_iff (by linarith)).mpr ?_
          have hm_le : (m : ℝ) ≤ 2 * X := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith))
          have hj_le_X : ((j * H_int : ℕ) : ℝ) ≤ X := (Nat.cast_le.mpr hj_le).trans hLX
          rw [Nat.cast_add]; linarith
        simp only [Finset.mem_union, Finset.mem_Ioc]
        rcases le_or_gt (m + j * H_int) ⌊2 * X⌋₊ with hle | hgt
        · exact Or.inl ⟨by omega, hle⟩
        · exact Or.inr ⟨hgt, hle4⟩
      have hdisj : Disjoint (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) (Finset.Ioc ⌊2 * X⌋₊ ⌊2 * (2 * X)⌋₊) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by simp only [Finset.mem_Ioc] at h1 h2; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hT_nn _).trans_eq
        (Finset.sum_union hdisj)
    have hmain : (1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          (1 / (M_sub : ℝ)) * ∑ j ∈ Finset.range M_sub, T (m + j * H_int) ≤
        ((1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, T m) +
          2 * ((1 / (2 * X)) * ∑ m ∈ Finset.Ioc ⌊2 * X⌋₊ ⌊2 * (2 * X)⌋₊, T m) := by
      have hcomm : ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
            (1 / (M_sub : ℝ)) * ∑ j ∈ Finset.range M_sub, T (m + j * H_int) =
          (1 / (M_sub : ℝ)) * ∑ j ∈ Finset.range M_sub,
            ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, T (m + j * H_int) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      rw [hcomm]
      have havg : (1 / (M_sub : ℝ)) * ∑ j ∈ Finset.range M_sub,
            ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, T (m + j * H_int) ≤
          (∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, T m) +
            ∑ m ∈ Finset.Ioc ⌊2 * X⌋₊ ⌊2 * (2 * X)⌋₊, T m := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift_j) (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hMpos.ne']
      refine (mul_le_mul_of_nonneg_left havg (by positivity)).trans_eq ?_
      field_simp [hXpos.ne']
    have herr1 : (1 / X) * (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) *
        (2 * Real.pi * K / (M_sub : ℝ))) ≤ 4 * Real.pi * K / (M_sub : ℝ) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Ioc_card_le_two_mul hX1)
        (by positivity)) (by positivity)).trans_eq (by field_simp [hXpos.ne']; ring)
    have herr2 : (1 / X) * (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) *
        ((M_sub : ℝ) / (L : ℝ))) ≤ 2 * (M_sub : ℝ) / (L : ℝ) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Ioc_card_le_two_mul hX1)
        (by positivity)) (by positivity)).trans_eq (by field_simp [hXpos.ne'])
    rw [mul_add, mul_add] at hpf
    change (1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        ‖(1 / (L : ℂ)) * ∑ n ∈ Finset.Ioc m (m + L),
          f n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ≤
      (1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          (1 / (M_sub : ℝ)) * ∑ j ∈ Finset.range M_sub, T (m + j * H_int) +
        (1 / X) * (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) * (2 * Real.pi * K / (M_sub : ℝ))) +
        (1 / X) * (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) * ((M_sub : ℝ) / (L : ℝ))) at hpf
    linarith only [hpf, hmain, herr1, herr2]
  set B_l2 : ℝ := ε / (1000 * ((Q : ℝ) + 1) * (D : ℝ))
  have hB_nn : 0 ≤ B_l2 := by positivity
  have hSX := dyadic_rational_shift_bound hf_mult hb hq a hD1 hM1 h4DM hLX hB_nn
    (fun χ d hd1 hdD ↦ hshort χ d hd1 hdD (X / (d : ℝ)) le_rfl
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg d)))
  have hS2X := dyadic_rational_shift_bound hf_mult hb hq a hD1 hM1 h4DM
    (by linarith : (L : ℝ) ≤ 2 * X) hB_nn (fun χ d hd1 hdD ↦ hshort χ d hd1 hdD (2 * X / (d : ℝ))
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg d)) le_rfl)
  have hφ_le_Q : (q.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Nat.totient_le q).trans hqQ
  have h4q_le : (4 : ℝ) ^ q ≤ (4 : ℝ) ^ Q := pow_le_pow_right₀ (by norm_num) hqQ
  have hinv_X : 1 / X ≤ 1 / (L : ℝ) := one_div_le_one_div_of_le hLpos hLX
  have hinv_2X : 1 / (2 * X) ≤ 1 / (L : ℝ) := one_div_le_one_div_of_le hLpos (by linarith)
  have h1_freeze : 4 * Real.pi * K / (M_sub : ℝ) ≤ ε / 8 := by
    have hMge : 32 * Real.pi * K / ε ≤ (M_sub : ℝ) := by
      have hceil := Nat.le_ceil (32 * Real.pi * K / ε)
      have hMcast : (M_sub : ℝ) = (⌈32 * Real.pi * K / ε⌉₊ : ℝ) + 1 := by
        dsimp only [M_sub]; push_cast; rfl
      linarith
    rw [div_le_iff₀ hMpos]
    have := (div_le_iff₀ hε).mp hMge; linarith
  have h2_tail : 9 * (4 : ℝ) ^ q / Real.sqrt (D : ℝ) ≤ ε / 8 := by
    have hDge : (72 * (4 : ℝ) ^ Q / ε) ^ 2 ≤ (D : ℝ) := by
      have hceil := Nat.le_ceil ((72 * (4 : ℝ) ^ Q / ε) ^ 2)
      have hDcast : (D : ℝ) = (⌈(72 * (4 : ℝ) ^ Q / ε) ^ 2⌉₊ : ℝ) + 1 := by
        dsimp only [D]; push_cast; rfl
      linarith
    have hsqrtD : 72 * (4 : ℝ) ^ Q / ε ≤ Real.sqrt (D : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 72 * (4 : ℝ) ^ Q / ε)]
      exact Real.sqrt_le_sqrt hDge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hDpos)]
    have h1 := (div_le_iff₀ hε).mp hsqrtD
    have h2 : 9 * (4 : ℝ) ^ q ≤ 9 * (4 : ℝ) ^ Q := by linarith
    linarith
  have h3_main : 3 * ((D : ℝ) * (q.totient : ℝ) * (2 * B_l2)) ≤ ε / 8 := by
    have h1 : (D : ℝ) * (q.totient : ℝ) * (2 * B_l2) ≤
        (D : ℝ) * ((Q : ℝ) + 1) * (2 * B_l2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hDpos.le) (by positivity)
    have h2 : (D : ℝ) * ((Q : ℝ) + 1) * (2 * B_l2) = ε / 500 := by
      dsimp only [B_l2]; field_simp [hDpos.ne', (show ((Q : ℝ) + 1) ≠ 0 by positivity)]
      ring
    linarith
  have h4_L : 2 * (M_sub : ℝ) / (L : ℝ) +
      (D : ℝ) * (q.totient : ℝ) * (1 / X + 2 / H_sub) +
      2 * ((D : ℝ) * (q.totient : ℝ) * (1 / (2 * X) + 2 / H_sub)) ≤ ε / 8 := by
    have h1 : 2 * (M_sub : ℝ) / (L : ℝ) ≤
        2 * (D : ℝ) * (Q : ℝ) * (M_sub : ℝ) / (L : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hLpos.le
      have hDQ : (1 : ℝ) ≤ (D : ℝ) * (Q : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ D * Q)
      nlinarith
    have h2 : (D : ℝ) * (q.totient : ℝ) * (1 / X + 2 / H_sub) ≤
        (D : ℝ) * (Q : ℝ) * (1 / (L : ℝ) + 2 * (M_sub : ℝ) / (L : ℝ)) := by
      have hH_eq : 2 / H_sub = 2 * (M_sub : ℝ) / (L : ℝ) := by
        dsimp only [H_sub]; field_simp [hLpos.ne', hMpos.ne']
      rw [hH_eq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hφ_le_Q hDpos.le)
        (add_le_add hinv_X le_rfl) (by positivity) (by positivity)
    have h3 : (D : ℝ) * (q.totient : ℝ) * (1 / (2 * X) + 2 / H_sub) ≤
        (D : ℝ) * (Q : ℝ) * (1 / (L : ℝ) + 2 * (M_sub : ℝ) / (L : ℝ)) := by
      have hH_eq : 2 / H_sub = 2 * (M_sub : ℝ) / (L : ℝ) := by
        dsimp only [H_sub]; field_simp [hLpos.ne', hMpos.ne']
      rw [hH_eq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hφ_le_Q hDpos.le)
        (add_le_add hinv_2X le_rfl) (by positivity) (by positivity)
    have h4 : (D : ℝ) * (Q : ℝ) * (1 / (L : ℝ) + 2 * (M_sub : ℝ) / (L : ℝ)) ≤
        3 * (D : ℝ) * (Q : ℝ) * (M_sub : ℝ) / (L : ℝ) := by
      have hM1r : (1 : ℝ) ≤ (M_sub : ℝ) := by exact_mod_cast hM1
      have hsum : 1 / (L : ℝ) + 2 * (M_sub : ℝ) / (L : ℝ) ≤ 3 * (M_sub : ℝ) / (L : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hLpos.le
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
    have hL_ge : 88 * (D : ℝ) * (Q : ℝ) * (M_sub : ℝ) / ε ≤ (L : ℝ) :=
      (le_max_right _ _).trans hL0
    have h5 : 11 * (D : ℝ) * (Q : ℝ) * (M_sub : ℝ) / (L : ℝ) ≤ ε / 8 := by
      rw [div_le_iff₀ hLpos]
      have := (div_le_iff₀ hε).mp hL_ge; linarith
    have halg : 2 * (D : ℝ) * (Q : ℝ) * (M_sub : ℝ) / (L : ℝ) +
        3 * (D : ℝ) * (Q : ℝ) * (M_sub : ℝ) / (L : ℝ) +
        2 * (3 * (D : ℝ) * (Q : ℝ) * (M_sub : ℝ) / (L : ℝ)) =
        11 * (D : ℝ) * (Q : ℝ) * (M_sub : ℝ) / (L : ℝ) := by ring
    linarith
  dsimp only at hSX hS2X
  change (1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, T m ≤
      3 * (4 : ℝ) ^ q / Real.sqrt (D : ℝ) +
        (D : ℝ) * (q.totient : ℝ) * (2 * B_l2 + 1 / X + 2 / H_sub) at hSX
  change (1 / (2 * X)) * ∑ m ∈ Finset.Ioc ⌊2 * X⌋₊ ⌊2 * (2 * X)⌋₊, T m ≤
      3 * (4 : ℝ) ^ q / Real.sqrt (D : ℝ) +
        (D : ℝ) * (q.totient : ℝ) * (2 * B_l2 + 1 / (2 * X) + 2 / H_sub) at hS2X
  have hcomb : (3 * (4 : ℝ) ^ q / Real.sqrt (D : ℝ) +
        (D : ℝ) * (q.totient : ℝ) * (2 * B_l2 + 1 / X + 2 / H_sub)) +
      2 * (3 * (4 : ℝ) ^ q / Real.sqrt (D : ℝ) +
        (D : ℝ) * (q.totient : ℝ) * (2 * B_l2 + 1 / (2 * X) + 2 / H_sub)) =
      9 * (4 : ℝ) ^ q / Real.sqrt (D : ℝ) + 3 * ((D : ℝ) * (q.totient : ℝ) * (2 * B_l2)) +
      (D : ℝ) * (q.totient : ℝ) * (1 / X + 2 / H_sub) +
      2 * ((D : ℝ) * (q.totient : ℝ) * (1 / (2 * X) + 2 / H_sub)) := by ring
  linarith only [hL2_le_L1, hstep1, hSX, hS2X, hcomb, h1_freeze, h2_tail, h3_main, h4_L, hε]

end MajorArcReduction

end PaperLib.Pretentious
