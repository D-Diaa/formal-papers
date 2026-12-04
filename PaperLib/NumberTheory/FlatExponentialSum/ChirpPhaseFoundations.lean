module

public import PaperLib.NumberTheory.GaussSum.TwistedUnitSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

/-!
# Quadratic-Phase Additive-Energy Bounds and Reciprocal Dissociativity

This module establishes the Fourier-analytic moment inequalities and reciprocal-sum multiplicity
bounds over $\mathbb{Z}/p\mathbb{Z}$ underlying flat exponential-sum estimates:

1. **Additive Character Parseval & Moment Bounds**: unit norm, conjugation, Parseval's identity for
   rescaled Fourier transforms over $\mathbb{Z}/p\mathbb{Z}$, the bilinear quadratic-phase
   additive-energy inequality
   $$\left|\sum_{b_1 \in B_1} \sum_{b_2 \in B_2} e_p(\theta(b_1 - b_2)^2)\right|
     \le |B_1|^{1/2} E(B_1, B_1)^{1/8} |B_2|^{1/2} E(B_2, B_2)^{1/8} p^{1/8},$$
   and the fourth-moment Fourier-convolution inequality on subsets of $\mathbb{Z}/p\mathbb{Z}$.
2. **Reciprocal $m$-Dissociativity & Fiber Multiplicity Bounds**: the reciprocal-sum uniqueness
   predicate on subsets of $\mathbb{Z}/p\mathbb{Z}$ together with its zero-fiber bound
   $\lambda(0) \le k! |A_2|^k$ and second-moment bound
   $\sum_{\xi} \lambda(\xi)^2 \le (2k)! |A_2|^{2k}$.

## Main declarations

- `FlatExponentialSum.norm_stdAddChar`, `FlatExponentialSum.conj_stdAddChar`,
  `FlatExponentialSum.parseval_stdAddChar_mul`,
  `FlatExponentialSum.norm_quadPhase_sum_le_addEnergy`,
  `FlatExponentialSum.norm_fourier_fourthMoment_pow_four_le`: Parseval identity, quadratic-phase
  additive-energy inequality, and fourth-moment Fourier-convolution inequality.
- `FlatExponentialSum.IsReciprocalDissociative`, `FlatExponentialSum.exists_perm_of_fiber_card_eq`,
  `FlatExponentialSum.reciprocalDiffFiber`, `FlatExponentialSum.reciprocalDiffCount`,
  `FlatExponentialSum.sum_reciprocalDiffCount`, `FlatExponentialSum.reciprocalDiffCount_zero_le`,
  `FlatExponentialSum.sum_sq_reciprocalDiffCount_le`: reciprocal dissociativity and fiber bounds.
-/

@[expose] public section

namespace FlatExponentialSum

section CharacterParsevalAndEnergy

/-- Every value of the standard additive character `ZMod.stdAddChar` on `ZMod p` (`p ≠ 0`) has
complex modulus `1`. -/
theorem norm_stdAddChar {p : ℕ} [NeZero p] (x : ZMod p) :
    ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one ?_ (NeZero.ne p)
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
    AddChar.map_zero_eq_one]

/-- Complex conjugation sends `ZMod.stdAddChar x` to `ZMod.stdAddChar (-x)`. -/
theorem conj_stdAddChar {p : ℕ} [NeZero p] (x : ZMod p) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) :=
  (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm

/-- Parseval's identity on `ZMod p` with a nonzero dilation `c`:
`∑ x, ‖∑ z, f z * e_p(c * x * z)‖^2 = p * ∑ z, ‖f z‖^2`. -/
theorem parseval_stdAddChar_mul {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (f : ZMod p → ℂ) :
    (∑ x : ZMod p, ‖∑ z : ZMod p, f z * ZMod.stdAddChar (c * x * z)‖ ^ 2) =
      (p : ℝ) * ∑ z : ZMod p, ‖f z‖ ^ 2 := by
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = (w * starRingEnd ℂ w).re := fun w ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hlhs_re : (∑ x : ZMod p, ‖∑ z : ZMod p, f z * ZMod.stdAddChar (c * x * z)‖ ^ 2) =
      (∑ x : ZMod p, (∑ z₁ : ZMod p, f z₁ * ZMod.stdAddChar (c * x * z₁)) *
        starRingEnd ℂ (∑ z₂ : ZMod p, f z₂ * ZMod.stdAddChar (c * x * z₂))).re := by
    simp_rw [hsq, ← Complex.re_sum]
  rw [hlhs_re]
  have hexpand : (∑ x : ZMod p,
        (∑ z₁ : ZMod p, f z₁ * ZMod.stdAddChar (c * x * z₁)) *
          starRingEnd ℂ (∑ z₂ : ZMod p, f z₂ * ZMod.stdAddChar (c * x * z₂))) =
      ∑ z₁ : ZMod p, ∑ z₂ : ZMod p,
        f z₁ * starRingEnd ℂ (f z₂) *
          ∑ x : ZMod p, ZMod.stdAddChar (x * (c * (z₁ - z₂))) := by
    trans ∑ x : ZMod p, ∑ z₁ : ZMod p, ∑ z₂ : ZMod p,
      f z₁ * starRingEnd ℂ (f z₂) * ZMod.stdAddChar (x * (c * (z₁ - z₂)))
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      rw [(starRingEnd ℂ).map_mul, conj_stdAddChar]
      have harg : c * x * z₁ + -(c * x * z₂) = x * (c * (z₁ - z₂)) := by ring
      calc (f z₁ * ZMod.stdAddChar (c * x * z₁)) *
              (starRingEnd ℂ (f z₂) * ZMod.stdAddChar (-(c * x * z₂)))
          = f z₁ * starRingEnd ℂ (f z₂) *
              (ZMod.stdAddChar (c * x * z₁) * ZMod.stdAddChar (-(c * x * z₂))) := by ring
        _ = f z₁ * starRingEnd ℂ (f z₂) * ZMod.stdAddChar (x * (c * (z₁ - z₂))) := by
            rw [← AddChar.map_add_eq_mul, harg]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun z₂ _ ↦ (Finset.mul_sum _ _ _).symm)
  rw [hexpand]
  have hinner : (∑ z₁ : ZMod p, ∑ z₂ : ZMod p,
        f z₁ * starRingEnd ℂ (f z₂) *
          ∑ x : ZMod p, ZMod.stdAddChar (x * (c * (z₁ - z₂)))) =
      ∑ z₁ : ZMod p, (((p : ℝ) * ‖f z₁‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
    trans ∑ z₂ : ZMod p, if z₂ = z₁ then f z₁ * starRingEnd ℂ (f z₂) * (p : ℂ) else 0
    · refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      by_cases hz : z₂ = z₁
      · subst hz
        rw [GaussSum.sum_stdAddChar_mul_eq_ite]
        simp
      · have hcz : c * (z₁ - z₂) ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm hz))
        rw [GaussSum.sum_stdAddChar_mul_eq_ite, ite_eq_right hcz, mul_zero, ite_eq_right hz]
    · rw [Finset.sum_ite_eq' Finset.univ z₁]
      simp only [Finset.mem_univ, ↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
  rw [hinner, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.mul_sum]

private lemma diffCount_sq_sum_eq_addEnergy {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) :
    (∑ x : G, (((B ×ˢ B).filter fun q ↦ q.1 - q.2 = x).card : ℝ) ^ 2) =
      (Finset.addEnergy B B : ℝ) := by
  norm_cast
  symm
  rw [Finset.addEnergy]
  have hbij : (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun p ↦ p.1.1 + p.2.1 = p.1.2 + p.2.2) =
      Finset.univ.biUnion fun x : G ↦
        ((B ×ˢ B).filter fun q ↦ q.1 - q.2 = x) ×ˢ
          ((B ×ˢ B).filter fun q ↦ q.2 - q.1 = x) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨⟨hab, hcd⟩, heq⟩ ↦ ⟨a - b, ⟨hab, rfl⟩, hcd, ?_⟩,
      fun ⟨x, ⟨hab, hx1⟩, hcd, hx2⟩ ↦ ⟨⟨hab, hcd⟩, ?_⟩⟩
    · rw [eq_comm, sub_eq_sub_iff_add_eq_add, add_comm d b]
      exact heq
    · have h1 : a - b = d - c := hx1.trans hx2.symm
      rw [sub_eq_sub_iff_add_eq_add, add_comm d b] at h1
      exact h1
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_product, sq]
    congr 1
    refine Finset.card_bij (fun q _ ↦ q.swap)
      (fun ⟨c, d⟩ hcd ↦ ?_) (fun q₁ _ q₂ _ h ↦ Prod.swap_injective h)
      (fun ⟨c, d⟩ hcd ↦ ⟨(d, c), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_product] at hcd ⊢
      exact ⟨⟨hcd.1.2, hcd.1.1⟩, hcd.2⟩
    · simp only [Finset.mem_filter, Finset.mem_product] at hcd ⊢
      exact ⟨⟨hcd.1.2, hcd.1.1⟩, hcd.2⟩
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨q₁, _⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    exact hxy (h1.1.2.symm.trans h2.1.2)

private lemma addEnergy_singleton_eq_one {G : Type*} [AddCommGroup G] [DecidableEq G] (a : G) :
    Finset.addEnergy ({a} : Finset G) {a} = 1 := by
  rw [Finset.addEnergy]
  simp [Finset.filter_singleton]

private lemma quadPhase_sum_zmod2 {θ : ZMod 2} (hθ : θ ≠ 0) (B₁ B₂ : Finset (ZMod 2)) :
    ‖∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖ ≤
      (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
        (B₂.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₂ B₂ : ℝ) ^ (1 / 8 : ℝ) *
        (2 : ℝ) ^ (1 / 8 : ℝ) := by
  have hrhs_nn : 0 ≤ (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
      (B₂.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₂ B₂ : ℝ) ^ (1 / 8 : ℝ) *
      (2 : ℝ) ^ (1 / 8 : ℝ) := by positivity
  by_cases hB₁0 : B₁ = ∅
  · subst hB₁0; simp
  by_cases hB₂0 : B₂ = ∅
  · subst hB₂0; simp
  have hsq2 : ∀ u : ZMod 2, u ^ 2 = u := by decide
  have h1le1 : B₁.card ≤ 2 := (Finset.card_le_univ B₁).trans_eq (ZMod.card 2)
  have h1le2 : B₂.card ≤ 2 := (Finset.card_le_univ B₂).trans_eq (ZMod.card 2)
  have hpos1 : 1 ≤ B₁.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hB₁0)
  have hpos2 : 1 ≤ B₂.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hB₂0)
  by_cases hc1 : B₁.card = 2
  · have huniv1 : B₁ = Finset.univ :=
      Finset.eq_univ_of_card B₁ (hc1.trans (ZMod.card 2).symm)
    have hzero : (∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)) = 0 := by
      rw [huniv1, Finset.sum_comm]
      refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
      have hlin : (∑ b₁ : ZMod 2, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)) =
          ZMod.stdAddChar (-(θ * b₂)) * ∑ b₁ : ZMod 2, ZMod.stdAddChar (b₁ * θ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [hsq2, ← AddChar.map_add_eq_mul]
        congr 1; ring
      rw [hlin, GaussSum.sum_stdAddChar_mul_eq_ite θ, ite_eq_right hθ, mul_zero]
    rw [hzero, norm_zero]
    exact hrhs_nn
  by_cases hc2 : B₂.card = 2
  · have huniv2 : B₂ = Finset.univ :=
      Finset.eq_univ_of_card B₂ (hc2.trans (ZMod.card 2).symm)
    have hzero : (∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)) = 0 := by
      rw [huniv2]
      refine Finset.sum_eq_zero fun b₁ _ ↦ ?_
      have hlin : (∑ b₂ : ZMod 2, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)) =
          ZMod.stdAddChar (θ * b₁) * ∑ b₂ : ZMod 2, ZMod.stdAddChar (b₂ * (-θ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        rw [hsq2, ← AddChar.map_add_eq_mul]
        congr 1; ring
      rw [hlin, GaussSum.sum_stdAddChar_mul_eq_ite (-θ), ite_eq_right (neg_ne_zero.mpr hθ),
        mul_zero]
    rw [hzero, norm_zero]
    exact hrhs_nn
  have hcard1 : B₁.card = 1 := by omega
  have hcard2 : B₂.card = 1 := by omega
  obtain ⟨a₁, rfl⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨a₂, rfl⟩ := Finset.card_eq_one.mp hcard2
  rw [addEnergy_singleton_eq_one, addEnergy_singleton_eq_one]
  simp only [Finset.sum_singleton, norm_stdAddChar, Finset.card_singleton, Nat.cast_one,
    Real.one_rpow, one_mul]
  exact Real.one_le_rpow (by norm_num) (by positivity)

/-- For an odd prime `p`, `(2 : ZMod p) ≠ 0`. -/
theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h20
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hp1 | hp_eq
  · exact (Fact.out : p.Prime).ne_one hp1
  · exact hp2 hp_eq

private lemma quadPhase_pow_four_le {p : ℕ} [NeZero p] (θ : ZMod p) (B₁ B₂ : Finset (ZMod p)) :
    ‖∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖ ^ 4 ≤
      (B₁.card : ℝ) ^ 2 * (B₂.card : ℝ) ^ 2 *
        ∑ q ∈ B₂ ×ˢ B₂, ‖∑ b₁ ∈ B₁, (ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2)) : ℂ)‖ ^ 2 := by
  set W : ℝ := ‖∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖
  have hW_cs1 : W ^ 2 ≤ (B₁.card : ℝ) *
      ∑ b₁ ∈ B₁, ‖∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖ ^ 2 := by
    have htri : W ≤ ∑ b₁ ∈ B₁, 1 * ‖∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖ := by
      simpa only [one_mul] using norm_sum_le B₁ _
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq B₁ (fun _ ↦ (1 : ℝ))
      (fun b₁ ↦ ‖∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    exact h1.trans h2
  have hstep1 : (∑ b₁ ∈ B₁, ‖∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖ ^ 2) ≤
      ∑ q ∈ B₂ ×ˢ B₂, ‖∑ b₁ ∈ B₁, (ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2)) : ℂ)‖ := by
    have hexp : (∑ b₁ ∈ B₁, ‖∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖ ^ 2) =
        (∑ q ∈ B₂ ×ˢ B₂, ZMod.stdAddChar (θ * (q.1 ^ 2 - q.2 ^ 2)) *
          ∑ b₁ ∈ B₁, (ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2)) : ℂ)).re := by
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := fun z ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp_rw [hsq, ← Complex.re_sum]
      congr 1
      trans ∑ b₁ ∈ B₁, ∑ q ∈ B₂ ×ˢ B₂,
        ZMod.stdAddChar (θ * (q.1 ^ 2 - q.2 ^ 2)) *
          ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2))
      · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [map_sum, Finset.sum_mul, Finset.sum_product]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [conj_stdAddChar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1; ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hexp]
    refine (le_abs_self _).trans (Complex.abs_re_le_norm _) |>.trans
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_))
    rw [norm_mul, norm_stdAddChar, one_mul]
  have hW2 := hW_cs1.trans (mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg _))
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ W ^ 2) hW2 2
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (B₂ ×ˢ B₂) (fun _ ↦ (1 : ℝ))
    (fun q ↦ ‖∑ b₁ ∈ B₁, (ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2)) : ℂ)‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
    mul_one, ← sq, Nat.cast_pow] at hcs2
  calc W ^ 4 = (W ^ 2) ^ 2 := by ring
    _ ≤ ((B₁.card : ℝ) * ∑ q ∈ B₂ ×ˢ B₂,
          ‖∑ b₁ ∈ B₁, (ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2)) : ℂ)‖) ^ 2 := hsq
    _ = (B₁.card : ℝ) ^ 2 * (∑ q ∈ B₂ ×ˢ B₂,
          ‖∑ b₁ ∈ B₁, (ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2)) : ℂ)‖) ^ 2 := by ring
    _ ≤ (B₁.card : ℝ) ^ 2 * ((B₂.card : ℝ) ^ 2 * ∑ q ∈ B₂ ×ˢ B₂,
          ‖∑ b₁ ∈ B₁, (ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2)) : ℂ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ = (B₁.card : ℝ) ^ 2 * (B₂.card : ℝ) ^ 2 * ∑ q ∈ B₂ ×ˢ B₂,
          ‖∑ b₁ ∈ B₁, (ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2)) : ℂ)‖ ^ 2 := by ring

private lemma quadPhase_pow_eight_le_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {θ : ZMod p} (hθ : θ ≠ 0) (B₁ B₂ : Finset (ZMod p)) :
    ‖∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖ ^ 8 ≤
      (B₁.card : ℝ) ^ 4 * (Finset.addEnergy B₁ B₁ : ℝ) *
        (B₂.card : ℝ) ^ 4 * (Finset.addEnergy B₂ B₂ : ℝ) * (p : ℝ) := by
  set W : ℝ := ‖∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖
  have hW4 : W ^ 4 ≤ (B₁.card : ℝ) ^ 2 * (B₂.card : ℝ) ^ 2 *
      ∑ q ∈ B₂ ×ˢ B₂, ‖∑ b₁ ∈ B₁, (ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2)) : ℂ)‖ ^ 2 :=
    quadPhase_pow_four_le θ B₁ B₂
  let lam : ZMod p → ℝ := fun x ↦ (((B₁ ×ˢ B₁).filter fun p₁ ↦ p₁.1 - p₁.2 = x).card : ℝ)
  let mu : ZMod p → ℝ := fun y ↦ (((B₂ ×ˢ B₂).filter fun p₂ ↦ p₂.1 - p₂.2 = y).card : ℝ)
  have hbilin : (∑ q ∈ B₂ ×ˢ B₂,
        ‖∑ b₁ ∈ B₁, (ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2)) : ℂ)‖ ^ 2) ≤
      ∑ x : ZMod p, lam x * ‖∑ y : ZMod p, (mu y : ℂ) * ZMod.stdAddChar ((-2 * θ) * x * y)‖ := by
    have hprod_sum : ∀ (S : Finset (ZMod p)) (g : ZMod p → ℂ),
        (∑ q ∈ S ×ˢ S, g (q.1 - q.2)) =
          ∑ z : ZMod p, (((S ×ˢ S).filter fun q ↦ q.1 - q.2 = z).card : ℂ) * g z := by
      intro S g
      have hpart : S ×ˢ S = Finset.univ.biUnion fun z : ZMod p ↦
          (S ×ˢ S).filter fun q ↦ q.1 - q.2 = z := by
        ext q
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun hq ↦ ⟨q.1 - q.2, hq, rfl⟩, fun ⟨_, hq, _⟩ ↦ hq⟩
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        trans ∑ _q ∈ (S ×ˢ S).filter (fun q ↦ q.1 - q.2 = z), g z
        · exact Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
        · rw [Finset.sum_const, nsmul_eq_mul]
      · intro z₁ _ z₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        exact fun q h1 h2 ↦ hne ((Finset.mem_filter.mp h1).2.symm.trans
          (Finset.mem_filter.mp h2).2)
    have hexp2 : (∑ q ∈ B₂ ×ˢ B₂,
          ‖∑ b₁ ∈ B₁, (ZMod.stdAddChar ((-2 * θ) * b₁ * (q.1 - q.2)) : ℂ)‖ ^ 2) =
        (∑ x : ZMod p, (lam x : ℂ) *
          ∑ y : ZMod p, (mu y : ℂ) * ZMod.stdAddChar ((-2 * θ) * x * y)).re := by
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := fun z ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp_rw [hsq, ← Complex.re_sum]
      congr 1
      trans ∑ q ∈ B₂ ×ˢ B₂, ∑ p₁ ∈ B₁ ×ˢ B₁,
        (ZMod.stdAddChar ((-2 * θ) * (p₁.1 - p₁.2) * (q.1 - q.2)) : ℂ)
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_sum, Finset.sum_mul, Finset.sum_product]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁' _ ↦ ?_
        rw [conj_stdAddChar, ← AddChar.map_add_eq_mul]
        congr 1; ring
      · rw [Finset.sum_comm]
        trans ∑ p₁ ∈ B₁ ×ˢ B₁, ∑ y : ZMod p,
          (mu y : ℂ) * ZMod.stdAddChar ((-2 * θ) * (p₁.1 - p₁.2) * y)
        · refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          dsimp only [mu]
          push_cast
          exact hprod_sum B₂ (fun y ↦ ZMod.stdAddChar ((-2 * θ) * (p₁.1 - p₁.2) * y))
        · dsimp only [lam]
          push_cast
          exact hprod_sum B₁
            (fun x ↦ ∑ y : ZMod p, (mu y : ℂ) * ZMod.stdAddChar ((-2 * θ) * x * y))
    rw [hexp2]
    refine (le_abs_self _).trans (Complex.abs_re_le_norm _) |>.trans
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hc_ne : (-2 * θ : ZMod p) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (two_ne_zero_zmod hp2)) hθ
  have hcs3 : (∑ x : ZMod p,
        lam x * ‖∑ y : ZMod p, (mu y : ℂ) * ZMod.stdAddChar ((-2 * θ) * x * y)‖) ^ 2 ≤
      (Finset.addEnergy B₁ B₁ : ℝ) * ((p : ℝ) * (Finset.addEnergy B₂ B₂ : ℝ)) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ lam
      (fun x ↦ ‖∑ y : ZMod p, (mu y : ℂ) * ZMod.stdAddChar ((-2 * θ) * x * y)‖)
    rw [diffCount_sq_sum_eq_addEnergy B₁, parseval_stdAddChar_mul hc_ne] at h1
    have hmu_sq : (∑ y : ZMod p, ‖(mu y : ℂ)‖ ^ 2) = (Finset.addEnergy B₂ B₂ : ℝ) := by
      have hnorm : ∀ y : ZMod p, ‖(mu y : ℂ)‖ ^ 2 = (mu y) ^ 2 := fun y ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm]
      exact diffCount_sq_sum_eq_addEnergy B₂
    rwa [hmu_sq] at h1
  have hW4_le := hW4.trans (mul_le_mul_of_nonneg_left hbilin (by positivity))
  calc W ^ 8 = (W ^ 4) ^ 2 := by ring
    _ ≤ ((B₁.card : ℝ) ^ 2 * (B₂.card : ℝ) ^ 2 * ∑ x : ZMod p,
          lam x * ‖∑ y : ZMod p, (mu y : ℂ) * ZMod.stdAddChar ((-2 * θ) * x * y)‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity : 0 ≤ W ^ 4) hW4_le 2
    _ = (B₁.card : ℝ) ^ 4 * (B₂.card : ℝ) ^ 4 * (∑ x : ZMod p,
          lam x * ‖∑ y : ZMod p, (mu y : ℂ) * ZMod.stdAddChar ((-2 * θ) * x * y)‖) ^ 2 := by ring
    _ ≤ (B₁.card : ℝ) ^ 4 * (B₂.card : ℝ) ^ 4 *
          ((Finset.addEnergy B₁ B₁ : ℝ) * ((p : ℝ) * (Finset.addEnergy B₂ B₂ : ℝ))) :=
        mul_le_mul_of_nonneg_left hcs3 (by positivity)
    _ = (B₁.card : ℝ) ^ 4 * (Finset.addEnergy B₁ B₁ : ℝ) *
          (B₂.card : ℝ) ^ 4 * (Finset.addEnergy B₂ B₂ : ℝ) * (p : ℝ) := by ring

/-- **Quadratic-Phase Additive-Energy Inequality**: for any prime `p`, nonzero `θ ∈ ZMod p`, and
subsets `B₁, B₂ ⊆ ZMod p`,
`‖∑_{b₁ ∈ B₁} ∑_{b₂ ∈ B₂} e_p(θ (b₁ - b₂)^2)‖ ≤
  |B₁|^{1/2} E(B₁, B₁)^{1/8} |B₂|^{1/2} E(B₂, B₂)^{1/8} p^{1/8}`. -/
theorem norm_quadPhase_sum_le_addEnergy {p : ℕ} [Fact p.Prime] {θ : ZMod p} (hθ : θ ≠ 0)
    (B₁ B₂ : Finset (ZMod p)) :
    ‖∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖ ≤
      (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
        (B₂.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₂ B₂ : ℝ) ^ (1 / 8 : ℝ) *
        (p : ℝ) ^ (1 / 8 : ℝ) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact quadPhase_sum_zmod2 hθ B₁ B₂
  · set W := ‖∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, (ZMod.stdAddChar (θ * (b₁ - b₂) ^ 2) : ℂ)‖
    have h8 : W ^ 8 ≤ (B₁.card : ℝ) ^ 4 * (Finset.addEnergy B₁ B₁ : ℝ) *
        (B₂.card : ℝ) ^ 4 * (Finset.addEnergy B₂ B₂ : ℝ) * (p : ℝ) :=
      quadPhase_pow_eight_le_of_ne_two hp2 hθ B₁ B₂
    have hpow := Real.rpow_le_rpow (by positivity) h8 (by positivity : (0 : ℝ) ≤ 1 / 8)
    have hW0 : 0 ≤ W := norm_nonneg _
    have hlhs : (W ^ 8) ^ (1 / 8 : ℝ) = W := by
      rw [← Real.rpow_natCast W 8, ← Real.rpow_mul hW0,
        show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hrhs : ((B₁.card : ℝ) ^ 4 * (Finset.addEnergy B₁ B₁ : ℝ) *
          (B₂.card : ℝ) ^ 4 * (Finset.addEnergy B₂ B₂ : ℝ) * (p : ℝ)) ^ (1 / 8 : ℝ) =
        (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
          (B₂.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₂ B₂ : ℝ) ^ (1 / 8 : ℝ) *
          (p : ℝ) ^ (1 / 8 : ℝ) := by
      repeat rw [Real.mul_rpow (by positivity) (by positivity)]
      have hc4 : ∀ u : ℝ, 0 ≤ u → (u ^ 4) ^ (1 / 8 : ℝ) = u ^ (1 / 2 : ℝ) := fun u hu ↦ by
        rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hu]
        norm_num
      rw [hc4 _ (Nat.cast_nonneg _), hc4 _ (Nat.cast_nonneg _)]
    rw [hlhs, hrhs] at hpow
    exact hpow

/-- **Fourth-Moment Fourier-Convolution Bound**: for prime `p`, nonzero `c ∈ ZMod p`, `X ⊆ ZMod p`,
`ζ' : ZMod p → ℂ`, and `ζ : ZMod p → ℝ` with `‖ζ' z‖ ≤ ζ z`,
`‖∑_{x ∈ X} ∑_z ζ'(z) e_p(c x z)‖^4 ≤ |X|^3 p ∑_w (∑_z ζ(z) ζ(w - z))^2`. -/
theorem norm_fourier_fourthMoment_pow_four_le {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (X : Finset (ZMod p)) (ζ' : ZMod p → ℂ) (ζ : ZMod p → ℝ) (hζ : ∀ z, ‖ζ' z‖ ≤ ζ z) :
    ‖∑ x ∈ X, ∑ z : ZMod p, ζ' z * ZMod.stdAddChar (c * x * z)‖ ^ 4 ≤
      (X.card : ℝ) ^ 3 * (p : ℝ) *
        ∑ w : ZMod p, (∑ z : ZMod p, ζ z * ζ (w - z)) ^ 2 := by
  let g : ZMod p → ℝ := fun x ↦ ‖∑ z : ZMod p, ζ' z * ZMod.stdAddChar (c * x * z)‖
  have htri : ‖∑ x ∈ X, ∑ z : ZMod p, ζ' z * ZMod.stdAddChar (c * x * z)‖ ≤ ∑ x ∈ X, g x :=
    norm_sum_le X _
  have hcs1 : (∑ x ∈ X, g x) ^ 2 ≤ (X.card : ℝ) * ∑ x ∈ X, g x ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq X (fun _ ↦ (1 : ℝ)) g
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  have hcs2 : (∑ x ∈ X, g x ^ 2) ^ 2 ≤ (X.card : ℝ) * ∑ x ∈ X, g x ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq X (fun _ ↦ (1 : ℝ)) (fun x ↦ g x ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    refine h.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hsub_univ : (∑ x ∈ X, g x ^ 4) ≤ ∑ x : ZMod p, g x ^ 4 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun x _ _ ↦ by positivity
  let convC : ZMod p → ℂ := fun w ↦ ∑ z : ZMod p, ζ' z * ζ' (w - z)
  have hg4_eq : ∀ x : ZMod p,
      g x ^ 4 = ‖∑ w : ZMod p, convC w * ZMod.stdAddChar (c * x * w)‖ ^ 2 := by
    intro x
    have hsq_eq : (∑ z : ZMod p, ζ' z * ZMod.stdAddChar (c * x * z)) ^ 2 =
        ∑ w : ZMod p, convC w * ZMod.stdAddChar (c * x * w) := by
      rw [sq, Finset.sum_mul]
      trans ∑ z₁ : ZMod p, ∑ w : ZMod p,
        ζ' z₁ * ζ' (w - z₁) * ZMod.stdAddChar (c * x * w)
      · refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Fintype.sum_bijective (fun z₂ ↦ z₁ + z₂) (Equiv.addLeft z₁).bijective _ _
          fun z₂ ↦ ?_
        have hsub : z₁ + z₂ - z₁ = z₂ := add_sub_cancel_left z₁ z₂
        have harg : c * x * z₁ + c * x * z₂ = c * x * (z₁ + z₂) := by ring
        rw [hsub]
        calc (ζ' z₁ * ZMod.stdAddChar (c * x * z₁)) * (ζ' z₂ * ZMod.stdAddChar (c * x * z₂))
            = ζ' z₁ * ζ' z₂ * (ZMod.stdAddChar (c * x * z₁) * ZMod.stdAddChar (c * x * z₂)) := by
                ring
          _ = ζ' z₁ * ζ' z₂ * ZMod.stdAddChar (c * x * (z₁ + z₂)) := by
                rw [← AddChar.map_add_eq_mul, harg]
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ ↦ (Finset.sum_mul _ _ _).symm
    calc g x ^ 4 = (g x ^ 2) ^ 2 := by ring
      _ = ‖(∑ z : ZMod p, ζ' z * ZMod.stdAddChar (c * x * z)) ^ 2‖ ^ 2 := by rw [norm_pow]
      _ = ‖∑ w : ZMod p, convC w * ZMod.stdAddChar (c * x * w)‖ ^ 2 := by rw [hsq_eq]
  have hpars : (∑ x : ZMod p, g x ^ 4) ≤
      (p : ℝ) * ∑ w : ZMod p, (∑ z : ZMod p, ζ z * ζ (w - z)) ^ 2 := by
    simp_rw [hg4_eq, parseval_stdAddChar_mul hc convC]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) (Nat.cast_nonneg p)
    have hpt : ‖convC w‖ ≤ ∑ z : ZMod p, ζ z * ζ (w - z) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hζ z) (hζ (w - z)) (norm_nonneg _) ((norm_nonneg _).trans (hζ z))
    exact pow_le_pow_left₀ (norm_nonneg _) hpt 2
  calc ‖∑ x ∈ X, ∑ z : ZMod p, ζ' z * ZMod.stdAddChar (c * x * z)‖ ^ 4
      ≤ (∑ x ∈ X, g x) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) htri 4
    _ = ((∑ x ∈ X, g x) ^ 2) ^ 2 := by ring
    _ ≤ ((X.card : ℝ) * ∑ x ∈ X, g x ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (X.card : ℝ) ^ 2 * (∑ x ∈ X, g x ^ 2) ^ 2 := by ring
    _ ≤ (X.card : ℝ) ^ 2 * ((X.card : ℝ) * ∑ x ∈ X, g x ^ 4) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ = (X.card : ℝ) ^ 3 * ∑ x ∈ X, g x ^ 4 := by ring
    _ ≤ (X.card : ℝ) ^ 3 * ((p : ℝ) * ∑ w : ZMod p, (∑ z : ZMod p, ζ z * ζ (w - z)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsub_univ.trans hpars) (by positivity)
    _ = (X.card : ℝ) ^ 3 * (p : ℝ) * ∑ w : ZMod p, (∑ z : ZMod p, ζ z * ζ (w - z)) ^ 2 := by ring

end CharacterParsevalAndEnergy

section ReciprocalDissociativity

/-- A subset `A ⊆ ZMod p` is *reciprocally `m`-dissociative* if for every `a ∈ A` and every pair of
`m`-tuples `u, v : Fin m → ZMod p` with entries in `A.erase a`, equality of reciprocal sums
`∑ i, (a - u i)⁻¹ = ∑ i, (a - v i)⁻¹` implies that `v` is a coordinate permutation of `u`. -/
def IsReciprocalDissociative {p : ℕ} (A : Finset (ZMod p)) (m : ℕ) : Prop :=
  ∀ a ∈ A, ∀ u v : Fin m → ZMod p,
    (∀ i, u i ∈ A.erase a) → (∀ i, v i ∈ A.erase a) →
      (∑ i : Fin m, (a - u i)⁻¹) = (∑ i : Fin m, (a - v i)⁻¹) →
      ∃ σ : Equiv.Perm (Fin m), u ∘ σ = v

/-- Definitional expansion of `IsReciprocalDissociative`. -/
lemma isReciprocalDissociative_def {p : ℕ} (A : Finset (ZMod p)) (m : ℕ) :
    IsReciprocalDissociative A m ↔
      ∀ a ∈ A, ∀ u v : Fin m → ZMod p,
        (∀ i, u i ∈ A.erase a) → (∀ i, v i ∈ A.erase a) →
          (∑ i : Fin m, (a - u i)⁻¹) = (∑ i : Fin m, (a - v i)⁻¹) →
          ∃ σ : Equiv.Perm (Fin m), u ∘ σ = v :=
  Iff.rfl

/-- Two `k`-tuples `u, v : Fin k → α` have identical fiber cardinalities over every `y : α` if and
only if they differ by a coordinate permutation `σ : Equiv.Perm (Fin k)`. -/
theorem exists_perm_of_fiber_card_eq {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} (u v : Fin k → α),
      (∀ y : α, (Finset.univ.filter fun i ↦ u i = y).card =
        (Finset.univ.filter fun i ↦ v i = y).card) →
      ∃ σ : Equiv.Perm (Fin k), u ∘ σ = v
  | 0, u, v, _ => ⟨Equiv.refl (Fin 0), funext fun i ↦ i.elim0⟩
  | k + 1, u, v, hcard => by
    have hv0 : (0 : Fin (k + 1)) ∈ Finset.univ.filter (fun i ↦ v i = v 0) := by simp
    have hpos : 0 < (Finset.univ.filter fun i ↦ u i = v 0).card := by
      rw [hcard (v 0)]
      exact Finset.card_pos.mpr ⟨0, hv0⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
    have hui₀ : u i₀ = v 0 := (Finset.mem_filter.mp hi₀).2
    let u' : Fin (k + 1) → α := u ∘ Equiv.swap 0 i₀
    have hu'0 : u' 0 = v 0 := by simp [u', hui₀]
    have hcard_u' : ∀ y : α, (Finset.univ.filter fun i ↦ u' i = y).card =
        (Finset.univ.filter fun i ↦ v i = y).card := by
      intro y
      rw [← hcard y]
      refine Finset.card_bij (fun i _ ↦ Equiv.swap 0 i₀ i)
        (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ (Equiv.swap 0 i₀).injective h)
        (fun j hj ↦ ⟨Equiv.swap 0 i₀ j, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, u', Function.comp_apply] at hi ⊢
        exact hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, u', Function.comp_apply,
          Equiv.swap_apply_self] at hj ⊢
        exact hj
    have hsucc_card : ∀ y : α,
        (Finset.univ.filter fun i : Fin k ↦ u' i.succ = y).card =
          (Finset.univ.filter fun i : Fin k ↦ v i.succ = y).card := by
      intro y
      have hsplit : ∀ f : Fin (k + 1) → α,
          (Finset.univ.filter fun i : Fin (k + 1) ↦ f i = y).card =
            (if f 0 = y then 1 else 0) +
              (Finset.univ.filter fun i : Fin k ↦ f i.succ = y).card := by
        intro f
        have huniv : (Finset.univ : Finset (Fin (k + 1))) =
            insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
          ext x
          cases x using Fin.cases <;> simp
        have hnot0 : (0 : Fin (k + 1)) ∉ Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          simp
        rw [huniv, Finset.filter_insert]
        split_ifs with h0
        · rw [Finset.card_insert_of_notMem (by simp [hnot0]), add_comm 1]
          congr 1
          rw [Finset.filter_map, Finset.card_map]
          rfl
        · rw [zero_add, Finset.filter_map, Finset.card_map]
          rfl
      have htot := hcard_u' y
      rw [hsplit u', hsplit v, hu'0] at htot
      omega
    obtain ⟨τ, hτ⟩ := exists_perm_of_fiber_card_eq (fun i ↦ u' i.succ) (fun i ↦ v i.succ)
      hsucc_card
    let τ_ext : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.cases 0 (fun i ↦ (τ i).succ)
        invFun := Fin.cases 0 (fun i ↦ (τ.symm i).succ)
        left_inv := fun x ↦ by cases x using Fin.cases <;> simp
        right_inv := fun x ↦ by cases x using Fin.cases <;> simp }
    refine ⟨Equiv.swap 0 i₀ * τ_ext, funext fun x ↦ ?_⟩
    cases x using Fin.cases with
    | zero =>
      change u' 0 = v 0
      exact hu'0
    | succ j =>
      change u' (τ j).succ = v j.succ
      exact congrFun hτ j

private lemma fiber_card_eq_of_perm {α : Type*} [DecidableEq α] {m : ℕ}
    {u v : Fin m → α} (σ : Equiv.Perm (Fin m)) (hσ : u ∘ σ = v) (y : α) :
    (Finset.univ.filter fun i ↦ u i = y).card = (Finset.univ.filter fun i ↦ v i = y).card := by
  subst hσ
  refine Finset.card_bij (fun i _ ↦ σ.symm i)
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ σ.symm.injective h)
    (fun j hj ↦ ⟨σ j, ?_, σ.symm_apply_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hi ⊢
    exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    exact hj

private def firstHalfIdx {k : ℕ} (i : Fin k) : Fin (2 * k) :=
  ⟨i.1, by omega⟩

private def secondHalfIdx {k : ℕ} (i : Fin k) : Fin (2 * k) :=
  ⟨k + i.1, by omega⟩

private def firstHalfEmb (k : ℕ) : Fin k ↪ Fin (2 * k) :=
  ⟨firstHalfIdx, fun a b h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; change a.1 = b.1 at hv; exact hv)⟩

private def secondHalfEmb (k : ℕ) : Fin k ↪ Fin (2 * k) :=
  ⟨secondHalfIdx, fun a b h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; change k + a.1 = k + b.1 at hv; omega)⟩

private def joinHalves {α : Type*} {k : ℕ} (u v : Fin k → α) (j : Fin (2 * k)) : α :=
  if h : j.1 < k then u ⟨j.1, h⟩ else v ⟨j.1 - k, by omega⟩

private lemma joinHalves_firstHalf {α : Type*} {k : ℕ} (u v : Fin k → α) (i : Fin k) :
    joinHalves u v (firstHalfIdx i) = u i := by
  simp [joinHalves, firstHalfIdx, i.2]

private lemma joinHalves_secondHalf {α : Type*} {k : ℕ} (u v : Fin k → α) (i : Fin k) :
    joinHalves u v (secondHalfIdx i) = v i := by
  have hnot : ¬ (k + i.1 < k) := by omega
  have hsub : k + i.1 - k = i.1 := by omega
  simp [joinHalves, secondHalfIdx, hnot, hsub]

private lemma joinHalves_split {α : Type*} {k : ℕ} (w : Fin (2 * k) → α) :
    joinHalves (fun i ↦ w (firstHalfIdx i)) (fun i ↦ w (secondHalfIdx i)) = w := by
  funext j
  by_cases hj : j.1 < k
  · simp only [joinHalves, hj, ↓reduceDIte]
    congr 1
  · simp only [joinHalves, hj, ↓reduceDIte]
    congr 1
    ext
    change k + (j.1 - k) = j.1
    omega

private lemma univ_fin_two_mul {k : ℕ} :
    (Finset.univ : Finset (Fin (2 * k))) =
      (Finset.univ.map (firstHalfEmb k)) ∪ (Finset.univ.map (secondHalfEmb k)) := by
  ext j
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, firstHalfEmb, secondHalfEmb,
    true_and, true_iff]
  by_cases hj : j.1 < k
  · left
    exact ⟨⟨j.1, hj⟩, by ext; rfl⟩
  · right
    refine ⟨⟨j.1 - k, by omega⟩, ?_⟩
    ext
    change k + (j.1 - k) = j.1
    omega

private lemma disjoint_halfIdx_maps {k : ℕ} :
    Disjoint (Finset.univ.map (firstHalfEmb k)) (Finset.univ.map (secondHalfEmb k)) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  rcases Finset.mem_map.mp h1 with ⟨i₁, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨i₂, _, heq⟩
  have hv := congrArg Fin.val heq
  change k + i₂.1 = i₁.1 at hv
  omega

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] {k : ℕ} (f : Fin (2 * k) → M) :
    (∑ j : Fin (2 * k), f j) =
      (∑ i : Fin k, f (firstHalfIdx i)) + (∑ i : Fin k, f (secondHalfIdx i)) := by
  rw [univ_fin_two_mul, Finset.sum_union disjoint_halfIdx_maps, Finset.sum_map, Finset.sum_map]
  rfl

private lemma fiber_card_joinHalves {α : Type*} [DecidableEq α] {k : ℕ}
    (u v : Fin k → α) (y : α) :
    (Finset.univ.filter fun j : Fin (2 * k) ↦ joinHalves u v j = y).card =
      (Finset.univ.filter fun i : Fin k ↦ u i = y).card +
        (Finset.univ.filter fun i : Fin k ↦ v i = y).card := by
  rw [univ_fin_two_mul, Finset.filter_union,
    Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) disjoint_halfIdx_maps),
    Finset.filter_map, Finset.card_map, Finset.filter_map, Finset.card_map]
  congr 1
  · congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    change (i ∈ Finset.univ ∧ joinHalves u v (firstHalfIdx i) = y) ↔ (i ∈ Finset.univ ∧ u i = y)
    rw [joinHalves_firstHalf]
  · congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    change (i ∈ Finset.univ ∧ joinHalves u v (secondHalfIdx i) = y) ↔ (i ∈ Finset.univ ∧ v i = y)
    rw [joinHalves_secondHalf]

/-- The fiber of `2k`-tuples `w : Fin (2 * k) → ZMod p` in `A₂` whose signed reciprocal sum
`∑_{i < k} ((a₁ - w_i)⁻¹ - (a₁ - w_{i + k})⁻¹)` equals `ξ`. -/
def reciprocalDiffFiber {p : ℕ} (a₁ : ZMod p) (A₂ : Finset (ZMod p)) (k : ℕ) (ξ : ZMod p) :
    Finset (Fin (2 * k) → ZMod p) :=
  (Fintype.piFinset fun _ : Fin (2 * k) ↦ A₂).filter fun w ↦
    (∑ i : Fin k, (a₁ - w ⟨i.1, by omega⟩)⁻¹) -
      (∑ i : Fin k, (a₁ - w ⟨k + i.1, by omega⟩)⁻¹) = ξ

/-- Definitional expansion of `reciprocalDiffFiber`. -/
lemma reciprocalDiffFiber_def {p : ℕ} (a₁ : ZMod p) (A₂ : Finset (ZMod p)) (k : ℕ) (ξ : ZMod p) :
    reciprocalDiffFiber a₁ A₂ k ξ =
      (Fintype.piFinset fun _ : Fin (2 * k) ↦ A₂).filter fun w ↦
        (∑ i : Fin k, (a₁ - w ⟨i.1, by omega⟩)⁻¹) -
          (∑ i : Fin k, (a₁ - w ⟨k + i.1, by omega⟩)⁻¹) = ξ :=
  rfl

/-- Number of `2k`-tuples in `A₂` achieving signed reciprocal sum `ξ`. -/
def reciprocalDiffCount {p : ℕ} (a₁ : ZMod p) (A₂ : Finset (ZMod p)) (k : ℕ) (ξ : ZMod p) : ℕ :=
  (reciprocalDiffFiber a₁ A₂ k ξ).card

/-- Definitional expansion of `reciprocalDiffCount`. -/
lemma reciprocalDiffCount_def {p : ℕ} (a₁ : ZMod p) (A₂ : Finset (ZMod p)) (k : ℕ) (ξ : ZMod p) :
    reciprocalDiffCount a₁ A₂ k ξ = (reciprocalDiffFiber a₁ A₂ k ξ).card :=
  rfl

/-- Total mass identity: `∑_{ξ ∈ ZMod p} λ(ξ) = |A₂|^{2k}`. -/
theorem sum_reciprocalDiffCount {p : ℕ} [NeZero p] (a₁ : ZMod p) (A₂ : Finset (ZMod p)) (k : ℕ) :
    (∑ ξ : ZMod p, reciprocalDiffCount a₁ A₂ k ξ) = A₂.card ^ (2 * k) := by
  classical
  have hpart : (Fintype.piFinset fun _ : Fin (2 * k) ↦ A₂) =
      Finset.univ.biUnion (reciprocalDiffFiber a₁ A₂ k) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, reciprocalDiffFiber, Finset.mem_filter,
      true_and]
    exact ⟨fun hw ↦ ⟨_, hw, rfl⟩, fun ⟨_, hw, _⟩ ↦ hw⟩
  have hdisj : (Set.univ : Set (ZMod p)).PairwiseDisjoint (reciprocalDiffFiber a₁ A₂ k) := by
    intro ξ₁ _ ξ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard := congrArg Finset.card hpart
  rw [Fintype.card_piFinset_const, Finset.card_biUnion (by simpa using hdisj)] at hcard
  exact hcard.symm

/-- Zero-fiber bound under reciprocal `(2k)`-dissociativity: `λ(0) ≤ k! * |A₂|^k`. -/
theorem reciprocalDiffCount_zero_le {p : ℕ} {A A₂ : Finset (ZMod p)} {a₁ : ZMod p} {k : ℕ}
    (hdiss : IsReciprocalDissociative A (2 * k)) (ha₁ : a₁ ∈ A) (hA₂ : A₂ ⊆ A.erase a₁) :
    reciprocalDiffCount a₁ A₂ k 0 ≤ k.factorial * A₂.card ^ k := by
  classical
  cases k with
  | zero =>
    simp only [Nat.mul_zero, Nat.factorial_zero, pow_zero, one_mul, reciprocalDiffCount,
      reciprocalDiffFiber]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | succ k' =>
    set k := k' + 1
    by_cases hA₂0 : A₂ = ∅
    · subst hA₂0
      have hemp : (Fintype.piFinset fun _ : Fin (2 * k) ↦ (∅ : Finset (ZMod p))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        exact Finset.notMem_empty _ (Fintype.mem_piFinset.mp hw ⟨0, by omega⟩)
      simp [reciprocalDiffCount, reciprocalDiffFiber, hemp]
    let permOrbit : (Fin k → ZMod p) → Finset (Fin (2 * k) → ZMod p) := fun u ↦
      (Finset.univ : Finset (Equiv.Perm (Fin k))).image fun (σ : Equiv.Perm (Fin k)) ↦
        joinHalves u (u ∘ σ)
    have hsub : reciprocalDiffFiber a₁ A₂ k 0 ⊆
        (Fintype.piFinset fun _ : Fin k ↦ A₂).biUnion permOrbit := by
      intro w hw
      simp only [reciprocalDiffFiber, Finset.mem_filter, Fintype.mem_piFinset, sub_eq_zero] at hw
      rcases hw with ⟨hwA, hsum⟩
      let u : Fin k → ZMod p := fun i ↦ w (firstHalfIdx i)
      let v : Fin k → ZMod p := fun i ↦ w (secondHalfIdx i)
      let c : Fin k → ZMod p := fun _ ↦ u 0
      have hcA : u 0 ∈ A.erase a₁ := hA₂ (hwA (firstHalfIdx 0))
      let U : Fin (2 * k) → ZMod p := joinHalves u c
      let V : Fin (2 * k) → ZMod p := joinHalves v c
      have hU_mem : ∀ j, U j ∈ A.erase a₁ := fun j ↦ by
        dsimp [U, joinHalves]
        split_ifs with hj
        · exact hA₂ (hwA (firstHalfIdx ⟨j.1, hj⟩))
        · exact hcA
      have hV_mem : ∀ j, V j ∈ A.erase a₁ := fun j ↦ by
        dsimp [V, joinHalves]
        split_ifs with hj
        · exact hA₂ (hwA (secondHalfIdx ⟨j.1, hj⟩))
        · exact hcA
      have hUV_sum : (∑ j : Fin (2 * k), (a₁ - U j)⁻¹) = ∑ j : Fin (2 * k), (a₁ - V j)⁻¹ := by
        rw [sum_fin_two_mul, sum_fin_two_mul]
        simp only [U, V, joinHalves_firstHalf, joinHalves_secondHalf]
        change (∑ i : Fin k, (a₁ - w ⟨i.1, _⟩)⁻¹) + _ =
          (∑ i : Fin k, (a₁ - w ⟨k + i.1, _⟩)⁻¹) + _
        rw [hsum]
      obtain ⟨σ2, hσ2⟩ := hdiss a₁ ha₁ U V hU_mem hV_mem hUV_sum
      have hfib : ∀ y : ZMod p,
          (Finset.univ.filter fun i : Fin k ↦ u i = y).card =
            (Finset.univ.filter fun i : Fin k ↦ v i = y).card := by
        intro y
        have htot := fiber_card_eq_of_perm σ2 hσ2 y
        dsimp only [U, V] at htot
        rw [fiber_card_joinHalves u c y, fiber_card_joinHalves v c y] at htot
        omega
      obtain ⟨σ, hσ⟩ := exists_perm_of_fiber_card_eq u v hfib
      rw [Finset.mem_biUnion]
      refine ⟨u, Fintype.mem_piFinset.mpr fun i ↦ hwA (firstHalfIdx i), ?_⟩
      simp only [permOrbit, Finset.mem_image]
      refine ⟨σ, Finset.mem_univ σ, ?_⟩
      rw [hσ]
      exact joinHalves_split w
    calc reciprocalDiffCount a₁ A₂ k 0
        ≤ ((Fintype.piFinset fun _ : Fin k ↦ A₂).biUnion permOrbit).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ A₂), (permOrbit u).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Fintype.piFinset (fun _ : Fin k ↦ A₂), k.factorial := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin])
      _ = k.factorial * A₂.card ^ k := by
          rw [Finset.sum_const, Fintype.card_piFinset_const, smul_eq_mul, mul_comm]

/-- Second-moment fiber bound under reciprocal `(2k)`-dissociativity:
`∑_{ξ ∈ ZMod p} λ(ξ)^2 ≤ (2k)! * |A₂|^{2k}`. -/
theorem sum_sq_reciprocalDiffCount_le {p : ℕ} [NeZero p] {A A₂ : Finset (ZMod p)} {a₁ : ZMod p}
    {k : ℕ} (hdiss : IsReciprocalDissociative A (2 * k)) (ha₁ : a₁ ∈ A) (hA₂ : A₂ ⊆ A.erase a₁) :
    (∑ ξ : ZMod p, (reciprocalDiffCount a₁ A₂ k ξ) ^ 2) ≤
      (2 * k).factorial * A₂.card ^ (2 * k) := by
  classical
  let P : Finset ((Fin (2 * k) → ZMod p) × (Fin (2 * k) → ZMod p)) :=
    ((Fintype.piFinset fun _ : Fin (2 * k) ↦ A₂) ×ˢ
      (Fintype.piFinset fun _ : Fin (2 * k) ↦ A₂)).filter fun pq ↦
      (∑ i : Fin k, (a₁ - pq.1 (firstHalfIdx i))⁻¹) -
          (∑ i : Fin k, (a₁ - pq.1 (secondHalfIdx i))⁻¹) =
        (∑ i : Fin k, (a₁ - pq.2 (firstHalfIdx i))⁻¹) -
          (∑ i : Fin k, (a₁ - pq.2 (secondHalfIdx i))⁻¹)
  have hP_card : (∑ ξ : ZMod p, (reciprocalDiffCount a₁ A₂ k ξ) ^ 2) = P.card := by
    have hbij : P = Finset.univ.biUnion fun ξ : ZMod p ↦
        (reciprocalDiffFiber a₁ A₂ k ξ) ×ˢ (reciprocalDiffFiber a₁ A₂ k ξ) := by
      rw [Finset.ext_iff]
      rintro ⟨w₁, w₂⟩
      rw [Finset.mem_filter, Finset.mem_biUnion]
      simp only [Finset.mem_product, Finset.mem_univ, reciprocalDiffFiber, Finset.mem_filter,
        firstHalfIdx, secondHalfIdx, true_and]
      exact ⟨fun ⟨⟨h1, h2⟩, heq⟩ ↦ ⟨_, ⟨h1, rfl⟩, h2, heq.symm⟩,
        fun ⟨_, ⟨h1, hx1⟩, h2, hx2⟩ ↦ ⟨⟨h1, h2⟩, hx1.trans hx2.symm⟩⟩
    have hdisj : (Set.univ : Set (ZMod p)).PairwiseDisjoint (fun ξ : ZMod p ↦
        (reciprocalDiffFiber a₁ A₂ k ξ) ×ˢ (reciprocalDiffFiber a₁ A₂ k ξ)) := by
      intro ξ₁ _ ξ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨w₁, _⟩ h1 h2
      simp only [Finset.mem_product, reciprocalDiffFiber, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
    rw [hbij, Finset.card_biUnion (by simpa using hdisj)]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [Finset.card_product, sq, reciprocalDiffCount]
  rw [hP_card]
  let pack : (Fin (2 * k) → ZMod p) → (Fin (2 * k) → ZMod p) →
      (Fin (2 * k) → ZMod p) × (Fin (2 * k) → ZMod p) := fun u v ↦
    (joinHalves (fun i ↦ u (firstHalfIdx i)) (fun i ↦ v (secondHalfIdx i)),
     joinHalves (fun i ↦ v (firstHalfIdx i)) (fun i ↦ u (secondHalfIdx i)))
  let pairOrbit : (Fin (2 * k) → ZMod p) →
      Finset ((Fin (2 * k) → ZMod p) × (Fin (2 * k) → ZMod p)) := fun u ↦
    (Finset.univ : Finset (Equiv.Perm (Fin (2 * k)))).image fun (σ : Equiv.Perm (Fin (2 * k))) ↦
      pack u (u ∘ σ)
  have hsub : P ⊆ (Fintype.piFinset fun _ : Fin (2 * k) ↦ A₂).biUnion pairOrbit := by
    intro ⟨w₁, w₂⟩ hw
    dsimp only [P] at hw
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hw
    rcases hw with ⟨⟨hw₁, hw₂⟩, heq⟩
    let u : Fin (2 * k) → ZMod p :=
      joinHalves (fun i ↦ w₁ (firstHalfIdx i)) (fun i ↦ w₂ (secondHalfIdx i))
    let v : Fin (2 * k) → ZMod p :=
      joinHalves (fun i ↦ w₂ (firstHalfIdx i)) (fun i ↦ w₁ (secondHalfIdx i))
    have hu_A₂ : ∀ j, u j ∈ A₂ := fun j ↦ by
      dsimp [u, joinHalves]
      split_ifs with hj
      · exact hw₁ (firstHalfIdx ⟨j.1, hj⟩)
      · exact hw₂ (secondHalfIdx ⟨j.1 - k, _⟩)
    have hv_A₂ : ∀ j, v j ∈ A₂ := fun j ↦ by
      dsimp [v, joinHalves]
      split_ifs with hj
      · exact hw₂ (firstHalfIdx ⟨j.1, hj⟩)
      · exact hw₁ (secondHalfIdx ⟨j.1 - k, _⟩)
    have huv_sum : (∑ j : Fin (2 * k), (a₁ - u j)⁻¹) = ∑ j : Fin (2 * k), (a₁ - v j)⁻¹ := by
      rw [sum_fin_two_mul, sum_fin_two_mul]
      simp only [u, v, joinHalves_firstHalf, joinHalves_secondHalf]
      exact sub_eq_sub_iff_add_eq_add.mp heq
    obtain ⟨σ, hσ⟩ := hdiss a₁ ha₁ u v (fun j ↦ hA₂ (hu_A₂ j)) (fun j ↦ hA₂ (hv_A₂ j)) huv_sum
    rw [Finset.mem_biUnion]
    refine ⟨u, Fintype.mem_piFinset.mpr hu_A₂, ?_⟩
    simp only [pairOrbit, Finset.mem_image]
    refine ⟨σ, Finset.mem_univ σ, ?_⟩
    rw [hσ]
    dsimp only [pack, u, v]
    simp only [joinHalves_firstHalf, joinHalves_secondHalf]
    rw [joinHalves_split, joinHalves_split]
  calc P.card
      ≤ ((Fintype.piFinset fun _ : Fin (2 * k) ↦ A₂).biUnion pairOrbit).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ Fintype.piFinset (fun _ : Fin (2 * k) ↦ A₂), (pairOrbit u).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ Fintype.piFinset (fun _ : Fin (2 * k) ↦ A₂), (2 * k).factorial := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin])
    _ = (2 * k).factorial * A₂.card ^ (2 * k) := by
        rw [Finset.sum_const, Fintype.card_piFinset_const, smul_eq_mul, mul_comm]

/-- The empty subset of `ZMod p` is vacuously reciprocally `m`-dissociative. -/
@[simp] theorem isReciprocalDissociative_empty {p : ℕ} (m : ℕ) :
    IsReciprocalDissociative (∅ : Finset (ZMod p)) m :=
  fun _ ha ↦ absurd ha (Finset.notMem_empty _)

/-- Concrete non-vacuity witness on `ZMod 5` verifying quadratic-phase energy bound and
singleton reciprocal dissociativity. -/
theorem chirpPhaseFoundations_witness_zmod5 :
    ‖∑ b₁ ∈ ({0, 1} : Finset (ZMod 5)), ∑ b₂ ∈ ({0, 1} : Finset (ZMod 5)),
        (ZMod.stdAddChar ((1 : ZMod 5) * (b₁ - b₂) ^ 2) : ℂ)‖ ≤
      (({0, 1} : Finset (ZMod 5)).card : ℝ) ^ (1 / 2 : ℝ) *
        (Finset.addEnergy ({0, 1} : Finset (ZMod 5)) {0, 1} : ℝ) ^ (1 / 8 : ℝ) *
        (({0, 1} : Finset (ZMod 5)).card : ℝ) ^ (1 / 2 : ℝ) *
        (Finset.addEnergy ({0, 1} : Finset (ZMod 5)) {0, 1} : ℝ) ^ (1 / 8 : ℝ) *
        (5 : ℝ) ^ (1 / 8 : ℝ) ∧
      IsReciprocalDissociative ({0} : Finset (ZMod 5)) 2 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨norm_quadPhase_sum_le_addEnergy one_ne_zero {0, 1} {0, 1}, ?_⟩
  intro a ha u _ hu _ _
  have ha0 : a = 0 := Finset.mem_singleton.mp ha
  subst ha0
  exact absurd (hu 0) (by simp)

end ReciprocalDissociativity

end FlatExponentialSum
