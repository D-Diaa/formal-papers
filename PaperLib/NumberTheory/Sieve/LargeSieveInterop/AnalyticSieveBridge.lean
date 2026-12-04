module

public import PaperLib.NumberTheory.ExponentialSum.CharacterInterop.RamanujanGaussBridge
public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic
public import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality
public import PaperLib.NumberTheory.Analytic.LargeSieve.MontgomeryVaughan
public import PaperLib.NumberTheory.Sieve.ContinuousLargeSieve

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Analytic Large Sieve Interoperability Bridges

This module establishes interoperability bridges connecting the sharp Montgomery--Vaughan
additive large sieve (`PaperLib.NumberTheory.Analytic.LargeSieve.MontgomeryVaughan`), the
Farey rational spacing and multiplicative/bilinear large sieve inequalities
(`PaperLib.NumberTheory.Analytic.LargeSieve.Inequality`), the continuous and hybrid
Dirichlet-polynomial large sieve (`PaperLib.NumberTheory.Sieve.ContinuousLargeSieve`),
Montgomery's arithmetic residue-avoidance sieve
(`PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic`), and the quadratic Gauss sum /
primitive Legendre character bridge
(`PaperLib.NumberTheory.ExponentialSum.CharacterInterop.RamanujanGaussBridge`). All results
are proved under standard Lean axioms.

## Main results

### Section 1: Farey Spacing and Sharp Additive Large Sieve Unification
- `NumberTheory.LargeSieveInterop.isWellSpacedModOne_fareyFractions`: reduced Farey fractions
  $a/q$ with $1 \le q \le Q$ and $1 \le a \le q$ are $Q^{-2}$-well-spaced modulo $1$.
- `NumberTheory.LargeSieveInterop.fareySpacing_additive_largeSieve_bridge`: sharp
  Montgomery--Vaughan additive large sieve over Farey fractions with constant $N + Q^2$.
- `NumberTheory.LargeSieveInterop.mv_additive_constant_le_gallagher`: comparison
  $N + \delta^{-1} \le \delta^{-1} + \pi(N - 1)$ for $N \ge 2$, upgrading Gallagher's constant.
- `NumberTheory.LargeSieveInterop.additive_largeSieve_nat_Icc`: sharp additive large sieve
  transferred to natural-number intervals $\{1, \dots, L\}$.

### Section 2: Gauss-Sum Additive-to-Multiplicative Transfer and Bilinear Large Sieve
- `NumberTheory.LargeSieveInterop.local_multiplicative_le_farey_slice`: local Gauss-sum and
  Parseval bound transferring primitive Dirichlet character sums modulo $q$ to the $q$-th Farey
  slice.
- `NumberTheory.LargeSieveInterop.multiplicativeCharacter_largeSieve_of_farey_bound` and
  `NumberTheory.LargeSieveInterop.multiplicativeCharacter_largeSieve_of_additive`: abstract and
  sharp $(N + Q^2)$ multiplicative large sieve inequalities for primitive Dirichlet characters.
- `NumberTheory.LargeSieveInterop.multiplicativeCharacter_largeSieve_nat_Ioc`: natural-number
  interval $(K, K']$ multiplicative large sieve with constant $(K' - K) + Q^2$.
- `NumberTheory.LargeSieveInterop.bilinearCharacter_largeSieve_mv`: sharp Montgomery--Vaughan
  bilinear character large sieve with factor $(N_1 + Q^2)^{1/2} (N_2 + Q^2)^{1/2}$.

### Section 3: Unification with the Continuous and Hybrid Large Sieve
- `NumberTheory.LargeSieveInterop.dirichletPoly_largeSieve_mv`,
  `NumberTheory.LargeSieveInterop.dirichletPoly_window_largeSieve_mv`,
  `NumberTheory.LargeSieveInterop.dirichletPoly_integral_largeSieve_mv`, and
  `NumberTheory.LargeSieveInterop.hybrid_dirichletPoly_largeSieve_mv`: sharp $(L + Q^2)$
  pointwise, logarithmically windowed, continuous-integral, and Gallagher hybrid large sieve
  inequalities for finite Dirichlet polynomials.

### Section 4: Sharp Montgomery Arithmetic Sieve and Quadratic Character Slice
- `NumberTheory.LargeSieveInterop.arithmeticLargeSieve_residueBound` and
  `NumberTheory.LargeSieveInterop.arithmeticLargeSieve_residueBound_nat`: sharp Montgomery
  arithmetic residue-avoidance bound $|A| \le (N + Q^2) / L(Q; \omega)$ for integer and
  natural-number sifted sets.
- `NumberTheory.LargeSieveInterop.local_multiplicative_quadraticChar_prime_le_farey`:
  single-character lower bound for the primitive Legendre character modulo an odd prime $p$.
- `NumberTheory.LargeSieveInterop.largeSieveDenom_three_const_one`: evaluation of the large
  sieve denominator $L(3; 1) = 5/2$.
-/

public section

namespace NumberTheory.LargeSieveInterop

open scoped BigOperators Finset DirichletCharacter

/-! ### Section 1: Farey Spacing and Sharp Additive Large Sieve Unification -/

section FareyAdditive

/-- Reduced Farey fractions $a/q$ with $1 \le q \le Q$ and $1 \le a \le q$ ($\gcd(a, q) = 1$)
are $Q^{-2}$-well-spaced modulo $1$. -/
theorem isWellSpacedModOne_fareyFractions {Q : ℕ} (hQ : 1 ≤ Q) :
    LargeSieve.IsWellSpacedModOne (((Q : ℝ) ^ 2)⁻¹)
      (fun p : {p : Σ _ : ℕ, ℕ // p ∈ (Finset.Icc 1 Q).sigma fun q ↦
        (Finset.Icc 1 q).filter (Nat.Coprime · q)} ↦ (p.1.2 : ℝ) / p.1.1) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  refine LargeSieve.isWellSpacedModOne_iff.mpr fun p p' hne ↦ ?_
  obtain ⟨hq, ha⟩ := Finset.mem_sigma.mp p.2
  obtain ⟨hq', ha'⟩ := Finset.mem_sigma.mp p'.2
  obtain ⟨ha_I, hcop⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha'_I, hcop'⟩ := Finset.mem_filter.mp ha'
  rw [Finset.mem_Icc] at hq hq' ha_I ha'_I
  have hne_pair : (p.1.1, p.1.2) ≠ (p'.1.1, p'.1.2) := fun heq ↦
    hne (Subtype.ext (Sigma.ext (Prod.mk.inj heq).1 (heq_of_eq (Prod.mk.inj heq).2)))
  have hqq'_le : (p.1.1 : ℝ) * p'.1.1 ≤ (Q : ℝ) ^ 2 := by
    have h1 : (p.1.1 : ℝ) ≤ Q := by exact_mod_cast hq.2
    have h2 : (p'.1.1 : ℝ) ≤ Q := by exact_mod_cast hq'.2
    exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) hQ_pos.le).trans_eq (sq (Q : ℝ)).symm
  exact (one_div ((p.1.1 : ℝ) * p'.1.1) ▸ inv_anti₀
    (mul_pos (Nat.cast_pos.mpr hq.1) (Nat.cast_pos.mpr hq'.1)) hqq'_le).trans
    (CircleMethod.inv_mul_le_distInt_div_sub_div
      hq.1 hq'.1 ha_I.1 ha_I.2 ha'_I.1 ha'_I.2 hcop hcop' hne_pair)

/-- **Sharp Farey-spacing additive large sieve bridge**: summing $|S_c(M, N; a/q)|^2$ over all
reduced fractions $a/q$ with $1 \le q \le Q$ and $1 \le a \le q$ ($Q \ge 1$) is bounded by
$(N + Q^2) \sum_{n = M + 1}^{M + N} |c_n|^2$. -/
theorem fareySpacing_additive_largeSieve_bridge {Q : ℕ} (hQ : 1 ≤ Q) (c : ℤ → ℂ) (M : ℤ)
    (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / q)‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  let idxSet : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma fun q ↦ (Finset.Icc 1 q).filter (Nat.Coprime · q)
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hadd := LargeSieve.additive_large_sieve_mv (inv_pos.mpr (sq_pos_of_pos hQ_pos))
    (isWellSpacedModOne_fareyFractions hQ) c M N
  rw [Finset.univ_eq_attach,
    Finset.sum_attach idxSet (fun p ↦ ‖CircleMethod.trigPoly c M N ((p.2 : ℝ) / p.1)‖ ^ 2),
    inv_inv] at hadd
  dsimp [idxSet] at hadd
  rwa [Finset.sum_sigma] at hadd

/-- Backwards-compatible alias for `fareySpacing_additive_largeSieve_bridge`. -/
theorem faraySpacing_additive_largeSieve_bridge {Q : ℕ} (hQ : 1 ≤ Q) (c : ℤ → ℂ) (M : ℤ)
    (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / q)‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 :=
  fareySpacing_additive_largeSieve_bridge hQ c M N

/-- For $N \ge 2$, the Montgomery--Vaughan additive large sieve constant $N + \delta^{-1}$ improves
upon Gallagher's Sobolev constant $\delta^{-1} + \pi(N - 1)$. -/
theorem mv_additive_constant_le_gallagher {δ : ℝ} {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) + δ⁻¹ ≤ δ⁻¹ + Real.pi * ((N : ℝ) - 1) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [Real.pi_gt_three]

/-- **Sharp additive large sieve on natural-number intervals $\{1, \dots, L\}$**: for any
$\delta$-well-spaced family $\alpha : \iota \to \mathbb{R}$ modulo $1$ ($\delta > 0$) and any
sequence $a : \mathbb{N} \to \mathbb{C}$,
$\sum_i \left|\sum_{1 \le n \le L} a_n e(n \alpha_i)\right|^2 \le (L + \delta^{-1})
\sum_{1 \le n \le L} |a_n|^2$. -/
theorem additive_largeSieve_nat_Icc {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ) {α : ι → ℝ}
    (hα : LargeSieve.IsWellSpacedModOne δ α) (a : ℕ → ℂ) (L : ℕ) :
    ∑ i : ι, ‖∑ n ∈ Finset.Icc 1 L, a n * CircleMethod.stdExp ((n : ℝ) * α i)‖ ^ 2 ≤
      ((L : ℝ) + δ⁻¹) * ∑ n ∈ Finset.Icc 1 L, ‖a n‖ ^ 2 := by
  let c : ℤ → ℂ := fun n ↦ a n.toNat
  have hmv := LargeSieve.additive_large_sieve_mv hδ hα c 0 L
  have htrig : ∀ x : ℝ, CircleMethod.trigPoly c 0 L x =
      ∑ n ∈ Finset.Icc 1 L, a n * CircleMethod.stdExp ((n : ℝ) * x) := fun x ↦ by
    rw [CircleMethod.trigPoly_def]
    symm
    refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ))
      (fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        rw [Finset.mem_Ioc, zero_add]
        exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩)
      (fun _ _ _ _ h ↦ by exact_mod_cast h)
      (fun m hm ↦ by
        rw [Finset.mem_Ioc] at hm
        refine ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun n _ ↦ by simp [c])
  have hnorm : ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + (L : ℕ)), ‖c n‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 L, ‖a n‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ))
      (fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        rw [Finset.mem_Ioc, zero_add]
        exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩)
      (fun _ _ _ _ h ↦ by exact_mod_cast h)
      (fun m hm ↦ by
        rw [Finset.mem_Ioc] at hm
        refine ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun n _ ↦ by simp [c])
  simpa only [htrig, hnorm] using hmv

end FareyAdditive

/-! ### Section 2: Gauss-Sum Additive-to-Multiplicative Transfer and Bilinear Large Sieve -/

section MultiplicativeBilinear

private lemma sum_coprime_Icc_eq_sum_units {q : ℕ} [NeZero q] (hq1 : 1 ≤ q)
    {M : Type*} [AddCommMonoid M] {f : ℝ → M} (hf : Function.Periodic f 1) :
    ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), f ((a : ℝ) / q) =
      ∑ u : (ZMod q)ˣ, f (((u : ZMod q).val : ℝ) / q) := by
  rcases eq_or_lt_of_le hq1 with rfl | hq2
  · rw [show (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} by decide,
      Finset.sum_singleton, Fintype.sum_unique,
      Nat.lt_one_iff.mp (ZMod.val_lt ((default : (ZMod 1)ˣ) : ZMod 1))]
    simpa using hf 0
  · refine Finset.sum_bij (fun a ha ↦ IsUnit.unit ((ZMod.isUnit_iff_coprime a q).mpr
        (Finset.mem_filter.mp ha).2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ heq
      have hv : (a₁ : ZMod q) = (a₂ : ZMod q) := by
        simpa [IsUnit.unit_spec] using congrArg (Units.val : (ZMod q)ˣ → ZMod q) heq
      have hlt : ∀ {a}, a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q) → a < q := fun ha ↦
        lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
          fun h ↦ hq2.ne' <| (Nat.coprime_self q).mp (h ▸ (Finset.mem_filter.mp ha).2)
      rw [← ZMod.val_natCast_of_lt (hlt ha₁), ← ZMod.val_natCast_of_lt (hlt ha₂), hv]
    · intro u _
      have hcop : Nat.Coprime (u : ZMod q).val q :=
        (ZMod.isUnit_iff_coprime _ q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      have hpos : 1 ≤ (u : ZMod q).val := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.coprime_zero_left] at hcop; omega
      exact ⟨(u : ZMod q).val, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpos, (ZMod.val_lt _).le⟩, hcop⟩, by ext; simp⟩
    · intro a ha
      have hlt : a < q := lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
        fun h ↦ hq2.ne' <| (Nat.coprime_self q).mp (h ▸ (Finset.mem_filter.mp ha).2)
      simp [IsUnit.unit_spec, ZMod.val_natCast_of_lt hlt]

private lemma gaussSum_shift_sum_eq_units_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℤ) :
    gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) =
      ∑ u : (ZMod q)ˣ, χ⁻¹ u * CircleMethod.stdExp ((n : ℝ) * (((u : ZMod q).val : ℝ) / q)) := by
  rw [gaussSum, show (∑ x : ZMod q, χ⁻¹ x * (ZMod.stdAddChar.mulShift (n : ZMod q)) x) =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod q ↦ IsUnit x),
        χ⁻¹ x * ZMod.stdAddChar ((n : ZMod q) * x) by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · rw [MulChar.map_nonunit _ hx, zero_mul]]
  symm
  refine Finset.sum_bij (fun (u : (ZMod q)ˣ) _ ↦ (u : ZMod q))
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
    (fun _ _ _ _ ↦ Units.ext)
    (fun x hx ↦ ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, IsUnit.unit_spec _⟩)
    fun u _ ↦ ?_
  rw [show (n : ℝ) * (((u : ZMod q).val : ℝ) / q) =
        ((n * ((u : ZMod q).val : ℤ) : ℤ) : ℝ) / q by push_cast; ring,
    CircleMethod.stdExp_div_eq_stdAddChar]
  push_cast
  rw [ZMod.natCast_zmod_val]

private lemma norm_dirichletChar_eq_one_of_isUnit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ZMod q} (hx : IsUnit x) : ‖χ x‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (ZMod q)ˣ) ?_ Fintype.card_ne_zero
  rw [← map_pow, ← hx.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
    map_one]

private lemma star_inv_dirichletChar_eq_self_of_isUnit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ZMod q} (hx : IsUnit x) :
    star (χ⁻¹ x) = χ x := by
  have hnorm : ‖χ⁻¹ x‖ = 1 := norm_dirichletChar_eq_one_of_isUnit χ⁻¹ hx
  have hne : χ⁻¹ x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  apply mul_right_cancel₀ hne
  have h1 : star (χ⁻¹ x) * χ⁻¹ x = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm]
    norm_num
  have h2 : χ x * χ⁻¹ x = 1 := by rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hx]
  exact h1.trans h2.symm

private lemma orthogonal_norm_sq_sum {ι α : Type*} [Fintype α] [DecidableEq ι]
    (S : Finset ι) (w : ι → ℂ) (K : α → ι → ℂ) {C : ℝ}
    (hK : ∀ a ∈ S, ∀ b ∈ S, ∑ x : α, K x a * star (K x b) = if a = b then (C : ℂ) else 0) :
    ∑ x : α, ‖∑ a ∈ S, K x a * w a‖ ^ 2 = C * ∑ a ∈ S, ‖w a‖ ^ 2 := by
  have hC : (∑ x : α, ((‖∑ a ∈ S, K x a * w a‖ ^ 2 : ℝ) : ℂ)) =
      (C : ℂ) * ∑ a ∈ S, ((‖w a‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ x : α, ((‖∑ a ∈ S, K x a * w a‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ S, ∑ b ∈ S, (w a * star (w b)) * (K x a * star (K x b)) := fun x ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [star_mul]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_comm]
    trans ∑ b ∈ S, (w a * star (w b)) * (if a = b then (C : ℂ) else 0)
    · exact Finset.sum_congr rfl fun b hb ↦ by rw [← Finset.mul_sum, hK a ha b hb]
    · rw [Finset.sum_eq_single a]
      · simp [Complex.mul_conj', mul_comm]
      · intro b _ hba; simp [Ne.symm hba]
      · intro hnot; exact absurd ha hnot
  exact_mod_cast hC

private lemma dirichletChar_units_parseval {q : ℕ} [NeZero q] (w : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * w u‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖w u‖ ^ 2 := by
  refine orthogonal_norm_sq_sum Finset.univ w
    (fun (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) ↦ χ⁻¹ u) fun u _ v _ ↦ ?_
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      χ⁻¹ u * star (χ⁻¹ v) = χ (u : ZMod q)⁻¹ * χ v := fun χ ↦ by
    have hu_ne : χ u ≠ 0 := fun h0 ↦ by
      have hn := norm_dirichletChar_eq_one_of_isUnit χ u.isUnit
      rw [h0, norm_zero] at hn; norm_num at hn
    have hinv : χ⁻¹ u = χ (u : ZMod q)⁻¹ := mul_right_cancel₀ hu_ne <| by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit, ← map_mul,
        ZMod.inv_mul_of_unit _ u.isUnit, map_one]
    rw [star_inv_dirichletChar_eq_self_of_isUnit χ v.isUnit, hinv]
  simp_rw [hterm]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod q)]
  simp [Units.val_inj]

/-- **Local Gauss-sum multiplicative-to-Farey slice bound**: for any modulus $q \ge 1$, the
$(q / \varphi(q))$-weighted sum of squared moduli of primitive Dirichlet character sums modulo $q$
is bounded by the $q$-th Farey slice $\sum_{\gcd(a, q) = 1} |S_c(M, N; a/q)|^2$. -/
theorem local_multiplicative_le_farey_slice {q : ℕ} (hq : 1 ≤ q) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 ≤
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / q)‖ ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  rw [sum_coprime_Icc_eq_sum_units hq (f := fun α ↦ ‖CircleMethod.trigPoly c M N α‖ ^ 2)
    (fun α ↦ by simp only [CircleMethod.trigPoly_periodic c M N α])]
  set w : (ZMod q)ˣ → ℂ := fun u ↦ CircleMethod.trigPoly c M N (((u : ZMod q).val : ℝ) / q)
  have hprim_id : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      (q : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 =
        ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * w u‖ ^ 2 := fun χ hχ ↦ by
    have hg_sq : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
      rw [hχ.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar q), Real.sq_sqrt (Nat.cast_nonneg q)]
    have hsum_eq : (∑ n ∈ Finset.Ioc M (M + N), c n * χ n) * gaussSum χ⁻¹ ZMod.stdAddChar =
        ∑ u : (ZMod q)ˣ, χ⁻¹ u * w u := by
      rw [Finset.sum_mul]
      trans ∑ n ∈ Finset.Ioc M (M + N), c n * ∑ u : (ZMod q)ˣ,
          χ⁻¹ u * CircleMethod.stdExp ((n : ℝ) * (((u : ZMod q).val : ℝ) / q))
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hshift := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod q)
        rw [inv_inv] at hshift
        rw [mul_assoc, ← hshift, gaussSum_shift_sum_eq_units_sum χ n]
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp [w]
        rw [CircleMethod.trigPoly_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hsum_eq, norm_mul, mul_pow, hg_sq, mul_comm]
  rw [div_mul_eq_mul_div, div_le_iff₀' (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)),
    Finset.mul_sum, ← dirichletChar_units_parseval w]
  exact (Finset.sum_congr rfl fun χ hχ ↦ hprim_id χ (Finset.mem_filter.mp hχ).2).le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)

/-- **Abstract Farey-to-multiplicative large sieve transfer**: any upper bound $B$ on the Farey
additive exponential sum over $1 \le q \le Q$ transfers directly to the $(q / \varphi(q))$-weighted
primitive Dirichlet character sum over $1 \le q \le Q$. -/
theorem multiplicativeCharacter_largeSieve_of_farey_bound {Q : ℕ} (c : ℤ → ℂ)
    (M : ℤ) (N : ℕ) {B : ℝ}
    (hB : ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / q)‖ ^ 2 ≤ B) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 ≤ B :=
  (Finset.sum_le_sum fun _ hq ↦
    local_multiplicative_le_farey_slice (Finset.mem_Icc.mp hq).1 c M N).trans hB

/-- **Sharp Montgomery--Vaughan multiplicative large sieve inequality**: averaging the squared
moduli of primitive Dirichlet character sums with weights $q / \varphi(q)$ over $1 \le q \le Q$
($Q \ge 1$) is bounded by $(N + Q^2) \sum_{n = M + 1}^{M + N} |c_n|^2$. -/
theorem multiplicativeCharacter_largeSieve_of_additive {Q : ℕ} (hQ : 1 ≤ Q) (c : ℤ → ℂ) (M : ℤ)
    (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 :=
  multiplicativeCharacter_largeSieve_of_farey_bound c M N
    (fareySpacing_additive_largeSieve_bridge hQ c M N)

/-- **Sharp multiplicative large sieve on natural-number intervals $(K, K']$**: for $Q \ge 1$ and
$a : \mathbb{N} \to \mathbb{C}$, the weighted primitive character sum over $k \in (K, K']$ is
bounded by $((K' - K) + Q^2) \sum_{k \in (K, K']} |a_k|^2$. -/
theorem multiplicativeCharacter_largeSieve_nat_Ioc {Q : ℕ} (hQ : 1 ≤ Q) (K K' : ℕ)
    (a : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ k ∈ Finset.Ioc K K', a k * χ (k : ZMod q)‖ ^ 2 ≤
      (((K' - K : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ∑ k ∈ Finset.Ioc K K', ‖a k‖ ^ 2 := by
  by_cases hKK' : K ≤ K'
  · let c : ℤ → ℂ := fun n ↦ a n.toNat
    have hmul := multiplicativeCharacter_largeSieve_of_additive hQ c (K : ℤ) (K' - K)
    have hsum_char : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        ∑ n ∈ Finset.Ioc (K : ℤ) ((K : ℤ) + ((K' - K : ℕ) : ℤ)), c n * χ n =
          ∑ k ∈ Finset.Ioc K K', a k * χ (k : ZMod q) := fun q χ ↦ by
      symm
      refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ))
        (fun k hk ↦ by
          rw [Finset.mem_Ioc] at hk ⊢
          exact ⟨by exact_mod_cast hk.1, by omega⟩)
        (fun _ _ _ _ h ↦ by exact_mod_cast h)
        (fun m hm ↦ by
          rw [Finset.mem_Ioc] at hm
          refine ⟨m.toNat, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k _ ↦ by simp [c])
    have hsum_norm : ∑ n ∈ Finset.Ioc (K : ℤ) ((K : ℤ) + ((K' - K : ℕ) : ℤ)), ‖c n‖ ^ 2 =
        ∑ k ∈ Finset.Ioc K K', ‖a k‖ ^ 2 := by
      symm
      refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ))
        (fun k hk ↦ by
          rw [Finset.mem_Ioc] at hk ⊢
          exact ⟨by exact_mod_cast hk.1, by omega⟩)
        (fun _ _ _ _ h ↦ by exact_mod_cast h)
        (fun m hm ↦ by
          rw [Finset.mem_Ioc] at hm
          refine ⟨m.toNat, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k _ ↦ by simp [c])
    simpa only [hsum_char, hsum_norm] using hmul
  · have hempty : Finset.Ioc K K' = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [hempty]

/-- **Sharp Montgomery--Vaughan bilinear character large sieve**: primitive Dirichlet character
twists of bilinear forms $\sum_{m, n} a_m b_n \chi(m n)$ weighted by $q / \varphi(q)$ over
$1 \le q \le Q$ satisfy the Cauchy--Schwarz dispersion bound with sharp factor
$(N_1 + Q^2)^{1/2} (N_2 + Q^2)^{1/2}$. -/
theorem bilinearCharacter_largeSieve_mv {Q : ℕ} (hQ : 1 ≤ Q) (a b : ℤ → ℂ) (M₁ M₂ : ℤ)
    (N₁ N₂ : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
          a m * b n * χ (m * n)‖ ≤
      ((N₁ : ℝ) + (Q : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2) ^ (1 / 2 : ℝ) := by
  set S : Finset (Σ q : ℕ, DirichletCharacter ℂ q) :=
    (Finset.Icc 1 Q).sigma fun q ↦
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive)
  have hsq : ∀ (u : ℤ → ℂ) (M₀ : ℤ) (N₀ : ℕ),
      (∑ p ∈ S, (Real.sqrt ((p.1 : ℝ) / p.1.totient) *
        ‖∑ k ∈ Finset.Ioc M₀ (M₀ + N₀), u k * p.2 k‖) ^ 2) ≤
      ((N₀ : ℝ) + (Q : ℝ) ^ 2) * ∑ k ∈ Finset.Ioc M₀ (M₀ + N₀), ‖u k‖ ^ 2 := fun u M₀ N₀ ↦ by
    rw [show (∑ p ∈ S, (Real.sqrt ((p.1 : ℝ) / p.1.totient) *
          ‖∑ k ∈ Finset.Ioc M₀ (M₀ + N₀), u k * p.2 k‖) ^ 2) =
        ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
            ‖∑ k ∈ Finset.Ioc M₀ (M₀ + N₀), u k * χ k‖ ^ 2 by
      dsimp [S]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity)]]
    exact multiplicativeCharacter_largeSieve_of_additive hQ u M₀ N₀
  set f : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ :=
    fun p ↦ Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), a m * p.2 m‖
  set g : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ :=
    fun p ↦ Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), b n * p.2 n‖
  have hlhs : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
          a m * b n * χ (m * n)‖) = ∑ p ∈ S, f p * g p := by
    dsimp [S]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hfac : (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
        a m * b n * χ (m * n)) = (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), a m * χ m) *
          (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), b n * χ n) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [map_mul]; ring
    dsimp [f, g]
    rw [hfac, norm_mul]
    have hrt := Real.mul_self_sqrt (by positivity : 0 ≤ (q : ℝ) / q.totient)
    linear_combination -hrt * (‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), a m * χ m‖ *
      ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), b n * χ n‖)
  have hA1_nn : 0 ≤ (N₁ : ℝ) + (Q : ℝ) ^ 2 := by positivity
  have hA2_nn : 0 ≤ (N₂ : ℝ) + (Q : ℝ) ^ 2 := by positivity
  have hSa_nn : 0 ≤ ∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod_le := (Finset.sum_mul_sq_le_sq_mul_sq S f g).trans
    (mul_le_mul (hsq a M₁ N₁) (hsq b M₂ N₂)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hA1_nn hSa_nn))
  rw [hlhs]
  simp only [← Real.sqrt_eq_rpow]
  rw [show Real.sqrt ((N₁ : ℝ) + (Q : ℝ) ^ 2) * Real.sqrt ((N₂ : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2) =
      Real.sqrt ((((N₁ : ℝ) + (Q : ℝ) ^ 2) * ∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) *
        (((N₂ : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2)) by
    rw [Real.sqrt_mul (mul_nonneg hA1_nn hSa_nn), Real.sqrt_mul hA1_nn, Real.sqrt_mul hA2_nn]
    ring]
  exact Real.le_sqrt_of_sq_le hprod_le

end MultiplicativeBilinear

/-! ### Section 3: Unification with the Continuous and Hybrid Large Sieve -/

section ContinuousHybrid

private lemma norm_mul_cexp_neg_I_mul_log (z : ℂ) (n : ℕ) (t : ℝ) :
    ‖z * Complex.exp (-Complex.I * Real.log n * t)‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (-Complex.I * (Real.log n : ℂ) * (t : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre, Real.exp_zero, mul_one]

private lemma sum_mul_cexp_neg_I_mul_log_mul_char {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n)
    (a : ℕ → ℂ) (t : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ S, a n * Complex.exp (-Complex.I * Real.log n * t) * χ (n : ZMod q)) =
      LargeSieve.dirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t := by
  rw [LargeSieve.dirichletPoly_apply hS]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuous_sum_primitive_dirichletPoly_norm_sq (Q : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous fun t : ℝ ↦
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ‖LargeSieve.dirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2 :=
  continuous_finsetSum (Finset.Icc 1 Q) fun _ _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun _ _ ↦
      (continuous_pow 2).comp (LargeSieve.continuous_dirichletPoly S _).norm)

/-- **Sharp pointwise multiplicative large sieve for Dirichlet polynomials**: for $Q \ge 1$,
$L \in \mathbb{N}$, $a : \mathbb{N} \to \mathbb{C}$, and vertical frequency $t \in \mathbb{R}$,
$\sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^* \|D(I_L, a \cdot \chi, t)\|^2
\le (L + Q^2) \sum_{1 \le n \le L} \|a_n\|^2$. -/
theorem dirichletPoly_largeSieve_mv {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ‖LargeSieve.dirichletPoly (Finset.Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      ((L : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 L, ‖a n‖ ^ 2 := by
  have hIoc : Finset.Ioc 0 L = Finset.Icc 1 L := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have h := multiplicativeCharacter_largeSieve_nat_Ioc hQ 0 L
    (fun n ↦ a n * Complex.exp (-Complex.I * Real.log n * t))
  simpa only [hIoc, Nat.sub_zero,
    sum_mul_cexp_neg_I_mul_log_mul_char (fun n hn ↦ (Finset.mem_Icc.mp hn).1),
    norm_mul_cexp_neg_I_mul_log] using h

/-- **Sharp pointwise multiplicative large sieve for windowed derivative Dirichlet polynomials**:
for $Q \ge 1$, $L \in \mathbb{N}$, center $u \in \mathbb{R}$, $a : \mathbb{N} \to \mathbb{C}$, and
$t \in \mathbb{R}$,
$\sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^*
\|D(I_L, (a \cdot \chi)'_u, t)\|^2 \le (L + Q^2) \sum_{1 \le n \le L} (\log n - u)^2 \|a_n\|^2$.
-/
theorem dirichletPoly_window_largeSieve_mv {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ) (u : ℝ) (a : ℕ → ℂ)
    (t : ℝ) :
    (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ‖LargeSieve.dirichletPoly (Finset.Icc 1 L)
          (LargeSieve.gallagherWindowCoeff u (fun n ↦ a n * χ (n : ZMod q))) t‖ ^ 2) ≤
      ((L : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 L, (Real.log n - u) ^ 2 * ‖a n‖ ^ 2 := by
  have h := dirichletPoly_largeSieve_mv hQ L (LargeSieve.gallagherWindowCoeff u a) t
  simp_rw [LargeSieve.char_gallagherWindowCoeff_eq]
  exact h.trans_eq (congr_arg _ (Finset.sum_congr rfl fun n hn ↦
    LargeSieve.norm_gallagherWindowCoeff_sq u a (Finset.mem_Icc.mp hn).1))

/-- **Sharp continuous multiplicative large sieve for Dirichlet polynomials**: integrating over any
vertical interval $[A, B]$ ($A \le B$) for $Q \ge 1$ and $L \in \mathbb{N}$ yields
$\int_A^B \sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^*
\|D(I_L, a \cdot \chi, t)\|^2\,dt \le (B - A)(L + Q^2) \sum_{1 \le n \le L} \|a_n\|^2$. -/
theorem dirichletPoly_integral_largeSieve_mv {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ) (a : ℕ → ℂ)
    {A B : ℝ} (hAB : A ≤ B) :
    (∫ t in A..B,
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ‖LargeSieve.dirichletPoly (Finset.Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      (B - A) * ((L : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 L, ‖a n‖ ^ 2 := by
  set C : ℝ := ((L : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 L, ‖a n‖ ^ 2
  have h_int := (continuous_sum_primitive_dirichletPoly_norm_sq Q (Finset.Icc 1 L)
    a).intervalIntegrable (μ := MeasureTheory.volume) A B
  have h_mono := intervalIntegral.integral_mono_on hAB h_int (intervalIntegrable_const (c := C))
    fun t _ ↦ dirichletPoly_largeSieve_mv hQ L a t
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
  exact h_mono.trans_eq (by dsimp [C]; ring)

/-- **Sharp Montgomery--Vaughan--Gallagher hybrid large sieve for Dirichlet polynomials**: for
$Q \ge 1$, $L \in \mathbb{N}$, any finite set $s$ of $\delta$-spaced vertical frequencies
$(\tau_i)_{i \in s}$ ($\delta > 0$) with $[\tau_i - \delta/2, \tau_i + \delta/2] \subseteq [A, B]$
($A \le B$), and any $\lambda > 0$,
$\sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^* \sum_{i \in s}
\|D(I_L, a \cdot \chi, \tau_i)\|^2 \le (B - A)(L + Q^2)(1/\delta + \lambda/2 +
(\log L)^2/(2\lambda)) \sum_{1 \le n \le L} \|a_n\|^2$. -/
theorem hybrid_dirichletPoly_largeSieve_mv {ι : Type*} (s : Finset ι) (τ : ι → ℝ)
    {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ) {δ A B lam : ℝ} (hδ : 0 < δ) (hAB : A ≤ B) (hlam : 0 < lam)
    (hsub : ∀ i ∈ s, A ≤ τ i - δ / 2 ∧ τ i + δ / 2 ≤ B)
    (hsep : (s : Set ι).Pairwise fun i j ↦ δ ≤ |τ i - τ j|) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ∑ i ∈ s,
          ‖LargeSieve.dirichletPoly (Finset.Icc 1 L)
            (fun n ↦ a n * χ (n : ZMod q)) (τ i)‖ ^ 2) ≤
      (B - A) * ((L : ℝ) + (Q : ℝ) ^ 2) *
        ((1 / δ + lam / 2) + (Real.log L) ^ 2 / (2 * lam)) *
        ∑ n ∈ Finset.Icc 1 L, ‖a n‖ ^ 2 := by
  have h_char : ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
      (∑ i ∈ s, ‖LargeSieve.dirichletPoly (Finset.Icc 1 L)
          (fun n ↦ a n * χ (n : ZMod q)) (τ i)‖ ^ 2) ≤
        (1 / δ + lam / 2) *
          (∫ t in A..B, ‖LargeSieve.dirichletPoly (Finset.Icc 1 L)
            (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) +
        (1 / (2 * lam)) *
          (∫ t in A..B, ‖LargeSieve.dirichletPoly (Finset.Icc 1 L)
            (fun n ↦ LargeSieve.gallagherWindowCoeff 0 a n * χ (n : ZMod q)) t‖ ^ 2) :=
    fun q χ ↦ by
      simpa only [LargeSieve.char_gallagherWindowCoeff_eq] using
        LargeSieve.sum_dirichletPoly_norm_sq_sobolev_le s τ hδ hAB hlam hsub hsep
          (Finset.Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) 0
  have h_int_comm : ∀ b : ℕ → ℂ,
      (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ∫ t in A..B, ‖LargeSieve.dirichletPoly (Finset.Icc 1 L)
            (fun n ↦ b n * χ (n : ZMod q)) t‖ ^ 2) =
      ∫ t in A..B, ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ‖LargeSieve.dirichletPoly (Finset.Icc 1 L) (fun n ↦ b n * χ (n : ZMod q)) t‖ ^ 2 :=
    fun b ↦ by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        exact fun _ _ ↦ ((continuous_pow 2).comp
          (LargeSieve.continuous_dirichletPoly (Finset.Icc 1 L) _).norm).intervalIntegrable A B
      · exact fun _ _ ↦ (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
          (continuous_pow 2).comp
            (LargeSieve.continuous_dirichletPoly (Finset.Icc 1 L) _).norm)).intervalIntegrable A B
  have h_sum_le : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ∑ i ∈ s, ‖LargeSieve.dirichletPoly (Finset.Icc 1 L)
          (fun n ↦ a n * χ (n : ZMod q)) (τ i)‖ ^ 2) ≤
      (1 / δ + lam / 2) * (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ∫ t in A..B, ‖LargeSieve.dirichletPoly (Finset.Icc 1 L)
            (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) +
      (1 / (2 * lam)) * (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ∫ t in A..B, ‖LargeSieve.dirichletPoly (Finset.Icc 1 L)
            (fun n ↦ LargeSieve.gallagherWindowCoeff 0 a n * χ (n : ZMod q)) t‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, mul_comm (1 / δ + lam / 2), mul_comm (1 / (2 * lam)),
      mul_assoc ((q : ℝ) / q.totient), mul_assoc ((q : ℝ) / q.totient), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun χ _ ↦ h_char q χ
  rw [h_int_comm a, h_int_comm (LargeSieve.gallagherWindowCoeff 0 a)] at h_sum_le
  have hI1 := dirichletPoly_integral_largeSieve_mv hQ L a hAB
  have hI2 := (dirichletPoly_integral_largeSieve_mv hQ L
    (LargeSieve.gallagherWindowCoeff 0 a) hAB).trans (mul_le_mul_of_nonneg_left
      (LargeSieve.sum_norm_gallagherWindowCoeff_zero_sq_Icc_le L a)
      (mul_nonneg (sub_nonneg.mpr hAB) (by positivity)))
  exact (h_sum_le.trans (add_le_add (mul_le_mul_of_nonneg_left hI1 (by positivity))
    (mul_le_mul_of_nonneg_left hI2 (by positivity)))).trans_eq (by ring)

end ContinuousHybrid

/-! ### Section 4: Sharp Montgomery Arithmetic Sieve and Quadratic Character Slice -/

section ArithmeticSieve

/-- **Sharp Montgomery arithmetic residue-avoidance sieve**: if $A \subseteq (M, M + N]$ is
$\omega$-sifted up to $Q$ ($Q \ge 1$), then $|A| \le (N + Q^2) / L(Q; \omega)$. -/
theorem arithmeticLargeSieve_residueBound {M : ℤ} {N Q : ℕ} (hQ : 1 ≤ Q) {ω : ℕ → ℕ}
    {A : Finset ℤ} (hA : LargeSieve.IsSiftedUpTo M N Q ω A) :
    (#A : ℝ) ≤ ((N : ℝ) + (Q : ℝ) ^ 2) / LargeSieve.largeSieveDenom Q ω := by
  have hL_pos : 0 < LargeSieve.largeSieveDenom Q ω :=
    lt_of_lt_of_le zero_lt_one
      (LargeSieve.one_le_largeSieveDenom hQ fun p hpQ hp ↦
        ((LargeSieve.isSiftedUpTo_iff.mp hA).2 p hpQ hp).1)
  rcases Nat.eq_zero_or_pos #A with hA0 | hA_pos
  · rw [hA0, Nat.cast_zero]; positivity
  · set cA : ℤ → ℂ := fun n ↦ if n ∈ A then 1 else 0
    have hnorm : ∑ n ∈ Finset.Ioc M (M + N), ‖cA n‖ ^ 2 = (#A : ℝ) := by
      simp_rw [show ∀ n : ℤ, ‖cA n‖ ^ 2 = if n ∈ A then (1 : ℝ) else 0 from fun n ↦ by
        dsimp [cA]; split_ifs <;> simp]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (LargeSieve.isSiftedUpTo_iff.mp hA).1,
        Finset.sum_const, nsmul_one]
    have hlo : ((#A : ℝ) ^ 2) * LargeSieve.largeSieveDenom Q ω ≤
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖CircleMethod.trigPoly cA M N ((a : ℝ) / q)‖ ^ 2 := by
      rw [LargeSieve.largeSieveDenom_def, Finset.mul_sum]
      refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      obtain ⟨hq_I, hq_sq⟩ := Finset.mem_filter.mp hq
      exact LargeSieve.montgomery_local_lower_bound hA (Finset.mem_Icc.mp hq_I).1 hq_sq
        fun p hp ↦ (Nat.le_of_mem_primeFactors hp).trans (Finset.mem_Icc.mp hq_I).2
    have hcomb := hlo.trans (hnorm ▸ fareySpacing_additive_largeSieve_bridge hQ cA M N)
    have hA_R_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA_pos
    exact (le_div_iff₀ hL_pos).mpr (by nlinarith)

/-- **Sharp Montgomery arithmetic residue-avoidance sieve for natural-number sets**: if
$A \subseteq \{1, \dots, N\}$ embeds as an $\omega$-sifted integer set up to $Q$ ($Q \ge 1$),
then $|A| \le (N + Q^2) / L(Q; \omega)$. -/
theorem arithmeticLargeSieve_residueBound_nat {N Q : ℕ} (hQ : 1 ≤ Q) {ω : ℕ → ℕ}
    {A : Finset ℕ} (hA : LargeSieve.IsSiftedUpTo 0 N Q ω (A.map Nat.castEmbedding)) :
    (#A : ℝ) ≤ ((N : ℝ) + (Q : ℝ) ^ 2) / LargeSieve.largeSieveDenom Q ω := by
  simpa only [Finset.card_map] using arithmeticLargeSieve_residueBound hQ hA

/-- **Primitive Legendre character slice bound**: for any odd prime $p$, the single-character
contribution of the complex Legendre character modulo $p$ (certified primitive by
`NumberTheory.ExpSumInterop.isPrimitive_quadraticChar_zmod_prime`) is bounded by the $p$-th
Farey exponential-sum slice. -/
theorem local_multiplicative_quadraticChar_prime_le_farey {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((p : ℝ) / (p - 1)) *
      ‖∑ n ∈ Finset.Ioc M (M + N),
        c n * ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) (n : ZMod p))‖ ^ 2 ≤
      ∑ a ∈ (Finset.Icc 1 p).filter (Nat.Coprime · p),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / p)‖ ^ 2 := by
  have hp_prime : p.Prime := Fact.out
  let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ_prim : χ.IsPrimitive :=
    NumberTheory.ExpSumInterop.isPrimitive_quadraticChar_zmod_prime hp
  have hmem : χ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ p ↦ ψ.IsPrimitive) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ_prim⟩
  have hsingle : ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 ≤
      ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ p ↦ ψ.IsPrimitive),
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * ψ n‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun ψ : DirichletCharacter ℂ p ↦ ‖∑ n ∈ Finset.Ioc M (M + N), c n * ψ n‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem
  have htot : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp_prime, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
  calc ((p : ℝ) / (p - 1)) * ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2
      = ((p : ℝ) / p.totient) * ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 := by rw [htot]
    _ ≤ ((p : ℝ) / p.totient) *
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ p ↦ ψ.IsPrimitive),
            ‖∑ n ∈ Finset.Ioc M (M + N), c n * ψ n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsingle (by positivity)
    _ ≤ ∑ a ∈ (Finset.Icc 1 p).filter (Nat.Coprime · p),
          ‖CircleMethod.trigPoly c M N ((a : ℝ) / p)‖ ^ 2 :=
        local_multiplicative_le_farey_slice hp_prime.one_le c M N

/-- Exact evaluation of the large sieve denominator $L(3; 1) = 1 + 1 + \frac{1}{2} = \frac{5}{2}$
for $Q = 3$ and $\omega \equiv 1$. -/
theorem largeSieveDenom_three_const_one :
    LargeSieve.largeSieveDenom 3 (fun _ ↦ 1) = 5 / 2 := by
  rw [LargeSieve.largeSieveDenom_def]
  have hsq : (Finset.Icc 1 3).filter Squarefree = ({1, 2, 3} : Finset ℕ) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨⟨h1, h3⟩, _⟩; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨by norm_num, by norm_num⟩, squarefree_one⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, Nat.prime_two.squarefree⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, Nat.prime_three.squarefree⟩
  rw [hsq, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Nat.primeFactors_one, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  norm_num

end ArithmeticSieve

end NumberTheory.LargeSieveInterop
