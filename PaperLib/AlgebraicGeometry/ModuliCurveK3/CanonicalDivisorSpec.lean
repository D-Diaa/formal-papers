module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.PetriTensorCert
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.UnramifiedFiberSpec

/-!
# Canonical Divisor and Petri Tensor Specialization Certificates

This file transfers an effective canonical divisor `K_Ω`, a basis of global canonical sections
`ω : Fin g → L(K_Ω)`, and the canonical multiplication tensor `T : Fin g → Fin g → Fin M → Ω`
from a function field `F / Ω` (over an algebraically closed field `Ω`) to a specialized genus-`g`
function field `F_k / k` along a ring specialization `(σ, Φ)` that specializes both affine
holomorphy charts `R = holomorphyRing {P | x ∈ 𝒪_P}` and `Rinf = holomorphyRing {P | x⁻¹ ∈ 𝒪_P}`:

* `AlgebraicGeometry.exists_canonical_divisor_spec_cert`: extracts a finite certificate set
  `S_can ⊆ Ω` and Petri multiplication tensor `T : Fin g → Fin g → Fin M → Ω` encoding the
  canonical multiplication map on `L(K_Ω)`, and proves that under any compatible specialization
  `(σ, Φ)` to a genus-`g` function field `F_k / k`, there exist a canonical divisor `K_k` and a
  `k`-basis `ω_k` of `L(K_k)` whose multiplication relations are governed by `σ ∘ T`.
-/

@[expose] public section

universe u

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField Matrix

namespace AlgebraicGeometry

section CanonicalDivisorSpec

/-- Private helper: from specialized unramified fibers, holomorphic numerators `f_k`, `f'_k`,
the local pole-order certificates `ε_k^(ν - μ) * f_k = (x_k - u_k)^(ν - μ) * q`, linear
independence of `f_k`, and the multiplication tensor `T_k`, constructs a canonical divisor `K_k`
and a `k`-basis `ω_k` of `L(K_k)` whose multiplication relations are governed by `T_k`. -/
private theorem specialize_canonical_divisor_and_tensor {k F_k : Type u} [Field k] [IsAlgClosed k]
    [Field F_k] [Algebra k F_k] (hFk : IsFunctionField k F_k) {g : ℕ}
    (hg_k : genus k F_k = g) (hg1 : 1 ≤ g)
    {x_k : F_k} (hxk_tr : Transcendental k x_k) (hxk0 : x_k ≠ 0)
    {R_k Rinf_k : Subalgebra k F_k}
    (hRk_eq : R_k = holomorphyRing {Q : Place k F_k | x_k ∈ Q.integers})
    (hRinfk_eq : Rinf_k = holomorphyRing {Q : Place k F_k | x_k⁻¹ ∈ Q.integers})
    [Algebra (Polynomial k) R_k]
    (hXRk : ∀ (p : Polynomial k) (r : R_k),
      ((p • r : R_k) : F_k) = Polynomial.aeval x_k p * (r : F_k))
    {m L : ℕ} (u_k : Fin L → k) (huk_inj : Function.Injective u_k)
    (Q_fib : Fin L → Fin m → Place k F_k)
    (hQ_inj : ∀ l : Fin L, Function.Injective (Q_fib l))
    (hQ_ord : ∀ (l : Fin L) (j : Fin m),
      x_k ∈ (Q_fib l j).integers ∧ (Q_fib l j).ord (x_k - algebraMap k F_k (u_k l)) = 1)
    (hQ_exh : ∀ (l : Fin L) (Q : Place k F_k), x_k ∈ Q.integers →
      0 < Q.ord (x_k - algebraMap k F_k (u_k l)) → ∃ j : Fin m, Q = Q_fib l j)
    (ε_k : Fin L → Fin m → R_k)
    (hε_unit : ∀ (l : Fin L) (j : Fin m),
      (ε_k l j : F_k) ≠ 0 ∧ (Q_fib l j).ord (ε_k l j : F_k) = 0)
    (μ : Fin L → Fin m → ℕ) (ν : Fin L → ℕ)
    (hν_def : ∀ l : Fin L, ν l = ∑ j : Fin m, μ l j)
    (hsum_ν : ∑ l : Fin L, ν l = 2 * g - 2)
    (f_k : Fin g → R_k) (f'_k : Fin g → Rinf_k)
    (hf'_eq : ∀ a : Fin g, (f'_k a : F_k) = x_k⁻¹ ^ (2 * g - 2) * (f_k a : F_k))
    (hpole : ∀ (l : Fin L) (j : Fin m) (a : Fin g),
      ∃ q : R_k, ε_k l j ^ (ν l - μ l j) * f_k a =
        algebraMap (Polynomial k) R_k (Polynomial.X - Polynomial.C (u_k l)) ^ (ν l - μ l j) * q)
    (hf_li : LinearIndependent k (fun a : Fin g ↦ (f_k a : F_k)))
    {M : ℕ} (T_k : Fin g → Fin g → Fin M → k)
    (hT_iff : ∀ c : Fin g → Fin g → k,
      (∑ a : Fin g, ∑ b : Fin g,
        algebraMap k F_k (c a b) * ((f_k a : F_k) * (f_k b : F_k)) = 0) ↔
      ∀ idx : Fin M, ∑ a : Fin g, ∑ b : Fin g, c a b * T_k a b idx = 0) :
    ∃ (K_k : Divisor k F_k) (_ : K_k.IsRiemannRochDivisor g)
      (ω_k : Module.Basis (Fin g) k ↥(riemannRochSpace K_k)),
      ∀ c : Fin g → Fin g → k,
        (∑ a : Fin g, ∑ b : Fin g,
          algebraMap k F_k (c a b) * ((ω_k a : F_k) * (ω_k b : F_k)) = 0) ↔
        ∀ idx : Fin M, ∑ a : Fin g, ∑ b : Fin g, c a b * T_k a b idx = 0 := by
  classical
  have hex_k : IsIntegrallyClosedIn k F_k := isIntegrallyClosedIn_of_isAlgClosed
  have hxuk_ne : ∀ l : Fin L, x_k - algebraMap k F_k (u_k l) ≠ 0 := fun l h0 ↦
    hxk_tr ⟨Polynomial.X - Polynomial.C (u_k l), Polynomial.X_sub_C_ne_zero (u_k l), by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact h0⟩
  have hQ_ord_ne : ∀ (l₁ l₂ : Fin L) (j : Fin m), l₁ ≠ l₂ →
      (Q_fib l₁ j).ord (x_k - algebraMap k F_k (u_k l₂)) = 0 := by
    intro l₁ l₂ j hne
    have hdiff_ne : u_k l₁ - u_k l₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (huk_inj h)
    have halg_ne : algebraMap k F_k (u_k l₁ - u_k l₂) ≠ 0 :=
      (map_ne_zero_iff (algebraMap k F_k) (algebraMap k F_k).injective).mpr hdiff_ne
    have hsplit : x_k - algebraMap k F_k (u_k l₂) =
        (x_k - algebraMap k F_k (u_k l₁)) + algebraMap k F_k (u_k l₁ - u_k l₂) := by
      rw [map_sub]; ring
    have h1 : (Q_fib l₁ j).ord (x_k - algebraMap k F_k (u_k l₁)) = 1 := (hQ_ord l₁ j).2
    have h2 : (Q_fib l₁ j).ord (algebraMap k F_k (u_k l₁ - u_k l₂)) = 0 :=
      (Q_fib l₁ j).ord_algebraMap (u_k l₁ - u_k l₂)
    have hord_ne : (Q_fib l₁ j).ord (x_k - algebraMap k F_k (u_k l₁)) ≠
        (Q_fib l₁ j).ord (algebraMap k F_k (u_k l₁ - u_k l₂)) := by omega
    rw [hsplit, (Q_fib l₁ j).ord_add_eq_min_of_ord_ne (hxuk_ne l₁) halg_ne hord_ne, h1, h2]
    rfl
  have hQ_pair_inj : ∀ {l₁ l₂ : Fin L} {j₁ j₂ : Fin m},
      Q_fib l₁ j₁ = Q_fib l₂ j₂ → l₁ = l₂ ∧ j₁ = j₂ := by
    intro l₁ l₂ j₁ j₂ hQ
    have hl : l₁ = l₂ := by
      by_contra hne
      have h0 := hQ_ord_ne l₁ l₂ j₁ hne
      have h1 : (Q_fib l₁ j₁).ord (x_k - algebraMap k F_k (u_k l₂)) = 1 := by
        rw [hQ]; exact (hQ_ord l₂ j₂).2
      omega
    subst hl
    exact ⟨rfl, hQ_inj l₁ hQ⟩
  let K_k : Divisor k F_k :=
    ∑ l : Fin L, ∑ j : Fin m, (μ l j : ℤ) • WeilDivisor.ofPoint (Q_fib l j)
  have hcoeff_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Divisor k F_k) (Q : Place k F_k),
      (∑ i ∈ s, f i).coeff Q = ∑ i ∈ s, (f i).coeff Q := fun s f Q ↦ by
    induction s using Finset.induction_on with
    | empty => simp [WeilDivisor.coeff_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, WeilDivisor.coeff_add, ih]
  have hKk_coeff_fib : ∀ (l : Fin L) (j : Fin m), K_k.coeff (Q_fib l j) = (μ l j : ℤ) := by
    intro l j
    dsimp only [K_k]
    rw [hcoeff_sum, Finset.sum_eq_single l]
    · rw [hcoeff_sum, Finset.sum_eq_single j]
      · simp [WeilDivisor.coeff_ofPoint_self]
      · intro j' _ hj'
        have hne : Q_fib l j ≠ Q_fib l j' := fun h ↦ hj' (hQ_pair_inj h).2.symm
        simp [WeilDivisor.coeff_ofPoint_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro l' _ hl'
      rw [hcoeff_sum]
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have hne : Q_fib l j ≠ Q_fib l' j' := fun h ↦ hl' (hQ_pair_inj h).1.symm
      simp [WeilDivisor.coeff_ofPoint_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ l) h
  have hKk_coeff_other : ∀ Q : Place k F_k, (∀ l j, Q ≠ Q_fib l j) → K_k.coeff Q = 0 := by
    intro Q hQ
    dsimp only [K_k]
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [WeilDivisor.coeff_ofPoint_of_ne (hQ l j)]
  have hKk_deg : K_k.degree = 2 * (g : ℤ) - 2 := by
    dsimp only [K_k]
    rw [map_sum]
    have h1 : ∀ l : Fin L,
        Divisor.degree (∑ j : Fin m, (μ l j : ℤ) • WeilDivisor.ofPoint (Q_fib l j)) =
          (ν l : ℤ) := by
      intro l
      rw [map_sum, hν_def l, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, Divisor.degree_ofPoint,
        (Q_fib l j).degree_eq_one_of_isAlgClosed_of_isFunctionField hFk]
      simp
    simp_rw [h1, ← Nat.cast_sum, hsum_ν]
    omega
  let H_val : F_k := ∏ l : Fin L, (x_k - algebraMap k F_k (u_k l)) ^ ν l
  have hH_ne : H_val ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ pow_ne_zero _ (hxuk_ne l)
  have hord_prod : ∀ (Q : Place k F_k) (S : Finset (Fin L)),
      Q.ord (∏ l ∈ S, (x_k - algebraMap k F_k (u_k l)) ^ ν l) =
        ∑ l ∈ S, (ν l : ℤ) * Q.ord (x_k - algebraMap k F_k (u_k l)) := by
    intro Q S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert l S hl ih =>
      rw [Finset.prod_insert hl, Finset.sum_insert hl]
      have hp1 : (x_k - algebraMap k F_k (u_k l)) ^ ν l ≠ 0 := pow_ne_zero _ (hxuk_ne l)
      have hp2 : ∏ l' ∈ S, (x_k - algebraMap k F_k (u_k l')) ^ ν l' ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l' _ ↦ pow_ne_zero _ (hxuk_ne l')
      rw [Q.ord_mul hp1 hp2, Q.ord_pow, ih]
  have hH_ord_fib : ∀ (l : Fin L) (j : Fin m), (Q_fib l j).ord H_val = (ν l : ℤ) := by
    intro l j
    dsimp only [H_val]
    rw [hord_prod (Q_fib l j) Finset.univ, Finset.sum_eq_single l]
    · rw [(hQ_ord l j).2, mul_one]
    · intro l' _ hl'
      rw [hQ_ord_ne l l' j hl'.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  let ω_val : Fin g → F_k := fun a ↦ (f_k a : F_k) / H_val
  have hω_mem : ∀ a : Fin g, ω_val a ∈ riemannRochSpace K_k := by
    intro a
    by_cases hfa0 : (f_k a : F_k) = 0
    · change (f_k a : F_k) / H_val ∈ riemannRochSpace K_k
      rw [hfa0, zero_div]; exact (riemannRochSpace K_k).zero_mem
    · have hω_ne : ω_val a ≠ 0 := div_ne_zero hfa0 hH_ne
      rw [mem_riemannRochSpace_iff_neg_le_ord hω_ne]
      intro Q
      by_cases hxQ : x_k ∈ Q.integers
      · by_cases hQfib : ∃ l j, Q = Q_fib l j
        · obtain ⟨l, j, rfl⟩ := hQfib
          rw [hKk_coeff_fib l j]
          obtain ⟨q, hq⟩ := hpole l j a
          have hq_val : ((ε_k l j : F_k) ^ (ν l - μ l j)) * (f_k a : F_k) =
              ((x_k - algebraMap k F_k (u_k l)) ^ (ν l - μ l j)) * (q : F_k) := by
            have h1 := congrArg R_k.val hq
            rw [map_mul, map_pow, map_mul, map_pow] at h1
            have hxuk_R : ((algebraMap (Polynomial k) R_k (Polynomial.X - Polynomial.C (u_k l)) :
                R_k) : F_k) = x_k - algebraMap k F_k (u_k l) := by
              have h2 := hXRk (Polynomial.X - Polynomial.C (u_k l)) 1
              rw [Algebra.smul_def, mul_one, Subalgebra.coe_one, mul_one] at h2
              rw [h2, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
            change ((ε_k l j : F_k) ^ (ν l - μ l j)) * (f_k a : F_k) =
              (((algebraMap (Polynomial k) R_k (Polynomial.X - Polynomial.C (u_k l)) :
                R_k) : F_k) ^ (ν l - μ l j)) * (q : F_k) at h1
            rw [hxuk_R] at h1; exact h1
          have hεp_ne : (ε_k l j : F_k) ^ (ν l - μ l j) ≠ 0 := pow_ne_zero _ (hε_unit l j).1
          have hxup_ne : (x_k - algebraMap k F_k (u_k l)) ^ (ν l - μ l j) ≠ 0 :=
            pow_ne_zero _ (hxuk_ne l)
          have hq_ne : (q : F_k) ≠ 0 := fun hq0 ↦
            mul_ne_zero hεp_ne hfa0 (by rw [hq_val, hq0, mul_zero])
          have hord_eq := congrArg (Q_fib l j).ord hq_val
          rw [(Q_fib l j).ord_mul hεp_ne hfa0, (Q_fib l j).ord_mul hxup_ne hq_ne,
            (Q_fib l j).ord_pow, (Q_fib l j).ord_pow, (hε_unit l j).2, (hQ_ord l j).2] at hord_eq
          have hq_nonneg : 0 ≤ (Q_fib l j).ord (q : F_k) := by
            let v : F_k := q.1; have hq2 : v ∈ R_k := q.2
            rw [hRk_eq, mem_holomorphyRing_iff] at hq2
            exact (Q_fib l j).mem_integers_iff_ord_nonneg.mp (hq2 (Q_fib l j) hxQ)
          have hμ_le : μ l j ≤ ν l := by
            rw [hν_def l]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          change -(μ l j : ℤ) ≤ (Q_fib l j).ord ((f_k a : F_k) / H_val)
          rw [(Q_fib l j).ord_div hfa0 hH_ne, hH_ord_fib l j]
          omega
        · push Not at hQfib
          rw [hKk_coeff_other Q hQfib, neg_zero]
          have hf_nonneg : 0 ≤ Q.ord (f_k a : F_k) := by
            let v : F_k := (f_k a).1; have hf2 : v ∈ R_k := (f_k a).2
            rw [hRk_eq, mem_holomorphyRing_iff] at hf2
            exact Q.mem_integers_iff_ord_nonneg.mp (hf2 Q hxQ)
          have hH_ord0 : Q.ord H_val = 0 := by
            dsimp only [H_val]
            rw [hord_prod Q Finset.univ]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            have hxul_nonneg : 0 ≤ Q.ord (x_k - algebraMap k F_k (u_k l)) :=
              Q.mem_integers_iff_ord_nonneg.mp
                (Q.integers.sub_mem hxQ (Q.algebraMap_mem_integers _))
            have hnotpos : ¬ 0 < Q.ord (x_k - algebraMap k F_k (u_k l)) := fun hpos ↦ by
              obtain ⟨j, hj⟩ := hQ_exh l Q hxQ hpos
              exact hQfib l j hj
            have h0 : Q.ord (x_k - algebraMap k F_k (u_k l)) = 0 := by omega
            rw [h0, mul_zero]
          change 0 ≤ Q.ord ((f_k a : F_k) / H_val)
          rw [Q.ord_div hfa0 hH_ne, hH_ord0, sub_zero]
          exact hf_nonneg
      · have hQ_not_fib : ∀ l j, Q ≠ Q_fib l j := fun l j hQ ↦
          hxQ (hQ ▸ (hQ_ord l j).1)
        rw [hKk_coeff_other Q hQ_not_fib, neg_zero]
        have hxinv_Q : x_k⁻¹ ∈ Q.integers := by
          have hneg : Q.ord x_k < 0 := not_le.mp (fun h ↦ hxQ (Q.mem_integers_iff_ord_nonneg.mpr h))
          exact Q.mem_integers_iff_ord_nonneg.mpr (by rw [Q.ord_inv]; omega)
        have hf'_nonneg : 0 ≤ Q.ord (f'_k a : F_k) := by
          let v : F_k := (f'_k a).1; have hf'2 : v ∈ Rinf_k := (f'_k a).2
          rw [hRinfk_eq, mem_holomorphyRing_iff] at hf'2
          exact Q.mem_integers_iff_ord_nonneg.mp (hf'2 Q hxinv_Q)
        have hscaled_ord0 : Q.ord (x_k⁻¹ ^ (2 * g - 2) * H_val) = 0 := by
          rw [← hsum_ν]; exact ord_inf_scaled_prod_eq_zero hxk0 hxQ u_k ν
        have hscaled_ne : x_k⁻¹ ^ (2 * g - 2) * H_val ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (inv_ne_zero hxk0)) hH_ne
        have hω_rew : ω_val a = (f'_k a : F_k) / (x_k⁻¹ ^ (2 * g - 2) * H_val) := by
          dsimp only [ω_val]
          rw [hf'_eq a]
          have hxinv_pow_ne : x_k⁻¹ ^ (2 * g - 2) ≠ 0 := pow_ne_zero _ (inv_ne_zero hxk0)
          field_simp [hH_ne, hxinv_pow_ne]
        have hf'_ne : (f'_k a : F_k) ≠ 0 := by
          rw [hf'_eq a]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hxk0)) hfa0
        rw [hω_rew, Q.ord_div hf'_ne hscaled_ne, hscaled_ord0, sub_zero]
        exact hf'_nonneg
  let ω_vec : Fin g → ↥(riemannRochSpace K_k) := fun a ↦ ⟨ω_val a, hω_mem a⟩
  have hω_li : LinearIndependent k ω_vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum0 : ∑ a : Fin g, c a • (f_k a : F_k) = 0 := by
      have hval := congrArg (riemannRochSpace K_k).subtype hc
      rw [map_sum, map_zero] at hval
      have hmul := congrArg (· * H_val) hval
      rw [zero_mul, Finset.sum_mul] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, Algebra.smul_def, Algebra.smul_def]
      change algebraMap k F_k (c a) * (f_k a : F_k) =
        algebraMap k F_k (c a) * ((f_k a : F_k) / H_val) * H_val
      rw [mul_assoc, div_mul_cancel₀ _ hH_ne]
    exact Fintype.linearIndependent_iff.mp hf_li c hsum0
  have _ : FiniteDimensional k ↥(riemannRochSpace K_k) :=
    finiteDimensional_riemannRochSpace hFk K_k
  have _ : Nonempty (Fin g) := ⟨⟨0, by omega⟩⟩
  have hg_le_dim : g ≤ Divisor.dim K_k := by
    rw [Divisor.dim_def]
    simpa [Fintype.card_fin] using hω_li.fintype_card_le_finrank
  obtain ⟨hKk_RR, hKk_dim⟩ :=
    isRiemannRochDivisor_of_le_deg_of_ge_dim hFk hex_k hg_k hg1 (le_of_eq hKk_deg) hg_le_dim
  let ω_k : Module.Basis (Fin g) k ↥(riemannRochSpace K_k) :=
    basisOfLinearIndependentOfCardEqFinrank hω_li (by
      rw [Fintype.card_fin, ← Divisor.dim_def, hKk_dim])
  refine ⟨K_k, hKk_RR, ω_k, ?_⟩
  intro c
  have hrew : (∑ a : Fin g, ∑ b : Fin g,
        algebraMap k F_k (c a b) * ((ω_k a : F_k) * (ω_k b : F_k))) =
      (∑ a : Fin g, ∑ b : Fin g,
        algebraMap k F_k (c a b) * ((f_k a : F_k) * (f_k b : F_k))) / H_val ^ 2 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [ω_k, coe_basisOfLinearIndependentOfCardEqFinrank, ω_vec, ← div_eq_mul_inv]
    ring
  rw [hrew, div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hnum | hden
    · exact (hT_iff c).mp hnum
    · exact absurd hden (pow_ne_zero 2 hH_ne)
  · intro h
    exact Or.inl ((hT_iff c).mpr h)

/-- Private helper: transfer linear independence of sections `f_k` and the quadratic tensor
equivalence `hT_iff_k` across a specialization using basis lifts. -/
private theorem spec_sections_li_and_tensor_iff {Ω F k F_k : Type u}
    [Field Ω] [Field F] [Algebra Ω F] [Field k] [Field F_k] [Algebra k F_k]
    {A : Subring Ω} (σ : A →+* k)
    {R : Subalgebra Ω F} [Algebra (Polynomial Ω) R]
    {R_k : Subalgebra k F_k} [Algebra (Polynomial k) R_k]
    {x_k : F_k}
    (hXRk : ∀ (p : Polynomial k) (r : R_k),
      ((p • r : R_k) : F_k) = Polynomial.aeval x_k p * (r : F_k))
    {m g D_f D_prod : ℕ}
    (e : Module.Basis (Fin m) (Polynomial Ω) R)
    (e_k : Module.Basis (Fin m) (Polynomial k) R_k)
    (f_Ω : Fin g → R) (f_k : Fin g → R_k)
    (cols : Fin g → Fin m × Fin D_f)
    (det_f : Ω) (hdet_f_eq : det_f = (Matrix.of fun a b : Fin g ↦
      (e.repr (f_Ω a) (cols b).1).coeff (cols b).2.1).det)
    (hdet_f_ne : det_f ≠ 0) (hdet_f_A : det_f ∈ A) (hdet_finv_A : det_f⁻¹ ∈ A)
    (hf_lift : ∀ a i, ∃ pA : Polynomial A,
      pA.map A.subtype = e.repr (f_Ω a) i ∧ pA.map σ = e_k.repr (f_k a) i)
    (hD_prod_bound : ∀ (a b : Fin g) (i : Fin m), (e.repr (f_Ω a * f_Ω b) i).natDegree < D_prod)
    (hprod_lift : ∀ a b i, ∃ pA : Polynomial A,
      pA.map A.subtype = e.repr (f_Ω a * f_Ω b) i ∧ pA.map σ = e_k.repr (f_k a * f_k b) i)
    (T : Fin g → Fin g → Fin (m * D_prod) → Ω)
    (hT_def : ∀ a b idx, T a b idx =
      (e.repr (f_Ω a * f_Ω b) (finProdFinEquiv.symm idx).1).coeff (finProdFinEquiv.symm idx).2.1)
    (hT_A : ∀ a b idx, T a b idx ∈ A) :
    LinearIndependent k (fun a : Fin g ↦ (f_k a : F_k)) ∧
    ∀ c : Fin g → Fin g → k,
      (∑ a : Fin g, ∑ b : Fin g,
        algebraMap k F_k (c a b) * ((f_k a : F_k) * (f_k b : F_k)) = 0) ↔
      ∀ idx : Fin (m * D_prod),
        ∑ a : Fin g, ∑ b : Fin g, c a b * σ ⟨T a b idx, hT_A a b idx⟩ = 0 := by
  classical
  have hunit_σ : ∀ (z : Ω) (hz : z ∈ A), z ≠ 0 → z⁻¹ ∈ A → σ ⟨z, hz⟩ ≠ 0 := fun z hz hne hinv ↦ by
    have h1 : σ (⟨z, hz⟩ * ⟨z⁻¹, hinv⟩) = 1 := by
      have : (⟨z, hz⟩ : A) * ⟨z⁻¹, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hne)
      rw [this, map_one]
    rw [map_mul] at h1
    exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  have hcoeff_sum_k : ∀ {ι : Type} (s : Finset ι) (f : ι → Polynomial k) (d_deg : ℕ),
      (∑ a ∈ s, f a).coeff d_deg = ∑ a ∈ s, (f a).coeff d_deg :=
    fun s f d_deg ↦ map_sum (Polynomial.lcoeff k d_deg) f s
  let eMD : Fin (m * D_prod) ≃ Fin m × Fin D_prod := finProdFinEquiv.symm
  let T_k : Fin g → Fin g → Fin (m * D_prod) → k := fun a b idx ↦ σ ⟨T a b idx, hT_A a b idx⟩
  constructor
  · choose pAf hpAf_Ω hpAf_k using hf_lift
    let MfA : Matrix (Fin g) (Fin g) A :=
      Matrix.of fun a b ↦ (pAf a (cols b).1).coeff (cols b).2.1
    let Mfk : Matrix (Fin g) (Fin g) k :=
      Matrix.of fun a b ↦ (e_k.repr (f_k a) (cols b).1).coeff (cols b).2.1
    have hMf_Ω : A.subtype.mapMatrix MfA =
        Matrix.of fun a b ↦ (e.repr (f_Ω a) (cols b).1).coeff (cols b).2.1 := by
      ext a b
      simp only [MfA, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        ← Polynomial.coeff_map, hpAf_Ω]
    have hMf_k : σ.mapMatrix MfA = Mfk := by
      ext a b
      simp only [MfA, Mfk, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        ← Polynomial.coeff_map, hpAf_k]
    have hdet_Mfk_ne : Mfk.det ≠ 0 := by
      rw [← hMf_k, ← RingHom.map_det]
      have hdet_MfA : (MfA.det : Ω) = det_f := by
        change A.subtype MfA.det = det_f
        rw [RingHom.map_det, hMf_Ω, hdet_f_eq]
      have hEq : MfA.det = ⟨det_f, hdet_f_A⟩ := Subtype.ext hdet_MfA
      rw [hEq]
      exact hunit_σ det_f hdet_f_A hdet_f_ne hdet_finv_A
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_Rk : ∑ a : Fin g, (Polynomial.C (c a)) • f_k a = 0 := by
      apply Subtype.ext
      change R_k.val _ = 0
      rw [map_sum, ← hc]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change (((Polynomial.C (c a)) • f_k a : R_k) : F_k) = c a • (f_k a : F_k)
      rw [hXRk, Polynomial.aeval_C, Algebra.smul_def]
    have hmulVec : Mfkᵀ.mulVec c = 0 := by
      ext b
      have h0 := congrArg (fun r : R_k ↦ (e_k.repr r (cols b).1).coeff (cols b).2.1) hsum_Rk
      rw [map_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at h0
      change ∑ a : Fin g, Mfk a b * c a = 0
      rw [← h0]
      change _ = ((Finsupp.applyAddHom (cols b).1) (e_k.repr _)).coeff (cols b).2.1
      rw [map_sum, map_sum, hcoeff_sum_k]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [LinearEquiv.map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
        Polynomial.coeff_C_mul, mul_comm]; rfl
    have hdet_tr : Mfkᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet_Mfk_ne
    have h0 := congrArg (Mfkᵀ⁻¹.mulVec) hmulVec
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_tr),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    exact congrFun h0
  · choose pAp hpAp_Ω hpAp_k using hprod_lift
    have hcoeff_prod : ∀ (a b : Fin g) (i : Fin m) (d_deg : ℕ),
        (e_k.repr (f_k a * f_k b) i).coeff d_deg =
          if hd : d_deg < D_prod then T_k a b (eMD.symm (i, ⟨d_deg, hd⟩)) else 0 := by
      intro a b i d_deg
      rw [← hpAp_k a b i, Polynomial.coeff_map]
      by_cases hd : d_deg < D_prod
      · simp only [hd, dite_true]
        dsimp only [T_k]
        congr 1; apply Subtype.ext
        change A.subtype ((pAp a b i).coeff d_deg) = T a b (eMD.symm (i, ⟨d_deg, hd⟩))
        rw [← Polynomial.coeff_map, hpAp_Ω a b i, hT_def]
        simp [eMD]
      · simp only [hd, dite_false]
        have h0 : (pAp a b i).coeff d_deg = 0 := by
          apply Subtype.ext
          change A.subtype ((pAp a b i).coeff d_deg) = 0
          rw [← Polynomial.coeff_map, hpAp_Ω a b i]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le (hD_prod_bound a b i) (not_lt.mp hd))
        rw [h0, map_zero]
    intro c
    have hsum_iff : (∑ a : Fin g, ∑ b : Fin g,
          algebraMap k F_k (c a b) * ((f_k a : F_k) * (f_k b : F_k)) = 0) ↔
        ∑ a : Fin g, ∑ b : Fin g, (Polynomial.C (c a b)) • (f_k a * f_k b) = 0 := by
      have hval : ((∑ a : Fin g, ∑ b : Fin g,
            (Polynomial.C (c a b)) • (f_k a * f_k b) : R_k) : F_k) =
          ∑ a : Fin g, ∑ b : Fin g,
            algebraMap k F_k (c a b) * ((f_k a : F_k) * (f_k b : F_k)) := by
        change R_k.val _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        change (((Polynomial.C (c a b)) • (f_k a * f_k b) : R_k) : F_k) = _
        rw [hXRk, Polynomial.aeval_C, Subalgebra.coe_mul]
      exact ⟨fun h0 ↦ Subtype.ext (by rw [hval, h0]; rfl), fun h0 ↦ by rw [← hval, h0]; rfl⟩
    rw [hsum_iff]
    constructor
    · intro h0 idx
      have hrepr0 := congrArg (fun r : R_k ↦ (e_k.repr r (eMD idx).1).coeff (eMD idx).2.1) h0
      rw [map_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hrepr0
      rw [← hrepr0]
      change _ = ((Finsupp.applyAddHom (eMD idx).1) (e_k.repr _)).coeff (eMD idx).2.1
      rw [map_sum, map_sum, hcoeff_sum_k]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum, map_sum, hcoeff_sum_k]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [LinearEquiv.map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
        Polynomial.coeff_C_mul, hcoeff_prod a b (eMD idx).1 (eMD idx).2.1]
      have hlt : (eMD idx).2.1 < D_prod := (eMD idx).2.2
      simp only [hlt, dite_true]
      have hsym : eMD.symm ((eMD idx).1, ⟨(eMD idx).2.1, hlt⟩) = idx := by
        have hpair : ((eMD idx).1, (⟨(eMD idx).2.1, hlt⟩ : Fin D_prod)) = eMD idx := rfl
        rw [hpair, Equiv.symm_apply_apply]
      rw [hsym]
    · intro hidx
      apply e_k.repr.injective
      ext i d_deg
      rw [map_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
      change ((Finsupp.applyAddHom i) (e_k.repr _)).coeff d_deg = 0
      rw [map_sum, map_sum, hcoeff_sum_k]
      have hsum_eq : ∑ a : Fin g,
            ((Finsupp.applyAddHom i)
              (e_k.repr (∑ b : Fin g, (Polynomial.C (c a b)) • (f_k a * f_k b)))).coeff d_deg =
          ∑ a : Fin g, ∑ b : Fin g, c a b * (e_k.repr (f_k a * f_k b) i).coeff d_deg := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum, map_sum, hcoeff_sum_k]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [LinearEquiv.map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
          Polynomial.coeff_C_mul]
      rw [hsum_eq]
      by_cases hd : d_deg < D_prod
      · simp_rw [hcoeff_prod _ _ i d_deg, hd, dite_true]
        exact hidx (eMD.symm (i, ⟨d_deg, hd⟩))
      · simp_rw [hcoeff_prod _ _ i d_deg, hd, dite_false, mul_zero, Finset.sum_const_zero]

/-- Private helper: from `H_Ω`-cleared canonical sections `f_Ω : Fin g → R`, extract invertible
submatrix columns `cols`, determinant `det_f ≠ 0`, degree bound `D_prod`, and quadratic tensor
`T : Fin g → Fin g → Fin (m * D_prod) → Ω` characterizing linear relations among `ω_Ω a * ω_Ω b`. -/
private theorem omega_sections_li_and_tensor_iff {Ω F : Type u} [Field Ω] [Field F] [Algebra Ω F]
    {R : Subalgebra Ω F} [Algebra (Polynomial Ω) R]
    {x : F}
    (hXR : ∀ (p : Polynomial Ω) (r : R), ((p • r : R) : F) = Polynomial.aeval x p * (r : F))
    {m g : ℕ} (e : Module.Basis (Fin m) (Polynomial Ω) R)
    {K_Ω : Divisor Ω F} (ω_Ω : Module.Basis (Fin g) Ω ↥(riemannRochSpace K_Ω))
    (H_Ω : F) (hH_Ω_ne : H_Ω ≠ 0)
    (f_Ω : Fin g → R) (hf_val : ∀ a : Fin g, (f_Ω a : F) = H_Ω * (ω_Ω a : F)) :
    ∃ (D_f : ℕ) (cols : Fin g → Fin m × Fin D_f) (det_f : Ω) (D_prod : ℕ)
      (T : Fin g → Fin g → Fin (m * D_prod) → Ω),
      det_f = (Matrix.of fun a b : Fin g ↦ (e.repr (f_Ω a) (cols b).1).coeff (cols b).2.1).det ∧
      det_f ≠ 0 ∧
      (∀ (a b : Fin g) (i : Fin m), (e.repr (f_Ω a * f_Ω b) i).natDegree < D_prod) ∧
      (∀ a b idx, T a b idx =
        (e.repr (f_Ω a * f_Ω b) (finProdFinEquiv.symm idx).1).coeff
          (finProdFinEquiv.symm idx).2.1) ∧
      ∀ c : Fin g → Fin g → Ω,
        (∑ a : Fin g, ∑ b : Fin g,
          algebraMap Ω F (c a b) * ((ω_Ω a : F) * (ω_Ω b : F)) = 0) ↔
        ∀ idx : Fin (m * D_prod), ∑ a : Fin g, ∑ b : Fin g, c a b * T a b idx = 0 := by
  classical
  have hcoeff_sum_Ω : ∀ {ι : Type} (s : Finset ι) (f : ι → Polynomial Ω) (d_deg : ℕ),
      (∑ a ∈ s, f a).coeff d_deg = ∑ a ∈ s, (f a).coeff d_deg :=
    fun s f d_deg ↦ map_sum (Polynomial.lcoeff Ω d_deg) f s
  let deg_f : Fin g × Fin m → ℕ := fun p ↦ (e.repr (f_Ω p.1) p.2).natDegree
  let D_f : ℕ := 1 + Finset.univ.sup deg_f
  let eMDf : Fin (m * D_f) ≃ Fin m × Fin D_f := finProdFinEquiv.symm
  let V_f : Fin g → Fin (m * D_f) → Ω :=
    fun a idx ↦ (e.repr (f_Ω a) (eMDf idx).1).coeff (eMDf idx).2.1
  have hVf_li : LinearIndependent Ω V_f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_R : ∑ a : Fin g, (Polynomial.C (c a)) • f_Ω a = 0 := by
      apply e.repr.injective
      ext i d_deg
      rw [map_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
      change ((Finsupp.applyAddHom i) (e.repr _)).coeff d_deg = 0
      rw [map_sum, map_sum, hcoeff_sum_Ω]
      have hterm : ∀ a : Fin g,
          ((Finsupp.applyAddHom i) (e.repr ((Polynomial.C (c a)) • f_Ω a))).coeff d_deg =
            c a * (e.repr (f_Ω a) i).coeff d_deg := fun a ↦ by
        rw [LinearEquiv.map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
          Polynomial.coeff_C_mul]
      simp_rw [hterm]
      by_cases hd : d_deg < D_f
      · have hidx := congrFun hc (eMDf.symm (i, ⟨d_deg, hd⟩))
        have hpair : eMDf (eMDf.symm (i, ⟨d_deg, hd⟩)) = (i, ⟨d_deg, hd⟩) :=
          eMDf.apply_symm_apply (i, ⟨d_deg, hd⟩)
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, V_f, hpair]
          using hidx
      · refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hle : deg_f (a, i) ≤ Finset.univ.sup deg_f := Finset.le_sup (Finset.mem_univ (a, i))
        have hlt : (e.repr (f_Ω a) i).natDegree < d_deg := by
          dsimp only [deg_f, D_f] at hle hd; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    have hsum_ω : ∑ a : Fin g, c a • ω_Ω a = 0 := by
      apply Subtype.ext
      change ((∑ a : Fin g, c a • ω_Ω a : riemannRochSpace K_Ω) : F) = 0
      have hval := congrArg R.val hsum_R
      rw [map_sum, map_zero] at hval
      have hmul : H_Ω * ((∑ a : Fin g, c a • ω_Ω a : riemannRochSpace K_Ω) : F) = 0 := by
        rw [← hval]
        change H_Ω * ((riemannRochSpace K_Ω).subtype _) = _
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, Algebra.smul_def]
        change H_Ω * (algebraMap Ω F (c a) * (ω_Ω a : F)) =
          (((Polynomial.C (c a)) • f_Ω a : R) : F)
        rw [hXR, Polynomial.aeval_C, hf_val a]
        ring
      exact (mul_eq_zero.mp hmul).resolve_left hH_Ω_ne
    exact Fintype.linearIndependent_iff.mp ω_Ω.linearIndependent c hsum_ω
  obtain ⟨cols_idx, hdet_f_ne⟩ := exists_cols_det_ne_zero_of_linearIndependent V_f hVf_li
  let cols : Fin g → Fin m × Fin D_f := fun b ↦ eMDf (cols_idx b)
  let det_f : Ω := (Matrix.of fun a b : Fin g ↦ V_f a (cols_idx b)).det
  let deg_prod : (Fin g × Fin g) × Fin m → ℕ :=
    fun p ↦ (e.repr (f_Ω p.1.1 * f_Ω p.1.2) p.2).natDegree
  let D_prod : ℕ := 1 + Finset.univ.sup deg_prod
  let eMD : Fin (m * D_prod) ≃ Fin m × Fin D_prod := finProdFinEquiv.symm
  let T : Fin g → Fin g → Fin (m * D_prod) → Ω := fun a b idx ↦
    (e.repr (f_Ω a * f_Ω b) (eMD idx).1).coeff (eMD idx).2.1
  have hD_prod_bound : ∀ (a b : Fin g) (i : Fin m), (e.repr (f_Ω a * f_Ω b) i).natDegree < D_prod :=
    fun a b i ↦ by
      have hle : deg_prod ((a, b), i) ≤ Finset.univ.sup deg_prod :=
        Finset.le_sup (Finset.mem_univ ((a, b), i))
      dsimp only [deg_prod, D_prod] at hle ⊢; omega
  refine ⟨D_f, cols, det_f, D_prod, T, rfl, hdet_f_ne, hD_prod_bound, fun _ _ _ ↦ rfl, ?_⟩
  intro c
  have hmul_H : (∑ a : Fin g, ∑ b : Fin g,
        algebraMap Ω F (c a b) * ((ω_Ω a : F) * (ω_Ω b : F)) = 0) ↔
      ∑ a : Fin g, ∑ b : Fin g, (Polynomial.C (c a b)) • (f_Ω a * f_Ω b) = 0 := by
    have heq : (∑ a : Fin g, ∑ b : Fin g,
          algebraMap Ω F (c a b) * ((ω_Ω a : F) * (ω_Ω b : F))) * H_Ω ^ 2 =
        ((∑ a : Fin g, ∑ b : Fin g, (Polynomial.C (c a b)) • (f_Ω a * f_Ω b) : R) : F) := by
      change _ = R.val _
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change algebraMap Ω F (c a b) * ((ω_Ω a : F) * (ω_Ω b : F)) * H_Ω ^ 2 =
        (((Polynomial.C (c a b)) • (f_Ω a * f_Ω b) : R) : F)
      rw [hXR, Polynomial.aeval_C, Subalgebra.coe_mul, hf_val a, hf_val b]
      ring
    constructor
    · intro h0
      apply Subtype.ext
      rw [← heq, h0, zero_mul]; rfl
    · intro h0
      have h1 : (∑ a : Fin g, ∑ b : Fin g,
          algebraMap Ω F (c a b) * ((ω_Ω a : F) * (ω_Ω b : F))) * H_Ω ^ 2 = 0 := by
        rw [heq, h0]; rfl
      exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hH_Ω_ne)
  rw [hmul_H]
  constructor
  · intro h0 idx
    have hrepr0 := congrArg (fun r : R ↦ (e.repr r (eMD idx).1).coeff (eMD idx).2.1) h0
    rw [map_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hrepr0
    rw [← hrepr0]
    change _ = ((Finsupp.applyAddHom (eMD idx).1) (e.repr _)).coeff (eMD idx).2.1
    rw [map_sum, map_sum, hcoeff_sum_Ω]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, map_sum, hcoeff_sum_Ω]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [LinearEquiv.map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
      Polynomial.coeff_C_mul]
  · intro hidx
    apply e.repr.injective
    ext i d_deg
    rw [map_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
    change ((Finsupp.applyAddHom i) (e.repr _)).coeff d_deg = 0
    rw [map_sum, map_sum, hcoeff_sum_Ω]
    have hsum_eq : ∑ a : Fin g,
          ((Finsupp.applyAddHom i)
            (e.repr (∑ b : Fin g, (Polynomial.C (c a b)) • (f_Ω a * f_Ω b)))).coeff d_deg =
        ∑ a : Fin g, ∑ b : Fin g, c a b * (e.repr (f_Ω a * f_Ω b) i).coeff d_deg := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum, map_sum, hcoeff_sum_Ω]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [LinearEquiv.map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
        Polynomial.coeff_C_mul]
    rw [hsum_eq]
    by_cases hd : d_deg < D_prod
    · have h1 := hidx (eMD.symm (i, ⟨d_deg, hd⟩))
      have hpair : eMD (eMD.symm (i, ⟨d_deg, hd⟩)) = (i, ⟨d_deg, hd⟩) :=
        eMD.apply_symm_apply (i, ⟨d_deg, hd⟩)
      simpa only [T, hpair] using h1
    · refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hlt : (e.repr (f_Ω a * f_Ω b) i).natDegree < d_deg :=
        lt_of_lt_of_le (hD_prod_bound a b i) (not_lt.mp hd)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

/-- **Canonical divisor and Petri tensor specialization**: given a genus-`g` (`1 ≤ g`) function
field `F / Ω` over an algebraically closed field `Ω` with two affine holomorphy charts
`R = holomorphyRing {P | x ∈ 𝒪_P}` (basis `e`, factored discriminant `(c₀, s, a, d)` with
`c₀ ≠ 0` and unramifiedness `hunram_Ω`) and `Rinf = holomorphyRing {P | x⁻¹ ∈ 𝒪_P}` (basis `e'`),
extracts:
* an effective canonical divisor `K_Ω` and an `Ω`-basis `ω_Ω` of `L(K_Ω)`,
* a multiplication tensor `T : Fin g → Fin g → Fin M → Ω` representing `ω_Ω a * ω_Ω b`, and
* a finite certificate set `S_can ⊆ Ω`
such that under any specialization `(σ, Φ)` compatible with `S_can` to a genus-`g` function field
`F_k / k` with specialized bases `e_k`, `e'_k` and unramifiedness `hunram_k`, there exist a
canonical divisor `K_k` of `F_k / k` (`K_k.IsRiemannRochDivisor g`) and a `k`-basis `ω_k` of
`L(K_k)` whose multiplication relations in `F_k` are governed by `σ ∘ T`. -/
theorem exists_canonical_divisor_spec_cert {Ω F : Type u} [Field Ω] [IsAlgClosed Ω]
    [Field F] [Algebra Ω F]
    (hF : IsFunctionField Ω F) {g : ℕ} (hg : genus Ω F = g) (hg1 : 1 ≤ g)
    {x : F} (hx_tr : Transcendental Ω x) (hx0 : x ≠ 0)
    {R Rinf : Subalgebra Ω F}
    (hR_eq : R = holomorphyRing {P : Place Ω F | x ∈ P.integers})
    (hRinf_eq : Rinf = holomorphyRing {P : Place Ω F | x⁻¹ ∈ P.integers})
    [Algebra (Polynomial Ω) R] [IsScalarTower Ω (Polynomial Ω) R]
    (hXR : ∀ (p : Polynomial Ω) (r : R), ((p • r : R) : F) = Polynomial.aeval x p * (r : F))
    [Algebra (Polynomial Ω) Rinf]
    (hXRinf : ∀ (p : Polynomial Ω) (r : Rinf),
      ((p • r : Rinf) : F) = Polynomial.aeval x⁻¹ p * (r : F))
    {m : ℕ} (e : Module.Basis (Fin m) (Polynomial Ω) R)
    (e' : Module.Basis (Fin m) (Polynomial Ω) Rinf)
    (c₀ : Ω) (hc₀ : c₀ ≠ 0) (s : ℕ) (a : Fin s → Ω) (d : Fin s → ℕ)
    (hunram_Ω : ∀ (α : Ω) (𝔪 : Ideal R) (_ : 𝔪.IsMaximal),
      algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C α) ∈ 𝔪 →
      (Polynomial.C c₀ * ∏ r : Fin s, (Polynomial.X - Polynomial.C (a r)) ^ d r).eval α ≠ 0 →
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) =
        Ideal.span (Set.singleton (algebraMap R (Localization.AtPrime 𝔪)
          (algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C α))))) :
    ∃ (K_Ω : Divisor Ω F) (_ : K_Ω.IsRiemannRochDivisor g)
      (ω_Ω : Module.Basis (Fin g) Ω ↥(riemannRochSpace K_Ω))
      (M : ℕ) (T : Fin g → Fin g → Fin M → Ω) (S_can : Finset Ω)
      (hT_in : ∀ a b ν, T a b ν ∈ S_can),
      (∀ c : Fin g → Fin g → Ω,
        (∑ a : Fin g, ∑ b : Fin g, algebraMap Ω F (c a b) * ((ω_Ω a : F) * (ω_Ω b : F)) = 0) ↔
        ∀ ν : Fin M, ∑ a : Fin g, ∑ b : Fin g, c a b * T a b ν = 0) ∧
      ∀ {k F_k : Type u} [Field k] [IsAlgClosed k] [Field F_k] [Algebra k F_k]
        (_ : IsFunctionField k F_k) (_ : genus k F_k = g)
        {A : Subring Ω} (hS : ∀ c ∈ S_can, c ∈ A)
        (hc₀_A : c₀ ∈ A) (ha_A : ∀ r : Fin s, a r ∈ A)
        (σ : A →+* k) {S_A : Subring F} (Φ : S_A →+* F_k)
        (_ : ∀ c : A, ∃ hc : algebraMap Ω F c.1 ∈ S_A,
          Φ ⟨algebraMap Ω F c.1, hc⟩ = algebraMap k F_k (σ c))
        {x_k : F_k} (_ : Transcendental k x_k) (_ : x_k ≠ 0)
        (hx_mem : x ∈ S_A) (_ : Φ ⟨x, hx_mem⟩ = x_k)
        (hxinv_mem : x⁻¹ ∈ S_A) (_ : Φ ⟨x⁻¹, hxinv_mem⟩ = x_k⁻¹)
        (he_mem : ∀ i : Fin m, (e i : F) ∈ S_A)
        (he'_mem : ∀ i : Fin m, (e' i : F) ∈ S_A),
        let R_k : Subalgebra k F_k := holomorphyRing {Q : Place k F_k | x_k ∈ Q.integers}
        let Rinf_k : Subalgebra k F_k := holomorphyRing {Q : Place k F_k | x_k⁻¹ ∈ Q.integers}
        ∀ [Algebra (Polynomial k) R_k] [IsScalarTower k (Polynomial k) R_k]
          (_ : ∀ (p : Polynomial k) (r : R_k),
            ((p • r : R_k) : F_k) = Polynomial.aeval x_k p * (r : F_k))
          [Algebra (Polynomial k) Rinf_k] [IsScalarTower k (Polynomial k) Rinf_k]
          (_ : ∀ (p : Polynomial k) (r : Rinf_k),
            ((p • r : Rinf_k) : F_k) = Polynomial.aeval x_k⁻¹ p * (r : F_k))
          (e_k : Module.Basis (Fin m) (Polynomial k) R_k)
          (_ : ∀ i : Fin m, (e_k i : F_k) = Φ ⟨(e i : F), he_mem i⟩)
          (e'_k : Module.Basis (Fin m) (Polynomial k) Rinf_k)
          (_ : ∀ i : Fin m, (e'_k i : F_k) = Φ ⟨(e' i : F), he'_mem i⟩)
          (_ : ∀ (α : k) (𝔪 : Ideal R_k) (_ : 𝔪.IsMaximal),
            algebraMap (Polynomial k) R_k ((Polynomial.X : Polynomial k) - Polynomial.C α) ∈ 𝔪 →
            (Polynomial.C (σ ⟨c₀, hc₀_A⟩) *
              ∏ r : Fin s,
                ((Polynomial.X : Polynomial k) -
                  Polynomial.C (σ ⟨a r, ha_A r⟩)) ^ d r).eval α ≠ 0 →
            IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) =
              Ideal.span (Set.singleton (algebraMap R_k (Localization.AtPrime 𝔪)
                (algebraMap (Polynomial k) R_k
                  ((Polynomial.X : Polynomial k) - Polynomial.C α))))),
          ∃ (K_k : Divisor k F_k) (_ : K_k.IsRiemannRochDivisor g)
            (ω_k : Module.Basis (Fin g) k ↥(riemannRochSpace K_k)),
            ∀ c : Fin g → Fin g → k,
              (∑ a : Fin g, ∑ b : Fin g,
                algebraMap k F_k (c a b) * ((ω_k a : F_k) * (ω_k b : F_k)) = 0) ↔
              ∀ ν : Fin M,
                ∑ a : Fin g, ∑ b : Fin g, c a b * σ ⟨T a b ν, hS _ (hT_in a b ν)⟩ = 0 := by
  classical
  have hex_Ω : IsIntegrallyClosedIn Ω F := isIntegrallyClosedIn_of_isAlgClosed
  have hxar_ne : ∀ r : Fin s, x - algebraMap Ω F (a r) ≠ 0 := fun r h0 ↦
    hx_tr ⟨Polynomial.X - Polynomial.C (a r), Polynomial.X_sub_C_ne_zero (a r), by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact h0⟩
  let T_bad : Finset (Place Ω F) :=
    (Divisor.principal hF (Units.mk0 x hx0)).support ∪
    Finset.univ.biUnion fun r : Fin s ↦
      (Divisor.principal hF (Units.mk0 (x - algebraMap Ω F (a r)) (hxar_ne r))).support
  obtain ⟨K_Ω, hK_Ω_gen, hK_Ω_eff, hK_Ω_disj⟩ :=
    exists_effective_canonical_disjoint hF hex_Ω (hg.symm ▸ hg1) T_bad
  have hK_Ω : K_Ω.IsRiemannRochDivisor g := hg ▸ hK_Ω_gen
  have hK_fin : ∀ P ∈ K_Ω.support, x ∈ P.integers := fun P hPK ↦ by
    by_contra hnot
    have hneg : P.ord x < 0 := not_le.mp (fun h ↦ hnot (P.mem_integers_iff_ord_nonneg.mpr h))
    have hP_in : P ∈ T_bad := Finset.mem_union_left _ (by
      rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal]
      change P.ord x ≠ 0; omega)
    exact Finset.disjoint_left.mp hK_Ω_disj hPK hP_in
  have hK_xcoord : ∀ P ∈ K_Ω.support, ∃ α : Ω, 0 < P.ord (x - algebraMap Ω F α) := fun P hPK ↦ by
    have hxP : x ∈ P.integers := hK_fin P hPK
    have hdeg1 : Module.finrank Ω P.ResidueField = 1 := by
      rw [← Place.degree_eq_finrank]; exact P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
    have _ : FiniteDimensional Ω P.ResidueField := Module.finite_of_finrank_eq_succ hdeg1
    have hsurj : Function.Surjective (algebraMap Ω P.ResidueField) := by
      have hlin : LinearMap.range (Algebra.linearMap Ω P.ResidueField) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj (RingHom.injective (algebraMap Ω P.ResidueField)),
          Module.finrank_self, hdeg1]
      intro z
      have hz : z ∈ LinearMap.range (Algebra.linearMap Ω P.ResidueField) :=
        hlin.symm ▸ Submodule.mem_top
      exact hz
    obtain ⟨α, hα⟩ := hsurj (IsLocalRing.residue P.integers ⟨x, hxP⟩)
    refine ⟨α, ?_⟩
    have hsub_int : x - algebraMap Ω F α ∈ P.integers :=
      P.integers.sub_mem hxP (P.algebraMap_mem_integers α)
    have hres0 : IsLocalRing.residue P.integers ⟨x - algebraMap Ω F α, hsub_int⟩ = 0 := by
      have hsub_eq : (⟨x - algebraMap Ω F α, hsub_int⟩ : P.integers) =
          ⟨x, hxP⟩ - algebraMap Ω P.integers α := Subtype.ext rfl
      rw [hsub_eq, map_sub, ← hα]
      have htower : IsLocalRing.residue P.integers (algebraMap Ω P.integers α) =
          algebraMap Ω P.ResidueField α :=
        (IsScalarTower.algebraMap_apply Ω P.integers P.ResidueField α).symm
      rw [htower, sub_self]
    have hmax : (⟨x - algebraMap Ω F α, hsub_int⟩ : P.integers) ∈
        IsLocalRing.maximalIdeal P.integers := Ideal.Quotient.eq_zero_iff_mem.mp hres0
    have hne : x - algebraMap Ω F α ≠ 0 := fun h0 ↦
      hx_tr ⟨Polynomial.X - Polynomial.C α, Polynomial.X_sub_C_ne_zero α, by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact h0⟩
    rcases (mem_maximalIdeal_iff_ord_pos P ⟨x - algebraMap Ω F α, hsub_int⟩).mp hmax with h0 | hpos
    · exact absurd h0 hne
    · change 1 ≤ P.ord (x - algebraMap Ω F α) at hpos; omega
  let P_disc_Ω : Polynomial Ω :=
    Polynomial.C c₀ * ∏ r : Fin s, (Polynomial.X - Polynomial.C (a r)) ^ d r
  let xCoord : Place Ω F → Ω := fun P ↦
    if hP : P ∈ K_Ω.support then (hK_xcoord P hP).choose else 0
  have hxCoord_pos : ∀ P (hP : P ∈ K_Ω.support), 0 < P.ord (x - algebraMap Ω F (xCoord P)) :=
    fun P hP ↦ by simp only [xCoord, hP, dite_true]; exact (hK_xcoord P hP).choose_spec
  let S_u : Finset Ω := K_Ω.support.image xCoord
  let L : ℕ := S_u.card
  let eU : Fin L ≃ S_u := (Fintype.equivFinOfCardEq (Fintype.card_coe S_u)).symm
  let u : Fin L → Ω := fun l ↦ (eU l).1
  have hu_inj : Function.Injective u := fun l₁ l₂ h ↦ eU.injective (Subtype.ext h)
  have hu_ne_a : ∀ (l : Fin L) (r : Fin s), u l ≠ a r := by
    intro l r heq
    obtain ⟨P, hPK, hPx⟩ := Finset.mem_image.mp (eU l).2
    have hpos : 0 < P.ord (x - algebraMap Ω F (a r)) := by
      have : xCoord P = a r := hPx.trans heq
      rw [← this]; exact hxCoord_pos P hPK
    have hP_in : P ∈ T_bad := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_univ r, by
        rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal]
        change P.ord (x - algebraMap Ω F (a r)) ≠ 0; omega⟩)
    exact Finset.disjoint_left.mp hK_Ω_disj hPK hP_in
  have hu_unram : ∀ l : Fin L, P_disc_Ω.eval (u l) ≠ 0 := fun l ↦ by
    have hev_prod : (∏ r : Fin s, (Polynomial.X - Polynomial.C (a r)) ^ d r).eval (u l) =
        ∏ r : Fin s, ((Polynomial.X - Polynomial.C (a r)) ^ d r).eval (u l) :=
      map_prod (Polynomial.evalRingHom (u l)) _ Finset.univ
    simp only [P_disc_Ω, Polynomial.eval_mul, Polynomial.eval_C, hev_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    exact mul_ne_zero hc₀ (Finset.prod_ne_zero_iff.mpr fun r _ ↦
      pow_ne_zero _ (sub_ne_zero.mpr (hu_ne_a l r)))
  choose P_fib β ε q_sum q_ev hP_inj hdetβ hP_ord hP_exh hq_sum hq_ev h1_ev hmul_ev hε_ev
    hε_other using fun l : Fin L ↦
      exists_unramified_fiber_cert hF hx_tr hR_eq hXR e (u l)
        (fun 𝔪 h𝔪 hX ↦ hunram_Ω (u l) 𝔪 h𝔪 hX (hu_unram l))
  have hxu_ne : ∀ l : Fin L, x - algebraMap Ω F (u l) ≠ 0 := fun l h0 ↦
    hx_tr ⟨Polynomial.X - Polynomial.C (u l), Polynomial.X_sub_C_ne_zero (u l), by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact h0⟩
  have hP_ord_ne : ∀ (l₁ l₂ : Fin L) (j : Fin m), l₁ ≠ l₂ →
      (P_fib l₁ j).ord (x - algebraMap Ω F (u l₂)) = 0 := by
    intro l₁ l₂ j hne
    have hdiff_ne : u l₁ - u l₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (hu_inj h)
    have halg_ne : algebraMap Ω F (u l₁ - u l₂) ≠ 0 :=
      (map_ne_zero_iff (algebraMap Ω F) (algebraMap Ω F).injective).mpr hdiff_ne
    have hsplit : x - algebraMap Ω F (u l₂) =
        (x - algebraMap Ω F (u l₁)) + algebraMap Ω F (u l₁ - u l₂) := by
      rw [map_sub]; ring
    have h1 : (P_fib l₁ j).ord (x - algebraMap Ω F (u l₁)) = 1 := (hP_ord l₁ j).2
    have h2 : (P_fib l₁ j).ord (algebraMap Ω F (u l₁ - u l₂)) = 0 :=
      (P_fib l₁ j).ord_algebraMap (u l₁ - u l₂)
    rw [hsplit, (P_fib l₁ j).ord_add_eq_min_of_ord_ne (hxu_ne l₁) halg_ne (by omega), h1, h2]
    rfl
  have hP_pair_inj : ∀ {l₁ l₂ : Fin L} {j₁ j₂ : Fin m},
      P_fib l₁ j₁ = P_fib l₂ j₂ → l₁ = l₂ ∧ j₁ = j₂ := by
    intro l₁ l₂ j₁ j₂ hP
    have hl : l₁ = l₂ := by
      by_contra hne
      have h0 := hP_ord_ne l₁ l₂ j₁ hne
      have h1 : (P_fib l₁ j₁).ord (x - algebraMap Ω F (u l₂)) = 1 := by
        rw [hP]; exact (hP_ord l₂ j₂).2
      omega
    subst hl
    exact ⟨rfl, hP_inj l₁ hP⟩
  have hK_supp_sub : ∀ P ∈ K_Ω.support, ∃ l j, P = P_fib l j := by
    intro P hPK
    have hmem_u : xCoord P ∈ S_u := Finset.mem_image_of_mem xCoord hPK
    let l : Fin L := eU.symm ⟨xCoord P, hmem_u⟩
    have hul : u l = xCoord P := congrArg Subtype.val (eU.apply_symm_apply ⟨xCoord P, hmem_u⟩)
    obtain ⟨j, hj⟩ := hP_exh l P (hK_fin P hPK) (hul.symm ▸ hxCoord_pos P hPK)
    exact ⟨l, j, hj⟩
  let μ : Fin L → Fin m → ℕ := fun l j ↦ (K_Ω.coeff (P_fib l j)).toNat
  let ν : Fin L → ℕ := fun l ↦ ∑ j : Fin m, μ l j
  have hμ_coe : ∀ l j, (μ l j : ℤ) = K_Ω.coeff (P_fib l j) := fun l j ↦
    Int.toNat_of_nonneg (hK_Ω_eff (P_fib l j))
  have hsum_ν : ∑ l : Fin L, ν l = 2 * g - 2 := by
    have hdeg_eq : K_Ω.degree = 2 * (g : ℤ) - 2 := hK_Ω.degree_eq hF hex_Ω
    have hdeg_sum : K_Ω.degree = ∑ P ∈ K_Ω.support, K_Ω.coeff P := by
      rw [Divisor.degree_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, Nat.cast_one, mul_one]; rfl
    let pairSet : Finset (Place Ω F) :=
      Finset.univ.biUnion fun l : Fin L ↦ Finset.univ.image (P_fib l)
    have hsub : K_Ω.support ⊆ pairSet := fun P hPK ↦ by
      obtain ⟨l, j, rfl⟩ := hK_supp_sub P hPK
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l,
        Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hsum_pair : ∑ P ∈ pairSet, K_Ω.coeff P = ∑ P ∈ K_Ω.support, K_Ω.coeff P := by
      symm
      refine Finset.sum_subset hsub fun P _ hnot ↦
        not_ne_iff.mp (mt WeilDivisor.mem_support_iff.mpr hnot)
    have hsum_prod : ∑ P ∈ pairSet, K_Ω.coeff P =
        ∑ l : Fin L, ∑ j : Fin m, K_Ω.coeff (P_fib l j) := by
      dsimp only [pairSet]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun l _ ↦
          Finset.sum_image (fun j₁ _ j₂ _ h ↦ hP_inj l h)
      · intro l₁ _ l₂ _ hne
        change Disjoint (Finset.univ.image (P_fib l₁)) (Finset.univ.image (P_fib l₂))
        rw [Finset.disjoint_left]
        intro P h1 h2
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j₂, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne (hP_pair_inj h2'.symm).1
    have hcast : ((∑ l : Fin L, ν l : ℕ) : ℤ) = 2 * (g : ℤ) - 2 := by
      rw [← hdeg_eq, hdeg_sum, ← hsum_pair, hsum_prod]
      simp_rw [Nat.cast_sum, ν, Nat.cast_sum, hμ_coe]
    omega
  have _ : FiniteDimensional Ω ↥(riemannRochSpace K_Ω) :=
    finiteDimensional_riemannRochSpace hF K_Ω
  have hdim_KΩ : Module.finrank Ω ↥(riemannRochSpace K_Ω) = g := by
    rw [← Divisor.dim_def, hK_Ω.dim_eq hF hex_Ω]
  let ω_Ω : Module.Basis (Fin g) Ω ↥(riemannRochSpace K_Ω) :=
    (Module.finBasis Ω ↥(riemannRochSpace K_Ω)).reindex (finCongr hdim_KΩ)
  let H_Ω : F := ∏ l : Fin L, (x - algebraMap Ω F (u l)) ^ ν l
  have hH_Ω_ne : H_Ω ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ pow_ne_zero _ (hxu_ne l)
  have hord_prod_Ω : ∀ (P : Place Ω F) (S : Finset (Fin L)),
      P.ord (∏ l ∈ S, (x - algebraMap Ω F (u l)) ^ ν l) =
        ∑ l ∈ S, (ν l : ℤ) * P.ord (x - algebraMap Ω F (u l)) := by
    intro P S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert l S hl ih =>
      rw [Finset.prod_insert hl, Finset.sum_insert hl]
      have hp1 : (x - algebraMap Ω F (u l)) ^ ν l ≠ 0 := pow_ne_zero _ (hxu_ne l)
      have hp2 : ∏ l' ∈ S, (x - algebraMap Ω F (u l')) ^ ν l' ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l' _ ↦ pow_ne_zero _ (hxu_ne l')
      rw [P.ord_mul hp1 hp2, P.ord_pow, ih]
  have hH_Ω_ord_fib : ∀ (l : Fin L) (j : Fin m), (P_fib l j).ord H_Ω = (ν l : ℤ) := by
    intro l j
    dsimp only [H_Ω]
    rw [hord_prod_Ω (P_fib l j) Finset.univ, Finset.sum_eq_single l]
    · rw [(hP_ord l j).2, mul_one]
    · intro l' _ hl'; rw [hP_ord_ne l l' j hl'.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  have hf_mem_R : ∀ a : Fin g, H_Ω * (ω_Ω a : F) ∈ R := by
    intro a
    rw [hR_eq, mem_holomorphyRing_iff]
    intro P hxP
    by_cases hω0 : (ω_Ω a : F) = 0
    · rw [hω0, mul_zero]; exact P.integers.zero_mem
    · apply P.mem_integers_iff_ord_nonneg.mpr
      rw [P.ord_mul hH_Ω_ne hω0]
      have hω_ord := (mem_riemannRochSpace_iff_neg_le_ord hω0).mp (ω_Ω a).2 P
      by_cases hPK : P ∈ K_Ω.support
      · obtain ⟨l, j, rfl⟩ := hK_supp_sub P hPK
        rw [hH_Ω_ord_fib l j]
        have hμ_le : μ l j ≤ ν l :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have hcoeff := hμ_coe l j
        omega
      · have hK0 : K_Ω.coeff P = 0 := not_ne_iff.mp (mt WeilDivisor.mem_support_iff.mpr hPK)
        have hH_nonneg : 0 ≤ P.ord H_Ω := by
          dsimp only [H_Ω]; rw [hord_prod_Ω P Finset.univ]
          refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
          exact P.mem_integers_iff_ord_nonneg.mp
            (P.integers.sub_mem hxP (P.algebraMap_mem_integers _))
        omega
  have hf'_mem_Rinf : ∀ a : Fin g, x⁻¹ ^ (2 * g - 2) * (H_Ω * (ω_Ω a : F)) ∈ Rinf := by
    intro a
    rw [hRinf_eq, mem_holomorphyRing_iff]
    intro P hxinvP
    by_cases hω0 : (ω_Ω a : F) = 0
    · rw [hω0, mul_zero, mul_zero]; exact P.integers.zero_mem
    · by_cases hxP : x ∈ P.integers
      · have hHω_int : H_Ω * (ω_Ω a : F) ∈ P.integers := by
          have hf2 := hf_mem_R a; rw [hR_eq, mem_holomorphyRing_iff] at hf2; exact hf2 P hxP
        exact mul_mem (pow_mem hxinvP (2 * g - 2)) hHω_int
      · have hscaled0 : P.ord (x⁻¹ ^ (2 * g - 2) * H_Ω) = 0 := by
          rw [← hsum_ν]; exact ord_inf_scaled_prod_eq_zero hx0 hxP u ν
        have hscaled_ne : x⁻¹ ^ (2 * g - 2) * H_Ω ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx0)) hH_Ω_ne
        have hP_not_K : P ∉ K_Ω.support := fun hPK ↦ hxP (hK_fin P hPK)
        have hK0 : K_Ω.coeff P = 0 := not_ne_iff.mp (mt WeilDivisor.mem_support_iff.mpr hP_not_K)
        have hω_ord := (mem_riemannRochSpace_iff_neg_le_ord hω0).mp (ω_Ω a).2 P
        rw [← mul_assoc]
        apply P.mem_integers_iff_ord_nonneg.mpr
        rw [P.ord_mul hscaled_ne hω0, hscaled0, zero_add]
        omega
  let f_Ω : Fin g → R := fun a ↦ ⟨H_Ω * (ω_Ω a : F), hf_mem_R a⟩
  let f'_Ω : Fin g → Rinf := fun a ↦ ⟨x⁻¹ ^ (2 * g - 2) * (H_Ω * (ω_Ω a : F)), hf'_mem_Rinf a⟩
  have hq_pole_ex : ∀ (l : Fin L) (j : Fin m) (a : Fin g),
      ∃ q : R, ε l j ^ (ν l - μ l j) * f_Ω a =
        algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (u l)) ^ (ν l - μ l j) * q := by
    intro l j a
    let d_exp := ν l - μ l j
    by_cases hd0 : d_exp = 0
    · refine ⟨f_Ω a, ?_⟩
      change ε l j ^ d_exp * f_Ω a =
        algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (u l)) ^ d_exp * f_Ω a
      rw [hd0, pow_zero, pow_zero]
    · let q_val : F :=
        ((ε l j : F) ^ d_exp * (f_Ω a : F)) / ((x - algebraMap Ω F (u l)) ^ d_exp)
      have hden_ne : (x - algebraMap Ω F (u l)) ^ d_exp ≠ 0 := pow_ne_zero _ (hxu_ne l)
      have hq_in_R : q_val ∈ R := by
        rw [hR_eq, mem_holomorphyRing_iff]
        intro P hxP
        by_cases hnum0 : (ε l j : F) ^ d_exp * (f_Ω a : F) = 0
        · dsimp only [q_val]; rw [hnum0, zero_div]; exact P.integers.zero_mem
        · have hε_pow_ne : (ε l j : F) ^ d_exp ≠ 0 := left_ne_zero_of_mul hnum0
          have hf_ne : (f_Ω a : F) ≠ 0 := right_ne_zero_of_mul hnum0
          have hω_ne : (ω_Ω a : F) ≠ 0 := right_ne_zero_of_mul hf_ne
          apply P.mem_integers_iff_ord_nonneg.mpr
          dsimp only [q_val]
          rw [P.ord_div hnum0 hden_ne, P.ord_mul hε_pow_ne hf_ne, P.ord_pow, P.ord_pow]
          have hε_nonneg : 0 ≤ P.ord (ε l j : F) := by
            let v : F := (ε l j).1; have h2 : v ∈ R := (ε l j).2
            rw [hR_eq, mem_holomorphyRing_iff] at h2
            exact P.mem_integers_iff_ord_nonneg.mp (h2 P hxP)
          have hf_nonneg : 0 ≤ P.ord (f_Ω a : F) := by
            let v : F := (f_Ω a).1; have h2 : v ∈ R := (f_Ω a).2
            rw [hR_eq, mem_holomorphyRing_iff] at h2
            exact P.mem_integers_iff_ord_nonneg.mp (h2 P hxP)
          have hxu_nonneg : 0 ≤ P.ord (x - algebraMap Ω F (u l)) :=
            P.mem_integers_iff_ord_nonneg.mp
              (P.integers.sub_mem hxP (P.algebraMap_mem_integers _))
          by_cases hpos : 0 < P.ord (x - algebraMap Ω F (u l))
          · obtain ⟨j', rfl⟩ := hP_exh l P hxP hpos
            rw [(hP_ord l j').2, mul_one]
            by_cases hjj : j' = j
            · subst hjj
              have hω_ord := (mem_riemannRochSpace_iff_neg_le_ord hω_ne).mp (ω_Ω a).2 (P_fib l j')
              have hf_ord : (P_fib l j').ord (f_Ω a : F) =
                  (ν l : ℤ) + (P_fib l j').ord (ω_Ω a : F) := by
                change (P_fib l j').ord (H_Ω * (ω_Ω a : F)) = _
                rw [(P_fib l j').ord_mul hH_Ω_ne hω_ne, hH_Ω_ord_fib l j']
              have hcoeff := hμ_coe l j'
              have hμ_le : μ l j' ≤ ν l :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j')
              have hε_mul : 0 ≤ (d_exp : ℤ) * (P_fib l j').ord (ε l j' : F) :=
                mul_nonneg (Nat.cast_nonneg _) hε_nonneg
              dsimp only [d_exp] at hε_mul ⊢
              omega
            · have hε_ge1 : 1 ≤ (P_fib l j').ord (ε l j : F) := hε_other l j j' hjj
              have hmul_ge : (d_exp : ℤ) ≤ (d_exp : ℤ) * (P_fib l j').ord (ε l j : F) := by
                nlinarith
              omega
          · have hxu0 : P.ord (x - algebraMap Ω F (u l)) = 0 := by omega
            rw [hxu0, mul_zero, sub_zero]
            exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hε_nonneg) hf_nonneg
      refine ⟨⟨q_val, hq_in_R⟩, Subtype.ext ?_⟩
      change ((ε l j : F) ^ d_exp) * (f_Ω a : F) =
        (((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (u l)) : R) : F) ^ d_exp) *
          q_val
      have hxu_R : ((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (u l)) : R) : F) =
          x - algebraMap Ω F (u l) := by
        have h1 := hXR (Polynomial.X - Polynomial.C (u l)) 1
        rw [Algebra.smul_def, mul_one, Subalgebra.coe_one, mul_one] at h1
        rw [h1, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      rw [hxu_R]
      dsimp only [q_val]
      exact (mul_div_cancel₀ _ hden_ne).symm
  choose q_pole hq_pole using hq_pole_ex
  obtain ⟨D_f, cols, det_f, D_prod, T, hdet_f_eq, hdet_f_ne, hD_prod_bound, hT_def, hT_Ω⟩ :=
    omega_sections_li_and_tensor_iff hXR e ω_Ω H_Ω hH_Ω_ne f_Ω (fun _ ↦ rfl)
  let M : ℕ := m * D_prod
  let coordsOf : R → Finset Ω := fun y ↦
    Finset.univ.biUnion fun i : Fin m ↦ (e.repr y i).support.image (e.repr y i).coeff
  let coordsOf' : Rinf → Finset Ω := fun y ↦
    Finset.univ.biUnion fun i : Fin m ↦ (e'.repr y i).support.image (e'.repr y i).coeff
  let S_base : Finset Ω :=
    {c₀, c₀⁻¹, det_f, det_f⁻¹} ∪
    coordsOf (1 : R) ∪
    (Finset.univ.biUnion fun i : Fin m ↦ Finset.univ.biUnion fun j : Fin m ↦ coordsOf (e i * e j))
  let S_fib : Finset Ω :=
    Finset.univ.biUnion fun l : Fin L ↦
      {u l, ((Matrix.of (β l)).det)⁻¹} ∪
      (Finset.univ.image fun r : Fin s ↦ (u l - a r)⁻¹) ∪
      (Finset.univ.biUnion fun l₂ : Fin L ↦ if u l = u l₂ then ∅ else {(u l - u l₂)⁻¹}) ∪
      coordsOf (q_sum l) ∪
      (Finset.univ.biUnion fun j : Fin m ↦
        coordsOf (ε l j) ∪
        Finset.univ.biUnion fun i : Fin m ↦ {β l j i} ∪ coordsOf (q_ev l j i))
  let S_sec : Finset Ω :=
    (Finset.univ.biUnion fun a : Fin g ↦
      coordsOf (f_Ω a) ∪ coordsOf' (f'_Ω a) ∪
      Finset.univ.biUnion fun l : Fin L ↦ Finset.univ.biUnion fun j : Fin m ↦
        coordsOf (q_pole l j a)) ∪
    (Finset.univ.biUnion fun a : Fin g ↦ Finset.univ.biUnion fun b : Fin g ↦
      coordsOf (f_Ω a * f_Ω b) ∪ Finset.univ.image (T a b))
  let S_can : Finset Ω := S_base ∪ S_fib ∪ S_sec
  have hT_in : ∀ a b idx, T a b idx ∈ S_can := fun a b idx ↦
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_univ a, Finset.mem_biUnion.mpr
        ⟨b, Finset.mem_univ b, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ idx))⟩⟩))
  refine ⟨K_Ω, hK_Ω, ω_Ω, M, T, S_can, hT_in, hT_Ω, ?_⟩
  · intro k F_k _ _ _ _ hFk hg_k A hS hc₀_A ha_A σ S_A Φ hΦ_A x_k hxk_tr hxk0 hx_mem hΦx
      hxinv_mem hΦxinv he_mem he'_mem R_k Rinf_k algRk towerRk hXRk algRinfk towerRinfk hXRinfk
      e_k hek_val e'_k he'k_val hunram_k
    have hmap_R : ∀ (y : R), (∀ c ∈ coordsOf y, c ∈ A) →
        ∃ (yk : R_k) (hy_mem : (y : F) ∈ S_A),
          (yk : F_k) = Φ ⟨(y : F), hy_mem⟩ ∧
          ∀ i : Fin m, ∃ pA : Polynomial A,
            pA.map A.subtype = e.repr y i ∧ pA.map σ = e_k.repr yk i := fun y hy ↦
      spec_holomorphy_mem_and_repr σ Φ hΦ_A hx_mem hΦx hXR hXRk e e_k he_mem hek_val y
        (fun i n hn ↦ hy _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hn⟩))
    have hmap_Rinf : ∀ (y : Rinf), (∀ c ∈ coordsOf' y, c ∈ A) →
        ∃ (yk : Rinf_k) (hy_mem : (y : F) ∈ S_A),
          (yk : F_k) = Φ ⟨(y : F), hy_mem⟩ ∧
          ∀ i : Fin m, ∃ pA : Polynomial A,
            pA.map A.subtype = e'.repr y i ∧ pA.map σ = e'_k.repr yk i := fun y hy ↦
      spec_holomorphy_mem_and_repr σ Φ hΦ_A hxinv_mem hΦxinv hXRinf hXRinfk e' e'_k he'_mem
        he'k_val y (fun i n hn ↦ hy _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hn⟩))
    have hunit_σ : ∀ (z : Ω) (hz : z ∈ A) (hz_ne : z ≠ 0) (hzinv : z⁻¹ ∈ A),
        σ ⟨z, hz⟩ ≠ 0 := fun z hz hz_ne hzinv ↦ by
      have h1 : σ (⟨z, hz⟩ * ⟨z⁻¹, hzinv⟩) = 1 := by
        have : (⟨z, hz⟩ : A) * ⟨z⁻¹, hzinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hz_ne)
        rw [this, map_one]
      rw [map_mul] at h1
      exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
    have hbase_in : ∀ c ∈ S_base, c ∈ A := fun c hc ↦
      hS c (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
    have hfib_in : ∀ l : Fin L, ∀ c,
        c ∈ ({u l, ((Matrix.of (β l)).det)⁻¹} ∪
          (Finset.univ.image fun r : Fin s ↦ (u l - a r)⁻¹) ∪
          (Finset.univ.biUnion fun l₂ : Fin L ↦ if u l = u l₂ then ∅ else {(u l - u l₂)⁻¹}) ∪
          coordsOf (q_sum l) ∪
          (Finset.univ.biUnion fun j : Fin m ↦
            coordsOf (ε l j) ∪
            Finset.univ.biUnion fun i : Fin m ↦ {β l j i} ∪ coordsOf (q_ev l j i))) →
        c ∈ A := fun l c hc ↦
      hS c (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hc⟩)))
    have hsec_in : ∀ c ∈ S_sec, c ∈ A := fun c hc ↦ hS c (Finset.mem_union_right _ hc)
    have hc₀inv_A : c₀⁻¹ ∈ A := hbase_in _ (by simp [S_base])
    have hc₀k_ne : σ ⟨c₀, hc₀_A⟩ ≠ 0 := hunit_σ c₀ hc₀_A hc₀ hc₀inv_A
    have hu_A : ∀ l : Fin L, u l ∈ A := fun l ↦ hfib_in l _ (by simp)
    let u_k : Fin L → k := fun l ↦ σ ⟨u l, hu_A l⟩
    have huk_inj : Function.Injective u_k := by
      intro l₁ l₂ h
      by_contra hne
      have hne_u : u l₁ ≠ u l₂ := fun hu ↦ hne (hu_inj hu)
      have hinv_A : (u l₁ - u l₂)⁻¹ ∈ A := hfib_in l₁ _ (by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_biUnion.mpr ⟨l₂, Finset.mem_univ l₂, by simp [hne_u]⟩)
      have hsub_ne : σ (⟨u l₁, hu_A l₁⟩ - ⟨u l₂, hu_A l₂⟩) ≠ 0 :=
        hunit_σ (u l₁ - u l₂) (A.sub_mem (hu_A l₁) (hu_A l₂)) (sub_ne_zero.mpr hne_u) hinv_A
      rw [map_sub] at hsub_ne
      exact hsub_ne (sub_eq_zero.mpr h)
    have huk_ne_a : ∀ (l : Fin L) (r : Fin s), u_k l ≠ σ ⟨a r, ha_A r⟩ := by
      intro l r h
      have hinv_A : (u l - a r)⁻¹ ∈ A := hfib_in l _ (by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))))))
      have hsub_ne : σ (⟨u l, hu_A l⟩ - ⟨a r, ha_A r⟩) ≠ 0 :=
        hunit_σ (u l - a r) (A.sub_mem (hu_A l) (ha_A r)) (sub_ne_zero.mpr (hu_ne_a l r)) hinv_A
      rw [map_sub] at hsub_ne
      exact hsub_ne (sub_eq_zero.mpr h)
    have hPdisc_uk : ∀ l : Fin L,
        (Polynomial.C (σ ⟨c₀, hc₀_A⟩) *
          ∏ r : Fin s, ((Polynomial.X : Polynomial k) -
            Polynomial.C (σ ⟨a r, ha_A r⟩)) ^ d r).eval (u_k l) ≠ 0 := fun l ↦ by
      have hev_prod :
          (∏ r : Fin s,
              ((Polynomial.X : Polynomial k) - Polynomial.C (σ ⟨a r, ha_A r⟩)) ^ d r).eval (u_k l) =
            ∏ r : Fin s,
              (((Polynomial.X : Polynomial k) - Polynomial.C (σ ⟨a r, ha_A r⟩)) ^ d r).eval
                (u_k l) :=
        map_prod (Polynomial.evalRingHom (u_k l)) _ Finset.univ
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hev_prod,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
      exact mul_ne_zero hc₀k_ne (Finset.prod_ne_zero_iff.mpr fun r _ ↦
        pow_ne_zero _ (sub_ne_zero.mpr (huk_ne_a l r)))
    -- Transfer `1 : R` and `e i * e j` lifts for fiber homomorphisms
    obtain ⟨one_k, hone_mem, hone_val, hone_lift⟩ :=
      hmap_R (1 : R) (fun c hc ↦ hbase_in c (by simp [S_base, hc]))
    have hone_eq : one_k = 1 := Subtype.ext (by
      rw [hone_val]
      have h1 : (⟨((1 : R) : F), hone_mem⟩ : S_A) = 1 := Subtype.ext rfl
      rw [h1, map_one]; rfl)
    choose mul_k hmul_mem hmul_val hmul_lift using fun i j : Fin m ↦
      hmap_R (e i * e j) (fun c hc ↦ hbase_in c (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hc⟩⟩)))
    have hmul_eq : ∀ i j : Fin m, mul_k i j = e_k i * e_k j := fun i j ↦ Subtype.ext (by
      change (mul_k i j : F_k) = (e_k i : F_k) * (e_k j : F_k)
      rw [hmul_val i j, hek_val i, hek_val j]
      have h1 : (⟨((e i * e j : R) : F), hmul_mem i j⟩ : S_A) =
          ⟨(e i : F), he_mem i⟩ * ⟨(e j : F), he_mem j⟩ := Subtype.ext rfl
      rw [h1, map_mul])
    -- Transfer each unramified fiber `l : Fin L`
    have hβ_A : ∀ l j i, β l j i ∈ A := fun l j i ↦ hfib_in l _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩)⟩))
    let β_k : Fin L → Fin m → Fin m → k := fun l j i ↦ σ ⟨β l j i, hβ_A l j i⟩
    choose ε_k hε_mem hε_val hε_lift using fun l j ↦ hmap_R (ε l j)
      (fun c hc ↦ hfib_in l c (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ hc⟩)))
    choose q_sum_k hqsum_mem hqsum_val _ using fun l ↦ hmap_R (q_sum l)
      (fun c hc ↦ hfib_in l c (Finset.mem_union_left _ (Finset.mem_union_right _ hc)))
    choose q_ev_k hqev_mem hqev_val _ using fun l j i ↦ hmap_R (q_ev l j i)
      (fun c hc ↦ hfib_in l c (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hc⟩)⟩)))
    have hfib_spec : ∀ l : Fin L, ∃ Q_f : Fin m → Place k F_k,
        Function.Injective Q_f ∧
        (∀ j : Fin m, x_k ∈ (Q_f j).integers ∧ (Q_f j).ord (x_k - algebraMap k F_k (u_k l)) = 1) ∧
        (∀ Q : Place k F_k, x_k ∈ Q.integers → 0 < Q.ord (x_k - algebraMap k F_k (u_k l)) →
          ∃ j : Fin m, Q = Q_f j) ∧
        (∀ j : Fin m, (ε_k l j : F_k) ≠ 0 ∧ (Q_f j).ord (ε_k l j : F_k) = 0) := by
      intro l
      let βA : Matrix (Fin m) (Fin m) A := Matrix.of fun j i ↦ ⟨β l j i, hβ_A l j i⟩
      have hdetβ_A : (βA.det : Ω) = (Matrix.of (β l)).det := by
        change A.subtype βA.det = _
        rw [RingHom.map_det]
        rfl
      have hdetβ_k : (Matrix.of (β_k l)).det ≠ 0 := by
        have hM : (Matrix.of (β_k l)) = σ.mapMatrix βA := by ext j i; rfl
        rw [hM, ← RingHom.map_det]
        have hinv_A : ((Matrix.of (β l)).det)⁻¹ ∈ A := hfib_in l _ (by simp)
        have hdet_eq : βA.det = ⟨(Matrix.of (β l)).det, hdetβ_A ▸ βA.det.2⟩ := Subtype.ext hdetβ_A
        rw [hdet_eq]
        exact hunit_σ _ (hdetβ_A ▸ βA.det.2) (hdetβ l) hinv_A
      obtain ⟨hul_mem, hΦul⟩ := hΦ_A ⟨u l, hu_A l⟩
      have hxu_mem : x - algebraMap Ω F (u l) ∈ S_A := S_A.sub_mem hx_mem hul_mem
      have hΦxu : Φ ⟨x - algebraMap Ω F (u l), hxu_mem⟩ = x_k - algebraMap k F_k (u_k l) := by
        have hsub : (⟨x - algebraMap Ω F (u l), hxu_mem⟩ : S_A) =
            ⟨x, hx_mem⟩ - ⟨algebraMap Ω F (u l), hul_mem⟩ := Subtype.ext rfl
        rw [hsub, map_sub, hΦx, hΦul]
      have hxu_R : ((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (u l)) : R) : F) =
          x - algebraMap Ω F (u l) := by
        have h1 := hXR (Polynomial.X - Polynomial.C (u l)) 1
        rw [Algebra.smul_def, mul_one, Subalgebra.coe_one, mul_one] at h1
        rw [h1, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      have hxu_Rk :
          ((algebraMap (Polynomial k) R_k (Polynomial.X - Polynomial.C (u_k l)) : R_k) : F_k) =
          x_k - algebraMap k F_k (u_k l) := by
        have h1 := hXRk (Polynomial.X - Polynomial.C (u_k l)) 1
        rw [Algebra.smul_def, mul_one, Subalgebra.coe_one, mul_one] at h1
        rw [h1, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      refine specialize_unramified_fiber hFk hxk_tr rfl hXRk e_k (u_k l) (β_k l) hdetβ_k
        (ε_k l) (q_sum_k l) (q_ev_k l) ?_ ?_ ?_ ?_ ?_
        (fun 𝔪 h𝔪 hX ↦ hunram_k (u_k l) 𝔪 h𝔪 hX (hPdisc_uk l))
      · apply Subtype.ext
        change R_k.val ((∑ j : Fin m, ε_k l j) - 1) =
          R_k.val (algebraMap (Polynomial k) R_k (Polynomial.X - Polynomial.C (u_k l)) * q_sum_k l)
        rw [map_sub, map_sum, map_one, map_mul]
        change (∑ j : Fin m, (ε_k l j : F_k)) - 1 =
          ((algebraMap (Polynomial k) R_k (Polynomial.X - Polynomial.C (u_k l)) : R_k) : F_k) *
            (q_sum_k l : F_k)
        rw [hxu_Rk, hqsum_val l, ← hΦxu]
        simp_rw [hε_val l]
        rw [← map_one Φ, ← map_sum Φ, ← map_sub Φ, ← map_mul Φ]
        congr 1; apply Subtype.ext
        change S_A.subtype ((∑ j : Fin m, ⟨(ε l j : F), hε_mem l j⟩) - 1) =
          (x - algebraMap Ω F (u l)) * (q_sum l : F)
        rw [map_sub, map_sum, map_one]
        have hSval : ∀ j : Fin m, S_A.subtype ⟨(ε l j : F), hε_mem l j⟩ = (ε l j : F) := fun _ ↦ rfl
        simp_rw [hSval]
        have h := congrArg R.val (hq_sum l)
        rw [map_sub, map_sum, map_one, map_mul] at h
        change (∑ j : Fin m, (ε l j : F)) - 1 =
          ((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (u l)) : R) : F) *
            (q_sum l : F) at h
        rw [hxu_R] at h; exact h
      · intro j i
        obtain ⟨hβ_mem, hΦβ⟩ := hΦ_A ⟨β l j i, hβ_A l j i⟩
        apply Subtype.ext
        change (ε_k l j : F_k) * ((e_k i : F_k) - algebraMap k F_k (β_k l j i)) =
          ((algebraMap (Polynomial k) R_k (Polynomial.X - Polynomial.C (u_k l)) : R_k) : F_k) *
            (q_ev_k l j i : F_k)
        rw [hε_val l j, hek_val i, ← hΦβ, hxu_Rk, hqev_val l j i, ← hΦxu,
          ← map_sub Φ, ← map_mul Φ, ← map_mul Φ]
        congr 1; apply Subtype.ext
        change (ε l j : F) * ((e i : F) - algebraMap Ω F (β l j i)) =
          (x - algebraMap Ω F (u l)) * (q_ev l j i : F)
        have h := congrArg R.val (hq_ev l j i)
        rw [map_mul, map_sub, map_mul] at h
        change (ε l j : F) * ((e i : F) - algebraMap Ω F (β l j i)) =
          ((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (u l)) : R) : F) *
            (q_ev l j i : F) at h
        rw [hxu_R] at h; exact h
      · intro j
        choose pA hpA_Ω hpA_k using hone_lift
        have hA : ∑ i : Fin m, (pA i).eval ⟨u l, hu_A l⟩ * ⟨β l j i, hβ_A l j i⟩ = (1 : A) := by
          apply Subtype.ext
          change A.subtype _ = 1
          rw [map_sum]
          have h1 : ∀ i : Fin m, A.subtype ((pA i).eval ⟨u l, hu_A l⟩ * ⟨β l j i, hβ_A l j i⟩) =
              ((e.repr (1 : R) i).eval (u l)) * β l j i := fun i ↦ by
            rw [map_mul, ← Polynomial.eval_map_apply, hpA_Ω i]; rfl
          simp_rw [h1]; exact h1_ev l j
        have hσ := congrArg σ hA
        rw [map_sum, map_one] at hσ
        rw [← hσ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, ← Polynomial.eval_map_apply, hpA_k i, hone_eq]
      · intro j i₁ i₂
        choose pA hpA_Ω hpA_k using hmul_lift i₁ i₂
        have hA : (⟨β l j i₁, hβ_A l j i₁⟩ : A) * ⟨β l j i₂, hβ_A l j i₂⟩ =
            ∑ i : Fin m, (pA i).eval ⟨u l, hu_A l⟩ * ⟨β l j i, hβ_A l j i⟩ := by
          apply Subtype.ext
          change β l j i₁ * β l j i₂ = A.subtype _
          rw [map_sum]
          have h1 : ∀ i : Fin m, A.subtype ((pA i).eval ⟨u l, hu_A l⟩ * ⟨β l j i, hβ_A l j i⟩) =
              ((e.repr (e i₁ * e i₂) i).eval (u l)) * β l j i := fun i ↦ by
            rw [map_mul, ← Polynomial.eval_map_apply, hpA_Ω i]; rfl
          simp_rw [h1]; exact hmul_ev l j i₁ i₂
        have hσ := congrArg σ hA
        rw [map_mul, map_sum] at hσ
        rw [hσ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, ← Polynomial.eval_map_apply, hpA_k i, hmul_eq i₁ i₂]
      · intro j
        choose pA hpA_Ω hpA_k using hε_lift l j
        have hA : ∑ i : Fin m, (pA i).eval ⟨u l, hu_A l⟩ * ⟨β l j i, hβ_A l j i⟩ = (1 : A) := by
          apply Subtype.ext
          change A.subtype _ = 1
          rw [map_sum]
          have h1 : ∀ i : Fin m, A.subtype ((pA i).eval ⟨u l, hu_A l⟩ * ⟨β l j i, hβ_A l j i⟩) =
              ((e.repr (ε l j) i).eval (u l)) * β l j i := fun i ↦ by
            rw [map_mul, ← Polynomial.eval_map_apply, hpA_Ω i]; rfl
          simp_rw [h1]; exact hε_ev l j
        have hσ := congrArg σ hA
        rw [map_sum, map_one] at hσ
        rw [← hσ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, ← Polynomial.eval_map_apply, hpA_k i]
    choose Q_fib hQ_inj hQ_ord hQ_exh hε_unit using hfib_spec
    -- Transfer `f_Ω`, `f'_Ω`, `q_pole`, and `f_Ω a * f_Ω b`
    choose f_k hf_mem hf_val hf_lift using fun a : Fin g ↦ hmap_R (f_Ω a)
      (fun c hc ↦ hsec_in c (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_univ a, Finset.mem_union_left _ (Finset.mem_union_left _ hc)⟩)))
    choose f'_k hf'_mem hf'_val _ using fun a : Fin g ↦ hmap_Rinf (f'_Ω a)
      (fun c hc ↦ hsec_in c (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_univ a, Finset.mem_union_left _ (Finset.mem_union_right _ hc)⟩)))
    choose q_pole_k hqpole_mem hqpole_val _ using fun l j a ↦ hmap_R (q_pole l j a)
      (fun c hc ↦ hsec_in c (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_univ a, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l,
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hc⟩⟩)⟩)))
    choose prod_k hprod_mem hprod_val hprod_lift using fun a b : Fin g ↦
      hmap_R (f_Ω a * f_Ω b) (fun c hc ↦ hsec_in c (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_biUnion.mpr
          ⟨b, Finset.mem_univ b, Finset.mem_union_left _ hc⟩⟩)))
    have hprod_eq : ∀ a b : Fin g, prod_k a b = f_k a * f_k b := fun a b ↦ Subtype.ext (by
      change (prod_k a b : F_k) = (f_k a : F_k) * (f_k b : F_k)
      rw [hprod_val a b, hf_val a, hf_val b]
      have h1 : (⟨((f_Ω a * f_Ω b : R) : F), hprod_mem a b⟩ : S_A) =
          ⟨(f_Ω a : F), hf_mem a⟩ * ⟨(f_Ω b : F), hf_mem b⟩ := Subtype.ext rfl
      rw [h1, map_mul])
    have hf'_eq : ∀ a : Fin g, (f'_k a : F_k) = x_k⁻¹ ^ (2 * g - 2) * (f_k a : F_k) := fun a ↦ by
      rw [hf'_val a, hf_val a, ← hΦxinv, ← map_pow Φ, ← map_mul Φ]
      congr 1
    have hpole_k : ∀ (l : Fin L) (j : Fin m) (a : Fin g),
        ∃ q : R_k, ε_k l j ^ (ν l - μ l j) * f_k a =
          algebraMap (Polynomial k) R_k (Polynomial.X - Polynomial.C (u_k l)) ^ (ν l - μ l j) *
            q := by
      intro l j a
      obtain ⟨hul_mem, hΦul⟩ := hΦ_A ⟨u l, hu_A l⟩
      have hxu_mem : x - algebraMap Ω F (u l) ∈ S_A := S_A.sub_mem hx_mem hul_mem
      have hΦxu : Φ ⟨x - algebraMap Ω F (u l), hxu_mem⟩ = x_k - algebraMap k F_k (u_k l) := by
        have hsub : (⟨x - algebraMap Ω F (u l), hxu_mem⟩ : S_A) =
            ⟨x, hx_mem⟩ - ⟨algebraMap Ω F (u l), hul_mem⟩ := Subtype.ext rfl
        rw [hsub, map_sub, hΦx, hΦul]
      have hxu_R : ((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (u l)) : R) : F) =
          x - algebraMap Ω F (u l) := by
        have h1 := hXR (Polynomial.X - Polynomial.C (u l)) 1
        rw [Algebra.smul_def, mul_one, Subalgebra.coe_one, mul_one] at h1
        rw [h1, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      have hxu_Rk :
          ((algebraMap (Polynomial k) R_k (Polynomial.X - Polynomial.C (u_k l)) : R_k) : F_k) =
          x_k - algebraMap k F_k (u_k l) := by
        have h1 := hXRk (Polynomial.X - Polynomial.C (u_k l)) 1
        rw [Algebra.smul_def, mul_one, Subalgebra.coe_one, mul_one] at h1
        rw [h1, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      refine ⟨q_pole_k l j a, Subtype.ext ?_⟩
      change ((ε_k l j : F_k) ^ (ν l - μ l j)) * (f_k a : F_k) =
        (((algebraMap (Polynomial k) R_k (Polynomial.X - Polynomial.C (u_k l)) : R_k) : F_k) ^
          (ν l - μ l j)) * (q_pole_k l j a : F_k)
      rw [hε_val l j, hf_val a, hxu_Rk, hqpole_val l j a, ← hΦxu,
        ← map_pow Φ, ← map_mul Φ, ← map_pow Φ, ← map_mul Φ]
      congr 1; apply Subtype.ext
      change ((ε l j : F) ^ (ν l - μ l j)) * (f_Ω a : F) =
        ((x - algebraMap Ω F (u l)) ^ (ν l - μ l j)) * (q_pole l j a : F)
      have h := congrArg R.val (hq_pole l j a)
      rw [map_mul, map_pow, map_mul, map_pow] at h
      change ((ε l j : F) ^ (ν l - μ l j)) * (f_Ω a : F) =
        (((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (u l)) : R) : F) ^
          (ν l - μ l j)) * (q_pole l j a : F) at h
      rw [hxu_R] at h; exact h
    obtain ⟨hf_li, hT_iff_k⟩ := spec_sections_li_and_tensor_iff σ hXRk e e_k f_Ω f_k cols det_f
      hdet_f_eq hdet_f_ne (hbase_in _ (by simp [S_base])) (hbase_in _ (by simp [S_base])) hf_lift
      hD_prod_bound (fun a b i ↦ by
        obtain ⟨pA, hpA_Ω, hpA_k⟩ := hprod_lift a b i
        exact ⟨pA, hpA_Ω, hprod_eq a b ▸ hpA_k⟩)
      T hT_def (fun a b idx ↦ hS _ (hT_in a b idx))
    let T_k : Fin g → Fin g → Fin M → k := fun a b idx ↦ σ ⟨T a b idx, hS _ (hT_in a b idx)⟩
    exact specialize_canonical_divisor_and_tensor hFk hg_k hg1 hxk_tr hxk0 rfl rfl hXRk
      u_k huk_inj Q_fib hQ_inj hQ_ord hQ_exh ε_k hε_unit μ ν (fun _ ↦ rfl) hsum_ν
      f_k f'_k hf'_eq hpole_k hf_li T_k hT_iff_k

end CanonicalDivisorSpec

end AlgebraicGeometry
