module

public import PaperLib.InformationTheory.Coding.IrreducibleCyclicTrace
public import PaperLib.InformationTheory.Coding.PlessPowerMoments
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semiprimitive Irreducible Cyclic Codes over Quadratic Finite-Field Extensions

Classification of semiprimitive irreducible cyclic codes $\mathcal{C}_{n,\gamma} \le F^n$ over
a quadratic finite-field extension $E / F$ ($[E : F] = 2$, $q = \lvert F\rvert$, $\lvert E\rvert =
q^2$), where $\gamma \in E$ is a primitive $(\lvert E\rvert - 1)$-th root of unity,
$n \mid (\lvert E\rvert - 1)$ is positive, and $u \coloneqq \gcd(q + 1, (\lvert E\rvert - 1)/n)$:

1. **Non-degenerate semiprimitive regime ($u < q + 1$)**: injectivity of
   `irreducibleCyclicCodeword F n γ`, dimension $2$, codeword weight set $\{w_1, n\}$ with
   $w_1 = n(q + 1 - u)/(q + 1)$, multiplicities $A_{w_1} = (q^2 - 1)/u$ and
   $A_n = (q^2 - 1)(u - 1)/u$, closed-form weight enumerator polynomial, and $1$-weight ($u = 1$)
   vs. $2$-weight ($1 < u < q + 1$) classification.
2. **Degenerate repetition regime ($u = q + 1$)**: dimension $1$, constant nonzero weight $n$ with
   multiplicity $q - 1$, nonzero weight set $\{n\}$, $1$-weight property, and monomial equivalence
   with `TauCeti.repetitionCode F (Fin n)`.
3. **Concrete `[Nontrivial]` witness**: explicit instantiation on
   `AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])` over `ZMod 2` witnessing both $u = 1 < 3$ ($n = 3$)
   and $u = 3 = q + 1$ ($n = 1$).

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.CodingTheory

open Finset Polynomial _root_.CodingTheory PaperLib.InformationTheory.Coding

/-! ### 1. Quadratic trace zeros and root-of-unity periodicity -/

section QuadraticTrace

private lemma card_eq_sq {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hdeg : Module.finrank F E = 2) : Fintype.card E = Fintype.card F ^ 2 := by
  simpa [Nat.card_eq_fintype_card, hdeg] using Module.natCard_eq_pow_finrank (K := F) (V := E)

private lemma card_sub_one_eq_mul {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hdeg : Module.finrank F E = 2) :
    Fintype.card E - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [card_eq_sq hdeg]; zify [hq, Nat.one_le_pow 2 (Fintype.card F) hq]; ring

private lemma exists_pow_eq_of_ne_zero {E : Type*} [Field E] [Fintype E] {γ x : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) (hx : x ≠ 0) :
    ∃ b < Fintype.card E - 1, γ ^ b = x := by
  have hE : 1 < Fintype.card E := Fintype.one_lt_card
  have : NeZero (Fintype.card E - 1) := ⟨by omega⟩
  exact hγ.eq_pow_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x hx)

private lemma mem_range_algebraMap_iff_pow_card_eq
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] (x : E) :
    x ∈ Set.range (algebraMap F E) ↔ x ^ Fintype.card F = x := by
  rw [← IntermediateField.mem_bot (F := F) (E := E),
    ← IntermediateField.frobeniusPow_one (K := F) (L := E),
    IntermediateField.mem_frobeniusPow, pow_one, Nat.card_eq_fintype_card]

private lemma trace_eq_zero_iff_pow_card_eq_neg
    {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) (x : E) :
    Algebra.trace F E x = 0 ↔ x ^ Fintype.card F = -x := by
  have htr : algebraMap F E (Algebra.trace F E x) = x + x ^ Fintype.card F := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow F E x, hdeg, Nat.card_eq_fintype_card,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one]
  rw [← map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective, htr,
    add_comm, add_eq_zero_iff_eq_neg]

private lemma exists_int_trace_zpow_eq_zero_iff
    {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) :
    ∃ b₀ : ℤ, ∀ k : ℤ, Algebra.trace F E (γ ^ k) = 0 ↔
      ((Fintype.card F + 1 : ℕ) : ℤ) ∣ (k - b₀) := by
  have hker : 1 < Nat.card (LinearMap.ker (Algebra.trace F E)) := by
    rw [FiniteField.natCard_ker_trace, hdeg, Nat.card_eq_fintype_card]
    simpa using Fintype.one_lt_card (α := F)
  obtain ⟨⟨x₀, hx₀_mem⟩, hx₀_ne⟩ := @exists_ne _ (Finite.one_lt_card_iff_nontrivial.mp hker) 0
  have hx₀ : x₀ ≠ 0 := fun h ↦ hx₀_ne (Subtype.ext h)
  have hx₀_pow : x₀ ^ Fintype.card F = -x₀ := (trace_eq_zero_iff_pow_card_eq_neg hdeg x₀).mp hx₀_mem
  obtain ⟨b₀, _, rfl⟩ := exists_pow_eq_of_ne_zero hγ hx₀
  have hγ_ne : γ ≠ 0 := (hγ.isUnit (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)).ne_zero
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  refine ⟨(b₀ : ℤ), fun k ↦ ?_⟩
  have hmul : (γ ^ k) ^ Fintype.card F = -(γ ^ k) ↔
      (γ ^ (k - (b₀ : ℤ))) ^ Fintype.card F = γ ^ (k - (b₀ : ℤ)) := by
    rw [zpow_sub₀ hγ_ne, zpow_natCast, div_pow, hx₀_pow, div_neg, neg_eq_iff_eq_neg, ← neg_div]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (div_left_inj₀ (pow_ne_zero b₀ hγ_ne)).mp h⟩
  rw [trace_eq_zero_iff_pow_card_eq_neg hdeg (γ ^ k), hmul,
    ← mem_range_algebraMap_iff_pow_card_eq, mem_range_algebraMap_iff_pow_card_eq]
  conv_lhs =>
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card F), pow_succ, mul_left_eq_self₀,
      or_iff_left (zpow_ne_zero _ hγ_ne), ← zpow_natCast, ← zpow_mul, hγ.zpow_eq_one_iff_dvd,
      card_sub_one_eq_mul hdeg, Nat.cast_mul, mul_comm ((Fintype.card F - 1 : ℕ) : ℤ)]
  exact mul_dvd_mul_iff_right (by omega : ((Fintype.card F - 1 : ℕ) : ℤ) ≠ 0)

end QuadraticTrace

/-! ### 2. Modular congruence counting and arithmetic helpers -/

section CongruenceCounting

private lemma eq_of_fin_dvd_sub_of_coprime {q' s' : ℕ} (hcop : Nat.Coprime q' s') {d' : ℤ}
    {r₁ r₂ : Fin q'} (hr₁ : ((q' : ℕ) : ℤ) ∣ ((s' : ℤ) * ((r₁ : ℕ) : ℤ) - d'))
    (hr₂ : ((q' : ℕ) : ℤ) ∣ ((s' : ℤ) * ((r₂ : ℕ) : ℤ) - d')) : r₁ = r₂ := by
  have hdiff : ((q' : ℕ) : ℤ) ∣ (s' : ℤ) * (((r₁ : ℕ) : ℤ) - ((r₂ : ℕ) : ℤ)) := by
    convert dvd_sub hr₁ hr₂ using 1; ring
  have hdvd : q' ∣ s' * (((r₁ : ℕ) : ℤ) - ((r₂ : ℕ) : ℤ)).natAbs := by
    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp hdiff
  have hzero := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdvd) (by omega)
  ext; omega

private lemma int_dvd_sub_of_emod_eq {q : ℕ} {a b : ℤ} (h : a % q = b % q) :
    ((q : ℕ) : ℤ) ∣ a - b := by
  have h1 := Int.emod_def a q; have h2 := Int.emod_def b q; exact ⟨a / q - b / q, by linarith⟩

private lemma card_filter_dvd_sub_of_coprime_of_dvd {q' s' N : ℕ} (hq' : 0 < q')
    (hcop : Nat.Coprime q' s') (hdvd : q' ∣ N) (d' : ℤ) :
    ((Finset.univ : Finset (Fin N)).filter
      (fun i : Fin N ↦ ((q' : ℕ) : ℤ) ∣ ((s' : ℤ) * ((i : ℕ) : ℤ) - d'))).card = N / q' := by
  classical
  let f : Fin q' → Fin q' := fun r ↦ ⟨(s' * (r : ℕ)) % q', Nat.mod_lt _ hq'⟩
  have hinj : Function.Injective f := fun r₁ r₂ hfeq ↦
    eq_of_fin_dvd_sub_of_coprime hcop (d' := ((s' : ℤ) * (r₂ : ℕ)))
      (int_dvd_sub_of_emod_eq (by exact_mod_cast congrArg Fin.val hfeq)) ⟨0, by ring⟩
  have hq'_z : (0 : ℤ) < (q' : ℤ) := Nat.cast_pos.mpr hq'
  have hmod_nonneg : 0 ≤ d' % (q' : ℤ) := Int.emod_nonneg d' (ne_of_gt hq'_z)
  obtain ⟨r₀, hr₀⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩).2
    ⟨(d' % (q' : ℤ)).toNat, by have := Int.emod_lt_of_pos d' hq'_z; omega⟩
  have hr₀_dvd : ((q' : ℕ) : ℤ) ∣ ((s' : ℤ) * ((r₀ : ℕ) : ℤ) - d') :=
    int_dvd_sub_of_emod_eq (by
      have hfv := congrArg Fin.val hr₀; dsimp [f] at hfv
      zify [hmod_nonneg] at hfv ⊢; rw [Int.toNat_of_nonneg hmod_nonneg] at hfv; exact hfv)
  have hS : ((Finset.univ : Finset (Fin q')).filter
      (fun r : Fin q' ↦ ((q' : ℕ) : ℤ) ∣ ((s' : ℤ) * ((r : ℕ) : ℤ) - d'))).card = 1 :=
    Finset.card_eq_one.mpr ⟨r₀, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀_dvd⟩, fun r hr ↦
        eq_of_fin_dvd_sub_of_coprime hcop (Finset.mem_filter.mp hr).2 hr₀_dvd⟩⟩
  set m := N / q'; have hmN : m * q' = N := Nat.div_mul_cancel hdvd
  have hrew : ∀ x y : ℕ, (s' : ℤ) * (((x * q' + y : ℕ) : ℤ)) - d' =
      ((q' : ℕ) : ℤ) * ((s' : ℤ) * (x : ℤ)) + ((s' : ℤ) * (y : ℤ) - d') :=
    fun x y ↦ by push_cast; ring
  have hbij : ((Finset.univ : Finset (Fin N)).filter
      (fun i : Fin N ↦ ((q' : ℕ) : ℤ) ∣ ((s' : ℤ) * ((i : ℕ) : ℤ) - d'))).card =
      ((Finset.univ : Finset (Fin m)) ×ˢ ((Finset.univ : Finset (Fin q')).filter
        (fun r : Fin q' ↦ ((q' : ℕ) : ℤ) ∣ ((s' : ℤ) * ((r : ℕ) : ℤ) - d')))).card := by
    symm
    refine Finset.card_bij
      (fun (p : Fin m × Fin q') _ ↦ (⟨p.1.1 * q' + p.2.1,
        by nlinarith [p.1.2, p.2.2, hmN]⟩ : Fin N))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.mem_product, Finset.mem_filter] at hp
        rw [hrew]; exact dvd_add (dvd_mul_right _ _) hp.2.2⟩)
      (fun p₁ _ p₂ _ heq ↦ by
        have hval : p₁.1.1 * q' + p₁.2.1 = p₂.1.1 * q' + p₂.2.1 := congrArg Fin.val heq
        have hfst : p₁.1.1 = p₂.1.1 := by nlinarith [p₁.2.2, p₂.2.2]
        exact Prod.ext (Fin.ext hfst) (Fin.ext (by nlinarith [hfst])))
      (fun i hi ↦ by
        let j : Fin m := ⟨i.1 / q', Nat.div_lt_of_lt_mul (by rw [mul_comm, hmN]; exact i.2)⟩
        let r : Fin q' := ⟨i.1 % q', Nat.mod_lt _ hq'⟩
        have hjr : j.1 * q' + r.1 = i.1 := by dsimp [j, r]; rw [mul_comm, Nat.div_add_mod]
        refine ⟨(j, r), Finset.mem_product.mpr ⟨Finset.mem_univ j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩⟩, Fin.ext hjr⟩
        have hi' := (Finset.mem_filter.mp hi).2
        rw [← hjr, hrew] at hi'; exact (dvd_add_right (dvd_mul_right _ _)).mp hi')
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, hS, mul_one]

private lemma div_gcd_dvd_length {q N n : ℕ} (hq : 1 < q)
    (hN : N = (q - 1) * (q + 1)) (hn_dvd : n ∣ N) :
    (q + 1) / Nat.gcd (q + 1) (N / n) ∣ n := by
  set s := N / n; set u := Nat.gcd (q + 1) s
  have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left s (by omega)
  have hns : n * s = (q - 1) * (q + 1) := hN ▸ Nat.mul_div_cancel' hn_dvd
  have hu_q1 : (q + 1) / u * u = q + 1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hu_s : s / u * u = s := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hmul : n * (s / u) = (q - 1) * ((q + 1) / u) := Nat.eq_of_mul_eq_mul_right hu_pos <| by
    calc (n * (s / u)) * u = n * (s / u * u) := by ring
      _ = n * s := by rw [hu_s]
      _ = (q - 1) * (q + 1) := hns
      _ = (q - 1) * ((q + 1) / u * u) := by rw [hu_q1]
      _ = ((q - 1) * ((q + 1) / u)) * u := by ring
  exact (Nat.coprime_div_gcd_div_gcd hu_pos).dvd_of_dvd_mul_right ⟨q - 1, by rw [hmul, mul_comm]⟩

private lemma sub_div_div_gcd_eq_mul_sub_div {q s n : ℕ}
    (hdvd_n : (q + 1) / Nat.gcd (q + 1) s ∣ n) :
    n - n / ((q + 1) / Nat.gcd (q + 1) s) = n * (q + 1 - Nat.gcd (q + 1) s) / (q + 1) := by
  set u := Nat.gcd (q + 1) s
  have hu_le : u ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) (Nat.gcd_dvd_left _ _)
  set q' := (q + 1) / u; set m := n / q'
  have hmu : m * (q + 1) = n * u := by
    rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left (q + 1) s), ← mul_assoc, Nat.div_mul_cancel hdvd_n]
  have hmn : m ≤ n := Nat.div_le_self n q'
  have hmul : (n - m) * (q + 1) = n * (q + 1 - u) := by zify [hmn, hu_le] at hmu ⊢; linarith
  rw [← hmul, Nat.mul_div_cancel _ (Nat.succ_pos q)]

private lemma low_weight_pos_and_lt {q N n : ℕ} (hq : 1 < q) (hn_pos : 0 < n)
    (hN : N = (q - 1) * (q + 1)) (hn_dvd : n ∣ N)
    (hu_lt : Nat.gcd (q + 1) (N / n) < q + 1) :
    0 < n * (q + 1 - Nat.gcd (q + 1) (N / n)) / (q + 1) ∧
      n * (q + 1 - Nat.gcd (q + 1) (N / n)) / (q + 1) < n := by
  have hdvd_n : (q + 1) / Nat.gcd (q + 1) (N / n) ∣ n := div_gcd_dvd_length hq hN hn_dvd
  rw [← sub_div_div_gcd_eq_mul_sub_div hdvd_n]
  set q' := (q + 1) / Nat.gcd (q + 1) (N / n)
  have hu_q1 : q' * Nat.gcd (q + 1) (N / n) = q + 1 :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hq'_gt : 1 < q' := lt_of_mul_lt_mul_right
    (by rw [one_mul, hu_q1]; exact hu_lt : 1 * _ < q' * _) (Nat.zero_le _)
  have hm_pos : 0 < n / q' := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd_n)
    (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos q) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos q)))
  have hm_lt : n / q' < n := Nat.div_lt_self hn_pos hq'_gt
  exact ⟨Nat.sub_pos_of_lt hm_lt, Nat.sub_lt hn_pos hm_pos⟩

end CongruenceCounting

/-! ### 3. Non-degenerate semiprimitive regime (`u < q + 1`) -/

section SemiprimitiveCaseLt

private lemma hammingNorm_irreducibleCyclicCodeword_zpow
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    {n : ℕ} (hn_dvd : n ∣ Fintype.card E - 1) {b₀ : ℤ}
    (hb₀ : ∀ k : ℤ, Algebra.trace F E (γ ^ k) = 0 ↔
      ((Fintype.card F + 1 : ℕ) : ℤ) ∣ (k - b₀)) (b : ℕ) :
    hammingNorm (irreducibleCyclicCodeword F n γ (γ ^ b)) =
      if ((Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) : ℕ) : ℤ) ∣ ((b : ℤ) - b₀) then
        n * (Fintype.card F + 1 - Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n)) /
          (Fintype.card F + 1)
      else n := by
  classical
  set q := Fintype.card F; set N := Fintype.card E - 1; set s := N / n; set u := Nat.gcd (q + 1) s
  set d : ℤ := b₀ - (b : ℤ)
  let Z : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter
    (fun i : Fin n ↦ ((q + 1 : ℕ) : ℤ) ∣ ((s : ℤ) * ((i : ℕ) : ℤ) - d))
  have hnorm_add : hammingNorm (irreducibleCyclicCodeword F n γ (γ ^ b)) + Z.card = n := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i : Fin n ↦ irreducibleCyclicCodeword F n γ (γ ^ b) i ≠ 0)
    have hZ_eq : ((Finset.univ : Finset (Fin n)).filter
        (fun i : Fin n ↦ ¬ (irreducibleCyclicCodeword F n γ (γ ^ b) i ≠ 0))) = Z := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Z]
      rw [irreducibleCyclicCodeword_apply, ← pow_mul, ← pow_add, ← zpow_natCast,
        hb₀ (((b + s * (i : ℕ) : ℕ) : ℤ)),
        show ((b + s * (i : ℕ) : ℕ) : ℤ) - b₀ = (s : ℤ) * ((i : ℕ) : ℤ) - d by dsimp [d]; ring]
    rw [hZ_eq, Finset.card_univ, Fintype.card_fin] at hpart; exact hpart
  have hd_iff : ((u : ℕ) : ℤ) ∣ ((b : ℤ) - b₀) ↔ ((u : ℕ) : ℤ) ∣ d := by
    dsimp [d]; rw [← dvd_neg, neg_sub]
  by_cases hud : ((u : ℕ) : ℤ) ∣ ((b : ℤ) - b₀)
  · simp only [hud, ↓reduceIte]; obtain ⟨d', hd'⟩ := hd_iff.mp hud
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left s (by omega)
    have hdvd_n : (q + 1) / u ∣ n :=
      div_gcd_dvd_length Fintype.one_lt_card (card_sub_one_eq_mul hdeg) hn_dvd
    have hZ_eq' : Z = (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦
        (((q + 1) / u : ℕ) : ℤ) ∣ (((s / u : ℕ) : ℤ) * ((i : ℕ) : ℤ) - d')) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z]
      have hu_q1 : (u : ℤ) * (((q + 1) / u : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) := by
        exact_mod_cast (mul_comm u ((q + 1) / u)).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _))
      have hu_s : (u : ℤ) * (((s / u : ℕ) : ℤ)) = (s : ℤ) := by
        exact_mod_cast (mul_comm u (s / u)).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _))
      have hfactor : (s : ℤ) * ((i : ℕ) : ℤ) - d =
          (u : ℤ) * ((((s / u : ℕ) : ℤ) * ((i : ℕ) : ℤ) - d')) := by rw [hd', ← hu_s]; ring
      rw [← hu_q1, hfactor, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (ne_of_gt hu_pos))]
    have hZ_card : Z.card = n / ((q + 1) / u) := by
      rw [hZ_eq']
      exact card_filter_dvd_sub_of_coprime_of_dvd
        (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos q) (Nat.gcd_dvd_left _ _)) hu_pos)
        (Nat.coprime_div_gcd_div_gcd hu_pos) hdvd_n d'
    have _hZ_le : Z.card ≤ n := hZ_card ▸ Nat.div_le_self _ _
    rw [show hammingNorm (irreducibleCyclicCodeword F n γ (γ ^ b)) = n - Z.card by omega,
      hZ_card, sub_div_div_gcd_eq_mul_sub_div hdvd_n]
  · simp only [hud, ↓reduceIte]
    have hZ_card : Z.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ by
        have hi1 : ((u : ℕ) : ℤ) ∣ (s : ℤ) * ((i : ℕ) : ℤ) :=
          dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) ((i : ℕ) : ℤ)
        have hi2 : ((u : ℕ) : ℤ) ∣ (s : ℤ) * ((i : ℕ) : ℤ) - d :=
          dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) h
        have hid : ((u : ℕ) : ℤ) ∣ d := by simpa using dvd_sub hi1 hi2
        exact hud (hd_iff.mpr hid))
    omega

/-- When `u = Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1`, the
irreducible cyclic codeword map `irreducibleCyclicCodeword F n γ` is injective. -/
theorem irreducibleCyclicCodeword_injective_of_gcd_lt
    {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n) (hn_dvd : n ∣ Fintype.card E - 1)
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1) :
    Function.Injective (irreducibleCyclicCodeword F n γ) := by
  classical
  rw [injective_iff_map_eq_zero]; intro β hβ0; by_contra hβ_ne
  obtain ⟨b₀, hb₀⟩ := exists_int_trace_zpow_eq_zero_iff hdeg hγ
  obtain ⟨b, _, rfl⟩ := exists_pow_eq_of_ne_zero hγ hβ_ne
  have hnorm := hammingNorm_irreducibleCyclicCodeword_zpow hdeg hn_dvd hb₀ b
  rw [hβ0, hammingNorm_zero] at hnorm
  have hlow := low_weight_pos_and_lt (Fintype.one_lt_card (α := F)) hn_pos
    (card_sub_one_eq_mul hdeg) hn_dvd hu
  split_ifs at hnorm <;> omega

/-- When `u = Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1`, the
irreducible cyclic code `irreducibleCyclicCode F n γ` has dimension `2` over `F`. -/
theorem finrank_irreducibleCyclicCode_of_gcd_lt
    {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n) (hn_dvd : n ∣ Fintype.card E - 1)
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1) :
    Module.finrank F (irreducibleCyclicCode F n γ) = 2 := by
  have hinj := irreducibleCyclicCodeword_injective_of_gcd_lt hdeg hγ hn_pos hn_dvd hu
  rw [irreducibleCyclicCode_def, TauCeti.cyclicEvalCode_def, ← irreducibleCyclicCodeword_def,
    ← (LinearEquiv.ofInjective (irreducibleCyclicCodeword F n γ) hinj).finrank_eq, hdeg]

/-- For any divisor `n ∣ Fintype.card E - 1` and nonzero `β : E`, the Hamming norm of
`irreducibleCyclicCodeword F n γ β` is either
`n * (Fintype.card F + 1 - u) / (Fintype.card F + 1)` or `n`, where
`u = Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n)`. -/
theorem hammingNorm_irreducibleCyclicCodeword_of_gcd_lt
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_dvd : n ∣ Fintype.card E - 1) {β : E} (hβ : β ≠ 0) :
    let u := Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n)
    hammingNorm (irreducibleCyclicCodeword F n γ β) =
        n * (Fintype.card F + 1 - u) / (Fintype.card F + 1) ∨
      hammingNorm (irreducibleCyclicCodeword F n γ β) = n := by
  dsimp only
  obtain ⟨b₀, hb₀⟩ := exists_int_trace_zpow_eq_zero_iff hdeg hγ
  obtain ⟨b, _, rfl⟩ := exists_pow_eq_of_ne_zero hγ hβ
  have hnorm := hammingNorm_irreducibleCyclicCodeword_zpow hdeg hn_dvd hb₀ b
  split_ifs at hnorm
  · exact Or.inl hnorm
  · exact Or.inr hnorm

private lemma weightDistribution_low_and_full_of_gcd_lt
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n) (hn_dvd : n ∣ Fintype.card E - 1)
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1) :
    let u := Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n)
    (irreducibleCyclicCode F n γ : Set (Fin n → F)).weightDistribution
        (n * (Fintype.card F + 1 - u) / (Fintype.card F + 1)) =
      (Fintype.card F ^ 2 - 1) / u ∧
    (irreducibleCyclicCode F n γ : Set (Fin n → F)).weightDistribution n =
      (Fintype.card F ^ 2 - 1) * (u - 1) / u := by
  classical
  dsimp only; set N := Fintype.card E - 1; set u := Nat.gcd (Fintype.card F + 1) (N / n)
  set w₁ := n * (Fintype.card F + 1 - u) / (Fintype.card F + 1)
  have hinj := irreducibleCyclicCodeword_injective_of_gcd_lt hdeg hγ hn_pos hn_dvd hu
  have hcard_wd : ∀ w, 0 < w →
      (irreducibleCyclicCode F n γ : Set (Fin n → F)).weightDistribution w =
        ((Finset.univ : Finset (Fin N)).filter (fun b : Fin N ↦
          hammingNorm (irreducibleCyclicCodeword F n γ (γ ^ (b : ℕ))) = w)).card := by
    intro w hw; rw [Set.weightDistribution_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]; symm
    refine Fintype.card_of_bijective (f := fun b ↦
      ⟨irreducibleCyclicCodeword F n γ (γ ^ (b.1 : ℕ)),
        ⟨irreducibleCyclicCodeword_mem_irreducibleCyclicCode F n γ _,
          (Finset.mem_filter.mp b.2).2⟩⟩) ⟨fun b₁ b₂ heq ↦
      Subtype.ext (Fin.ext (hγ.pow_inj b₁.1.2 b₂.1.2 (hinj (congrArg Subtype.val heq)))),
      fun ⟨v, ⟨hv, hvw⟩⟩ ↦ by
        rcases mem_irreducibleCyclicCode_iff.mp hv with ⟨β, rfl⟩
        have hβ : β ≠ 0 := by rintro rfl; rw [map_zero, hammingNorm_zero] at hvw; omega
        obtain ⟨b, hb_lt, rfl⟩ := exists_pow_eq_of_ne_zero hγ hβ
        exact ⟨⟨⟨b, hb_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩, rfl⟩⟩
  have hlow := low_weight_pos_and_lt (Fintype.one_lt_card (α := F)) hn_pos
    (card_sub_one_eq_mul hdeg) hn_dvd hu
  obtain ⟨b₀, hb₀⟩ := exists_int_trace_zpow_eq_zero_iff hdeg hγ
  have hne : w₁ ≠ n := ne_of_lt hlow.2
  have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have hu_dvd_N : u ∣ N := by
    dsimp [N, u]; rw [card_sub_one_eq_mul hdeg]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hfilter_low : ((Finset.univ : Finset (Fin N)).filter
      (fun b : Fin N ↦ hammingNorm (irreducibleCyclicCodeword F n γ (γ ^ (b : ℕ))) = w₁)) =
      ((Finset.univ : Finset (Fin N)).filter
        (fun b : Fin N ↦ ((u : ℕ) : ℤ) ∣ (((b : ℕ) : ℤ) - b₀))) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hammingNorm_irreducibleCyclicCodeword_zpow hdeg hn_dvd hb₀ (b : ℕ)]
    split_ifs with hdvd
    · exact iff_of_true rfl hdvd
    · exact iff_of_false hne.symm hdvd
  have hfilter_full : ((Finset.univ : Finset (Fin N)).filter
      (fun b : Fin N ↦ hammingNorm (irreducibleCyclicCodeword F n γ (γ ^ (b : ℕ))) = n)) =
      ((Finset.univ : Finset (Fin N)).filter
        (fun b : Fin N ↦ ¬ (((u : ℕ) : ℤ) ∣ (((b : ℕ) : ℤ) - b₀)))) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hammingNorm_irreducibleCyclicCodeword_zpow hdeg hn_dvd hb₀ (b : ℕ)]
    split_ifs with hdvd
    · exact iff_of_false hne (not_not.mpr hdvd)
    · exact iff_of_true rfl hdvd
  have hcard_low : ((Finset.univ : Finset (Fin N)).filter
      (fun b : Fin N ↦ ((u : ℕ) : ℤ) ∣ (((b : ℕ) : ℤ) - b₀))).card = N / u := by
    simpa only [Nat.cast_one, one_mul] using
      card_filter_dvd_sub_of_coprime_of_dvd hu_pos (Nat.coprime_one_right u) hu_dvd_N b₀
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun b : Fin N ↦ ((u : ℕ) : ℤ) ∣ (((b : ℕ) : ℤ) - b₀))
  rw [hcard_low, Finset.card_univ, Fintype.card_fin] at hpart
  have hdiv_sub : N - N / u = N * (u - 1) / u := by
    have hNu : N / u * u = N := Nat.div_mul_cancel hu_dvd_N
    have hmul : (N - N / u) * u = N * (u - 1) := by
      zify [Nat.div_le_self N u, hu_pos] at hNu ⊢; linarith
    rw [← hmul, Nat.mul_div_cancel _ hu_pos]
  refine ⟨?_, ?_⟩
  · rw [hcard_wd w₁ hlow.1, hfilter_low, hcard_low]; dsimp [N]; rw [card_eq_sq hdeg]
  · rw [hcard_wd n hn_pos, hfilter_full, show ((Finset.univ : Finset (Fin N)).filter
        (fun b : Fin N ↦ ¬ (((u : ℕ) : ℤ) ∣ (((b : ℕ) : ℤ) - b₀)))).card =
        N * (u - 1) / u by omega]
    dsimp [N]; rw [card_eq_sq hdeg]

/-- When `u = Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1`, the
multiplicity of the low weight `n * (Fintype.card F + 1 - u) / (Fintype.card F + 1)` in
`irreducibleCyclicCode F n γ` equals `(Fintype.card F ^ 2 - 1) / u`. -/
theorem weightDistribution_irreducibleCyclicCode_low_of_gcd_lt
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n) (hn_dvd : n ∣ Fintype.card E - 1)
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1) :
    let u := Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n)
    (irreducibleCyclicCode F n γ : Set (Fin n → F)).weightDistribution
        (n * (Fintype.card F + 1 - u) / (Fintype.card F + 1)) =
      (Fintype.card F ^ 2 - 1) / u :=
  (weightDistribution_low_and_full_of_gcd_lt hdeg hγ hn_pos hn_dvd hu).1

/-- When `u = Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1`, the
multiplicity of the full weight `n` in `irreducibleCyclicCode F n γ` equals
`(Fintype.card F ^ 2 - 1) * (u - 1) / u`. -/
theorem weightDistribution_irreducibleCyclicCode_full_of_gcd_lt
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n) (hn_dvd : n ∣ Fintype.card E - 1)
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1) :
    let u := Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n)
    (irreducibleCyclicCode F n γ : Set (Fin n → F)).weightDistribution n =
      (Fintype.card F ^ 2 - 1) * (u - 1) / u :=
  (weightDistribution_low_and_full_of_gcd_lt hdeg hγ hn_pos hn_dvd hu).2

private lemma nonzeroWeights_subset_pair_of_gcd_lt
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_dvd : n ∣ Fintype.card E - 1) :
    let u := Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n)
    nonzeroWeights (irreducibleCyclicCode F n γ : Set (Fin n → F)) ⊆
      {n * (Fintype.card F + 1 - u) / (Fintype.card F + 1), n} := by
  dsimp only; intro w hw
  rw [mem_nonzeroWeights_iff, Set.weightDistribution_ne_zero_iff (Set.toFinite _)] at hw
  rcases hw with ⟨hw0, v, hv, hvw⟩; rcases mem_irreducibleCyclicCode_iff.mp hv with ⟨β, rfl⟩
  have hβ : β ≠ 0 := by rintro rfl; rw [map_zero, hammingNorm_zero] at hvw; exact hw0 hvw.symm
  rcases hammingNorm_irreducibleCyclicCodeword_of_gcd_lt hdeg hγ hn_dvd hβ with h1 | h2
  · simp [← hvw, h1]
  · simp [← hvw, h2]

/-- When `u = Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1`, the
weight enumerator polynomial of `irreducibleCyclicCode F n γ` equals
`1 + C ((Fintype.card F ^ 2 - 1) / u) * X ^ (n * (Fintype.card F + 1 - u) / (Fintype.card F + 1)) +
C ((Fintype.card F ^ 2 - 1) * (u - 1) / u) * X ^ n`. -/
theorem weightPolynomial_irreducibleCyclicCode_of_gcd_lt
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n) (hn_dvd : n ∣ Fintype.card E - 1)
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1) :
    let u := Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n)
    (irreducibleCyclicCode F n γ : Set (Fin n → F)).weightPolynomial =
      1 +
        Polynomial.C (((Fintype.card F ^ 2 - 1) / u : ℕ) : ℤ) *
          Polynomial.X ^ (n * (Fintype.card F + 1 - u) / (Fintype.card F + 1)) +
        Polynomial.C (((Fintype.card F ^ 2 - 1) * (u - 1) / u : ℕ) : ℤ) *
          Polynomial.X ^ n := by
  dsimp only
  have hlow := low_weight_pos_and_lt (Fintype.one_lt_card (α := F)) hn_pos
    (card_sub_one_eq_mul hdeg) hn_dvd hu
  obtain ⟨hA_low, hA_full⟩ := weightDistribution_low_and_full_of_gcd_lt hdeg hγ hn_pos hn_dvd hu
  rw [weightPolynomial_of_nonzeroWeights_subset_pair (irreducibleCyclicCode F n γ).zero_mem
      (ne_of_gt hlow.1) (ne_of_gt hn_pos) (ne_of_lt hlow.2)
      (nonzeroWeights_subset_pair_of_gcd_lt hdeg hγ hn_dvd),
    hA_low, hA_full, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- When `Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = 1`,
`irreducibleCyclicCode F n γ` is a `1`-weight code. -/
theorem isMWeightCode_irreducibleCyclicCode_of_gcd_eq_one
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n) (hn_dvd : n ∣ Fintype.card E - 1)
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = 1) :
    IsMWeightCode (irreducibleCyclicCode F n γ : Set (Fin n → F)) 1 := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hu_lt : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1 := by
    omega
  have hlow := low_weight_pos_and_lt (Fintype.one_lt_card (α := F)) hn_pos
    (card_sub_one_eq_mul hdeg) hn_dvd hu_lt
  obtain ⟨hA_low, hA_full⟩ := weightDistribution_low_and_full_of_gcd_lt hdeg hγ hn_pos hn_dvd hu_lt
  set w₁ := n * (Fintype.card F + 1 -
    Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n)) / (Fintype.card F + 1)
  have hnz_eq : nonzeroWeights (irreducibleCyclicCode F n γ : Set (Fin n → F)) = {w₁} := by
    refine Finset.Subset.antisymm (fun w hw ↦ ?_) (Finset.singleton_subset_iff.mpr ?_)
    · rcases Finset.mem_insert.mp (nonzeroWeights_subset_pair_of_gcd_lt hdeg hγ hn_dvd hw) with
        rfl | hwn
      · exact Finset.mem_singleton_self _
      · rw [Finset.mem_singleton.mp hwn, mem_nonzeroWeights_iff, hA_full, hu,
          Nat.sub_self, mul_zero, Nat.zero_div] at hw
        exact absurd rfl hw.2
    · rw [mem_nonzeroWeights_iff, hA_low, hu, Nat.div_one]
      have : 1 < Fintype.card F ^ 2 := by nlinarith [Fintype.one_lt_card (α := F)]
      exact ⟨ne_of_gt hlow.1, by omega⟩
  rw [isMWeightCode_iff, hnz_eq, Finset.card_singleton]

/-- When `1 < u` and `u < Fintype.card F + 1` for
`u = Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n)`, `irreducibleCyclicCode F n γ` is a
`2`-weight code. -/
theorem isMWeightCode_irreducibleCyclicCode_of_one_lt_gcd_lt
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n) (hn_dvd : n ∣ Fintype.card E - 1)
    (hu_gt : 1 < Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n))
    (hu_lt : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) < Fintype.card F + 1) :
    IsMWeightCode (irreducibleCyclicCode F n γ : Set (Fin n → F)) 2 := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hlow := low_weight_pos_and_lt hq1 hn_pos (card_sub_one_eq_mul hdeg) hn_dvd hu_lt
  obtain ⟨hA_low, hA_full⟩ := weightDistribution_low_and_full_of_gcd_lt hdeg hγ hn_pos hn_dvd hu_lt
  set u := Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n)
  set w₁ := n * (Fintype.card F + 1 - u) / (Fintype.card F + 1)
  have hu_le_sq : u ≤ Fintype.card F ^ 2 - 1 := by
    have hsq : Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
      rw [← card_eq_sq hdeg, card_sub_one_eq_mul hdeg]
    have hq1_le : Fintype.card F + 1 ≤ Fintype.card F ^ 2 - 1 :=
      hsq ▸ Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hnz_eq : nonzeroWeights (irreducibleCyclicCode F n γ : Set (Fin n → F)) = {w₁, n} := by
    refine Finset.Subset.antisymm (nonzeroWeights_subset_pair_of_gcd_lt hdeg hγ hn_dvd) ?_
    intro w hw; rw [mem_nonzeroWeights_iff]
    rcases Finset.mem_insert.mp hw with rfl | hwn
    · exact ⟨ne_of_gt hlow.1, by rw [hA_low]; exact ne_of_gt (Nat.div_pos hu_le_sq (by omega))⟩
    · rw [Finset.mem_singleton.mp hwn, hA_full]
      have hle : u ≤ (Fintype.card F ^ 2 - 1) * (u - 1) := by
        calc u = u * 1 := (mul_one u).symm
          _ ≤ (Fintype.card F ^ 2 - 1) * (u - 1) := Nat.mul_le_mul hu_le_sq (by omega)
      exact ⟨ne_of_gt hn_pos, ne_of_gt (Nat.div_pos hle (by omega))⟩
  rw [isMWeightCode_iff, hnz_eq, Finset.card_pair (ne_of_lt hlow.2)]

end SemiprimitiveCaseLt

/-! ### 4. Degenerate repetition regime (`u = q + 1`) -/

section SemiprimitiveCaseEq

private lemma exists_ne_zero_irreducibleCyclicCode_eq_span_of_gcd_eq
    {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) {n : ℕ}
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = Fintype.card F + 1) :
    ∃ a : F, a ≠ 0 ∧
      irreducibleCyclicCode F n γ = Submodule.span F {fun i : Fin n ↦ a ^ (i : ℕ)} := by
  set s := (Fintype.card E - 1) / n
  obtain ⟨k, hk⟩ : Fintype.card F + 1 ∣ s := hu ▸ Nat.gcd_dvd_right _ _
  have hpow_sub : (γ ^ s) ^ (Fintype.card F - 1) = 1 := by
    have hexp : s * (Fintype.card F - 1) = (Fintype.card E - 1) * k := by
      rw [hk, card_sub_one_eq_mul hdeg]; ring
    rw [← pow_mul, hexp, pow_mul, hγ.pow_eq_one, one_pow]
  obtain ⟨a, ha⟩ : γ ^ s ∈ Set.range (algebraMap F E) := by
    rw [mem_range_algebraMap_iff_pow_card_eq, ← Nat.sub_add_cancel Fintype.card_pos,
      pow_succ, hpow_sub, one_mul]
  have hγ_ne : γ ≠ 0 := (hγ.isUnit (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)).ne_zero
  have ha_ne : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact pow_ne_zero s hγ_ne ha.symm
  have hword : ∀ β : E,
      irreducibleCyclicCodeword F n γ β =
        Algebra.trace F E β • (fun i : Fin n ↦ a ^ (i : ℕ)) := fun β ↦ by
    ext i; rw [irreducibleCyclicCodeword_apply, Pi.smul_apply, smul_eq_mul, ← ha, ← map_pow,
      mul_comm β, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  refine ⟨a, ha_ne, ?_⟩; ext v; rw [mem_irreducibleCyclicCode_iff, Submodule.mem_span_singleton]
  refine ⟨fun ⟨β, hβ⟩ ↦ ⟨Algebra.trace F E β, hβ ▸ (hword β).symm⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨β, hβ⟩ := FiniteField.trace_surjective (K := F) (L := E) c
  exact ⟨β, by rw [hword, hβ, hc]⟩

/-- When `Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = Fintype.card F + 1`,
`irreducibleCyclicCode F n γ` has dimension `1` over `F`. -/
theorem finrank_irreducibleCyclicCode_of_gcd_eq
    {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n)
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = Fintype.card F + 1) :
    Module.finrank F (irreducibleCyclicCode F n γ) = 1 := by
  obtain ⟨a, _, hspan⟩ := exists_ne_zero_irreducibleCyclicCode_eq_span_of_gcd_eq hdeg hγ hu
  have hv_ne : (fun i : Fin n ↦ a ^ (i : ℕ)) ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 ⟨0, hn_pos⟩; simp at h00
  rw [hspan, finrank_span_singleton hv_ne]

/-- When `Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = Fintype.card F + 1`,
`irreducibleCyclicCode F n γ` has `Fintype.card F - 1` codewords of weight `n` and `0` codewords of
weight `i` for all `1 ≤ i ≠ n`. -/
theorem weightDistribution_irreducibleCyclicCode_of_gcd_eq
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n)
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = Fintype.card F + 1) :
    (irreducibleCyclicCode F n γ : Set (Fin n → F)).weightDistribution n = Fintype.card F - 1 ∧
      ∀ i, 1 ≤ i → i ≠ n →
        (irreducibleCyclicCode F n γ : Set (Fin n → F)).weightDistribution i = 0 := by
  obtain ⟨a, ha_ne, hspan⟩ := exists_ne_zero_irreducibleCyclicCode_eq_span_of_gcd_eq hdeg hγ hu
  have hconst_wt : ∀ x ∈ (irreducibleCyclicCode F n γ : Set (Fin n → F)), x ≠ 0 →
      hammingNorm x = n := by
    intro x hx hx0; rw [SetLike.mem_coe, hspan, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    have hc_ne : c ≠ 0 := by rintro rfl; exact hx0 (zero_smul _ _)
    have hno_zero : ∀ i : Fin n, (c • fun j : Fin n ↦ a ^ (j : ℕ)) i ≠ 0 := fun i ↦
      mul_ne_zero hc_ne (pow_ne_zero (i : ℕ) ha_ne)
    rw [hammingNorm, Finset.filter_true_of_mem (fun i _ ↦ hno_zero i), Finset.card_univ,
      Fintype.card_fin]
  have hcard : Nat.card (irreducibleCyclicCode F n γ) = Fintype.card F := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := irreducibleCyclicCode F n γ),
      Nat.card_eq_fintype_card, finrank_irreducibleCyclicCode_of_gcd_eq hdeg hγ hn_pos hu, pow_one]
  have hwd :=
    TauCeti.weightDistribution_eq_of_constant_weight (Set.toFinite _) (Submodule.zero_mem _)
      hconst_wt
  refine ⟨?_, fun i hi1 hin ↦ ?_⟩
  · rw [hwd n]; simp only [ne_of_gt hn_pos, ↓reduceIte, SetLike.coe_sort_coe, hcard]
  · rw [hwd i]; simp only [show i ≠ 0 by omega, hin, ↓reduceIte]

/-- When `Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = Fintype.card F + 1`, the set
of nonzero weights of `irreducibleCyclicCode F n γ` is `{n}`. -/
theorem nonzeroWeights_irreducibleCyclicCode_of_gcd_eq
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n)
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = Fintype.card F + 1) :
    nonzeroWeights (irreducibleCyclicCode F n γ : Set (Fin n → F)) = {n} := by
  obtain ⟨hAn, hAi⟩ := weightDistribution_irreducibleCyclicCode_of_gcd_eq hdeg hγ hn_pos hu
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  ext i; rw [mem_nonzeroWeights_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hi0, hA⟩ ↦ by by_contra hin; exact hA (hAi i (by omega) hin), ?_⟩
  rintro rfl; exact ⟨ne_of_gt hn_pos, by rw [hAn]; omega⟩

/-- When `Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = Fintype.card F + 1`,
`irreducibleCyclicCode F n γ` is a `1`-weight code. -/
theorem isMWeightCode_irreducibleCyclicCode_of_gcd_eq
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    {n : ℕ} (hn_pos : 0 < n)
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = Fintype.card F + 1) :
    IsMWeightCode (irreducibleCyclicCode F n γ : Set (Fin n → F)) 1 := by
  rw [isMWeightCode_iff, nonzeroWeights_irreducibleCyclicCode_of_gcd_eq hdeg hγ hn_pos hu,
    Finset.card_singleton]

/-- When `Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = Fintype.card F + 1`,
`irreducibleCyclicCode F n γ` is monomially equivalent to the repetition code
`TauCeti.repetitionCode F (Fin n)`. -/
theorem isMonomialEquivalent_irreducibleCyclicCode_repetitionCode_of_gcd_eq
    {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {n : ℕ} {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1))
    (hu : Nat.gcd (Fintype.card F + 1) ((Fintype.card E - 1) / n) = Fintype.card F + 1) :
    TauCeti.IsMonomialEquivalent (irreducibleCyclicCode F n γ)
      (TauCeti.repetitionCode F (Fin n)) := by
  obtain ⟨a, ha_ne, hspan⟩ := exists_ne_zero_irreducibleCyclicCode_eq_span_of_gcd_eq hdeg hγ hu
  let u : Fin n → Fˣ := fun i ↦ (Units.mk0 a ha_ne)⁻¹ ^ (i : ℕ)
  have hmap : ∀ c : F,
      TauCeti.monomialEquiv u (Equiv.refl (Fin n)) (c • fun i : Fin n ↦ a ^ (i : ℕ)) =
        Function.const (Fin n) c := fun c ↦ by
    ext i
    simp only [TauCeti.monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply, Pi.smul_apply,
      smul_eq_mul, Function.const_apply, u, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_mk0, inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero (i : ℕ) ha_ne), mul_one]
  rw [TauCeti.isMonomialEquivalent_iff]; refine ⟨u, Equiv.refl (Fin n), ?_⟩
  ext v; simp only [Submodule.mem_map, TauCeti.mem_repetitionCode, hspan,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨w, ⟨c, rfl⟩, rfl⟩; exact ⟨c, (hmap c).symm⟩
  · rintro ⟨c, rfl⟩; exact ⟨c • fun i : Fin n ↦ a ^ (i : ℕ), ⟨c, rfl⟩, hmap c⟩

end SemiprimitiveCaseEq

/-! ### 5. Concrete `[Nontrivial]` witness -/

section ConcreteWitness

private lemma irreducible_quadratic_of_no_roots {F : Type*} [Field F]
    (h : F[X]) (hdeg : h.natDegree = 2) (hmon : h.Monic) (hno : ∀ x : F, h.eval x ≠ 0) :
    Irreducible h := by
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hab, h0, mul_zero])
  have hdeg_sum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (Polynomial.eq_C_of_natDegree_eq_zero ha ▸ Polynomial.isUnit_C.mpr
      (Ne.isUnit fun h0 ↦ ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero])))
  · by_cases hb : b.natDegree = 0
    · exact Or.inr (Polynomial.eq_C_of_natDegree_eq_zero hb ▸ Polynomial.isUnit_C.mpr
        (Ne.isUnit fun h0 ↦ hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero])))
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have hlc : a.coeff 1 ≠ 0 := by
        simpa [Polynomial.leadingCoeff, ha1] using Polynomial.leadingCoeff_ne_zero.mpr ha0
      set r : F := -(a.coeff 0) * (a.coeff 1)⁻¹
      have hroot : a.eval r = 0 := by
        conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : a.natDegree ≤ 1)]
        simp only [eval_add, eval_mul, eval_C, eval_X, r]
        rw [mul_comm (a.coeff 1), mul_assoc, inv_mul_cancel₀ hlc, mul_one, neg_add_cancel]
      have hev := congrArg (Polynomial.eval r) hab
      rw [Polynomial.eval_mul, hroot, zero_mul] at hev; exact hno r hev

/-- Concrete `[Nontrivial]` witness over `ZMod 2` and `AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])`:
the adjoined root `γ` is a primitive cube root of unity (`|E| - 1 = 3`), witnessing both the
non-degenerate `1`-weight regime `u = 1 < 3` at `n = 3` (dimension `2`, weight polynomial
`1 + 3 X ^ 2`) and the degenerate repetition regime `u = 3 = q + 1` at `n = 1` (dimension `1`,
nonzero weight `{1}`, and monomial equivalence with `TauCeti.repetitionCode (ZMod 2) (Fin 1)`). -/
theorem exists_semiprimitiveCyclicCode_adjoinRoot :
    ∃ (h : (ZMod 2)[X]) (_ : Fact (Irreducible h)) (_ : Fintype (AdjoinRoot h))
      (γ : AdjoinRoot h),
      IsPrimitiveRoot γ (Fintype.card (AdjoinRoot h) - 1) ∧
      Module.finrank (ZMod 2) (irreducibleCyclicCode (ZMod 2) 3 γ) = 2 ∧
      (irreducibleCyclicCode (ZMod 2) 3 γ : Set (Fin 3 → ZMod 2)).weightDistribution 2 = 3 ∧
      (irreducibleCyclicCode (ZMod 2) 3 γ : Set (Fin 3 → ZMod 2)).weightDistribution 3 = 0 ∧
      (irreducibleCyclicCode (ZMod 2) 3 γ : Set (Fin 3 → ZMod 2)).weightPolynomial =
        1 + Polynomial.C 3 * Polynomial.X ^ 2 ∧
      IsMWeightCode (irreducibleCyclicCode (ZMod 2) 3 γ : Set (Fin 3 → ZMod 2)) 1 ∧
      Module.finrank (ZMod 2) (irreducibleCyclicCode (ZMod 2) 1 γ) = 1 ∧
      (irreducibleCyclicCode (ZMod 2) 1 γ : Set (Fin 1 → ZMod 2)).weightDistribution 1 = 1 ∧
      nonzeroWeights (irreducibleCyclicCode (ZMod 2) 1 γ : Set (Fin 1 → ZMod 2)) = {1} ∧
      IsMWeightCode (irreducibleCyclicCode (ZMod 2) 1 γ : Set (Fin 1 → ZMod 2)) 1 ∧
      TauCeti.IsMonomialEquivalent (irreducibleCyclicCode (ZMod 2) 1 γ)
        (TauCeti.repetitionCode (ZMod 2) (Fin 1)) := by
  let h : (ZMod 2)[X] := X ^ 2 + X + 1
  have hh_deg : h.natDegree = 2 := by dsimp [h]; compute_degree!
  have hh_mon : h.Monic := by dsimp [h]; monicity!
  have hno : ∀ x : ZMod 2, h.eval x ≠ 0 := fun x ↦ by
    dsimp [h]; simp only [eval_add, eval_pow, eval_X, eval_one]; fin_cases x <;> decide
  have hfact : Fact (Irreducible h) := ⟨irreducible_quadratic_of_no_roots h hh_deg hh_mon hno⟩
  let E := AdjoinRoot h
  have : FiniteDimensional (ZMod 2) E := hh_mon.finite_adjoinRoot
  have : Finite E := Module.finite_of_finite (ZMod 2)
  let instFin : Fintype E := Fintype.ofFinite E
  have hdeg : Module.finrank (ZMod 2) E = 2 :=
    ((AdjoinRoot.powerBasis hh_mon.ne_zero).finrank.trans
      (AdjoinRoot.powerBasis_dim hh_mon.ne_zero)).trans hh_deg
  have hcard : Fintype.card E = 4 := by
    simpa [Nat.card_eq_fintype_card, hdeg] using Module.natCard_eq_pow_finrank (K := ZMod 2) (V :=
      E)
  let γ : E := AdjoinRoot.root h
  have hroot : γ ^ 2 + γ + 1 = 0 := by simpa [h, γ] using AdjoinRoot.eval₂_root h
  have hpow3 : γ ^ 3 = 1 := by
    have hmul : (γ - 1) * (γ ^ 2 + γ + 1) = γ ^ 3 - 1 := by ring
    rw [hroot, mul_zero, eq_comm, sub_eq_zero] at hmul; exact hmul
  have hne1 : γ ≠ 1 := fun h1 ↦ by
    rw [h1] at hroot
    have h0 : algebraMap (ZMod 2) E (1 + 1 + 1) = 0 := by simpa using hroot
    rw [show (1 + 1 + 1 : ZMod 2) = 1 from rfl, map_one] at h0; exact one_ne_zero h0
  have hγ : IsPrimitiveRoot γ (Fintype.card E - 1) := by
    rw [hcard]; refine IsPrimitiveRoot.mk_of_lt γ (by decide) hpow3 fun l hl0 hl3 ↦ ?_
    rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl
    · simpa using hne1
    · intro h2
      have h13 : γ = γ ^ 3 := by
        calc γ = 1 * γ := (one_mul γ).symm
          _ = γ ^ 2 * γ := by rw [h2]
          _ = γ ^ 3 := (pow_succ γ 2).symm
      exact hne1 (h13.trans hpow3)
  have hn3 : 3 ∣ Fintype.card E - 1 := by rw [hcard]
  have hu3 : Nat.gcd (Fintype.card (ZMod 2) + 1) ((Fintype.card E - 1) / 3) = 1 := by
    rw [hcard, ZMod.card 2]; decide
  have hu3_lt : Nat.gcd (Fintype.card (ZMod 2) + 1) ((Fintype.card E - 1) / 3) <
      Fintype.card (ZMod 2) + 1 := by rw [hu3, ZMod.card 2]; decide
  have hu1 : Nat.gcd (Fintype.card (ZMod 2) + 1) ((Fintype.card E - 1) / 1) =
      Fintype.card (ZMod 2) + 1 := by rw [hcard, ZMod.card 2]; rfl
  have hlow :=
    weightDistribution_irreducibleCyclicCode_low_of_gcd_lt hdeg hγ (by decide) hn3 hu3_lt
  have hfull :=
    weightDistribution_irreducibleCyclicCode_full_of_gcd_lt hdeg hγ (by decide) hn3 hu3_lt
  have hwp := weightPolynomial_irreducibleCyclicCode_of_gcd_lt hdeg hγ (by decide) hn3 hu3_lt
  dsimp only at hlow hfull hwp; rw [hu3, ZMod.card 2] at hlow hfull hwp; norm_num at hlow hfull hwp
  refine ⟨h, hfact, instFin, γ, hγ,
    finrank_irreducibleCyclicCode_of_gcd_lt hdeg hγ (by decide) hn3 hu3_lt,
    hlow, hfull, hwp,
    isMWeightCode_irreducibleCyclicCode_of_gcd_eq_one hdeg hγ (by decide) hn3 hu3,
    finrank_irreducibleCyclicCode_of_gcd_eq hdeg hγ (by decide) hu1, ?_,
    nonzeroWeights_irreducibleCyclicCode_of_gcd_eq hdeg hγ (by decide) hu1,
    isMWeightCode_irreducibleCyclicCode_of_gcd_eq hdeg hγ (by decide) hu1,
    isMonomialEquivalent_irreducibleCyclicCode_repetitionCode_of_gcd_eq hdeg hγ hu1⟩
  simpa [ZMod.card 2] using
    (weightDistribution_irreducibleCyclicCode_of_gcd_eq hdeg hγ (by decide) hu1).1

end ConcreteWitness

end PaperLib.CodingTheory
