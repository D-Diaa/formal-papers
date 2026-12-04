module

public import PaperLib.FieldTheory.KummerExtension.RadicalExtension.TwoPowerKernel
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# Order Criterion for the Schinzel Kernel Generator and Totally Real Intersections

This module establishes Schinzel's order criterion determining when the kernel generator
`PaperLib.Algebra.schinzelKernelGen K Kbar ζ f` fails to be a `2 ^ f`-th power in `Kˣ`, and
relates this condition in characteristic `0` to the total reality of the cyclotomic intersection
`K ∩ ℚ(ζ_{2^∞})`:

1. **Order criterion (`PaperLib.Algebra.schinzelKernelGen_not_mem_powerSubgroup_iff`)**: for
   `(ringExpChar K).Coprime 2`, a coherent family `ζ : ℕ → Kbarˣ` of primitive `2 ^ t`-th roots of
   unity with `ζ 2 = ζ_4 ∉ Kˣ`, and `f ≥ 1`, `PaperLib.Algebra.schinzelKernelGen K Kbar ζ f` fails
   to lie in `(Kˣ) ^ (2 ^ f)` if and only if either
   `(f : ℕ∞) ≤ PaperLib.Algebra.twoPowerRealTraceLevel K Kbar ζ`, or `ringChar K = 0` and
   `ζ_{2^t} - ζ_{2^t}⁻¹ ∉ K` for all `t ≥ 2`.
2. **Infinite two-power cyclotomic subfield and total reality**: defines
   `PaperLib.Algebra.cyclotomic2Inf Kbar ζ : Subfield Kbar`, proves
   `PaperLib.Algebra.isTotallyReal_inf_cyclotomic2Inf_iff` characterizing total reality of
   `K ∩ ℚ(ζ_{2^∞})` via `ζ_{2^t} - ζ_{2^t}⁻¹ ∉ K` for all `t ≥ 2`, and deduces
   `PaperLib.Algebra.schinzelKernelGen_not_mem_powerSubgroup_iff_isTotallyReal`.

## Main declarations

* `PaperLib.Algebra.schinzelKernelGen_not_mem_powerSubgroup_iff`: order criterion for
  `PaperLib.Algebra.schinzelKernelGen`.
* `PaperLib.Algebra.cyclotomic2Inf`, `PaperLib.Algebra.cyclotomic2Inf_def`: the subfield generated
  over the prime subfield by a coherent family of `2 ^ t`-th roots of unity.
* `PaperLib.Algebra.isTotallyReal_inf_cyclotomic2Inf_iff`: equivalence between total reality of
  `K ∩ ℚ(ζ_{2^∞})` and non-membership of `ζ_{2^t} - ζ_{2^t}⁻¹` in `K` for all `t ≥ 2`.
* `PaperLib.Algebra.schinzelKernelGen_not_mem_powerSubgroup_iff_isTotallyReal`: order criterion
  phrased in terms of `NumberField.IsTotallyReal`.

## Source correspondence

* A. Schinzel, *Abelian binomials, power residues and exponential congruences*, Acta Arith. 32
  (1977), 245–274: order criterion for the two-power Kummer kernel generator and total reality of
  the two-power cyclotomic intersection.
-/

public section

open IntermediateField Polynomial

namespace PaperLib

namespace Algebra

section OrderCriterion

private lemma natCast_ne_zero_of_coprime {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (hchar : (ringExpChar K).Coprime n) : (n : K) ≠ 0 := by
  intro hn0
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0c
  · have hre : ringExpChar K = ringChar K := by rw [ringExpChar, max_eq_left hp.one_lt.le]
    rw [hre] at hchar
    exact hp.not_dvd_one (hchar.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (ringChar.dvd hn0))
  · have hdvd : ringChar K ∣ n := ringChar.dvd hn0
    rw [h0c, zero_dvd_iff] at hdvd
    exact NeZero.ne n hdvd

private lemma sq_eq_neg_one_of_isPrimitiveRoot_four {Kbar : Type*} [Field Kbar] {u : Kbarˣ}
    (hu : IsPrimitiveRoot (u : Kbar) 4) : u ^ 2 = -1 := by
  have hsq : ((u : Kbar) ^ 2) ^ 2 = 1 := by
    calc
      ((u : Kbar) ^ 2) ^ 2 = (u : Kbar) ^ 4 := by ring
      _ = 1 := hu.pow_eq_one
  rcases sq_eq_one_iff.mp hsq with h1 | hneg
  · exact absurd h1 (hu.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  · exact Units.ext (by simpa using hneg)

private lemma notMem_range_of_units_notMem {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {u : Kbarˣ} (hu : u ∉ (Units.map (algebraMap K Kbar : K →* Kbar)).range) :
    (u : Kbar) ∉ (algebraMap K Kbar).range := by
  rintro ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact u.ne_zero hc.symm
  exact hu ⟨Units.mk0 c hc0, Units.ext hc⟩

private lemma coherent_pow_two_pow {Kbar : Type*} [Field Kbar] {ζ : ℕ → Kbarˣ}
    (hstep : ∀ t, ζ (t + 1) ^ 2 = ζ t) (s k : ℕ) :
    ζ (s + k) ^ (2 ^ k) = ζ s := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, pow_succ', pow_mul, hstep (s + k), ih]

private lemma coherent_pow_half {Kbar : Type*} [Field Kbar] {ζ : ℕ → Kbarˣ}
    (hζ : ∀ t, IsPrimitiveRoot (ζ t : Kbar) (2 ^ t) ∧ ζ (t + 1) ^ 2 = ζ t)
    {t : ℕ} (ht : 1 ≤ t) :
    (ζ t : Kbar) ^ (2 ^ (t - 1)) = -1 := by
  have hsq : ((ζ t : Kbar) ^ (2 ^ (t - 1))) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel ht, (hζ t).1.pow_eq_one]
  refine (sq_eq_one_iff.mp hsq).resolve_left ?_
  exact (hζ t).1.pow_ne_one_of_pos_of_lt (Nat.two_pow_pos (t - 1)).ne'
    (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))

private lemma exists_order_two_pow_of_pow_two_pow_eq_one {G : Type*} [Monoid G]
    {g : G} {f : ℕ} (hg : g ^ (2 ^ f) = 1) :
    ∃ t ≤ f, orderOf g = 2 ^ t := by
  have hdvd : orderOf g ∣ 2 ^ f := orderOf_dvd_of_pow_eq_one hg
  rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
  exact hdvd

private lemma exists_odd_mul_mod_two_pow_eq_one (m t : ℕ) (hm : m % 2 = 1) :
    ∃ k : ℕ, (m * k) % (2 ^ t) = 1 % (2 ^ t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨1, by omega⟩
  · have hne : NeZero (2 ^ t) := ⟨(Nat.two_pow_pos t).ne'⟩
    have hcop : Nat.Coprime m (2 ^ t) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right t
    let u := ZMod.unitOfCoprime m hcop
    refine ⟨(u⁻¹ : ZMod (2 ^ t)).val, ?_⟩
    have hu : ((m * (u⁻¹ : ZMod (2 ^ t)).val : ℕ) : ZMod (2 ^ t)) =
        ((1 : ℕ) : ZMod (2 ^ t)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime m hcop, Nat.cast_one]
      exact Units.mul_inv u
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hu

private lemma exists_realTrace_div_zeta_four_mem_range_of_char_ne_zero
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (hchar0 : ringChar K ≠ 0) (hchar : (ringExpChar K).Coprime 2) (ζ_4 : Kbarˣ)
    (hζ4 : IsPrimitiveRoot (ζ_4 : Kbar) 4)
    (hζ4_notMem : ζ_4 ∉ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (ζ : ℕ → Kbarˣ)
    (hζ : ∀ t, IsPrimitiveRoot (ζ t : Kbar) (2 ^ t) ∧ ζ (t + 1) ^ 2 = ζ t)
    (hζ2 : ζ 2 = ζ_4) {w₀ : ℕ}
    (hw : twoPowerRealTraceLevel K Kbar ζ = (w₀ : ℕ)) :
    twoPowerRealTrace ζ (w₀ + 1) * (ζ_4 : Kbar)⁻¹ ∈ (algebraMap K Kbar).range := by
  have hζ4' : IsPrimitiveRoot (ζ 2 : Kbar) 4 := hζ2 ▸ hζ4
  classical
  obtain ⟨_, ⟨c₀, hc₀⟩⟩ := twoPowerRealTrace_mem_range_of_twoPowerRealTraceLevel_eq hζ4' hw
  have hnot := twoPowerRealTrace_succ_notMem_range_of_twoPowerRealTraceLevel_eq hw
  set p := ringChar K
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero K p).resolve_right hchar0
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP K p := ringChar.charP K
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  let : Algebra (ZMod p) K := ZMod.algebra K p
  let : Algebra (ZMod p) Kbar := ZMod.algebra Kbar p
  have : IsScalarTower (ZMod p) K Kbar :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have hc₀_alg : IsAlgebraic (ZMod p) c₀ := by
    have hpoly : ((Polynomial.X : Polynomial (ZMod p)) ^ (2 ^ w₀) - 1) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (1 : ZMod p) (Nat.two_pow_pos w₀).ne').ne_zero
    have hz_alg : IsAlgebraic (ZMod p) (ζ w₀ : Kbar) :=
      ⟨_, hpoly, by simp [(hζ w₀).1.pow_eq_one]⟩
    have hzi_alg : IsAlgebraic (ZMod p) ((ζ w₀ : Kbar)⁻¹) :=
      ⟨_, hpoly, by
        rw [map_sub, map_pow, Polynomial.aeval_X, map_one, inv_pow, (hζ w₀).1.pow_eq_one,
          inv_one, sub_self]⟩
    have hsum_alg : IsAlgebraic (ZMod p) (algebraMap K Kbar c₀) := by
      rw [hc₀, twoPowerRealTrace_apply]
      exact hz_alg.add hzi_alg
    exact (isAlgebraic_algebraMap_iff (algebraMap K Kbar).injective).mp hsum_alg
  let k := IntermediateField.adjoin (ZMod p) ({c₀} : Set K)
  have : FiniteDimensional (ZMod p) k :=
    IntermediateField.adjoin.finiteDimensional hc₀_alg.isIntegral
  have : Finite k := Module.finite_of_finite (ZMod p)
  let k' := k.map (IsScalarTower.toAlgHom (ZMod p) K Kbar)
  have : Finite k' := Finite.of_equiv k (IntermediateField.equivMap k _).toEquiv
  let _ : Fintype k' := Fintype.ofFinite k'
  set q := Fintype.card k'
  have hp2 : p ≠ 2 := fun h ↦ by
    have hre : ringExpChar K = p := by rw [ringExpChar, max_eq_left hp_prime.one_lt.le]
    rw [hre, h] at hchar
    exact absurd hchar (by decide)
  have hq_odd : Odd q := by
    obtain ⟨r, _, hr⟩ := FiniteField.card k' p
    change Odd (Fintype.card k')
    rw [hr]
    exact (hp_prime.odd_of_ne_two hp2).pow
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hi_notMem_k' : (ζ_4 : Kbar) ∉ k' := by
    rintro ⟨y, _, hy⟩
    exact notMem_range_of_units_notMem hζ4_notMem ⟨y, hy⟩
  have hi_sq_k' : (ζ_4 : Kbar) ^ 2 ∈ k' := by
    rw [← Units.val_pow_eq_pow_val, sq_eq_neg_one_of_isPrimitiveRoot_four hζ4]
    exact neg_mem (one_mem k')
  let E := IntermediateField.adjoin k' ({(ζ_4 : Kbar)} : Set Kbar)
  have hi_sq_bot : (ζ_4 : Kbar) ^ 2 ∈ (⊥ : IntermediateField k' Kbar) := by
    rw [IntermediateField.mem_bot]
    exact ⟨⟨(ζ_4 : Kbar) ^ 2, hi_sq_k'⟩, rfl⟩
  have hi_notMem_bot : (ζ_4 : Kbar) ∉ (⊥ : IntermediateField k' Kbar) := by
    rw [IntermediateField.mem_bot]
    rintro ⟨y, hy⟩
    exact hi_notMem_k' (hy ▸ y.2)
  have hfinE : Module.finrank k' E = 2 := by
    have h := (⊥ : IntermediateField k' Kbar).finrank_sup_adjoin_simple_eq_mul_two
      hi_sq_bot hi_notMem_bot
    rwa [bot_sup_eq, IntermediateField.finrank_bot, one_mul] at h
  have : Module.Finite k' E := Module.finite_of_finrank_pos (by omega)
  have : Finite E := Module.finite_of_finite k'
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = q ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := k') (V := E), hfinE]
  have ha₀_mem : algebraMap K Kbar (c₀ + 2) ∈ k' := by
    rw [map_add, map_ofNat]
    refine k'.add_mem ?_ ?_
    · exact ⟨c₀, IntermediateField.mem_adjoin_simple_self (ZMod p) c₀, rfl⟩
    · rw [← one_add_one_eq_two]
      exact k'.add_mem (one_mem k') (one_mem k')
  let a₀ : k' := ⟨algebraMap K Kbar (c₀ + 2), ha₀_mem⟩
  have hξ_sq : twoPowerRealTrace ζ (w₀ + 1) ^ 2 = (a₀ : Kbar) := by
    rw [twoPowerRealTrace_sq_eq (fun s ↦ (hζ s).2) w₀, ← hc₀]
    dsimp only [a₀]
    rw [map_add, map_ofNat]
  have hξ_mem_E : twoPowerRealTrace ζ (w₀ + 1) ∈ E := by
    by_cases ha₀ : a₀ = 0
    · have h0 : twoPowerRealTrace ζ (w₀ + 1) = 0 :=
        sq_eq_zero_iff.mp (by rw [hξ_sq, ha₀, ZeroMemClass.coe_zero])
      rw [h0]
      exact zero_mem E
    · obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Eˣ)
      have ha₀E : (algebraMap k' E a₀ : E) ≠ 0 := by
        intro h0
        exact ha₀ ((algebraMap k' E).injective (by simpa using h0))
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hγ (Units.mk0 (algebraMap k' E a₀) ha₀E))
      have hord_γ : orderOf γ = q ^ 2 - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card,
          Fintype.card_units, hcardE]
      have ha₀_pow : (Units.mk0 (algebraMap k' E a₀) ha₀E) ^ (q - 1) = 1 := by
        apply Units.ext
        have hu : (Units.mk0 a₀ ha₀) ^ (q - 1) = 1 := by
          rw [← Fintype.card_units (α := k')]
          exact pow_card_eq_one
        have hu' := congrArg (fun x : k' ↦ algebraMap k' E x) (congrArg Units.val hu)
        simpa using hu'
      have hm_pow : γ ^ (m * ((q - 1 : ℕ) : ℤ)) = 1 := by
        rw [zpow_mul, hm, zpow_natCast, ha₀_pow]
      have hdvd_z : ((q ^ 2 - 1 : ℕ) : ℤ) ∣ m * ((q - 1 : ℕ) : ℤ) := by
        rw [← hord_γ]
        exact orderOf_dvd_iff_zpow_eq_one.mpr hm_pow
      obtain ⟨k_q, hk_q⟩ := hq_odd
      have h2_dvd_m : (2 : ℤ) ∣ m := by
        have hq2 : q ^ 2 - 1 = (q - 1) * (2 * (k_q + 1)) := by
          rw [hk_q]
          have h1 : 1 ≤ (2 * k_q + 1) ^ 2 := by nlinarith
          have h2 : 1 ≤ 2 * k_q + 1 := by omega
          zify [h1, h2]
          ring
        rcases hdvd_z with ⟨c_z, hc_z⟩
        rw [hq2, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hc_z
        have hq1_ne : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
        have hm_eq : m = 2 * ((k_q + 1 : ℕ) * c_z) := by
          apply mul_left_cancel₀ hq1_ne
          linear_combination hc_z
        exact ⟨_, hm_eq⟩
      rcases h2_dvd_m with ⟨m', rfl⟩
      have hsq_u : (((γ ^ m' : Eˣ) : E) : Kbar) ^ 2 = twoPowerRealTrace ζ (w₀ + 1) ^ 2 := by
        rw [hξ_sq]
        have h1 : (γ ^ m') ^ (2 : ℤ) = Units.mk0 (algebraMap k' E a₀) ha₀E := by
          rw [← zpow_mul, mul_comm m' 2, hm]
        have h2 := congrArg (fun v : Eˣ ↦ ((v : E) : Kbar)) h1
        simpa using h2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_u.symm with hpos | hneg
      · rw [hpos]
        exact (γ ^ m' : Eˣ).1.2
      · rw [hneg]
        exact neg_mem (γ ^ m' : Eˣ).1.2
  have hfrob_k' : ∀ c : k', c ^ q = c := FiniteField.pow_card
  let P : Polynomial E := Polynomial.X ^ q - Polynomial.X
  have hP_ne : P ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have hlt : (Polynomial.X : Polynomial E).natDegree <
        ((Polynomial.X : Polynomial E) ^ q).natDegree := by simp [hq_gt]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt] at hdeg
    simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
    omega
  have hP_deg : P.natDegree = q := by
    have hlt : (Polynomial.X : Polynomial E).natDegree <
        ((Polynomial.X : Polynomial E) ^ q).natDegree := by simp [hq_gt]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  let S : Finset E := Finset.univ.map ⟨algebraMap k' E, (algebraMap k' E).injective⟩
  have hS_card : S.card = q := by simp [S, q]
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨c, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp [P, ← map_pow, hfrob_k' c]
  have hroots_eq : P.roots.toFinset = S := by
    refine (Finset.eq_of_subset_of_card_le hS_sub ?_).symm
    calc
      P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = S.card := hP_deg.trans hS_card.symm
  have hpow_q_mem : ∀ x : E, x ^ q = x → x ∈ Set.range (algebraMap k' E) := by
    intro x hx
    have hmem : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, hx]
    rw [hroots_eq] at hmem
    rcases Finset.mem_map.mp hmem with ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩
  let iE : E := ⟨(ζ_4 : Kbar), IntermediateField.mem_adjoin_simple_self k' (ζ_4 : Kbar)⟩
  let ξE : E := ⟨twoPowerRealTrace ζ (w₀ + 1), hξ_mem_E⟩
  have hiE_sq : iE ^ 2 = -1 := by
    apply Subtype.ext
    simpa [iE] using congrArg Units.val (sq_eq_neg_one_of_isPrimitiveRoot_four hζ4)
  have hiE_q : iE ^ q = -iE := by
    have hsq : (iE ^ q) ^ 2 = iE ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, hiE_sq, hq_odd.neg_one_pow]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left fun h1 ↦ ?_
    rcases hpow_q_mem iE h1 with ⟨c, hc⟩
    have hc_val : (c : Kbar) = (ζ_4 : Kbar) := by simpa [iE] using congrArg Subtype.val hc
    exact hi_notMem_k' (hc_val ▸ c.2)
  have hξE_q : ξE ^ q = -ξE := by
    have hsq : (ξE ^ q) ^ 2 = ξE ^ 2 := by
      have hξE_sq : ξE ^ 2 = algebraMap k' E a₀ := by
        apply Subtype.ext
        simpa [ξE] using hξ_sq
      rw [← pow_mul, mul_comm, pow_mul, hξE_sq, ← map_pow, hfrob_k' a₀]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left fun h1 ↦ ?_
    rcases hpow_q_mem ξE h1 with ⟨c, hc⟩
    rcases c.2 with ⟨y, _, hy_eq⟩
    exact hnot ⟨y, hy_eq.trans (congrArg Subtype.val hc)⟩
  have hdiv_q : (ξE * iE⁻¹) ^ q = ξE * iE⁻¹ := by
    rw [mul_pow, inv_pow, hξE_q, hiE_q, inv_neg]
    ring
  rcases hpow_q_mem (ξE * iE⁻¹) hdiv_q with ⟨c, hc⟩
  rcases c.2 with ⟨y, _, hy_eq⟩
  refine ⟨y, ?_⟩
  have hc_Kbar : (c : Kbar) = twoPowerRealTrace ζ (w₀ + 1) * (ζ_4 : Kbar)⁻¹ := by
    simpa [ξE, iE] using congrArg (fun z : E ↦ (z : Kbar)) hc
  exact hy_eq.trans hc_Kbar

private lemma exists_realTrace_div_zeta_four_mem_range_of_sub_mem
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (hchar : (ringExpChar K).Coprime 2) (ζ_4 : Kbarˣ)
    (hζ4 : IsPrimitiveRoot (ζ_4 : Kbar) 4)
    (hζ4_notMem : ζ_4 ∉ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (ζ : ℕ → Kbarˣ)
    (hζ : ∀ t, IsPrimitiveRoot (ζ t : Kbar) (2 ^ t) ∧ ζ (t + 1) ^ 2 = ζ t)
    (hζ2 : ζ 2 = ζ_4) {w₀ : ℕ}
    (hw : twoPowerRealTraceLevel K Kbar ζ = (w₀ : ℕ))
    (hex : ∃ t : ℕ, 2 ≤ t ∧ ((ζ t : Kbar) - ((ζ t)⁻¹ : Kbar)) ∈ (algebraMap K Kbar).range) :
    twoPowerRealTrace ζ (w₀ + 1) * (ζ_4 : Kbar)⁻¹ ∈ (algebraMap K Kbar).range := by
  classical
  let t₀ := Nat.find hex
  obtain ⟨ht₀_2, ht₀_mem⟩ := Nat.find_spec hex
  have ht₀_val : Nat.find hex = t₀ := rfl
  rw [ht₀_val] at ht₀_2 ht₀_mem
  have hζ4' : IsPrimitiveRoot (ζ 2 : Kbar) 4 := hζ2 ▸ hζ4
  have ht₀_ne2 : t₀ ≠ 2 := by
    intro ht₀_eq
    rw [ht₀_eq] at ht₀_mem
    have hsq : (ζ 2 : Kbar) ^ 2 = -1 := by
      rw [hζ2]
      exact congrArg Units.val (sq_eq_neg_one_of_isPrimitiveRoot_four hζ4)
    have hinv : ((ζ 2)⁻¹ : Kbar) = -(ζ 2 : Kbar) := by
      refine inv_eq_of_mul_eq_one_right ?_
      calc
        (ζ 2 : Kbar) * -(ζ 2 : Kbar) = -((ζ 2 : Kbar) ^ 2) := by ring
        _ = 1 := by rw [hsq, neg_neg]
    rw [hinv, sub_neg_eq_add, ← two_mul, hζ2] at ht₀_mem
    rcases ht₀_mem with ⟨c, hc⟩
    have h2K : (2 : K) ≠ 0 := natCast_ne_zero_of_coprime hchar
    have h2Kbar : (2 : Kbar) ≠ 0 := by
      have h := (map_ne_zero (algebraMap K Kbar)).mpr h2K
      rwa [map_ofNat] at h
    exact notMem_range_of_units_notMem hζ4_notMem ⟨c / 2, by
      rw [map_div₀, map_ofNat, hc, mul_div_cancel_left₀ _ h2Kbar]⟩
  have ht₀_3 : 3 ≤ t₀ := by omega
  have htr_prev : twoPowerRealTrace ζ (t₀ - 1) ∈ (algebraMap K Kbar).range := by
    rcases ht₀_mem with ⟨c, hc⟩
    refine ⟨c ^ 2 + 2, ?_⟩
    have h1 : (ζ t₀ : Kbar) ^ 2 = (ζ (t₀ - 1) : Kbar) := by
      have h := congrArg Units.val (hζ (t₀ - 1)).2
      rwa [Nat.sub_add_cancel (by omega)] at h
    have h2 : ((ζ t₀)⁻¹ : Kbar) ^ 2 = ((ζ (t₀ - 1))⁻¹ : Kbar) := by
      rw [inv_pow, h1]
    have hmul : (ζ t₀ : Kbar) * ((ζ t₀)⁻¹ : Kbar) = 1 :=
      mul_inv_cancel₀ (ζ t₀).ne_zero
    rw [map_add, map_pow, map_ofNat, hc, twoPowerRealTrace_def]
    calc
      ((ζ t₀ : Kbar) - ((ζ t₀)⁻¹ : Kbar)) ^ 2 + 2
        = (ζ t₀ : Kbar) ^ 2 - 2 * ((ζ t₀ : Kbar) * ((ζ t₀)⁻¹ : Kbar)) +
            ((ζ t₀)⁻¹ : Kbar) ^ 2 + 2 := by ring
      _ = (ζ (t₀ - 1) : Kbar) + ((ζ (t₀ - 1))⁻¹ : Kbar) := by rw [h1, h2, hmul]; ring
  have htr_t₀_not : twoPowerRealTrace ζ t₀ ∉ (algebraMap K Kbar).range := by
    intro htr_t₀
    have h2_mem : (2 : Kbar) * (ζ t₀ : Kbar) ∈ (algebraMap K Kbar).range := by
      have hsum := add_mem htr_t₀ ht₀_mem
      rwa [twoPowerRealTrace_def, show ((ζ t₀ : Kbar) + ((ζ t₀)⁻¹ : Kbar)) +
        ((ζ t₀ : Kbar) - ((ζ t₀)⁻¹ : Kbar)) = 2 * (ζ t₀ : Kbar) by ring] at hsum
    rcases h2_mem with ⟨c, hc⟩
    have h2K : (2 : K) ≠ 0 := natCast_ne_zero_of_coprime hchar
    have h2Kbar : (2 : Kbar) ≠ 0 := by
      have h := (map_ne_zero (algebraMap K Kbar)).mpr h2K
      rwa [map_ofNat] at h
    have hzt₀_mem : (ζ t₀ : Kbar) ∈ (algebraMap K Kbar).range := by
      refine ⟨c / 2, ?_⟩
      rw [map_div₀, map_ofNat, hc, mul_div_cancel_left₀ _ h2Kbar]
    rcases hzt₀_mem with ⟨d, hd⟩
    have hzeta4 : (ζ 2 : Kbar) = (ζ t₀ : Kbar) ^ (2 ^ (t₀ - 2)) := by
      have h := congrArg Units.val (coherent_pow_two_pow (fun s ↦ (hζ s).2) 2 (t₀ - 2))
      rw [show 2 + (t₀ - 2) = t₀ by omega, Units.val_pow_eq_pow_val] at h
      exact h.symm
    exact notMem_range_of_units_notMem hζ4_notMem ⟨d ^ (2 ^ (t₀ - 2)), by
      rw [map_pow, hd, ← hzeta4, hζ2]⟩
  have hw₀_eq : w₀ = t₀ - 1 := by
    have hle1 : t₀ - 1 ≤ w₀ := by
      have hle : ((t₀ - 1 : ℕ) : ℕ∞) ≤ twoPowerRealTraceLevel K Kbar ζ :=
        le_sSup ⟨t₀ - 1, ⟨by omega, htr_prev⟩, rfl⟩
      rwa [hw, Nat.cast_le] at hle
    have hle2 : w₀ < t₀ := by
      by_contra! htw
      exact htr_t₀_not (twoPowerRealTrace_mem_range_of_le_twoPowerRealTraceLevel
        (fun s ↦ (hζ s).2) hζ4' (hw ▸ Nat.cast_le.mpr htw))
    omega
  have hw₀_succ : w₀ + 1 = t₀ := by omega
  rw [hw₀_succ]
  obtain ⟨s, ⟨cS, hcS⟩, hs_ne, hid⟩ :=
    exists_ne_zero_mem_range_mul_twoPowerRealTrace_eq hζ ht₀_3 htr_prev
  rw [hζ2] at hid
  rcases ht₀_mem with ⟨cδ, hcδ⟩
  refine ⟨cδ / cS, ?_⟩
  rw [map_div₀, hcδ, hcS, div_eq_iff hs_ne]
  calc
    (ζ t₀ : Kbar) - ((ζ t₀)⁻¹ : Kbar)
      = ((ζ_4 : Kbar) * ((ζ t₀ : Kbar) - ((ζ t₀)⁻¹ : Kbar))) * (ζ_4 : Kbar)⁻¹ := by
          rw [mul_comm (ζ_4 : Kbar), mul_assoc, mul_inv_cancel₀ ζ_4.ne_zero, mul_one]
    _ = (twoPowerRealTrace ζ t₀ * s) * (ζ_4 : Kbar)⁻¹ := by rw [hid]
    _ = twoPowerRealTrace ζ t₀ * (ζ_4 : Kbar)⁻¹ * s := by ring

private lemma not_exists_pow_of_le_twoPowerRealTraceLevel
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (hchar : (ringExpChar K).Coprime 2) (ζ_4 : Kbarˣ)
    (hζ4 : IsPrimitiveRoot (ζ_4 : Kbar) 4)
    (hζ4_notMem : ζ_4 ∉ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (ζ : ℕ → Kbarˣ)
    (hζ : ∀ t, IsPrimitiveRoot (ζ t : Kbar) (2 ^ t) ∧ ζ (t + 1) ^ 2 = ζ t)
    (hζ2 : ζ 2 = ζ_4) {f : ℕ} (hf : 1 ≤ f)
    (hfw : (f : ℕ∞) ≤ twoPowerRealTraceLevel K Kbar ζ)
    {z : Kˣ} (hz : schinzelKernelGen K Kbar ζ f = z ^ (2 ^ f)) : False := by
  have hζ4' : IsPrimitiveRoot (ζ 2 : Kbar) 4 := hζ2 ▸ hζ4
  have hw2 : 2 ≤ twoPowerRealTraceLevel K Kbar ζ := two_le_twoPowerRealTraceLevel hζ4'
  rcases eq_or_lt_of_le hfw with heq | hlt
  · have hw_eq : twoPowerRealTraceLevel K Kbar ζ = (f : ℕ∞) := heq.symm
    have hf2 : 2 ≤ f := Nat.cast_le.mp (hw_eq ▸ hw2)
    have halg := algebraMap_schinzelKernelGen_of_eq (K := K) (fun s ↦ (hζ s).2)
      hζ4' hf hw_eq
    have hnot_succ := twoPowerRealTrace_succ_notMem_range_of_twoPowerRealTraceLevel_eq hw_eq
    have hξ_ne : twoPowerRealTrace ζ (f + 1) ≠ 0 :=
      fun h0 ↦ hnot_succ ⟨0, by rw [map_zero, h0]⟩
    have huz : (algebraMap K Kbar (z : K)) ^ (2 ^ f) =
        -(twoPowerRealTrace ζ (f + 1)) ^ (2 ^ f) := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hz, halg]
    let r : Kbar := twoPowerRealTrace ζ (f + 1) * (algebraMap K Kbar (z : K))⁻¹
    have hz_ne : (algebraMap K Kbar (z : K)) ≠ 0 :=
      (map_ne_zero (algebraMap K Kbar)).mpr z.ne_zero
    have hr_pow : r ^ (2 ^ f) = -1 := by
      dsimp only [r]
      rw [mul_pow, inv_pow, huz, inv_neg, mul_neg,
        mul_inv_cancel₀ (pow_ne_zero (2 ^ f) hξ_ne)]
    have hr_pow1 : r ^ (2 ^ (f + 1)) = 1 := by
      rw [pow_succ, pow_mul, hr_pow]
      ring
    obtain ⟨m, _, hm_eq⟩ := (hζ (f + 1)).1.eq_pow_of_pow_eq_one hr_pow1
    have hm_odd : m % 2 = 1 := by
      by_contra hnot
      have hm2 : m = 2 * (m / 2) := by omega
      have h1 : r ^ (2 ^ f) = 1 := by
        rw [← hm_eq, hm2, mul_comm, pow_mul, ← pow_mul, ← pow_succ', pow_right_comm,
          (hζ (f + 1)).1.pow_eq_one, one_pow]
      rw [hr_pow] at h1
      have h2K : (2 : K) ≠ 0 := natCast_ne_zero_of_coprime hchar
      have h2Kbar : (2 : Kbar) ≠ 0 := by
        have h := (map_ne_zero (algebraMap K Kbar)).mpr h2K
        rwa [map_ofNat] at h
      exact h2Kbar (by linear_combination -h1)
    obtain ⟨_, ⟨cf, hcf⟩⟩ := twoPowerRealTrace_mem_range_of_twoPowerRealTraceLevel_eq hζ4' hw_eq
    have hzm_mem : (ζ f : Kbar) ^ m ∈ (algebraMap K Kbar).range := by
      refine ⟨(cf + 2) * (z : K)⁻¹ ^ 2, ?_⟩
      have hr_sq : r ^ 2 = (ζ f : Kbar) ^ m := by
        rw [← hm_eq, ← pow_mul, mul_comm m 2, pow_mul, ← Units.val_pow_eq_pow_val, (hζ f).2]
      have hξ_sq : twoPowerRealTrace ζ (f + 1) ^ 2 = (algebraMap K Kbar (z : K)) ^ 2 * r ^ 2 := by
        dsimp only [r]
        rw [mul_pow, inv_pow]
        field_simp [hz_ne]
      rw [twoPowerRealTrace_sq_eq (fun s ↦ (hζ s).2) f, ← hcf, hr_sq] at hξ_sq
      rw [map_mul, map_add, map_ofNat, map_pow, map_inv₀]
      rw [hξ_sq, mul_comm ((algebraMap K Kbar (z : K)) ^ 2), mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hz_ne, one_pow, mul_one]
    obtain ⟨k, hk⟩ := exists_odd_mul_mod_two_pow_eq_one m f hm_odd
    rcases hzm_mem with ⟨czm, hczm⟩
    have hzf_mem : (ζ f : Kbar) ∈ (algebraMap K Kbar).range := by
      refine ⟨czm ^ k, ?_⟩
      rw [map_pow, hczm, ← pow_mul, pow_eq_pow_mod _ (hζ f).1.pow_eq_one, hk,
        ← pow_eq_pow_mod _ (hζ f).1.pow_eq_one, pow_one]
    rcases hzf_mem with ⟨czf, hczf⟩
    have hzeta4 : (ζ 2 : Kbar) = (ζ f : Kbar) ^ (2 ^ (f - 2)) := by
      have h := congrArg Units.val (coherent_pow_two_pow (fun s ↦ (hζ s).2) 2 (f - 2))
      rw [show 2 + (f - 2) = f by omega, Units.val_pow_eq_pow_val] at h
      exact h.symm
    exact notMem_range_of_units_notMem hζ4_notMem ⟨czf ^ (2 ^ (f - 2)), by
      rw [map_pow, hczf, ← hzeta4, hζ2]⟩
  · rw [schinzelKernelGen_of_lt hlt] at hz
    have h2f : 2 ^ f = 2 ^ (f - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hf]
    have hsq : (algebraMap K Kbar ((z ^ (2 ^ (f - 1)) : Kˣ) : K)) ^ 2 = (ζ_4 : Kbar) ^ 2 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← pow_mul, ← h2f, ← hz,
        ← Units.val_pow_eq_pow_val, sq_eq_neg_one_of_isPrimitiveRoot_four hζ4]
      simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact notMem_range_of_units_notMem hζ4_notMem ⟨_, hpos⟩
    · exact notMem_range_of_units_notMem hζ4_notMem ⟨-_, by rw [map_neg, hneg, neg_neg]⟩

/-- **Schinzel's order criterion for the kernel generator.**
Let `(ringExpChar K).Coprime 2`, let `ζ_4 : Kbarˣ` be a primitive `4`-th root of unity outside `Kˣ`,
and let `ζ : ℕ → Kbarˣ` be a coherent family of primitive `2 ^ t`-th roots of unity with
`ζ 2 = ζ_4`. For `f ≥ 1`, `PaperLib.Algebra.schinzelKernelGen K Kbar ζ f` is not a `2 ^ f`-th power
in `Kˣ` if and only if either `(f : ℕ∞) ≤ PaperLib.Algebra.twoPowerRealTraceLevel K Kbar ζ`, or
`ringChar K = 0` and `((ζ t : Kbar) - ((ζ t)⁻¹ : Kbar)) ∉ (algebraMap K Kbar).range` for all
`t ≥ 2`. -/
theorem schinzelKernelGen_not_mem_powerSubgroup_iff
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (hchar : (ringExpChar K).Coprime 2) (ζ_4 : Kbarˣ)
    (hζ4 : IsPrimitiveRoot (ζ_4 : Kbar) 4)
    (hζ4_notMem : ζ_4 ∉ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (ζ : ℕ → Kbarˣ)
    (hζ : ∀ t, IsPrimitiveRoot (ζ t : Kbar) (2 ^ t) ∧ ζ (t + 1) ^ 2 = ζ t)
    (hζ2 : ζ 2 = ζ_4) {f : ℕ} (hf : 1 ≤ f) :
    ¬ (∃ z : Kˣ, schinzelKernelGen K Kbar ζ f = z ^ (2 ^ f)) ↔
      (f : ℕ∞) ≤ twoPowerRealTraceLevel K Kbar ζ ∨
        (ringChar K = 0 ∧
          ∀ t : ℕ, 2 ≤ t →
            ((ζ t : Kbar) - ((ζ t)⁻¹ : Kbar)) ∉ (algebraMap K Kbar).range) := by
  have hζ4' : IsPrimitiveRoot (ζ 2 : Kbar) 4 := hζ2 ▸ hζ4
  have hw2 : 2 ≤ twoPowerRealTraceLevel K Kbar ζ := two_le_twoPowerRealTraceLevel hζ4'
  refine ⟨fun hnot ↦ ?_, fun hrhs ⟨z, hz⟩ ↦ ?_⟩
  · by_cases hfw : (f : ℕ∞) ≤ twoPowerRealTraceLevel K Kbar ζ
    · exact Or.inl hfw
    · refine Or.inr ?_
      have hw_lt : twoPowerRealTraceLevel K Kbar ζ < (f : ℕ∞) := lt_of_not_ge hfw
      obtain ⟨w₀, hw₀⟩ := ENat.ne_top_iff_exists.mp (lt_of_lt_of_le hw_lt le_top).ne
      have hw_eq : twoPowerRealTraceLevel K Kbar ζ = (w₀ : ℕ) := hw₀.symm
      have hwf : w₀ < f := Nat.cast_lt.mp (hw_eq ▸ hw_lt)
      have hw0_2 : 2 ≤ w₀ := Nat.cast_le.mp (hw_eq ▸ hw2)
      have hf3 : 3 ≤ f := by omega
      have h2f4 : 4 ∣ 2 ^ f := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]
        exact Nat.pow_dvd_pow 2 (by omega)
      have hi_pow : (ζ_4 : Kbar) ^ (2 ^ f) = 1 := by
        obtain ⟨q, hq⟩ := h2f4
        rw [hq, pow_mul, hζ4.pow_eq_one, one_pow]
      have finish : twoPowerRealTrace ζ (w₀ + 1) * (ζ_4 : Kbar)⁻¹ ∈
          (algebraMap K Kbar).range → False := by
        rintro ⟨c, hc⟩
        have hnot_succ := twoPowerRealTrace_succ_notMem_range_of_twoPowerRealTraceLevel_eq hw_eq
        have hξ_ne : twoPowerRealTrace ζ (w₀ + 1) ≠ 0 :=
          fun h0 ↦ hnot_succ ⟨0, by rw [map_zero, h0]⟩
        have hc_ne : c ≠ 0 := by
          rintro rfl
          rw [map_zero] at hc
          exact mul_ne_zero hξ_ne (inv_ne_zero ζ_4.ne_zero) hc.symm
        refine hnot ⟨Units.mk0 c hc_ne, Units.ext ((algebraMap K Kbar).injective ?_)⟩
        have halg := algebraMap_schinzelKernelGen_of_gt (K := K) (fun s ↦ (hζ s).2)
          hζ4' hw_eq hwf
        rw [Units.val_pow_eq_pow_val, map_pow, Units.val_mk0, hc, mul_pow, inv_pow, hi_pow,
          inv_one, mul_one, halg]
      by_cases hchar0 : ringChar K = 0
      · refine ⟨hchar0, fun t ht hmem ↦ ?_⟩
        exact finish (exists_realTrace_div_zeta_four_mem_range_of_sub_mem hchar ζ_4 hζ4
          hζ4_notMem ζ hζ hζ2 hw_eq ⟨t, ht, hmem⟩)
      · exact absurd (exists_realTrace_div_zeta_four_mem_range_of_char_ne_zero hchar0 hchar ζ_4 hζ4
          hζ4_notMem ζ hζ hζ2 hw_eq) finish
  · rcases hrhs with hfw | ⟨_, hall⟩
    · exact not_exists_pow_of_le_twoPowerRealTraceLevel hchar ζ_4 hζ4 hζ4_notMem ζ hζ hζ2 hf hfw hz
    · by_cases hfw : (f : ℕ∞) ≤ twoPowerRealTraceLevel K Kbar ζ
      · exact not_exists_pow_of_le_twoPowerRealTraceLevel hchar ζ_4 hζ4 hζ4_notMem ζ hζ hζ2 hf
          hfw hz
      · have hw_lt : twoPowerRealTraceLevel K Kbar ζ < (f : ℕ∞) := lt_of_not_ge hfw
        obtain ⟨w₀, hw₀⟩ := ENat.ne_top_iff_exists.mp (lt_of_lt_of_le hw_lt le_top).ne
        have hw_eq : twoPowerRealTraceLevel K Kbar ζ = (w₀ : ℕ) := hw₀.symm
        have hwf : w₀ < f := Nat.cast_lt.mp (hw_eq ▸ hw_lt)
        have hw0_2 : 2 ≤ w₀ := Nat.cast_le.mp (hw_eq ▸ hw2)
        have halg := algebraMap_schinzelKernelGen_of_gt (K := K) (fun s ↦ (hζ s).2)
          hζ4' hw_eq hwf
        have hnot_succ := twoPowerRealTrace_succ_notMem_range_of_twoPowerRealTraceLevel_eq hw_eq
        have hξ_ne : twoPowerRealTrace ζ (w₀ + 1) ≠ 0 :=
          fun h0 ↦ hnot_succ ⟨0, by rw [map_zero, h0]⟩
        have huz : (algebraMap K Kbar (z : K)) ^ (2 ^ f) =
            (twoPowerRealTrace ζ (w₀ + 1)) ^ (2 ^ f) := by
          rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hz, halg]
        have hz_ne : (algebraMap K Kbar (z : K)) ≠ 0 :=
          (map_ne_zero (algebraMap K Kbar)).mpr z.ne_zero
        let r : Kbar := twoPowerRealTrace ζ (w₀ + 1) * (algebraMap K Kbar (z : K))⁻¹
        have hr_pow : r ^ (2 ^ f) = 1 := by
          dsimp only [r]
          rw [mul_pow, inv_pow, huz, mul_inv_cancel₀ (pow_ne_zero (2 ^ f) hξ_ne)]
        obtain ⟨s, _, hord⟩ := exists_order_two_pow_of_pow_two_pow_eq_one hr_pow
        rcases lt_trichotomy s 2 with hs2 | rfl | hs2
        · interval_cases s
          · rw [pow_zero, orderOf_eq_one_iff] at hord
            have hξz : twoPowerRealTrace ζ (w₀ + 1) = algebraMap K Kbar (z : K) := by
              have h := congrArg (· * algebraMap K Kbar (z : K)) hord
              simpa [r, hz_ne] using h
            exact hnot_succ ⟨z, hξz.symm⟩
          · rw [pow_one] at hord
            have hsq : r ^ 2 = 1 := by rw [← hord, pow_orderOf_eq_one]
            have hne1 : r ≠ 1 := by
              intro h1
              rw [h1, orderOf_one] at hord
              omega
            have hr_neg1 : r = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
            have hξz : twoPowerRealTrace ζ (w₀ + 1) = algebraMap K Kbar (-(z : K)) := by
              have h := congrArg (· * algebraMap K Kbar (z : K)) hr_neg1
              simpa [r, hz_ne] using h
            exact hnot_succ ⟨-z, hξz.symm⟩
        · have hord4 : orderOf r = 4 := by simpa using hord
          have hr_prim : IsPrimitiveRoot r 4 := hord4 ▸ IsPrimitiveRoot.orderOf r
          have hr_sq : r ^ 2 = (ζ_4 : Kbar) ^ 2 := by
            have h4 : r ^ 4 = 1 := hr_prim.pow_eq_one
            have hsq : (r ^ 2) ^ 2 = 1 := by
              calc
                (r ^ 2) ^ 2 = r ^ 4 := by ring
                _ = 1 := h4
            have hr2 : r ^ 2 = -1 := (sq_eq_one_iff.mp hsq).resolve_left
              (hr_prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
            rw [hr2, ← Units.val_pow_eq_pow_val, sq_eq_neg_one_of_isPrimitiveRoot_four hζ4]
            simp
          have hdiv_mem : twoPowerRealTrace ζ (w₀ + 1) * (ζ_4 : Kbar)⁻¹ ∈
              (algebraMap K Kbar).range := by
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr_sq with hpos | hneg
            · refine ⟨z, ?_⟩
              have h := congrArg (· * (algebraMap K Kbar (z : K)) * (ζ_4 : Kbar)⁻¹) hpos
              dsimp only [r] at h
              rw [mul_assoc (twoPowerRealTrace ζ (w₀ + 1)), inv_mul_cancel₀ hz_ne, mul_one,
                mul_comm (ζ_4 : Kbar), mul_assoc, mul_inv_cancel₀ ζ_4.ne_zero, mul_one] at h
              exact h.symm
            · refine ⟨-z, ?_⟩
              have h := congrArg (· * (algebraMap K Kbar (z : K)) * (ζ_4 : Kbar)⁻¹) hneg
              dsimp only [r] at h
              rw [mul_assoc (twoPowerRealTrace ζ (w₀ + 1)), inv_mul_cancel₀ hz_ne, mul_one,
                neg_mul, neg_mul, mul_comm (ζ_4 : Kbar), mul_assoc, mul_inv_cancel₀ ζ_4.ne_zero,
                mul_one] at h
              rw [map_neg]
              exact h.symm
          obtain ⟨_, htr_w⟩ :=
            twoPowerRealTrace_mem_range_of_twoPowerRealTraceLevel_eq hζ4' hw_eq
          obtain ⟨s_val, ⟨cS, hcS⟩, _, hid⟩ :=
            exists_ne_zero_mem_range_mul_twoPowerRealTrace_eq hζ (by omega : 3 ≤ w₀ + 1)
              (by simpa using htr_w)
          rw [hζ2] at hid
          rcases hdiv_mem with ⟨cd, hcd⟩
          have hsub_mem : ((ζ (w₀ + 1) : Kbar) - ((ζ (w₀ + 1))⁻¹ : Kbar)) ∈
              (algebraMap K Kbar).range := by
            refine ⟨cd * cS, ?_⟩
            rw [map_mul, hcd, hcS]
            calc
              twoPowerRealTrace ζ (w₀ + 1) * (ζ_4 : Kbar)⁻¹ * s_val
                = (twoPowerRealTrace ζ (w₀ + 1) * s_val) * (ζ_4 : Kbar)⁻¹ := by ring
              _ = ((ζ_4 : Kbar) * ((ζ (w₀ + 1) : Kbar) - ((ζ (w₀ + 1))⁻¹ : Kbar))) *
                    (ζ_4 : Kbar)⁻¹ := by rw [← hid]
              _ = (ζ (w₀ + 1) : Kbar) - ((ζ (w₀ + 1))⁻¹ : Kbar) := by
                  rw [mul_comm (ζ_4 : Kbar), mul_assoc, mul_inv_cancel₀ ζ_4.ne_zero, mul_one]
          exact hall (w₀ + 1) (by omega) hsub_mem
        · obtain ⟨_, ⟨cw, hcw⟩⟩ :=
            twoPowerRealTrace_mem_range_of_twoPowerRealTraceLevel_eq hζ4' hw_eq
          have hr_sq_mem : r ^ 2 ∈ (algebraMap K Kbar).range := by
            refine ⟨(cw + 2) * (z : K)⁻¹ ^ 2, ?_⟩
            have hξ_sq : twoPowerRealTrace ζ (w₀ + 1) ^ 2 =
                (algebraMap K Kbar (z : K)) ^ 2 * r ^ 2 := by
              dsimp only [r]
              rw [mul_pow, inv_pow]
              field_simp [hz_ne]
            rw [twoPowerRealTrace_sq_eq (fun s ↦ (hζ s).2) w₀, ← hcw] at hξ_sq
            rw [map_mul, map_add, map_ofNat, map_pow, map_inv₀]
            rw [hξ_sq, mul_comm ((algebraMap K Kbar (z : K)) ^ 2), mul_assoc, ← mul_pow,
              mul_inv_cancel₀ hz_ne, one_pow, mul_one]
          let y := (r ^ 2) ^ (2 ^ (s - 3))
          have hy_mem : y ∈ (algebraMap K Kbar).range := pow_mem hr_sq_mem _
          have hy_ord : orderOf y = 4 := by
            dsimp only [y]
            rw [← pow_mul, orderOf_pow' _ (mul_ne_zero (by decide) (Nat.two_pow_pos _).ne'), hord]
            have hmul : 2 * 2 ^ (s - 3) = 2 ^ (s - 2) := by
              rw [← pow_succ']
              congr 1
              omega
            rw [hmul, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
              Nat.pow_div (by omega) (by decide), show s - (s - 2) = 2 by omega]
          have hy_prim : IsPrimitiveRoot y 4 := hy_ord ▸ IsPrimitiveRoot.orderOf y
          have hy_sq : y ^ 2 = (ζ_4 : Kbar) ^ 2 := by
            have h4 : y ^ 4 = 1 := hy_prim.pow_eq_one
            have hsq : (y ^ 2) ^ 2 = 1 := by
              calc
                (y ^ 2) ^ 2 = y ^ 4 := by ring
                _ = 1 := h4
            have hy2 : y ^ 2 = -1 := (sq_eq_one_iff.mp hsq).resolve_left
              (hy_prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
            rw [hy2, ← Units.val_pow_eq_pow_val, sq_eq_neg_one_of_isPrimitiveRoot_four hζ4]
            simp
          rcases hy_mem with ⟨cy, hcy⟩
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hpos | hneg
          · exact notMem_range_of_units_notMem hζ4_notMem ⟨cy, hcy.trans hpos⟩
          · exact notMem_range_of_units_notMem hζ4_notMem ⟨-cy, by rw [map_neg, hcy, hneg, neg_neg]⟩

/-- The infinite two-power cyclotomic subfield generated over the prime subfield by a coherent
family `ζ` of primitive `2 ^ t`-th roots of unity in `Kbar`. -/
@[expose] def cyclotomic2Inf (Kbar : Type*) [Field Kbar] (ζ : ℕ → Kbarˣ) : Subfield Kbar :=
  Subfield.closure (Set.range fun t : ℕ ↦ (ζ t : Kbar))

/-- Definitional unfolding of `PaperLib.Algebra.cyclotomic2Inf`. -/
theorem cyclotomic2Inf_def (Kbar : Type*) [Field Kbar] (ζ : ℕ → Kbarˣ) :
    cyclotomic2Inf Kbar ζ = Subfield.closure (Set.range fun t : ℕ ↦ (ζ t : Kbar)) :=
  rfl

private lemma five_pow_two_pow_mod (k : ℕ) :
    5 ^ (2 ^ k) % 2 ^ (k + 3) = 1 + 2 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hdiv : 5 ^ (2 ^ k) = 2 ^ (k + 3) * (5 ^ (2 ^ k) / 2 ^ (k + 3)) + (1 + 2 ^ (k + 2)) := by
      conv_lhs => rw [← Nat.div_add_mod (5 ^ (2 ^ k)) (2 ^ (k + 3)), ih]
    set q := 5 ^ (2 ^ k) / 2 ^ (k + 3)
    have hsq : 5 ^ (2 ^ (k + 1)) =
        (1 + 2 ^ (k + 3)) + 2 ^ (k + 4) * (q + (1 + 2 * q) ^ 2 * 2 ^ k) := by
      have hp1 : 5 ^ (2 ^ (k + 1)) = (5 ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
      have hp2 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ']
      have hp3 : 2 * 2 ^ (k + 3) = 2 ^ (k + 4) := by rw [← pow_succ']
      have hp4 : 2 ^ (k + 2) * 2 ^ (k + 2) = 2 ^ (k + 4) * 2 ^ k := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [hp1, hdiv]
      calc
        (2 ^ (k + 3) * q + (1 + 2 ^ (k + 2))) ^ 2
          = (1 + (1 + 2 * q) * 2 ^ (k + 2)) ^ 2 := by rw [hp2]; ring
        _ = 1 + 2 * (1 + 2 * q) * 2 ^ (k + 2) +
              (1 + 2 * q) ^ 2 * (2 ^ (k + 2) * 2 ^ (k + 2)) := by ring
        _ = 1 + (1 + 2 * q) * (2 * 2 ^ (k + 2)) +
              (1 + 2 * q) ^ 2 * (2 ^ (k + 4) * 2 ^ k) := by rw [hp4]; ring
        _ = 1 + (1 + 2 * q) * 2 ^ (k + 3) +
              2 ^ (k + 4) * ((1 + 2 * q) ^ 2 * 2 ^ k) := by rw [← hp2]; ring
        _ = (1 + 2 ^ (k + 3)) + q * (2 * 2 ^ (k + 3)) +
              2 ^ (k + 4) * ((1 + 2 * q) ^ 2 * 2 ^ k) := by ring
        _ = (1 + 2 ^ (k + 3)) + 2 ^ (k + 4) * (q + (1 + 2 * q) ^ 2 * 2 ^ k) := by
            rw [hp3]
            ring
    have hlt2 : 1 + 2 ^ (k + 3) < 2 ^ (k + 4) := by
      have h1 : 1 < 2 ^ (k + 3) := one_lt_pow₀ (by decide) (by omega)
      calc
        1 + 2 ^ (k + 3) < 2 ^ (k + 3) + 2 ^ (k + 3) := by omega
        _ = 2 ^ (k + 4) := by rw [pow_succ']; ring
    rw [hsq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]

private lemma zmod_two_pow_subgroup_dichotomy {e₀ : ℕ}
    (H : Subgroup (ZMod (2 ^ (e₀ + 2)))ˣ)
    (hneg1 : -1 ∉ H)
    (hu0 : ∃ u₀ ∈ H, (TauCeti.ZMod.unitsTwoPowEquiv e₀ u₀).toAdd.1 = 1) :
    ∃ r' : ℕ, 3 ≤ r' ∧ r' ≤ e₀ + 2 ∧
      ∀ u ∈ H, (u.val.val : ZMod (2 ^ r')) = 1 ∨
        (u.val.val : ZMod (2 ^ r')) = ((2 ^ (r' - 1) - 1 : ℕ) : ZMod (2 ^ r')) := by
  classical
  let φ := TauCeti.ZMod.unitsTwoPowEquiv e₀
  obtain ⟨u₀, hu₀_H, hu₀_s⟩ := hu0
  have he₀ : 1 ≤ e₀ := by
    by_contra! he₀0
    obtain rfl : e₀ = 0 := by omega
    have hk0 : (φ u₀).toAdd.2 = 0 := by
      apply (ZMod.val_eq_zero _).mp
      have hlt : ((φ u₀).toAdd.2).val < 2 ^ 0 := ZMod.val_lt _
      omega
    have hprod : (φ u₀).toAdd = (1, 0) := Prod.ext hu₀_s hk0
    have hu₀_neg1 : u₀ = -1 := by
      apply φ.injective
      rw [TauCeti.ZMod.unitsTwoPowEquiv_neg_one]
      exact Multiplicative.toAdd.injective hprod
    exact hneg1 (hu₀_neg1 ▸ hu₀_H)
  let S_k : Finset (ZMod (2 ^ e₀)) :=
    Finset.univ.filter fun k ↦ φ.symm (Multiplicative.ofAdd (1, k)) ∈ H
  have hS_ne : S_k.Nonempty := by
    refine ⟨(φ u₀).toAdd.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hprod : Multiplicative.ofAdd (1, (φ u₀).toAdd.2) = φ u₀ := by
      apply Multiplicative.toAdd.injective
      exact Prod.ext hu₀_s.symm rfl
    rw [hprod, MulEquiv.symm_apply_apply]
    exact hu₀_H
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := S_k.exists_max_image addOrderOf hS_ne
  have hk₀_H : φ.symm (Multiplicative.ofAdd (1, k₀)) ∈ H := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_ne : k₀ ≠ 0 := by
    rintro rfl
    rw [← TauCeti.ZMod.unitsTwoPowEquiv_neg_one, MulEquiv.symm_apply_apply] at hk₀_H
    exact hneg1 hk₀_H
  have hk₀_dvd : addOrderOf k₀ ∣ 2 ^ e₀ := by
    have h := addOrderOf_dvd_card (x := k₀)
    rwa [ZMod.card] at h
  obtain ⟨s, hs_le, hs_ord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk₀_dvd
  have hs_pos : 1 ≤ s := by
    by_contra! hs0
    obtain rfl : s = 0 := by omega
    rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hs_ord
    exact hk₀_ne hs_ord
  have hk₀_pow_s : 2 ^ (e₀ - s) ∣ k₀.val := by
    have h0 : (2 ^ s) • k₀ = 0 := by
      rw [← hs_ord, addOrderOf_nsmul_eq_zero]
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val k₀, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
    rcases h0 with ⟨q, hq⟩
    have heq : 2 ^ e₀ = 2 ^ s * 2 ^ (e₀ - s) := by
      rw [← pow_add, Nat.add_sub_cancel' hs_le]
    have hq' : 2 ^ s * k₀.val = 2 ^ s * (2 ^ (e₀ - s) * q) := by
      calc
        2 ^ s * k₀.val = 2 ^ e₀ * q := hq
        _ = (2 ^ s * 2 ^ (e₀ - s)) * q := by rw [heq]
        _ = 2 ^ s * (2 ^ (e₀ - s) * q) := by ring
    exact ⟨q, mul_left_cancel₀ (Nat.two_pow_pos s).ne' hq'⟩
  have hk₀_not_dvd : ¬ (2 ^ (e₀ - s + 1) ∣ k₀.val) := by
    rintro ⟨q, hq⟩
    have h0 : (2 ^ (s - 1)) • k₀ = 0 := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val k₀, ← Nat.cast_mul, hq, ZMod.natCast_eq_zero_iff]
      have heq : 2 ^ (s - 1) * (2 ^ (e₀ - s + 1) * q) = 2 ^ e₀ * q := by
        rw [← mul_assoc, ← pow_add, show s - 1 + (e₀ - s + 1) = e₀ by omega]
      exact ⟨q, heq⟩
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hs_ord] at h0
    have hle : 2 ^ s ≤ 2 ^ (s - 1) := Nat.le_of_dvd (Nat.two_pow_pos (s - 1)) h0
    have hlt : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    omega
  obtain ⟨m₀, hm₀⟩ := hk₀_pow_s
  have hm₀_odd : m₀ % 2 = 1 := by
    by_contra hnot
    obtain ⟨m0', hm0'⟩ : ∃ m0', m₀ = 2 * m0' := ⟨m₀ / 2, by omega⟩
    refine hk₀_not_dvd ⟨m0', ?_⟩
    rw [hm₀, hm0', pow_succ]
    ring
  have hzero_dvd : ∀ k' : ZMod (2 ^ e₀),
      φ.symm (Multiplicative.ofAdd (0, k')) ∈ H → 2 ^ (e₀ - s + 1) ∣ k'.val := by
    intro k' hk'_H
    have hsum_H : φ.symm (Multiplicative.ofAdd (1, k₀ + k')) ∈ H := by
      have hprod : Multiplicative.ofAdd ((1 : ZMod 2), k₀ + k') =
          Multiplicative.ofAdd ((1 : ZMod 2), k₀) * Multiplicative.ofAdd ((0 : ZMod 2), k') := by
        apply Multiplicative.toAdd.injective
        simp
      rw [hprod, map_mul]
      exact H.mul_mem hk₀_H hk'_H
    have hmax := hk₀_max (k₀ + k') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_H⟩)
    have hord_sum : addOrderOf (k₀ + k') ∣ 2 ^ e₀ := by
      have h := addOrderOf_dvd_card (x := k₀ + k')
      rwa [ZMod.card] at h
    obtain ⟨s₁, _, hs₁_ord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_sum
    have hs₁_le : s₁ ≤ s := by
      rw [hs_ord, hs₁_ord] at hmax
      exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hmax
    have h0_sum : (2 ^ s) • (k₀ + k') = 0 := by
      have h1 : (2 ^ s₁) • (k₀ + k') = 0 := by
        rw [← hs₁_ord, addOrderOf_nsmul_eq_zero]
      have hpow : 2 ^ s = 2 ^ (s - s₁) * 2 ^ s₁ := by
        rw [← pow_add, Nat.sub_add_cancel hs₁_le]
      rw [hpow, mul_smul, h1, smul_zero]
    have h0_k₀ : (2 ^ s) • k₀ = 0 := by
      rw [← hs_ord, addOrderOf_nsmul_eq_zero]
    have h0_k' : (2 ^ s) • k' = 0 := by
      rw [smul_add, h0_k₀, zero_add] at h0_sum
      exact h0_sum
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val k', ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0_k'
    rcases h0_k' with ⟨q', hq'⟩
    have heq : 2 ^ e₀ = 2 ^ s * 2 ^ (e₀ - s) := by
      rw [← pow_add, Nat.add_sub_cancel' hs_le]
    have hk'_dvd : 2 ^ (e₀ - s) ∣ k'.val := by
      have hq'' : 2 ^ s * k'.val = 2 ^ s * (2 ^ (e₀ - s) * q') := by
        calc
          2 ^ s * k'.val = 2 ^ e₀ * q' := hq'
          _ = (2 ^ s * 2 ^ (e₀ - s)) * q' := by rw [heq]
          _ = 2 ^ s * (2 ^ (e₀ - s) * q') := by ring
      exact ⟨q', mul_left_cancel₀ (Nat.two_pow_pos s).ne' hq''⟩
    obtain ⟨m', hm'⟩ := hk'_dvd
    by_contra hnot_dvd
    have hm'_odd : m' % 2 = 1 := by
      by_contra hnot2
      obtain ⟨m'', hm''⟩ : ∃ m'', m' = 2 * m'' := ⟨m' / 2, by omega⟩
      refine hnot_dvd ⟨m'', ?_⟩
      rw [hm', hm'', pow_succ]
      ring
    have hcop : Nat.Coprime m' (2 ^ s) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ m')).symm).pow_right s
    obtain ⟨c, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop
      (one_lt_pow₀ (by decide) (by omega : s ≠ 0))
    let c_neg := c * (2 ^ s - m₀ % 2 ^ s)
    have hpow_H : φ.symm (Multiplicative.ofAdd (1, k₀ + c_neg • k')) ∈ H := by
      have hprod : Multiplicative.ofAdd ((1 : ZMod 2), k₀ + c_neg • k') =
          Multiplicative.ofAdd ((1 : ZMod 2), k₀) *
            (Multiplicative.ofAdd ((0 : ZMod 2), k')) ^ c_neg := by
        apply Multiplicative.toAdd.injective
        simp
      rw [hprod, map_mul, map_pow]
      exact H.mul_mem hk₀_H (H.pow_mem hk'_H c_neg)
    have hzero_eq : k₀ + c_neg • k' = 0 := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val k₀, ← ZMod.natCast_zmod_val k', ← Nat.cast_mul,
        ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      rw [hm₀, hm']
      have hmod1 : (m₀ + c_neg * m') % 2 ^ s = 0 := by
        dsimp only [c_neg]
        have hlt_s : m₀ % 2 ^ s < 2 ^ s := Nat.mod_lt m₀ (Nat.two_pow_pos s)
        have h1 : (m₀ + c * (2 ^ s - m₀ % 2 ^ s) * m') % 2 ^ s =
            (m₀ + (m' * c) * (2 ^ s - m₀ % 2 ^ s)) % 2 ^ s := by ring_nf
        have h2 : (m₀ % 2 ^ s + (2 ^ s - m₀ % 2 ^ s) % 2 ^ s) % 2 ^ s =
            (m₀ % 2 ^ s + (2 ^ s - m₀ % 2 ^ s)) % 2 ^ s := by
          simp [Nat.add_mod]
        rw [h1, Nat.add_mod, Nat.mul_mod (m' * c), hc.2, one_mul, Nat.mod_mod, h2,
          Nat.add_sub_cancel' hlt_s.le, Nat.mod_self]
      obtain ⟨q_s, hq_s⟩ := Nat.dvd_of_mod_eq_zero hmod1
      refine ⟨q_s, ?_⟩
      calc
        2 ^ (e₀ - s) * m₀ + c_neg * (2 ^ (e₀ - s) * m')
          = 2 ^ (e₀ - s) * (m₀ + c_neg * m') := by ring
        _ = 2 ^ (e₀ - s) * (2 ^ s * q_s) := by rw [hq_s]
        _ = 2 ^ e₀ * q_s := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs_le]
    rw [hzero_eq, ← TauCeti.ZMod.unitsTwoPowEquiv_neg_one, MulEquiv.symm_apply_apply] at hpow_H
    exact hneg1 hpow_H
  refine ⟨e₀ - s + 3, by omega, by omega, fun u hu ↦ ?_⟩
  set r' := e₀ - s + 3
  have hr'_eq : r' - 1 = e₀ - s + 2 := by omega
  have hu_eq : u = φ.symm (Multiplicative.ofAdd (φ u).toAdd) := by simp [φ]
  rcases hφu : (φ u).toAdd with ⟨s', k'⟩
  have hsym : φ.symm (Multiplicative.ofAdd (s', k')) =
      (-1 : (ZMod (2 ^ (e₀ + 2)))ˣ) ^ s'.val * ZMod.unitFive ^ k'.val :=
    TauCeti.ZMod.unitsTwoPowEquiv_symm_apply e₀ (s', k')
  have hu_val : u = (-1 : (ZMod (2 ^ (e₀ + 2)))ˣ) ^ s'.val * ZMod.unitFive ^ k'.val := by
    rw [hu_eq, hφu, hsym]
  have h5_mod : (5 ^ (2 ^ (e₀ - s + 1)) : ℕ) % 2 ^ r' = 1 := by
    have h := five_pow_two_pow_mod (e₀ - s + 1)
    have h1 : e₀ - s + 1 + 3 = r' + 1 := by omega
    have h2 : 1 + 2 ^ (e₀ - s + 1 + 2) = 1 + 2 ^ r' := by
      rw [show e₀ - s + 1 + 2 = r' by omega]
    rw [h1, h2] at h
    have hdvd : 2 ^ r' ∣ 2 ^ (r' + 1) := Nat.pow_dvd_pow 2 (Nat.le_succ r')
    have hmod := Nat.mod_mod_of_dvd (5 ^ (2 ^ (e₀ - s + 1))) hdvd
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))] at hmod
    exact hmod.symm
  have h5_zmod : (5 : ZMod (2 ^ r')) ^ (2 ^ (e₀ - s + 1)) = 1 := by
    have h : ((5 ^ (2 ^ (e₀ - s + 1)) : ℕ) : ZMod (2 ^ r')) = ((1 : ℕ) : ZMod (2 ^ r')) := by
      rw [ZMod.natCast_eq_natCast_iff', h5_mod,
        Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))]
    simpa [Nat.cast_pow] using h
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) s' with rfl | rfl
  · left
    have hk'_H : φ.symm (Multiplicative.ofAdd (0, k')) ∈ H := by
      have hprod : Multiplicative.ofAdd ((0 : ZMod 2), k') = φ u := by
        apply Multiplicative.toAdd.injective
        exact hφu.symm
      rw [hprod, MulEquiv.symm_apply_apply]
      exact hu
    obtain ⟨q', hq'⟩ := hzero_dvd k' hk'_H
    have hu_eq1 : u = ZMod.unitFive ^ k'.val := by
      rw [hu_val, ZMod.val_zero, pow_zero, one_mul]
    have hdvd : 2 ^ r' ∣ 2 ^ (e₀ + 2) := Nat.pow_dvd_pow 2 (by omega)
    have hcast := congrArg (ZMod.castHom hdvd (ZMod (2 ^ r'))) (congrArg Units.val hu_eq1)
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitFive, map_pow, map_ofNat] at hcast
    have hcast_u : ZMod.castHom hdvd (ZMod (2 ^ r')) (u : ZMod (2 ^ (e₀ + 2))) =
        (u.val.val : ZMod (2 ^ r')) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ (e₀ + 2)))]
      rw [map_natCast]
    rw [hcast_u] at hcast
    rw [hcast, hq', pow_mul, h5_zmod, one_pow]
  · right
    have hk'_H : φ.symm (Multiplicative.ofAdd (0, k' - k₀)) ∈ H := by
      have hprod : Multiplicative.ofAdd ((0 : ZMod 2), k' - k₀) =
          φ u * (Multiplicative.ofAdd ((1 : ZMod 2), k₀))⁻¹ := by
        apply Multiplicative.toAdd.injective
        simp only [hφu, sub_eq_add_neg, toAdd_ofAdd, toAdd_mul, toAdd_inv, Prod.neg_mk,
          Prod.mk_add_mk, Prod.mk.injEq, and_true, ZMod.neg_eq_self_mod_two]
        decide
      rw [hprod, map_mul, map_inv, MulEquiv.symm_apply_apply]
      exact H.mul_mem hu (H.inv_mem hk₀_H)
    obtain ⟨q', hq'⟩ := hzero_dvd (k' - k₀) hk'_H
    have hk'_zmod : (5 : ZMod (2 ^ r')) ^ k'.val = 1 + 2 ^ (r' - 1) := by
      have hmod_k : k'.val % 2 ^ (e₀ - s + 1) = 2 ^ (e₀ - s) := by
        have hsub : (k' - k₀).val = (k'.val + (2 ^ e₀ - k₀.val)) % 2 ^ e₀ := by
          have : NeZero k₀ := ⟨hk₀_ne⟩
          rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero]
        have hdvd1 : 2 ^ (e₀ - s + 1) ∣ 2 ^ e₀ := Nat.pow_dvd_pow 2 (by omega)
        have hdvd2 : 2 ^ (e₀ - s + 1) ∣ k'.val + (2 ^ e₀ - k₀.val) := by
          refine Nat.dvd_of_mod_eq_zero ?_
          have h := Nat.mod_mod_of_dvd (k'.val + (2 ^ e₀ - k₀.val)) hdvd1
          rw [← hsub, hq', Nat.mul_mod_right] at h
          exact h.symm
        have hlt_k0 : k₀.val < 2 ^ e₀ := ZMod.val_lt k₀
        have hk0_mod : k₀.val % 2 ^ (e₀ - s + 1) = 2 ^ (e₀ - s) := by
          obtain ⟨q0, hq0⟩ : ∃ q0, m₀ = 2 * q0 + 1 := ⟨m₀ / 2, by omega⟩
          rw [hm₀, hq0]
          have h1 : 2 ^ (e₀ - s) * (2 * q0 + 1) = 2 ^ (e₀ - s) + 2 ^ (e₀ - s + 1) * q0 := by
            rw [pow_succ']
            ring
          rw [h1, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))]
        have hmod_eq : k'.val % 2 ^ (e₀ - s + 1) = k₀.val % 2 ^ (e₀ - s + 1) := by
          obtain ⟨q_e, hq_e⟩ := hdvd1
          obtain ⟨q_d, hq_d⟩ := hdvd2
          have hsum : k'.val + 2 ^ e₀ = k₀.val + 2 ^ (e₀ - s + 1) * q_d := by omega
          have h1 : (k'.val + 2 ^ (e₀ - s + 1) * q_e) % 2 ^ (e₀ - s + 1) =
              (k₀.val + 2 ^ (e₀ - s + 1) * q_d) % 2 ^ (e₀ - s + 1) := by
            rw [← hq_e, hsum]
          rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1
        exact hmod_eq.trans hk0_mod
      have hk_decomp :
          k'.val = 2 ^ (e₀ - s + 1) * (k'.val / 2 ^ (e₀ - s + 1)) + 2 ^ (e₀ - s) := by
        conv_lhs => rw [← Nat.div_add_mod k'.val (2 ^ (e₀ - s + 1)), hmod_k]
      rw [hk_decomp, pow_add (5 : ZMod (2 ^ r')), pow_mul, h5_zmod, one_pow, one_mul]
      have h5_r : (5 ^ (2 ^ (e₀ - s)) : ℕ) % 2 ^ r' = 1 + 2 ^ (r' - 1) := by
        have h := five_pow_two_pow_mod (e₀ - s)
        rwa [← hr'_eq] at h
      have hlt_r : 1 + 2 ^ (r' - 1) < 2 ^ r' := by
        have h1 : 1 < 2 ^ (r' - 1) := one_lt_pow₀ (by decide) (by omega)
        calc
          1 + 2 ^ (r' - 1) < 2 ^ (r' - 1) + 2 ^ (r' - 1) := by omega
          _ = 2 ^ r' := by
            rw [← two_mul, ← pow_succ', show r' - 1 + 1 = r' by omega]
      have hcast5 : ((5 ^ (2 ^ (e₀ - s)) : ℕ) : ZMod (2 ^ r')) =
          ((1 + 2 ^ (r' - 1) : ℕ) : ZMod (2 ^ r')) := by
        rw [ZMod.natCast_eq_natCast_iff', h5_r, Nat.mod_eq_of_lt hlt_r]
      simpa [Nat.cast_pow, Nat.cast_add] using hcast5
    have hu_zmod : (u.val.val : ZMod (2 ^ r')) = -(1 + 2 ^ (r' - 1)) := by
      have hu_eq2 : u = -ZMod.unitFive ^ k'.val := by
        rw [hu_val, ZMod.val_one'' (by decide), pow_one, neg_one_mul]
      have hdvd : 2 ^ r' ∣ 2 ^ (e₀ + 2) := Nat.pow_dvd_pow 2 (by omega)
      have hcast := congrArg (ZMod.castHom hdvd (ZMod (2 ^ r'))) (congrArg Units.val hu_eq2)
      simp only [Units.val_neg, Units.val_pow_eq_pow_val, ZMod.coe_unitFive, map_neg, map_pow,
        map_ofNat] at hcast
      have hcast_u : ZMod.castHom hdvd (ZMod (2 ^ r')) (u : ZMod (2 ^ (e₀ + 2))) =
          (u.val.val : ZMod (2 ^ r')) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ (e₀ + 2)))]
        rw [map_natCast]
      rw [hcast_u] at hcast
      rw [hcast, hk'_zmod]
    rw [hu_zmod, hr'_eq]
    have hpow_le : 1 ≤ 2 ^ (e₀ - s + 2) := Nat.one_le_two_pow
    rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have htwo : (2 : ZMod (2 ^ r')) * 2 ^ (e₀ - s + 2) = 0 := by
      have h : ((2 * 2 ^ (e₀ - s + 2) : ℕ) : ZMod (2 ^ r')) = 0 := by
        rw [← pow_succ', ← hr'_eq, show r' - 1 + 1 = r' by omega, ZMod.natCast_self]
      simpa [Nat.cast_mul, Nat.cast_pow] using h
    linear_combination -htwo

/-- **Equivalence between `ζ_{2^t} - ζ_{2^t}⁻¹ ∉ K` and `K ∩ ℚ(ζ_{2^∞})` being totally real.**
When `ringChar K = 0` and `ζ_4 ∉ Kˣ`, the intersection `(algebraMap K Kbar).fieldRange ⊓
PaperLib.Algebra.cyclotomic2Inf Kbar ζ` is totally real (`NumberField.IsTotallyReal`) if and only
if `((ζ t : Kbar) - ((ζ t)⁻¹ : Kbar)) ∉ (algebraMap K Kbar).range` for all `t ≥ 2`. -/
theorem isTotallyReal_inf_cyclotomic2Inf_iff
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (hchar0 : ringChar K = 0) (ζ_4 : Kbarˣ)
    (hζ4 : IsPrimitiveRoot (ζ_4 : Kbar) 4)
    (hζ4_notMem : ζ_4 ∉ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (ζ : ℕ → Kbarˣ)
    (hζ : ∀ t, IsPrimitiveRoot (ζ t : Kbar) (2 ^ t) ∧ ζ (t + 1) ^ 2 = ζ t)
    (hζ2 : ζ 2 = ζ_4) :
    NumberField.IsTotallyReal ↥((algebraMap K Kbar).fieldRange ⊓ cyclotomic2Inf Kbar ζ) ↔
      ∀ t : ℕ, 2 ≤ t → ((ζ t : Kbar) - ((ζ t)⁻¹ : Kbar)) ∉ (algebraMap K Kbar).range := by
  have : CharP K 0 := hchar0 ▸ ringChar.charP K
  have : CharZero K := CharP.charP_to_charZero K
  have : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  let E : Subfield Kbar := (algebraMap K Kbar).fieldRange ⊓ cyclotomic2Inf Kbar ζ
  have : Algebra.IsAlgebraic ℚ E := by
    refine ⟨fun x ↦ ?_⟩
    have h_alg_Kbar : ∀ y ∈ cyclotomic2Inf Kbar ζ, IsAlgebraic ℚ y := by
      intro y hy
      induction hy using Subfield.closure_induction with
      | mem z hz =>
        rcases hz with ⟨t, rfl⟩
        exact ⟨Polynomial.X ^ (2 ^ t) - 1,
          (Polynomial.monic_X_pow_sub_C (1 : ℚ) (Nat.two_pow_pos t).ne').ne_zero,
          by simp [(hζ t).1.pow_eq_one]⟩
      | one => exact isAlgebraic_one
      | add a b _ _ ha hb => exact ha.add hb
      | neg a _ ha => exact ha.neg
      | mul a b _ _ ha hb => exact ha.mul hb
      | inv a _ ha => exact ha.inv
    exact (isAlgebraic_algebraMap_iff (algebraMap E Kbar).injective).mp (h_alg_Kbar x x.2.2)
  let C : ℕ → Subfield Kbar := fun t ↦ Subfield.closure {(ζ t : Kbar)}
  have hC_mono : Monotone C := by
    intro s t hst
    rw [Subfield.closure_le, Set.singleton_subset_iff]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
    have hpow : (ζ (s + k) : Kbar) ^ (2 ^ k) = (ζ s : Kbar) := by
      simpa [Units.val_pow_eq_pow_val] using
        congrArg Units.val (coherent_pow_two_pow (fun m ↦ (hζ m).2) s k)
    rw [← hpow]
    exact Subfield.pow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) _
  have hcyc_eq : cyclotomic2Inf Kbar ζ = ⨆ t : ℕ, C t := by
    apply le_antisymm
    · rw [cyclotomic2Inf_def, Subfield.closure_le]
      rintro z ⟨t, rfl⟩
      exact le_iSup C t (Subfield.subset_closure (Set.mem_singleton _))
    · refine iSup_le fun t ↦ ?_
      rw [Subfield.closure_le, Set.singleton_subset_iff]
      exact Subfield.subset_closure ⟨t, rfl⟩
  have hCt_alg : ∀ t : ℕ, Algebra.IsAlgebraic ℚ (C t) := fun t ↦ by
    refine ⟨fun x ↦ ?_⟩
    have h_alg_Kbar : ∀ y ∈ C t, IsAlgebraic ℚ y := by
      intro y hy
      induction hy using Subfield.closure_induction with
      | mem z hz =>
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact ⟨Polynomial.X ^ (2 ^ t) - 1,
          (Polynomial.monic_X_pow_sub_C (1 : ℚ) (Nat.two_pow_pos t).ne').ne_zero,
          by simp [(hζ t).1.pow_eq_one]⟩
      | one => exact isAlgebraic_one
      | add a b _ _ ha hb => exact ha.add hb
      | neg a _ ha => exact ha.neg
      | mul a b _ _ ha hb => exact ha.mul hb
      | inv a _ ha => exact ha.inv
    exact (isAlgebraic_algebraMap_iff (algebraMap (C t) Kbar).injective).mp (h_alg_Kbar x x.2)
  refine ⟨fun hTR t ht hmem ↦ ?_, fun hall ↦ ?_⟩
  · have hC_le : C t ≤ cyclotomic2Inf Kbar ζ :=
      Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (Subfield.subset_closure ⟨t, rfl⟩))
    let E_t : Subfield Kbar := (algebraMap K Kbar).fieldRange ⊓ C t
    have hEt_E : E_t ≤ E := inf_le_inf_left _ hC_le
    let : Algebra E_t (C t) := RingHom.toAlgebra (Subfield.inclusion inf_le_right)
    let : Algebra E_t E := RingHom.toAlgebra (Subfield.inclusion hEt_E)
    have : IsScalarTower ℚ E_t (C t) :=
      IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext (by simp)
    have : IsScalarTower ℚ E_t E :=
      IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext (by simp)
    have : Algebra.IsAlgebraic ℚ (C t) := hCt_alg t
    have : Algebra.IsAlgebraic E_t (C t) := Algebra.IsAlgebraic.tower_top (K := ℚ) E_t
    have : Algebra.IsAlgebraic E_t E := Algebra.IsAlgebraic.tower_top (K := ℚ) E_t
    let φCt : C t →ₐ[ℚ] ℂ := IsAlgClosed.lift
    let : Algebra E_t ℂ := RingHom.toAlgebra (φCt.toRingHom.comp (algebraMap E_t (C t)))
    let φE : E →ₐ[E_t] ℂ := IsAlgClosed.lift
    let δ_Et : E_t := ⟨(ζ t : Kbar) - ((ζ t)⁻¹ : Kbar),
      ⟨hmem, Subfield.sub_mem _ (Subfield.subset_closure (Set.mem_singleton _))
        (Subfield.inv_mem _ (Subfield.subset_closure (Set.mem_singleton _)))⟩⟩
    have hstar : star (φE (algebraMap E_t E δ_Et)) = φE (algebraMap E_t E δ_Et) := by
      have hm := NumberField.IsTotallyReal.maximalRealSubfield_eq_top (K := E)
      have hmem_max : algebraMap E_t E δ_Et ∈ NumberField.maximalRealSubfield E := by
        rw [hm]
        exact Subfield.mem_top _
      exact (NumberField.mem_maximalRealSubfield_iff _).mp hmem_max φE.toRingHom
    have hcomm : φE (algebraMap E_t E δ_Et) = φCt (algebraMap E_t (C t) δ_Et) :=
      φE.commutes δ_Et
    rw [hcomm] at hstar
    let zC : C t := ⟨(ζ t : Kbar), Subfield.subset_closure (Set.mem_singleton _)⟩
    have hzC_pow : (φCt zC) ^ (2 ^ t) = 1 := by
      rw [← map_pow]
      have h1 : zC ^ (2 ^ t) = 1 := Subtype.ext (by simp [zC, (hζ t).1.pow_eq_one])
      rw [h1, map_one]
    have hnorm : ‖φCt zC‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hzC_pow (Nat.two_pow_pos t).ne'
    have hinv_conj : (φCt zC)⁻¹ = star (φCt zC) := Complex.inv_eq_conj hnorm
    have hδ_val : φCt (algebraMap E_t (C t) δ_Et) = φCt zC - star (φCt zC) := by
      have h1 : algebraMap E_t (C t) δ_Et = zC - zC⁻¹ :=
        Subtype.ext (by change (δ_Et : Kbar) = _; simp [δ_Et, zC])
      rw [h1, map_sub, map_inv₀, hinv_conj]
    rw [hδ_val, star_sub, star_star] at hstar
    have hreal : φCt zC = star (φCt zC) := by
      have h2 : (2 : ℂ) * (φCt zC - star (φCt zC)) = 0 := by linear_combination -hstar
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
    have hz_sq : (φCt zC) ^ 2 = 1 := by
      calc
        (φCt zC) ^ 2 = φCt zC * φCt zC := by ring
        _ = φCt zC * star (φCt zC) := by conv_rhs => rw [← hreal]
        _ = φCt zC * (φCt zC)⁻¹ := by rw [hinv_conj]
        _ = 1 := mul_inv_cancel₀ ((map_ne_zero φCt).mpr (Subtype.coe_ne_coe.mp (ζ t).ne_zero))
    have hhalf_1 : (φCt zC) ^ (2 ^ (t - 1)) = 1 := by
      have h2t : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by
        rw [← pow_succ', show t - 2 + 1 = t - 1 by omega]
      rw [h2t, pow_mul, hz_sq, one_pow]
    have hhalf_neg1 : (φCt zC) ^ (2 ^ (t - 1)) = -1 := by
      rw [← map_pow]
      have h1 : zC ^ (2 ^ (t - 1)) = -1 :=
        Subtype.ext (by simpa [zC] using coherent_pow_half hζ (by omega : 1 ≤ t))
      rw [h1, map_neg, map_one]
    rw [hhalf_neg1] at hhalf_1
    exact absurd hhalf_1 (by norm_num)
  · rw [← NumberField.maximalRealSubfield_eq_top_iff_isTotallyReal]
    refine Subfield.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hx_sup : (x : Kbar) ∈ ⨆ t : ℕ, C t := hcyc_eq ▸ x.2.2
    obtain ⟨t₀, ht₀⟩ := (Subfield.mem_iSup_of_directed hC_mono.directed_le).mp hx_sup
    set t := max t₀ 2
    have ht2 : 2 ≤ t := le_max_right t₀ 2
    have hx_Ct : (x : Kbar) ∈ C t := hC_mono (le_max_left t₀ 2) ht₀
    let E_t : Subfield Kbar := (algebraMap K Kbar).fieldRange ⊓ C t
    have hC_le : C t ≤ cyclotomic2Inf Kbar ζ :=
      Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (Subfield.subset_closure ⟨t, rfl⟩))
    have hEt_E : E_t ≤ E := inf_le_inf_left _ hC_le
    let : Algebra E_t (C t) := RingHom.toAlgebra (Subfield.inclusion inf_le_right)
    have : IsScalarTower ℚ E_t (C t) :=
      IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext (by simp)
    have : Algebra.IsAlgebraic ℚ (C t) := hCt_alg t
    have : Algebra.IsAlgebraic E_t (C t) := Algebra.IsAlgebraic.tower_top (K := ℚ) E_t
    let : Algebra E_t ℂ := RingHom.toAlgebra (φ.comp (Subfield.inclusion hEt_E))
    let ψ : C t →ₐ[E_t] ℂ := IsAlgClosed.lift
    let x_Et : E_t := ⟨(x : Kbar), ⟨x.2.1, hx_Ct⟩⟩
    have hφψ : φ x = ψ (algebraMap E_t (C t) x_Et) := by
      exact (ψ.commutes x_Et).symm
    rw [hφψ]
    have : NeZero (2 ^ t) := ⟨(Nat.two_pow_pos t).ne'⟩
    have hCt_cyc : IsCyclotomicExtension {2 ^ t} ℚ (C t) := by
      let zC : C t := ⟨(ζ t : Kbar), Subfield.subset_closure (Set.mem_singleton _)⟩
      have hzC_prim : IsPrimitiveRoot zC (2 ^ t) :=
        IsPrimitiveRoot.of_map_of_injective (f := (C t).subtype) (hζ t).1 Subtype.val_injective
      have hsub_eq : IntermediateField.adjoin ℚ ({zC} : Set (C t)) = ⊤ := by
        refine IntermediateField.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        have hmem_adj : ∀ w (hw : w ∈ C t),
            (⟨w, hw⟩ : C t) ∈ IntermediateField.adjoin ℚ ({zC} : Set (C t)) := by
          intro w hw
          induction hw using Subfield.closure_induction with
          | mem z hz =>
            obtain rfl := Set.mem_singleton_iff.mp hz
            exact IntermediateField.mem_adjoin_simple_self ℚ zC
          | one => exact one_mem _
          | add a b ha hb iha ihb => exact add_mem iha ihb
          | neg a ha iha => exact neg_mem iha
          | mul a b ha hb iha ihb => exact mul_mem iha ihb
          | inv a ha iha => exact inv_mem iha
        exact hmem_adj y y.2
      have hadj_eq : Algebra.adjoin ℚ ({zC} : Set (C t)) = ⊤ := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          ((hCt_alg t).isAlgebraic zC), hsub_eq]
        rfl
      have hcyc_adj := hzC_prim.adjoin_isCyclotomicExtension ℚ
      exact IsCyclotomicExtension.equiv {2 ^ t} ℚ (Algebra.adjoin ℚ ({zC} : Set (C t)))
        ((Subalgebra.equivOfEq _ ⊤ hadj_eq).trans Subalgebra.topEquiv)
    have : NumberField (C t) := IsCyclotomicExtension.numberField {2 ^ t} ℚ (C t)
    have : IsGalois ℚ (C t) := IsCyclotomicExtension.isGalois {2 ^ t} ℚ (C t)
    by_contra hnot_star
    have hnot_max : algebraMap E_t (C t) x_Et ∉ NumberField.maximalRealSubfield (C t) := by
      intro hmem
      exact hnot_star ((NumberField.mem_maximalRealSubfield_iff _).mp hmem ψ.toRingHom)
    have hnot_fix : (IsCyclotomicExtension.Rat.galEquivZMod (2 ^ t) (C t)).symm (-1)
        (algebraMap E_t (C t) x_Et) ≠ algebraMap E_t (C t) x_Et := by
      intro hfix
      exact hnot_max ((TauCeti.IsCyclotomicExtension.Rat.galEquivZMod_symm_neg_one_apply_eq_self_iff
        (2 ^ t) (algebraMap E_t (C t) x_Et)).mp hfix)
    let E_t' : IntermediateField ℚ (C t) :=
      { (E_t.comap (C t).subtype) with
        algebraMap_mem' := fun q ↦ by
          change (algebraMap ℚ (C t) q : Kbar) ∈ E_t
          exact ⟨⟨algebraMap ℚ K q, by simp⟩, (algebraMap ℚ (C t) q).2⟩ }
    let H : Subgroup ((C t) ≃ₐ[ℚ] (C t)) := E_t'.fixingSubgroup
    let g := IsCyclotomicExtension.Rat.galEquivZMod (2 ^ t) (C t)
    let H' : Subgroup (ZMod (2 ^ t))ˣ := H.map g.toMonoidHom
    have hneg1_H' : -1 ∉ H' := by
      rintro ⟨τ, hτ, hτ_eq⟩
      have hτ_symm : τ = g.symm (-1) := (MulEquiv.eq_symm_apply g).mpr hτ_eq
      rw [hτ_symm] at hτ
      have hx_mem : algebraMap E_t (C t) x_Et ∈ E_t' := x_Et.2
      exact hnot_fix (hτ ⟨algebraMap E_t (C t) x_Et, hx_mem⟩)
    set e₀ : ℕ := t - 2
    have he₀ : t = e₀ + 2 := by omega
    have hpow_eq_e : 2 ^ t = 2 ^ (e₀ + 2) := congrArg (2 ^ ·) he₀
    let g_e : ((C t) ≃ₐ[ℚ] (C t)) ≃* (ZMod (2 ^ (e₀ + 2)))ˣ :=
      g.trans (Units.mapEquiv (ZMod.ringEquivCongr hpow_eq_e).toMulEquiv)
    let H'_e : Subgroup (ZMod (2 ^ (e₀ + 2)))ˣ := H.map g_e.toMonoidHom
    have hneg1_H'_e : -1 ∉ H'_e := by
      rintro ⟨τ, hτ, hτ_eq⟩
      refine hneg1_H' ⟨τ, hτ, ?_⟩
      apply (Units.mapEquiv (ZMod.ringEquivCongr hpow_eq_e).toMulEquiv).injective
      have h1 : Units.mapEquiv (ZMod.ringEquivCongr hpow_eq_e).toMulEquiv (-1) = -1 := by
        ext
        simp
      exact hτ_eq.trans h1.symm
    have hval_ge : ∀ τ : (C t) ≃ₐ[ℚ] (C t), (g τ).val.val = (g_e τ).val.val := by
      intro τ
      have hcast : ((g_e τ : (ZMod (2 ^ (e₀ + 2)))ˣ) : ZMod (2 ^ (e₀ + 2))) =
          ((g τ).val.val : ZMod (2 ^ (e₀ + 2))) := by
        change ZMod.ringEquivCongr hpow_eq_e ((g τ : (ZMod (2 ^ t))ˣ) : ZMod (2 ^ t)) = _
        conv_lhs => rw [← ZMod.natCast_zmod_val ((g τ : (ZMod (2 ^ t))ˣ) : ZMod (2 ^ t))]
        rw [map_natCast]
      have hlt : (g τ).val.val < 2 ^ (e₀ + 2) := by
        rw [← hpow_eq_e]
        exact (g τ).val.val_lt
      rw [hcast, ZMod.val_natCast_of_lt hlt]
    have hu0 : ∃ u₀ ∈ H'_e, (TauCeti.ZMod.unitsTwoPowEquiv e₀ u₀).toAdd.1 = 1 := by
      have hpow4 : (ζ t : Kbar) ^ (2 ^ e₀) = (ζ 2 : Kbar) := by
        have h := congrArg Units.val (coherent_pow_two_pow (fun s ↦ (hζ s).2) 2 e₀)
        rwa [add_comm, ← he₀, Units.val_pow_eq_pow_val] at h
      let z4C : C t := ⟨(ζ 2 : Kbar), by
        rw [← hpow4]
        exact Subfield.pow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) _⟩
      have hz4_notMem : z4C ∉ E_t' := by
        intro hz4
        exact notMem_range_of_units_notMem hζ4_notMem (hζ2 ▸ hz4.1)
      obtain ⟨τ₀, hτ₀_H, hτ₀_ne⟩ : ∃ τ₀ ∈ H, τ₀ z4C ≠ z4C := by
        by_contra! hall_fix
        have hmem_fix : z4C ∈ IntermediateField.fixedField H := fun ⟨τ, hτ⟩ ↦ hall_fix τ hτ
        rw [IsGalois.fixedField_fixingSubgroup E_t'] at hmem_fix
        exact hz4_notMem hmem_fix
      refine ⟨g_e τ₀, ⟨τ₀, hτ₀_H, rfl⟩, ?_⟩
      by_contra hs0
      have hs0' : (TauCeti.ZMod.unitsTwoPowEquiv e₀ (g_e τ₀)).toAdd.1 = 0 := by
        rcases (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1)
          (TauCeti.ZMod.unitsTwoPowEquiv e₀ (g_e τ₀)).toAdd.1 with h0 | h1
        · exact h0
        · exact absurd h1 hs0
      have hu_eq : g_e τ₀ = (TauCeti.ZMod.unitsTwoPowEquiv e₀).symm
          (Multiplicative.ofAdd (0, (TauCeti.ZMod.unitsTwoPowEquiv e₀ (g_e τ₀)).toAdd.2)) := by
        apply (TauCeti.ZMod.unitsTwoPowEquiv e₀).injective
        rw [MulEquiv.apply_symm_apply]
        apply Multiplicative.toAdd.injective
        exact Prod.ext hs0' rfl
      have h5_mod4 : (5 ^ ((TauCeti.ZMod.unitsTwoPowEquiv e₀ (g_e τ₀)).toAdd.2).val) % 4 = 1 := by
        rw [Nat.pow_mod, show 5 % 4 = 1 by decide, one_pow, Nat.mod_eq_of_lt (by decide)]
      have hu_mod4 : (g τ₀).val.val % 4 = 1 := by
        rw [hval_ge τ₀]
        have hsym := TauCeti.ZMod.unitsTwoPowEquiv_symm_apply e₀
          (0, (TauCeti.ZMod.unitsTwoPowEquiv e₀ (g_e τ₀)).toAdd.2)
        rw [← hu_eq, ZMod.val_zero, pow_zero, one_mul] at hsym
        have hdvd4 : 4 ∣ 2 ^ (e₀ + 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide]
          exact Nat.pow_dvd_pow 2 (by omega)
        have hcast := congrArg (ZMod.castHom hdvd4 (ZMod 4)) (congrArg Units.val hsym)
        simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitFive, map_pow, map_ofNat] at hcast
        have h5_4 : (5 : ZMod 4) = 1 := by decide
        rw [h5_4, one_pow] at hcast
        have hcast_u : ZMod.castHom hdvd4 (ZMod 4) ((g_e τ₀) : ZMod (2 ^ (e₀ + 2))) =
            ((g_e τ₀).val.val : ZMod 4) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val ((g_e τ₀) : ZMod (2 ^ (e₀ + 2)))]
          rw [map_natCast]
        rw [hcast_u] at hcast
        have hcast' : ((g_e τ₀).val.val : ZMod 4) = ((1 : ℕ) : ZMod 4) := by
          simpa using hcast
        have hmod := (ZMod.natCast_eq_natCast_iff' (g_e τ₀).val.val 1 4).mp hcast'
        exact hmod.trans (Nat.mod_eq_of_lt (by decide))
      let zC : C t := ⟨(ζ t : Kbar), Subfield.subset_closure (Set.mem_singleton _)⟩
      have hzC_pow : zC ^ (2 ^ t) = 1 :=
        Subtype.ext (by simp [zC, (hζ t).1.pow_eq_one])
      have hz4C_eq : z4C = zC ^ (2 ^ e₀) := Subtype.ext (by simp [z4C, zC, hpow4])
      have hz4C_pow4 : z4C ^ 4 = 1 := Subtype.ext (by simp [z4C, hζ2, hζ4.pow_eq_one])
      have hfix4 : τ₀ z4C = z4C := by
        rw [hz4C_eq, map_pow, IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq _ _ τ₀ hzC_pow,
          ← pow_mul, mul_comm, pow_mul, ← hz4C_eq, pow_eq_pow_mod _ hz4C_pow4, hu_mod4, pow_one]
      exact hτ₀_ne hfix4
    obtain ⟨r', hr'3, hr'le, hr'spec⟩ := zmod_two_pow_subgroup_dichotomy H'_e hneg1_H'_e hu0
    have hr'le_t : r' ≤ t := by omega
    have hpow_r' : (ζ t : Kbar) ^ (2 ^ (t - r')) = (ζ r' : Kbar) := by
      have h := congrArg Units.val
        (coherent_pow_two_pow (fun s ↦ (hζ s).2) r' (t - r'))
      rwa [Nat.add_sub_cancel' hr'le_t, Units.val_pow_eq_pow_val] at h
    let zr' : C t := ⟨(ζ r' : Kbar), by
      rw [← hpow_r']
      exact Subfield.pow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) _⟩
    have hzr'_pow : zr' ^ (2 ^ r') = 1 := Subtype.ext (by simp [zr', (hζ r').1.pow_eq_one])
    have hzr'_half : zr' ^ (2 ^ (r' - 1)) = -1 :=
      Subtype.ext (by simpa [zr'] using coherent_pow_half hζ (by omega : 1 ≤ r'))
    let δr' : C t := zr' - zr'⁻¹
    have hδr'_fix : δr' ∈ IntermediateField.fixedField H := by
      rintro ⟨τ, hτ⟩
      change τ δr' = δr'
      have hu_mem : g_e τ ∈ H'_e := ⟨τ, hτ, rfl⟩
      let zC : C t := ⟨(ζ t : Kbar), Subfield.subset_closure (Set.mem_singleton _)⟩
      have hzC_pow : zC ^ (2 ^ t) = 1 :=
        Subtype.ext (by simp [zC, (hζ t).1.pow_eq_one])
      have hzr'_eq : zr' = zC ^ (2 ^ (t - r')) := Subtype.ext (by simp [zr', zC, hpow_r'])
      have hτ_zr' : τ zr' = zr' ^ (g_e τ).val.val := by
        rw [← hval_ge τ, hzr'_eq, map_pow,
          IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq _ _ τ hzC_pow,
          ← pow_mul, mul_comm, pow_mul, ← hzr'_eq]
      rcases hr'spec (g_e τ) hu_mem with hmod1 | hmod2
      · have hmod_nat : (g_e τ).val.val % 2 ^ r' = 1 := by
          have hmod1' : ((g_e τ).val.val : ZMod (2 ^ r')) = ((1 : ℕ) : ZMod (2 ^ r')) := by
            simpa using hmod1
          have hm := (ZMod.natCast_eq_natCast_iff' (g_e τ).val.val 1 (2 ^ r')).mp hmod1'
          exact hm.trans (Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega)))
        have hfix_z : τ zr' = zr' := by
          rw [hτ_zr', pow_eq_pow_mod _ hzr'_pow, hmod_nat, pow_one]
        simp [δr', hfix_z]
      · have hlt_m : 2 ^ (r' - 1) - 1 < 2 ^ r' := by
          have h1 : 2 ^ (r' - 1) < 2 ^ r' := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
          exact lt_of_le_of_lt (Nat.sub_le _ _) h1
        have hmod_nat : (g_e τ).val.val % 2 ^ r' = 2 ^ (r' - 1) - 1 := by
          have hm := (ZMod.natCast_eq_natCast_iff' (g_e τ).val.val (2 ^ (r' - 1) - 1) (2 ^ r')).mp
            hmod2
          exact hm.trans (Nat.mod_eq_of_lt hlt_m)
        have hpow_m : zr' ^ (2 ^ (r' - 1) - 1) = -zr'⁻¹ := by
          have hmul : zr' ^ (2 ^ (r' - 1) - 1) * zr' = -1 := by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow), hzr'_half]
          calc
            zr' ^ (2 ^ (r' - 1) - 1) = (zr' ^ (2 ^ (r' - 1) - 1) * zr') * zr'⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (Subtype.coe_ne_coe.mp (ζ r').ne_zero), mul_one]
            _ = (-1) * zr'⁻¹ := by rw [hmul]
            _ = -zr'⁻¹ := neg_one_mul _
        have hfix_z : τ zr' = -zr'⁻¹ := by
          rw [hτ_zr', pow_eq_pow_mod _ hzr'_pow, hmod_nat, hpow_m]
        have hfix_inv : τ zr'⁻¹ = -zr' := by
          rw [map_inv₀, hfix_z, inv_neg, inv_inv]
        dsimp only [δr']
        rw [map_sub, hfix_z, hfix_inv]
        ring
    rw [IsGalois.fixedField_fixingSubgroup E_t'] at hδr'_fix
    have hδr'_range : ((ζ r' : Kbar) - ((ζ r')⁻¹ : Kbar)) ∈ (algebraMap K Kbar).range := by
      have h := hδr'_fix.1
      simpa [δr', zr'] using h
    exact hall r' (by omega) hδr'_range

/-- Order criterion for `PaperLib.Algebra.schinzelKernelGen` expressed in terms of
`NumberField.IsTotallyReal` of
`(algebraMap K Kbar).fieldRange ⊓ PaperLib.Algebra.cyclotomic2Inf Kbar ζ`. -/
theorem schinzelKernelGen_not_mem_powerSubgroup_iff_isTotallyReal
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (hchar : (ringExpChar K).Coprime 2) (ζ_4 : Kbarˣ)
    (hζ4 : IsPrimitiveRoot (ζ_4 : Kbar) 4)
    (hζ4_notMem : ζ_4 ∉ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (ζ : ℕ → Kbarˣ)
    (hζ : ∀ t, IsPrimitiveRoot (ζ t : Kbar) (2 ^ t) ∧ ζ (t + 1) ^ 2 = ζ t)
    (hζ2 : ζ 2 = ζ_4) {f : ℕ} (hf : 1 ≤ f) :
    ¬ (∃ z : Kˣ, schinzelKernelGen K Kbar ζ f = z ^ (2 ^ f)) ↔
      (f : ℕ∞) ≤ twoPowerRealTraceLevel K Kbar ζ ∨
        (ringChar K = 0 ∧
          NumberField.IsTotallyReal
            ↥((algebraMap K Kbar).fieldRange ⊓ cyclotomic2Inf Kbar ζ)) := by
  rw [schinzelKernelGen_not_mem_powerSubgroup_iff hchar ζ_4 hζ4 hζ4_notMem ζ hζ hζ2 hf]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨hchar0, hall⟩
    exact ⟨hchar0,
      (isTotallyReal_inf_cyclotomic2Inf_iff hchar0 ζ_4 hζ4 hζ4_notMem ζ hζ hζ2).mpr hall⟩
  · rintro ⟨hchar0, hTR⟩
    exact ⟨hchar0,
      (isTotallyReal_inf_cyclotomic2Inf_iff hchar0 ζ_4 hζ4 hζ4_notMem ζ hζ hζ2).mp hTR⟩

end OrderCriterion

end Algebra

end PaperLib
