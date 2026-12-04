module

public import PaperLib.Combinatorics.Additive.ZeroSumConstants.Defs

import PaperLib.Combinatorics.Additive.CyclicGaoInverse
import PaperLib.Combinatorics.Additive.ZeroSumConstants.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Exact Zero-Sum Constants, Properties C and D, and the Last `n`-Term Sum Conjecture

This module establishes exact evaluations of `egzConstant` (`s(G)`) and `etaConstant` (`η(G)`),
together with Gao's Properties C and D (`AddCommGroup.HasPropertyC`, `AddCommGroup.HasPropertyD`),
for several fundamental families of finite abelian groups, and formalizes the last `n`-term sum
conjecture (`AddCommGroup.ZeroIsLastNSumConjecture`).

## Main declarations

- `AddCommGroup.hasPropertyC_and_etaConstant_of_hasPropertyD`: general `0`-padding reduction
  deriving `etaConstant` and Property C from Property D.
- `AddCommGroup.zeroSumConstants_of_subsingleton`: trivial / subsingleton groups.
- `AddCommGroup.egzConstant_isAddCyclic`, `AddCommGroup.etaConstant_isAddCyclic`,
  `AddCommGroup.hasPropertyD_isAddCyclic`, `AddCommGroup.hasPropertyC_isAddCyclic` (plus `ZMod n`
  and `Fin 1 → ZMod n` specializations): exact constants and Properties C and D for finite
  cyclic groups.
- `AddCommGroup.zeroSumConstants_of_exponent_eq_two`: exact constants and Properties C and D for
  groups of exponent `2`.
- `AddCommGroup.egzConstant_pi_zmod_two_pow`, `AddCommGroup.hasPropertyD_pi_zmod_two_pow`,
  `AddCommGroup.etaConstant_pi_zmod_two_pow`, `AddCommGroup.hasPropertyC_pi_zmod_two_pow`:
  Harborth equality and Properties D and C for `(Fin r → ZMod (2 ^ a))` (`1 ≤ a`, `1 ≤ r`).
- `AddCommGroup.goodShortMaxCard_three_eq`, `AddCommGroup.egzConstant_pi_zmod_three`,
  `AddCommGroup.hasPropertyD_pi_zmod_three`, `AddCommGroup.etaConstant_pi_zmod_three`,
  `AddCommGroup.hasPropertyC_pi_zmod_three`: exact formulas and Properties D and C for
  `(Fin r → ZMod 3)`.
- `AddCommGroup.ZeroIsLastNSumConjectureFor`, `AddCommGroup.ZeroIsLastNSumConjecture`,
  `Multiset.nTermSums_eq_compl_zero_of_maximal`,
  `Multiset.not_hasZeroSumSubseq_erase_add_sub_of_notMem_nTermSums`,
  `AddCommGroup.HasPropertyD.zeroIsLastNSumConjectureFor`: the canonical open last `n`-term sum
  conjecture, sufficiency of a term of multiplicity `exp G - 1` in maximal zero-sum-free
  sequences, replacement stability, resolution for all groups with Property D (including
  `C_{2^a}^r`, `C_3^r`, and cyclic groups), and concrete extremal witnesses.
-/

public section

open scoped BigOperators

namespace AddCommGroup

open PaperLib.AddCommGroup

section ReductionAndSubsingleton

/-- General `0`-padding reduction: if `G` has Property D and `egzConstant G - 1 = L + (exp G - 1)`
with `L + 1 ≤ etaConstant G`, then `etaConstant G = L + 1` and `G` has Property C. -/
theorem hasPropertyC_and_etaConstant_of_hasPropertyD {G : Type*} [AddCommGroup G] [Finite G]
    (hexp2 : 2 ≤ AddMonoid.exponent G) {L : ℕ} (hD : HasPropertyD G)
    (hegz : egzConstant G - 1 = L + (AddMonoid.exponent G - 1))
    (heta_lb : L + 1 ≤ etaConstant G) :
    etaConstant G = L + 1 ∧ HasPropertyC G := by
  classical
  set n := AddMonoid.exponent G
  have hegz_eq : egzConstant G = L + n := by have := egzConstant_pos G; omega
  have heta_ub : etaConstant G ≤ L + 1 := by
    rw [etaConstant_le_iff_short]
    refine ⟨Nat.succ_pos _, fun S hS ↦ ?_⟩
    rw [← Multiset.hasZeroSumSubseq_replicate_zero_add_iff (by omega)]
    exact hasZeroSumSubseq_of_egzConstant_le (by simp; omega)
  have heta_eq : etaConstant G = L + 1 := le_antisymm heta_ub heta_lb
  refine ⟨heta_eq, ?_⟩
  rw [hasPropertyC_def]
  intro S hSc hSno
  have hSc' : S.card = L := by rw [hSc, heta_eq]; omega
  let S' : Multiset G := Multiset.replicate (n - 1) 0 + S
  have hS'c : S'.card = egzConstant G - 1 := by
    simp only [S', Multiset.card_add, Multiset.card_replicate, hSc', hegz_eq]; omega
  have hS'no : ¬ PaperLib.Multiset.HasZeroSumSubseq n S' := by
    rwa [Multiset.hasZeroSumSubseq_replicate_zero_add_iff (by omega)]
  rw [hasPropertyD_def] at hD
  obtain ⟨T, hT_eq⟩ := hD S' hS'c hS'no
  have h0_mem : (0 : G) ∈ T := by
    have h0S' : (0 : G) ∈ S' :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    rw [hT_eq, Finset.mem_repeatElem] at h0S'
    exact h0S'.2
  have hT_split : T.repeatElem (n - 1) =
      Multiset.replicate (n - 1) 0 + (T.erase 0).repeatElem (n - 1) := by
    have hins : insert (0 : G) (T.erase 0) = T := Finset.insert_erase h0_mem
    conv_lhs => rw [← hins, Finset.repeatElem_insert (Finset.notMem_erase 0 T)]
  rw [hT_split] at hT_eq
  rw [Multiset.ofFormSetRep_iff]
  exact ⟨T.erase 0, add_left_cancel hT_eq⟩

/-- Trivial / subsingleton abelian groups satisfy `egzConstant = 1`, `etaConstant = 1`,
`HasPropertyD`, and `HasPropertyC`. -/
theorem zeroSumConstants_of_subsingleton {G : Type*} [AddCommGroup G] [Subsingleton G] :
    egzConstant G = 1 ∧ etaConstant G = 1 ∧ HasPropertyD G ∧ HasPropertyC G := by
  have hexp : AddMonoid.exponent G = 1 := AddMonoid.exp_eq_one_of_subsingleton
  have hegz_le : egzConstant G ≤ 1 := by
    have h := egzConstant_le_card_mul_pred_add_one G
    rw [hexp, Nat.sub_self, mul_zero, zero_add] at h
    exact h
  have hegz : egzConstant G = 1 := le_antisymm hegz_le (egzConstant_pos G)
  have heta : etaConstant G = 1 :=
    le_antisymm ((etaConstant_le_egzConstant G).trans hegz.le) (etaConstant_pos G)
  have hD : HasPropertyD G := by
    rw [hasPropertyD_def]
    intro S hSc _
    have hS0 : S = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hS0]
    exact Multiset.zero_ofFormSetRep _
  have hC : HasPropertyC G := by
    rw [hasPropertyC_def]
    intro S hSc _
    have hS0 : S = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hS0]
    exact Multiset.zero_ofFormSetRep _
  exact ⟨hegz, heta, hD, hC⟩

end ReductionAndSubsingleton

section CyclicGroups

/-- For every finite cyclic additive group `G`, `egzConstant G = 2 * Nat.card G - 1`. -/
theorem egzConstant_isAddCyclic (G : Type*) [AddCommGroup G] [Finite G] [IsAddCyclic G] :
    egzConstant G = 2 * Nat.card G - 1 :=
  PaperLib.IsAddCyclic.egzConstant_eq_two_mul_card_sub_one G

/-- For every finite cyclic additive group `G`, `etaConstant G = Nat.card G`. -/
theorem etaConstant_isAddCyclic (G : Type*) [AddCommGroup G] [Finite G] [IsAddCyclic G] :
    etaConstant G = Nat.card G :=
  PaperLib.IsAddCyclic.etaConstant_eq_card G

/-- Every finite cyclic additive group has Property D. -/
theorem hasPropertyD_isAddCyclic (G : Type*) [AddCommGroup G] [Finite G] [IsAddCyclic G] :
    HasPropertyD G := by
  set n := Nat.card G
  have hn_pos : 0 < n := Nat.card_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with h1 | hn2
  · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact zeroSumConstants_of_subsingleton.2.2.1
  · have hne : NeZero n := ⟨by omega⟩
    let e : ZMod n ≃+ G := zmodAddCyclicAddEquiv ‹IsAddCyclic G›
    rw [← hasPropertyD_congr e, hasPropertyD_def]
    intro S hSc hSno
    have hegz : egzConstant (ZMod n) = 2 * n - 1 := by
      rw [egzConstant_isAddCyclic, Nat.card_zmod]
    have hexp : AddMonoid.exponent (ZMod n) = n := ZMod.exponent n
    rw [hegz] at hSc
    rw [hexp, PaperLib.Multiset.hasZeroSumSubseq_iff] at hSno
    rw [hexp, Multiset.ofFormSetRep_iff]
    rw [ZMod.not_exists_submultiset_card_sum_eq_zero_iff hn2 (by omega)] at hSno
    rcases hSno with ⟨a, b, hab, rfl⟩
    have h10 : (1 : ZMod n) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
      omega
    have hab_ne : a ≠ b := by
      intro h; subst h; simp only [sub_self] at hab
      exact h10 (isUnit_zero_iff.mp hab).symm
    refine ⟨{a, b}, ?_⟩
    rw [Finset.repeatElem_insert (by simp [hab_ne]), Finset.repeatElem_eq_sum]
    simp

/-- Every finite cyclic additive group has Property C. -/
theorem hasPropertyC_isAddCyclic (G : Type*) [AddCommGroup G] [Finite G] [IsAddCyclic G] :
    HasPropertyC G := by
  set n := Nat.card G
  have hn_pos : 0 < n := Nat.card_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with h1 | hn2
  · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact zeroSumConstants_of_subsingleton.2.2.2
  · have hexp : AddMonoid.exponent G = n := IsAddCyclic.exponent_eq_card
    have hD := hasPropertyD_isAddCyclic G
    have hegz := egzConstant_isAddCyclic G
    have heta_lb : (n - 1) + 1 ≤ etaConstant G := by rw [etaConstant_isAddCyclic]; omega
    exact (hasPropertyC_and_etaConstant_of_hasPropertyD (by omega) hD
      (by rw [hegz, hexp]; omega) heta_lb).2

theorem hasPropertyD_zmod (n : ℕ) [NeZero n] : HasPropertyD (ZMod n) :=
  hasPropertyD_isAddCyclic (ZMod n)

theorem hasPropertyC_zmod (n : ℕ) [NeZero n] : HasPropertyC (ZMod n) :=
  hasPropertyC_isAddCyclic (ZMod n)

theorem hasPropertyD_finOne_zmod (n : ℕ) [NeZero n] : HasPropertyD (Fin 1 → ZMod n) :=
  (hasPropertyD_congr (AddEquiv.funUnique (Fin 1) (ZMod n))).mpr (hasPropertyD_zmod n)

theorem hasPropertyC_finOne_zmod (n : ℕ) [NeZero n] : HasPropertyC (Fin 1 → ZMod n) :=
  (hasPropertyC_congr (AddEquiv.funUnique (Fin 1) (ZMod n))).mpr (hasPropertyC_zmod n)

end CyclicGroups

section ExponentTwo

/-- Every finite abelian group `G` of exponent `2` satisfies `egzConstant G = Nat.card G + 1`,
`etaConstant G = Nat.card G`, `HasPropertyD G`, and `HasPropertyC G`. -/
theorem zeroSumConstants_of_exponent_eq_two {G : Type*} [AddCommGroup G] [Finite G]
    (hexp : AddMonoid.exponent G = 2) :
    egzConstant G = Nat.card G + 1 ∧ etaConstant G = Nat.card G ∧
      HasPropertyD G ∧ HasPropertyC G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have htwo : ∀ x y : G, x + y = 0 ↔ x = y := by
    intro x y
    have h2y : y + y = 0 := by
      simpa [two_smul, hexp] using AddMonoid.exponent_nsmul_eq_zero y
    have hneg : -y = y := neg_eq_of_add_eq_zero_left h2y
    rw [add_eq_zero_iff_eq_neg, hneg]
  have hno_iff : ∀ S : Multiset G,
      ¬ PaperLib.Multiset.HasZeroSumSubseq 2 S ↔ ∀ g : G, S.count g ≤ 1 := by
    intro S
    rw [PaperLib.Multiset.hasZeroSumSubseq_iff]
    constructor
    · intro hno g
      by_contra hgt
      have hrep := Multiset.le_count_iff_replicate_le.mp (by omega : 2 ≤ S.count g)
      exact hno ⟨Multiset.replicate 2 g, hrep, Multiset.card_replicate 2 g,
        by simp [(htwo g g).mpr rfl]⟩
    · rintro hcnt ⟨T, hTS, hTc, hTsum⟩
      obtain ⟨x, y, hxy⟩ : ∃ x y : G, T = {x, y} := by
        obtain ⟨l, rfl⟩ := Quot.exists_rep T
        rcases l with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hTc
        exact ⟨x, y, rfl⟩
      subst hxy
      have hsum0 : x + y = 0 := by simpa [Multiset.insert_eq_cons] using hTsum
      obtain rfl := (htwo x y).mp hsum0
      have hle2 : 2 ≤ S.count x := by
        have h := (Multiset.le_iff_count.mp hTS) x
        simpa [Multiset.insert_eq_cons] using h
      exact absurd (hcnt x) (by omega)
  have hegz_ub : egzConstant G ≤ Nat.card G + 1 := by
    rw [egzConstant_le_iff, hexp]
    refine ⟨Nat.succ_pos _, fun S hS ↦ ?_⟩
    by_contra hno
    have hcnt := (hno_iff S).mp hno
    have hle : S.card ≤ Nat.card G := calc
      S.card = ∑ g : G, S.count g := by simp
      _ ≤ ∑ _ : G, 1 := Finset.sum_le_sum fun g _ ↦ hcnt g
      _ = Nat.card G := by simp [Nat.card_eq_fintype_card]
    omega
  have hegz_lb : Nat.card G < egzConstant G := by
    rw [lt_egzConstant_iff, hexp]
    refine ⟨Finset.univ.repeatElem 1, by simp [Nat.card_eq_fintype_card], ?_⟩
    rw [hno_iff]
    intro g; simp
  have hegz : egzConstant G = Nat.card G + 1 := by omega
  have hD : HasPropertyD G := by
    rw [hasPropertyD_def]
    intro S hSc hSno
    rw [hexp] at hSno ⊢
    rw [Multiset.ofFormSetRep_iff]
    have hcnt := (hno_iff S).mp hSno
    have hSc' : S.card = Fintype.card G := by rw [hSc, hegz, Nat.card_eq_fintype_card]; omega
    have hall1 : ∀ g : G, S.count g = 1 := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨g₀, hg₀⟩
      have hg₀' : S.count g₀ = 0 := by have := hcnt g₀; omega
      have hsum : S.card ≤ Fintype.card G - 1 := calc
        S.card = ∑ g : G, S.count g := by simp
        _ = ∑ g ∈ Finset.univ.erase g₀, S.count g := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g₀), hg₀', zero_add]
        _ ≤ ∑ _ ∈ Finset.univ.erase g₀, 1 := Finset.sum_le_sum fun g _ ↦ hcnt g
        _ = Fintype.card G - 1 := by simp
      have hpos : 0 < Fintype.card G := Fintype.card_pos
      omega
    refine ⟨Finset.univ, ?_⟩
    ext g
    simp [hall1 g]
  have hcard_pos : 0 < Nat.card G := Nat.card_pos
  have hC_eta := hasPropertyC_and_etaConstant_of_hasPropertyD (by omega) hD
    (L := Nat.card G - 1) (by rw [hegz, hexp]; omega) (by
      suffices Nat.card G - 1 < etaConstant G by omega
      rw [lt_etaConstant_iff_short, hexp]
      refine ⟨(Finset.univ.erase 0).repeatElem 1, ?_, ?_⟩
      · rw [Finset.card_repeatElem, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Nat.card_eq_fintype_card]
      rw [← Multiset.hasZeroSumSubseq_replicate_zero_add_iff (by omega), hno_iff]
      intro g
      by_cases hg : g = 0 <;> simp [hg])
  have heta : etaConstant G = Nat.card G := by omega
  exact ⟨hegz, heta, hD, hC_eta.2⟩

end ExponentTwo

section TwoPowCase

private def piCastTwoHom (r m : ℕ) : (Fin r → ZMod (2 * m)) →+ (Fin r → ZMod 2) where
  toFun v i := ZMod.castHom ⟨m, rfl⟩ (ZMod 2) (v i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; exact map_add (ZMod.castHom ⟨m, rfl⟩ (ZMod 2)) (x i) (y i)

private def doublePiHom (r m : ℕ) [NeZero m] : (Fin r → ZMod m) →+ (Fin r → ZMod (2 * m)) where
  toFun v i := ((2 * (v i).val : ℕ) : ZMod (2 * m))
  map_zero' := by ext i; simp
  map_add' x y := by
    ext i
    have hdiv := Nat.div_add_mod ((x i).val + (y i).val) m
    rw [Pi.add_apply, Pi.add_apply, ZMod.val_add]
    have hmul : 2 * (((x i).val + (y i).val) % m) + (2 * m) * (((x i).val + (y i).val) / m) =
        2 * (x i).val + 2 * (y i).val := by
      calc
        2 * (((x i).val + (y i).val) % m) + (2 * m) * (((x i).val + (y i).val) / m)
            = 2 * (m * (((x i).val + (y i).val) / m) + ((x i).val + (y i).val) % m) := by ring
        _ = 2 * ((x i).val + (y i).val) := by rw [hdiv]
        _ = 2 * (x i).val + 2 * (y i).val := by ring
    have hcast : ((2 * (((x i).val + (y i).val) % m) +
        (2 * m) * (((x i).val + (y i).val) / m) : ℕ) : ZMod (2 * m)) =
        ((2 * (x i).val + 2 * (y i).val : ℕ) : ZMod (2 * m)) := congrArg Nat.cast hmul
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hcast

private lemma doublePiHom_halve {r m : ℕ} [NeZero m] (hm : 1 ≤ m) {x : Fin r → ZMod (2 * m)}
    (hx : piCastTwoHom r m x = 0) :
    doublePiHom r m (fun i ↦ ((x i).val / 2 : ℕ)) = x := by
  have hne2 : NeZero (2 * m) := ⟨by omega⟩
  ext i
  have hcast : ZMod.castHom ⟨m, rfl⟩ (ZMod 2) (x i) = ((x i).val : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (x i)]
    exact map_natCast _ (x i).val
  have hdvd : 2 ∣ (x i).val :=
    (ZMod.natCast_eq_zero_iff (x i).val 2).mp (hcast.symm.trans (congrFun hx i))
  have hdiv_lt : (x i).val / 2 < m :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr ((x i).val_lt.trans_eq (mul_comm 2 m))
  simp only [doublePiHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    ZMod.val_natCast_of_lt hdiv_lt, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]

private lemma exists_le_of_le_map_local {α β : Type*} (f : α → β) {S : Multiset α}
    {T' : Multiset β} (h : T' ≤ S.map f) : ∃ T ≤ S, T.map f = T' := by
  classical
  induction T' using Multiset.induction_on generalizing S with
  | empty => exact ⟨0, Multiset.zero_le S, Multiset.map_zero f⟩
  | cons b T' ih =>
    rcases Multiset.mem_map.mp (Multiset.mem_of_le h (Multiset.mem_cons_self b T')) with
      ⟨a, ha, rfl⟩
    rcases Multiset.exists_cons_of_mem ha with ⟨S₁, rfl⟩
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    rcases ih h with ⟨T₁, hT₁, hmap⟩
    exact ⟨a ::ₘ T₁, Multiset.cons_le_cons a hT₁, by simp [hmap]⟩

private lemma exists_mod2_pair {r m : ℕ} (S : Multiset (Fin r → ZMod (2 * m)))
    (hS : 2 ^ r < S.card) :
    ∃ P ≤ S, P.card = 2 ∧ piCastTwoHom r m P.sum = 0 := by
  classical
  let π := piCastTwoHom r m
  have hcard_lt : Fintype.card (Fin r → ZMod 2) < (S.map π).card := by
    rw [Multiset.card_map, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact hS
  have hnot_nodup : ¬ (S.map π).Nodup := fun hnd ↦ by
    have hle : (S.map π).card ≤ Fintype.card (Fin r → ZMod 2) := by
      rw [← Multiset.toFinset_card_of_nodup hnd]
      exact Finset.card_le_univ _
    omega
  rw [Multiset.nodup_iff_count_le_one] at hnot_nodup
  push Not at hnot_nodup
  rcases hnot_nodup with ⟨z, hz⟩
  have hrep_le : Multiset.replicate 2 z ≤ S.map π :=
    Multiset.le_count_iff_replicate_le.mp hz
  rcases exists_le_of_le_map_local π hrep_le with ⟨P, hPS, hPmap⟩
  refine ⟨P, hPS, by simpa using congrArg Multiset.card hPmap, ?_⟩
  rw [map_multiset_sum, hPmap, Multiset.sum_replicate]
  ext i
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma extract_mod2_pairs (r m : ℕ) :
    ∀ k : ℕ, ∀ S : Multiset (Fin r → ZMod (2 * m)),
      2 * k + (2 ^ r - 1) ≤ S.card →
      ∃ 𝓜 : Multiset (Multiset (Fin r → ZMod (2 * m))),
      ∃ R : Multiset (Fin r → ZMod (2 * m)),
        𝓜.card = k ∧ 𝓜.sum + R = S ∧
        ∀ P ∈ 𝓜, P.card = 2 ∧ piCastTwoHom r m P.sum = 0
  | 0, S, _ => ⟨0, S, rfl, zero_add S, by simp⟩
  | k + 1, S, hS => by
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rcases exists_mod2_pair S (by omega) with ⟨P, hPS, hPc, hPsum⟩
    rcases Multiset.le_iff_exists_add.mp hPS with ⟨S', rfl⟩
    have hS' : 2 * k + (2 ^ r - 1) ≤ S'.card := by
      rw [Multiset.card_add, hPc] at hS
      omega
    rcases extract_mod2_pairs r m k S' hS' with ⟨𝓜, R, hMc, hMR, hM⟩
    refine ⟨P ::ₘ 𝓜, R, by simp [hMc], ?_, ?_⟩
    · rw [Multiset.sum_cons, ← hMR]; ac_rfl
    · intro Q hQ
      rcases Multiset.mem_cons.mp hQ with rfl | hQ
      · exact ⟨hPc, hPsum⟩
      · exact hM Q hQ

private lemma multiset_sum_card_two {α : Type*} {B : Multiset (Multiset α)}
    (h2 : ∀ P ∈ B, P.card = 2) : B.sum.card = B.card * 2 := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons P tl ih =>
    rw [Multiset.sum_cons, Multiset.card_add, h2 P (Multiset.mem_cons_self P tl),
      ih (fun Q hQ ↦ h2 Q (Multiset.mem_cons_of_mem hQ)), Multiset.card_cons]
    ring

private lemma multiset_sum_sum {G : Type*} [AddCommMonoid G] (B : Multiset (Multiset G)) :
    B.sum.sum = (B.map Multiset.sum).sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons P tl ih => rw [Multiset.sum_cons, Multiset.sum_add, Multiset.map_cons,
      Multiset.sum_cons, ih]

private lemma mem_multiset_sum {α : Type*} {x : α} {𝓜 : Multiset (Multiset α)}
    (hx : x ∈ 𝓜.sum) : ∃ P ∈ 𝓜, x ∈ P := by
  induction 𝓜 using Multiset.induction_on with
  | empty => simp at hx
  | cons P tl ih =>
    rw [Multiset.sum_cons, Multiset.mem_add] at hx
    rcases hx with hP | htl
    · exact ⟨P, Multiset.mem_cons_self P tl, hP⟩
    · rcases ih htl with ⟨Q, hQ, hxQ⟩
      exact ⟨Q, Multiset.mem_cons_of_mem hQ, hxQ⟩

private lemma hasZeroSumSubseq_of_mod2_sub {r m : ℕ} [NeZero m] (hm : 1 ≤ m)
    {S : Multiset (Fin r → ZMod (2 * m))}
    {𝓜 : Multiset (Multiset (Fin r → ZMod (2 * m)))}
    (hMS : 𝓜.sum ≤ S) (hM : ∀ P ∈ 𝓜, P.card = 2 ∧ piCastTwoHom r m P.sum = 0)
    (hw : PaperLib.Multiset.HasZeroSumSubseq m
      (𝓜.map (fun P i ↦ (((P.sum i).val / 2 : ℕ) : ZMod m)))) :
    PaperLib.Multiset.HasZeroSumSubseq (2 * m) S := by
  let q : Multiset (Fin r → ZMod (2 * m)) → Fin r → ZMod m :=
    fun P i ↦ (((P.sum i).val / 2 : ℕ) : ZMod m)
  rw [PaperLib.Multiset.hasZeroSumSubseq_iff] at hw ⊢
  rcases hw with ⟨w, hwM, hwc, hwsum⟩
  rcases exists_le_of_le_map_local q hwM with ⟨B, hBM, hBq⟩
  rcases Multiset.le_iff_exists_add.mp hBM with ⟨C, hMC⟩
  have hBS : B.sum ≤ S := by
    refine le_trans ?_ hMS
    rw [hMC, Multiset.sum_add]
    exact le_self_add
  have hBc : B.card = m := by simpa [← hBq] using hwc
  have hB_two : ∀ P ∈ B, P.card = 2 := fun P hP ↦ (hM P (Multiset.mem_of_le hBM hP)).1
  have hBcard : B.sum.card = 2 * m := by
    rw [multiset_sum_card_two hB_two, hBc, mul_comm]
  have hBsum : B.sum.sum = 0 := by
    have h2 : B.map Multiset.sum = (B.map q).map (doublePiHom r m) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun P hP ↦
        (doublePiHom_halve hm (hM P (Multiset.mem_of_le hBM hP)).2).symm
    rw [multiset_sum_sum B, h2, hBq, ← map_multiset_sum, hwsum, map_zero]
  exact ⟨B.sum, hBS, hBcard, hBsum⟩

private lemma hasZeroSumSubseq_of_mod2_pairs {r m : ℕ} [NeZero m] (hm : 1 ≤ m)
    (hegz_m : egzConstant (Fin r → ZMod m) = 2 ^ r * (m - 1) + 1)
    {S : Multiset (Fin r → ZMod (2 * m))}
    {𝓜 : Multiset (Multiset (Fin r → ZMod (2 * m)))}
    (hMS : 𝓜.sum ≤ S) (hM : ∀ P ∈ 𝓜, P.card = 2 ∧ piCastTwoHom r m P.sum = 0)
    (hMc : 2 ^ r * (m - 1) + 1 ≤ 𝓜.card) :
    PaperLib.Multiset.HasZeroSumSubseq (2 * m) S := by
  let q : Multiset (Fin r → ZMod (2 * m)) → Fin r → ZMod m :=
    fun P i ↦ (((P.sum i).val / 2 : ℕ) : ZMod m)
  have hq_le : egzConstant (Fin r → ZMod m) ≤ (𝓜.map q).card := by
    rw [Multiset.card_map, hegz_m]; exact hMc
  have hzero := hasZeroSumSubseq_of_egzConstant_le hq_le
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [PaperLib.Multiset.hasZeroSumSubseq_iff]
    obtain ⟨B, hBM, hBc⟩ : ∃ B ≤ 𝓜, B.card = m := by
      classical
      obtain ⟨l, rfl⟩ := Quot.exists_rep 𝓜
      have hm_le : m ≤ l.length := by
        have h1 : 2 ^ 0 * (m - 1) + 1 = m := by omega
        rw [h1] at hMc
        exact hMc
      exact ⟨(l.take m : List _), Multiset.coe_le.mpr (List.take_sublist m l).subperm,
        by simp [List.length_take, Nat.min_eq_left hm_le]⟩
    rcases Multiset.le_iff_exists_add.mp hBM with ⟨C, hMC⟩
    have hBS : B.sum ≤ S := by
      refine le_trans ?_ hMS
      rw [hMC, Multiset.sum_add]
      exact le_self_add
    have hB_two : ∀ P ∈ B, P.card = 2 := fun P hP ↦ (hM P (Multiset.mem_of_le hBM hP)).1
    have hBcard : B.sum.card = 2 * m := by
      rw [multiset_sum_card_two hB_two, hBc, mul_comm]
    exact ⟨B.sum, hBS, hBcard, by ext i; exact Fin.elim0 i⟩
  · have hne_r : NeZero r := ⟨hr0⟩
    rw [AddMonoid.exponent_pi_zmod] at hzero
    exact hasZeroSumSubseq_of_mod2_sub hm hMS hM hzero

private lemma eq_of_single_replace_ofFormSetRep {G : Type*} [Fintype G] {m : ℕ} (hm : 2 ≤ m)
    {c d : G} {W₀ : Multiset G} (hcard2 : m = 2 → (c ::ₘ W₀).card = Fintype.card G)
    (h1 : (c ::ₘ W₀).OfFormSetRep (m - 1)) (h2 : (d ::ₘ W₀).OfFormSetRep (m - 1)) : d = c := by
  classical
  rcases eq_or_lt_of_le hm with rfl | hm3
  · rw [Multiset.ofFormSetRep_iff] at h1 h2
    rcases h1 with ⟨T₁, hT₁⟩
    rcases h2 with ⟨T₂, hT₂⟩
    have hWcard := hcard2 rfl
    have hT₁_card : T₁.card = Fintype.card G := by
      have := congrArg Multiset.card hT₁
      rw [hWcard] at this
      simpa using this.symm
    have hT₂_card : T₂.card = Fintype.card G := by
      have := congrArg Multiset.card hT₂
      simp only [Multiset.card_cons, Finset.card_repeatElem, Nat.add_one_sub_one, mul_one] at this
      have hW0c : W₀.card + 1 = Fintype.card G := by simpa using hWcard
      omega
    rw [Finset.eq_univ_of_card T₁ hT₁_card] at hT₁
    rw [Finset.eq_univ_of_card T₂ hT₂_card] at hT₂
    exact (Multiset.cons_inj_left W₀).mp (hT₂.trans hT₁.symm)
  · have hcnt1 : (c ::ₘ W₀).count c = m - 1 :=
      Multiset.ofFormSetRep_iff_forall_count.mp h1 c (Multiset.mem_cons_self c W₀)
    have hc_mem_W₀ : c ∈ W₀ := by
      rw [Multiset.count_cons_self] at hcnt1
      exact Multiset.count_pos.mp (by omega)
    have hcnt2 : (d ::ₘ W₀).count c = m - 1 :=
      Multiset.ofFormSetRep_iff_forall_count.mp h2 c (Multiset.mem_cons_of_mem hc_mem_W₀)
    by_contra hdc
    rw [Multiset.count_cons_of_ne (Ne.symm hdc)] at hcnt2
    rw [Multiset.count_cons_self] at hcnt1
    omega

private lemma twoPow_inductive_step {r m : ℕ} [NeZero m] [NeZero r] (hm : 2 ≤ m)
    (hegz_m : egzConstant (Fin r → ZMod m) = 2 ^ r * (m - 1) + 1)
    (hD_m : HasPropertyD (Fin r → ZMod m)) :
    egzConstant (Fin r → ZMod (2 * m)) = 2 ^ r * (2 * m - 1) + 1 ∧
      HasPropertyD (Fin r → ZMod (2 * m)) := by
  classical
  have hne_2m : NeZero (2 * m) := ⟨by omega⟩
  let π := piCastTwoHom r m
  let q : Multiset (Fin r → ZMod (2 * m)) → Fin r → ZMod m :=
    fun P i ↦ (((P.sum i).val / 2 : ℕ) : ZMod m)
  have hegz_ub : egzConstant (Fin r → ZMod (2 * m)) ≤ 2 ^ r * (2 * m - 1) + 1 := by
    rw [egzConstant_le_iff, AddMonoid.exponent_pi_zmod]
    refine ⟨Nat.succ_pos _, fun S hS ↦ ?_⟩
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hS' : 2 * (2 ^ r * (m - 1) + 1) + (2 ^ r - 1) ≤ S.card := by
      have hid : 2 * (2 ^ r * (m - 1) + 1) + (2 ^ r - 1) = 2 ^ r * (2 * m - 1) + 1 := by
        have h1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
        rw [h1]
        calc
          2 * (2 ^ r * (m - 1) + 1) + (2 ^ r - 1)
              = 2 * (2 ^ r * (m - 1)) + (2 ^ r - 1) + 2 := by ring
          _ = 2 * (2 ^ r * (m - 1)) + 2 ^ r + 1 := by omega
          _ = 2 ^ r * (2 * (m - 1) + 1) + 1 := by ring
      omega
    rcases extract_mod2_pairs r m (2 ^ r * (m - 1) + 1) S hS' with ⟨𝓜, R, hMc, hMR, hM⟩
    exact hasZeroSumSubseq_of_mod2_pairs (by omega) hegz_m (hMR ▸ le_self_add) hM (by omega)
  have hegz_2m : egzConstant (Fin r → ZMod (2 * m)) = 2 ^ r * (2 * m - 1) + 1 :=
    le_antisymm hegz_ub (harborth_le_egzConstant (by omega))
  refine ⟨hegz_2m, ?_⟩
  rw [hasPropertyD_def]
  intro S hSc hSno
  rw [hegz_2m] at hSc
  rw [AddMonoid.exponent_pi_zmod] at hSno ⊢
  have hSc_exact : S.card = 2 ^ r * (2 * m - 1) := by omega
  have hS_pairs : 2 * (2 ^ r * (m - 1)) + (2 ^ r - 1) ≤ S.card := by
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hid : 2 * (2 ^ r * (m - 1)) + 2 ^ r = 2 ^ r * (2 * m - 1) := by
      have h1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      rw [h1]; ring
    omega
  rcases extract_mod2_pairs r m (2 ^ r * (m - 1)) S hS_pairs with ⟨𝓜, R, hMc, hMR, hM⟩
  have hRc : R.card = 2 ^ r := by
    have hsum_card : 𝓜.sum.card + R.card = S.card := by
      simpa [Multiset.card_add] using congrArg Multiset.card hMR
    have hMsum_card : 𝓜.sum.card = 2 ^ r * (m - 1) * 2 := by
      rw [multiset_sum_card_two (fun P hP ↦ (hM P hP).1), hMc]
    have hid : 2 ^ r * (m - 1) * 2 + 2 ^ r = 2 ^ r * (2 * m - 1) := by
      have h1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      rw [h1]; ring
    omega
  have hR_nodup : (R.map π).Nodup := by
    by_contra hdup
    rw [Multiset.nodup_iff_count_le_one] at hdup
    push Not at hdup
    rcases hdup with ⟨z, hz⟩
    rcases exists_le_of_le_map_local π (Multiset.le_count_iff_replicate_le.mp hz) with
      ⟨P₀, hP₀R, hP₀map⟩
    have hP₀c : P₀.card = 2 := by simpa using congrArg Multiset.card hP₀map
    have hP₀sum : π P₀.sum = 0 := by
      rw [map_multiset_sum, hP₀map, Multiset.sum_replicate]
      ext i
      rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hMS' : (P₀ ::ₘ 𝓜).sum ≤ S := by
      rw [Multiset.sum_cons, ← hMR]
      rcases Multiset.le_iff_exists_add.mp hP₀R with ⟨R', hR'⟩
      rw [hR']
      calc
        P₀ + 𝓜.sum ≤ P₀ + 𝓜.sum + R' := le_self_add
        _ = 𝓜.sum + (P₀ + R') := by ac_rfl
    refine hSno (hasZeroSumSubseq_of_mod2_pairs (by omega) hegz_m hMS' ?_ (by simp [hMc]))
    intro Q hQ
    rcases Multiset.mem_cons.mp hQ with rfl | hQ
    · exact ⟨hP₀c, hP₀sum⟩
    · exact hM Q hQ
  have hR_surj : ∀ x : Fin r → ZMod (2 * m), ∃ y ∈ R, π y = π x := by
    intro x
    have hfin_card : (R.map π).toFinset.card = Fintype.card (Fin r → ZMod 2) := by
      rw [Multiset.toFinset_card_of_nodup hR_nodup, Multiset.card_map, hRc,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have huniv : (R.map π).toFinset = Finset.univ := Finset.eq_univ_of_card _ hfin_card
    have hx_mem : π x ∈ (R.map π).toFinset := huniv ▸ Finset.mem_univ (π x)
    exact Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx_mem)
  have hswap : ∀ P ∈ 𝓜, ∀ x ∈ P, ∀ y ∈ R, π y = π x → x = y := by
    intro P hP x hx y hy hpi
    rcases Multiset.exists_cons_of_mem hx with ⟨P₀, rfl⟩
    have hP₀c : P₀.card = 1 := by
      have := (hM (x ::ₘ P₀) hP).1
      simpa using this
    obtain ⟨x', rfl⟩ := Multiset.card_eq_one.mp hP₀c
    rcases Multiset.exists_cons_of_mem hP with ⟨𝓜₀, h𝓜_eq⟩
    rcases Multiset.exists_cons_of_mem hy with ⟨R₀, hR_eq⟩
    let P' : Multiset (Fin r → ZMod (2 * m)) := y ::ₘ {x'}
    let 𝓜' : Multiset (Multiset (Fin r → ZMod (2 * m))) := P' ::ₘ 𝓜₀
    have hM'_sum : 𝓜'.sum ≤ S := by
      have heq : 𝓜'.sum + (x ::ₘ R₀) = S := by
        rw [← hMR, h𝓜_eq, hR_eq]
        dsimp only [𝓜', P']
        rw [Multiset.sum_cons, Multiset.sum_cons, ← Multiset.singleton_add x R₀,
          ← Multiset.singleton_add y {x'}, ← Multiset.singleton_add x {x'},
          ← Multiset.singleton_add y R₀]
        ac_rfl
      rw [← heq]; exact le_self_add
    have hM' : ∀ Q ∈ 𝓜', Q.card = 2 ∧ π Q.sum = 0 := by
      intro Q hQ
      rcases Multiset.mem_cons.mp hQ with rfl | hQ
      · refine ⟨by simp [P'], ?_⟩
        have hPsum := (hM (x ::ₘ {x'}) hP).2
        simp only [P', Multiset.sum_cons, Multiset.sum_singleton, map_add] at hPsum ⊢
        rw [hpi]; exact hPsum
      · exact hM Q (h𝓜_eq ▸ Multiset.mem_cons_of_mem hQ)
    have hno_M : ¬ PaperLib.Multiset.HasZeroSumSubseq m (𝓜.map q) := fun hsub ↦
      hSno (hasZeroSumSubseq_of_mod2_sub (by omega) (hMR ▸ le_self_add) hM hsub)
    have hno_M' : ¬ PaperLib.Multiset.HasZeroSumSubseq m (𝓜'.map q) := fun hsub ↦
      hSno (hasZeroSumSubseq_of_mod2_sub (by omega) hM'_sum hM' hsub)
    rw [hasPropertyD_def] at hD_m
    have hD1 : (q (x ::ₘ {x'}) ::ₘ 𝓜₀.map q).OfFormSetRep (m - 1) := by
      have heq : 𝓜.map q = q (x ::ₘ {x'}) ::ₘ 𝓜₀.map q := by rw [h𝓜_eq, Multiset.map_cons]
      rw [← heq]
      have hres := hD_m (𝓜.map q)
        (by rw [Multiset.card_map, hMc, hegz_m]; omega)
        (by simpa [AddMonoid.exponent_pi_zmod] using hno_M)
      simpa [AddMonoid.exponent_pi_zmod] using hres
    have hD2 : (q P' ::ₘ 𝓜₀.map q).OfFormSetRep (m - 1) := by
      have heq : 𝓜'.map q = q P' ::ₘ 𝓜₀.map q := by simp [𝓜']
      rw [← heq]
      have hMc0 : 𝓜₀.card + 1 = 2 ^ r * (m - 1) := by simpa [h𝓜_eq] using hMc
      have hres := hD_m (𝓜'.map q)
        (by rw [Multiset.card_map, hegz_m]; simp [𝓜', hMc0])
        (by simpa [AddMonoid.exponent_pi_zmod] using hno_M')
      simpa [AddMonoid.exponent_pi_zmod] using hres
    have hcard2 : m = 2 → (q (x ::ₘ {x'}) ::ₘ 𝓜₀.map q).card =
        Fintype.card (Fin r → ZMod m) := by
      rintro rfl
      have heq : 𝓜.map q = q (x ::ₘ {x'}) ::ₘ 𝓜₀.map q := by rw [h𝓜_eq, Multiset.map_cons]
      rw [← heq, Multiset.card_map, hMc, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring
    have hq_eq := eq_of_single_replace_ofFormSetRep hm hcard2 hD1 hD2
    have hsum_eq : P'.sum = (x ::ₘ {x'}).sum := by
      have h1 := doublePiHom_halve (by omega) (hM' P' (Multiset.mem_cons_self P' 𝓜₀)).2
      have h2 := doublePiHom_halve (by omega) (hM (x ::ₘ {x'}) hP).2
      rw [← h1, ← h2]
      exact congrArg (doublePiHom r m) hq_eq
    simp only [P', Multiset.sum_cons, Multiset.sum_singleton] at hsum_eq
    exact (add_right_cancel hsum_eq).symm
  have hS_sub_R : ∀ x ∈ S, x ∈ R.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset]
    rw [← hMR, Multiset.mem_add] at hx
    rcases hx with hxM | hxR
    · rcases mem_multiset_sum hxM with ⟨P, hP, hxP⟩
      obtain ⟨y, hy, hpi⟩ := hR_surj x
      exact (hswap P hP x hxP y hy hpi) ▸ hy
    · exact hxR
  have hcnt_le : ∀ x : Fin r → ZMod (2 * m), S.count x ≤ 2 * m - 1 := by
    intro x
    by_contra hlt
    have hrep : Multiset.replicate (2 * m) x ≤ S := Multiset.le_count_iff_replicate_le.mp (by omega)
    exact hSno ⟨Multiset.replicate (2 * m) x, hrep, Multiset.card_replicate _ _,
      by rw [Multiset.sum_replicate]; ext i; simp⟩
  have hsum_eq : ∑ x ∈ R.toFinset, S.count x = ∑ _ ∈ R.toFinset, (2 * m - 1) := by
    have h1 : ∑ x ∈ R.toFinset, S.count x = S.card := Multiset.sum_count_eq_card hS_sub_R
    have h2 : ∑ _ ∈ R.toFinset, (2 * m - 1) ≤ 2 ^ r * (2 * m - 1) := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le R).trans_eq hRc)
    have h3 : ∑ x ∈ R.toFinset, S.count x ≤ ∑ _ ∈ R.toFinset, (2 * m - 1) :=
      Finset.sum_le_sum fun x _ ↦ hcnt_le x
    omega
  have hall_eq : ∀ x ∈ R.toFinset, S.count x = 2 * m - 1 :=
    (Finset.sum_eq_sum_iff_of_le (fun x _ ↦ hcnt_le x)).mp hsum_eq
  rw [Multiset.ofFormSetRep_iff]
  refine ⟨R.toFinset, ?_⟩
  ext x
  rw [Finset.count_repeatElem]
  split_ifs with hx
  · exact hall_eq x hx
  · exact Multiset.count_eq_zero.mpr fun hxS ↦ hx (hS_sub_R x hxS)

private def piZModCongr (r : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (Fin r → ZMod m₁) ≃+ (Fin r → ZMod m₂) := by
  subst h; exact AddEquiv.refl _

private lemma egzConstant_and_hasPropertyD_pi_zmod_two_pow {a r : ℕ} (ha : 1 ≤ a) [NeZero r] :
    egzConstant (Fin r → ZMod (2 ^ a)) = 2 ^ r * (2 ^ a - 1) + 1 ∧
      HasPropertyD (Fin r → ZMod (2 ^ a)) := by
  induction a, ha using Nat.le_induction with
  | base =>
    let e := piZModCongr r (show 2 ^ 1 = 2 by norm_num)
    have hexp : AddMonoid.exponent (Fin r → ZMod 2) = 2 := AddMonoid.exponent_pi_zmod
    have hz := zeroSumConstants_of_exponent_eq_two hexp
    rw [egzConstant_congr e, hasPropertyD_congr e]
    refine ⟨?_, hz.2.2.1⟩
    simpa [Nat.card_pi, Nat.card_zmod] using hz.1
  | succ k hk ih =>
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hne_k : NeZero (2 ^ k) := ⟨by omega⟩
    have hstep := twoPow_inductive_step (r := r) h2k ih.1 ih.2
    let e := piZModCongr r (show 2 ^ (k + 1) = 2 * 2 ^ k by ring)
    rw [egzConstant_congr e, hasPropertyD_congr e]
    refine ⟨?_, hstep.2⟩
    simpa [pow_succ, mul_comm (2 ^ k) 2] using hstep.1

/-- Harborth equality for `s(C_{2^a}^r)`: `egzConstant (Fin r → ZMod (2 ^ a)) = 2^r * (2^a - 1) + 1`
for all `1 ≤ a` and `1 ≤ r`. -/
theorem egzConstant_pi_zmod_two_pow {a r : ℕ} (ha : 1 ≤ a) [NeZero r] :
    egzConstant (Fin r → ZMod (2 ^ a)) = 2 ^ r * (2 ^ a - 1) + 1 :=
  (egzConstant_and_hasPropertyD_pi_zmod_two_pow ha).1

/-- Property D for `(Fin r → ZMod (2 ^ a))` (`1 ≤ a`, `1 ≤ r`). -/
theorem hasPropertyD_pi_zmod_two_pow {a r : ℕ} (ha : 1 ≤ a) [NeZero r] :
    HasPropertyD (Fin r → ZMod (2 ^ a)) :=
  (egzConstant_and_hasPropertyD_pi_zmod_two_pow ha).2

/-- Harborth equality for `η(C_{2^a}^r)`:
`etaConstant (Fin r → ZMod (2 ^ a)) = (2^r - 1) * (2^a - 1) + 1` for `1 ≤ a` and `1 ≤ r`. -/
theorem etaConstant_pi_zmod_two_pow {a r : ℕ} (ha : 1 ≤ a) [NeZero r] :
    etaConstant (Fin r → ZMod (2 ^ a)) = (2 ^ r - 1) * (2 ^ a - 1) + 1 := by
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have hD := hasPropertyD_pi_zmod_two_pow (r := r) ha
  have hegz := egzConstant_pi_zmod_two_pow (r := r) ha
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hexp : AddMonoid.exponent (Fin r → ZMod (2 ^ a)) = 2 ^ a := AddMonoid.exponent_pi_zmod
  have hmul_id : (2 ^ r - 1) * (2 ^ a - 1) + (2 ^ a - 1) = 2 ^ r * (2 ^ a - 1) := by
    cases h : 2 ^ r with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  have hred := hasPropertyC_and_etaConstant_of_hasPropertyD (by omega) hD
    (L := (2 ^ r - 1) * (2 ^ a - 1)) (by rw [hegz, hexp, hmul_id]; omega)
    (harborth_le_etaConstant h2a)
  exact hred.1

/-- Property C for `(Fin r → ZMod (2 ^ a))` (`1 ≤ a`, `1 ≤ r`). -/
theorem hasPropertyC_pi_zmod_two_pow {a r : ℕ} (ha : 1 ≤ a) [NeZero r] :
    HasPropertyC (Fin r → ZMod (2 ^ a)) := by
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have hD := hasPropertyD_pi_zmod_two_pow (r := r) ha
  have hegz := egzConstant_pi_zmod_two_pow (r := r) ha
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hexp : AddMonoid.exponent (Fin r → ZMod (2 ^ a)) = 2 ^ a := AddMonoid.exponent_pi_zmod
  have hmul_id : (2 ^ r - 1) * (2 ^ a - 1) + (2 ^ a - 1) = 2 ^ r * (2 ^ a - 1) := by
    cases h : 2 ^ r with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  have hred := hasPropertyC_and_etaConstant_of_hasPropertyD (by omega) hD
    (L := (2 ^ r - 1) * (2 ^ a - 1)) (by rw [hegz, hexp, hmul_id]; omega)
    (harborth_le_etaConstant h2a)
  exact hred.2

end TwoPowCase

section ThreeCase

private lemma not_hasZeroSumSubseq_three_iff {r : ℕ} (S : Multiset (Fin r → ZMod 3)) :
    ¬ PaperLib.Multiset.HasZeroSumSubseq 3 S ↔
      (∀ x : Fin r → ZMod 3, S.count x ≤ 2) ∧ S.toFinset.IsMGood := by
  classical
  constructor
  · intro hno
    have hcnt : ∀ x : Fin r → ZMod 3, S.count x ≤ 2 := by
      intro x
      by_contra hlt
      have hrep := Multiset.le_count_iff_replicate_le.mp (by omega : 3 ≤ S.count x)
      rw [PaperLib.Multiset.hasZeroSumSubseq_iff] at hno
      refine hno ⟨Multiset.replicate 3 x, hrep, Multiset.card_replicate 3 x, ?_⟩
      rw [Multiset.sum_replicate]
      ext i
      rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    refine ⟨hcnt, ?_⟩
    rw [Finset.isMGood_def, PaperLib.Multiset.hasZeroSumSubseq_iff]
    rintro ⟨W, hWle, hWc, hWsum⟩
    rw [Finset.le_repeatElem_iff] at hWle
    have hWcnt1 : ∀ x : Fin r → ZMod 3, W.count x ≤ 1 := by
      intro a
      by_contra h2
      have hrep2 : Multiset.replicate 2 a ≤ W := Multiset.le_count_iff_replicate_le.mp (by omega)
      rcases Multiset.le_iff_exists_add.mp hrep2 with ⟨W', hW_eq⟩
      have hW'c : W'.card = 1 := by
        have := congrArg Multiset.card hW_eq
        simp only [Multiset.card_add, Multiset.card_replicate, hWc] at this
        omega
      obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hW'c
      have hba : b ≠ a := by
        intro h; subst h
        have hc := hWle.2 b
        rw [hW_eq, Multiset.count_add, Multiset.count_replicate_self,
          Multiset.count_singleton_self] at hc
        omega
      have hsum3 : a + a + b = 0 := by
        rw [hW_eq] at hWsum
        simpa [Multiset.sum_replicate, two_smul, add_assoc] using hWsum
      have h3a : a + a + a = 0 := by
        rw [← two_nsmul, ← succ_nsmul]
        ext i
        rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hb_eq : b = a := add_left_cancel (hsum3.trans h3a.symm)
      exact hba hb_eq
    have hWS : W ≤ S := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x ∈ W
      · have h1 := hWcnt1 x
        have hpos := Multiset.count_pos.mpr hx
        have hxS : x ∈ S := Multiset.mem_toFinset.mp (hWle.1 x hx)
        have hSpos := Multiset.count_pos.mpr hxS
        omega
      · simp [Multiset.count_eq_zero.mpr hx]
    rw [PaperLib.Multiset.hasZeroSumSubseq_iff] at hno
    exact hno ⟨W, hWS, hWc, hWsum⟩
  · rintro ⟨hcnt, hgood⟩ hsub
    rw [Finset.isMGood_def] at hgood
    refine hgood (hsub.mono ?_)
    rw [Finset.le_repeatElem_iff]
    exact ⟨fun x hx ↦ Multiset.mem_toFinset.mpr hx, hcnt⟩

/-- Over `(Fin r → ZMod 3)`, `goodShortMaxCard 3 r = goodSetMaxCard 3 r - 1`. -/
theorem goodShortMaxCard_three_eq (r : ℕ) :
    goodShortMaxCard 3 r = goodSetMaxCard 3 r - 1 := by
  have hlb := goodSetMaxCard_sub_one_le_goodShortMaxCard 3 r
  obtain ⟨T, hT, hcard⟩ := exists_isShortMGood_card_eq_goodShortMaxCard 3 r
  rw [Finset.isShortMGood_def] at hT
  have h0_not : (0 : Fin r → ZMod 3) ∉ T := fun h0 ↦
    hT (Multiset.zero_mem_hasShortZeroSumSubseq (by omega)
      (Finset.mem_repeatElem.mpr ⟨by omega, h0⟩))
  have hgood_ins : (insert (0 : Fin r → ZMod 3) T).IsMGood := by
    rw [Finset.isMGood_def, Finset.repeatElem_insert h0_not,
      Multiset.hasZeroSumSubseq_replicate_zero_add_iff (by omega)]
    exact hT
  have hub : goodShortMaxCard 3 r + 1 ≤ goodSetMaxCard 3 r := by
    rw [← hcard, ← Finset.card_insert_of_notMem h0_not]
    exact hgood_ins.le_goodSetMaxCard
  omega

/-- Exact value of `s(C_3^r)`: `egzConstant (Fin r → ZMod 3) = 2 * goodSetMaxCard 3 r + 1`
for `1 ≤ r`. -/
theorem egzConstant_pi_zmod_three (r : ℕ) [NeZero r] :
    egzConstant (Fin r → ZMod 3) = 2 * goodSetMaxCard 3 r + 1 := by
  have hlb := goodSetMaxCard_mul_pred_add_one_le_egzConstant (m := 3) (r := r) (by omega)
  have hub : egzConstant (Fin r → ZMod 3) ≤ 2 * goodSetMaxCard 3 r + 1 := by
    rw [egzConstant_le_iff, AddMonoid.exponent_pi_zmod]
    refine ⟨Nat.succ_pos _, fun S hS ↦ ?_⟩
    by_contra hno
    obtain ⟨hcnt, hgood⟩ := (not_hasZeroSumSubseq_three_iff S).mp hno
    have hcard_le : S.card ≤ 2 * goodSetMaxCard 3 r := calc
      S.card = ∑ x ∈ S.toFinset, S.count x := (Multiset.toFinset_sum_count_eq S).symm
      _ ≤ ∑ _ ∈ S.toFinset, 2 := Finset.sum_le_sum fun x _ ↦ hcnt x
      _ = 2 * S.toFinset.card := by simp [mul_comm]
      _ ≤ 2 * goodSetMaxCard 3 r := Nat.mul_le_mul_left 2 hgood.le_goodSetMaxCard
    omega
  omega

/-- Property D for `(Fin r → ZMod 3)` (`1 ≤ r`). -/
theorem hasPropertyD_pi_zmod_three (r : ℕ) [NeZero r] :
    HasPropertyD (Fin r → ZMod 3) := by
  rw [hasPropertyD_def]
  intro S hSc hSno
  rw [egzConstant_pi_zmod_three r] at hSc
  rw [AddMonoid.exponent_pi_zmod] at hSno ⊢
  obtain ⟨hcnt, hgood⟩ := (not_hasZeroSumSubseq_three_iff S).mp hSno
  have hsum_eq : ∑ x ∈ S.toFinset, S.count x = ∑ _ ∈ S.toFinset, 2 := by
    have h1 : ∑ x ∈ S.toFinset, S.count x = S.card := Multiset.toFinset_sum_count_eq S
    have h2 : ∑ _ ∈ S.toFinset, 2 ≤ 2 * goodSetMaxCard 3 r := by
      simpa [mul_comm] using Nat.mul_le_mul_left 2 hgood.le_goodSetMaxCard
    have h3 : ∑ x ∈ S.toFinset, S.count x ≤ ∑ _ ∈ S.toFinset, 2 :=
      Finset.sum_le_sum fun x _ ↦ hcnt x
    omega
  have hall2 : ∀ x ∈ S.toFinset, S.count x = 2 :=
    (Finset.sum_eq_sum_iff_of_le (fun x _ ↦ hcnt x)).mp hsum_eq
  rw [Multiset.ofFormSetRep_iff]
  refine ⟨S.toFinset, ?_⟩
  ext x
  rw [Finset.count_repeatElem]
  split_ifs with hx
  · exact hall2 x hx
  · exact Multiset.count_eq_zero.mpr (by simpa using hx)

/-- Exact value of `η(C_3^r)`: `etaConstant (Fin r → ZMod 3) = 2 * goodShortMaxCard 3 r + 1`
for `1 ≤ r`. -/
theorem etaConstant_pi_zmod_three (r : ℕ) [NeZero r] :
    etaConstant (Fin r → ZMod 3) = 2 * goodShortMaxCard 3 r + 1 := by
  have hD := hasPropertyD_pi_zmod_three r
  have hegz := egzConstant_pi_zmod_three r
  have hN := goodShortMaxCard_three_eq r
  have hMpos := goodSetMaxCard_pos 3 r
  have hexp : AddMonoid.exponent (Fin r → ZMod 3) = 3 := AddMonoid.exponent_pi_zmod
  have hred := hasPropertyC_and_etaConstant_of_hasPropertyD (by omega) hD
    (L := 2 * goodShortMaxCard 3 r) (by rw [hegz, hexp, hN]; omega)
    (goodShortMaxCard_mul_pred_add_one_le_etaConstant (m := 3) (r := r) (by omega))
  exact hred.1

/-- Property C for `(Fin r → ZMod 3)` (`1 ≤ r`). -/
theorem hasPropertyC_pi_zmod_three (r : ℕ) [NeZero r] :
    HasPropertyC (Fin r → ZMod 3) := by
  have hD := hasPropertyD_pi_zmod_three r
  have hegz := egzConstant_pi_zmod_three r
  have hN := goodShortMaxCard_three_eq r
  have hMpos := goodSetMaxCard_pos 3 r
  have hexp : AddMonoid.exponent (Fin r → ZMod 3) = 3 := AddMonoid.exponent_pi_zmod
  have hred := hasPropertyC_and_etaConstant_of_hasPropertyD (by omega) hD
    (L := 2 * goodShortMaxCard 3 r) (by rw [hegz, hexp, hN]; omega)
    (goodShortMaxCard_mul_pred_add_one_le_etaConstant (m := 3) (r := r) (by omega))
  exact hred.2

end ThreeCase

end AddCommGroup

/-! ## Last `n`-Term Sum Conjecture and Maximal Sequences -/

namespace Multiset

/-- If `S` over `G` is maximal `(exp G)`-zero-sum-free and contains an element `t` of multiplicity
at least `exp G - 1`, then `S.nTermSums (exp G) = {g : G | g ≠ 0}`. -/
theorem nTermSums_eq_compl_zero_of_maximal {G : Type*} [AddCommGroup G]
    (hpos : 1 ≤ AddMonoid.exponent G) {S : Multiset G}
    (hno : ¬ PaperLib.Multiset.HasZeroSumSubseq (AddMonoid.exponent G) S)
    (hmax : ∀ x : G, PaperLib.Multiset.HasZeroSumSubseq (AddMonoid.exponent G) (x ::ₘ S))
    (ht : ∃ t : G, Multiset.replicate (AddMonoid.exponent G - 1) t ≤ S) :
    S.nTermSums (AddMonoid.exponent G) = {g : G | g ≠ 0} := by
  classical
  set n := AddMonoid.exponent G
  ext g
  simp only [mem_nTermSums, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨T, hTS, hTc, rfl⟩ h0
    exact hno (PaperLib.Multiset.hasZeroSumSubseq_iff.mpr ⟨T, hTS, hTc, h0⟩)
  · intro hg
    rcases ht with ⟨t, htrep⟩
    rcases PaperLib.Multiset.hasZeroSumSubseq_iff.mp (hmax (t - g)) with ⟨T, hTS, hTc, hTsum⟩
    have hmem_tg : t - g ∈ T := by
      by_contra hnot
      refine hno (PaperLib.Multiset.hasZeroSumSubseq_iff.mpr ⟨T, ?_, hTc, hTsum⟩)
      rw [le_iff_count]
      intro x
      by_cases hx : x = t - g
      · subst hx; simp [count_eq_zero.mpr hnot]
      · have hle := (le_iff_count.mp hTS) x
        rwa [count_cons_of_ne hx] at hle
    rcases exists_cons_of_mem hmem_tg with ⟨U, rfl⟩
    have hUS : U ≤ S := (cons_le_cons_iff _).mp hTS
    have hUc : U.card = n - 1 := by simp only [card_cons] at hTc; omega
    have hUsum : U.sum = g - t := by
      rw [sum_cons] at hTsum
      rw [eq_neg_of_add_eq_zero_right hTsum, neg_sub]
    have hUcnt : U.count t < n - 1 := by
      by_contra hge
      have hrepU : replicate (n - 1) t ≤ U := le_count_iff_replicate_le.mp (by omega)
      have hU_eq : U = replicate (n - 1) t :=
        (eq_of_le_of_card_le hrepU (by simp [hUc])).symm
      rw [hU_eq, sum_replicate] at hUsum
      have hnt : n • t = 0 := AddMonoid.exponent_nsmul_eq_zero t
      have hsplit : n • t = t + (n - 1) • t := by
        conv_lhs => rw [show n = 1 + (n - 1) by omega]
        rw [add_nsmul, one_nsmul]
      rw [hsplit, hUsum, add_sub_cancel] at hnt
      exact hg hnt
    refine ⟨t ::ₘ U, ?_, by simp [hUc]; omega, by rw [sum_cons, hUsum, add_sub_cancel]⟩
    rw [le_iff_count]
    intro x
    by_cases hx : x = t
    · subst hx
      rw [count_cons_self]
      have hcntS := (le_iff_count.mp htrep) x
      rw [count_replicate_self] at hcntS
      omega
    · rw [count_cons_of_ne hx]
      exact (le_iff_count.mp hUS) x

/-- Replacement stability for the last `n`-term sum problem: if `S` has no `n`-term zero-sum
subsequence, `t ∈ S`, and `g ∉ S.nTermSums n`, then `(t - g) ::ₘ (S.erase t)` also has no
`n`-term zero-sum subsequence. -/
theorem not_hasZeroSumSubseq_erase_add_sub_of_notMem_nTermSums {G : Type*} [AddCommGroup G]
    [DecidableEq G] {n : ℕ} {S : Multiset G}
    (hno : ¬ PaperLib.Multiset.HasZeroSumSubseq n S) {t g : G}
    (ht : t ∈ S) (hg : g ∉ S.nTermSums n) :
    ¬ PaperLib.Multiset.HasZeroSumSubseq n ((t - g) ::ₘ S.erase t) := by
  rw [PaperLib.Multiset.hasZeroSumSubseq_iff]
  rintro ⟨T, hTS, hTc, hTsum⟩
  by_cases hmem : t - g ∈ T
  · rcases exists_cons_of_mem hmem with ⟨U, rfl⟩
    have hUS : U ≤ S.erase t := (cons_le_cons_iff _).mp hTS
    have htU_le : t ::ₘ U ≤ S := by
      have h1 : t ::ₘ U ≤ t ::ₘ S.erase t := cons_le_cons t hUS
      rwa [cons_erase ht] at h1
    have hsum : (t ::ₘ U).sum = g := by
      rw [sum_cons] at hTsum ⊢
      have hUsum : U.sum = g - t := by rw [eq_neg_of_add_eq_zero_right hTsum, neg_sub]
      rw [hUsum, add_sub_cancel]
    refine hg (mem_nTermSums.mpr ⟨t ::ₘ U, htU_le, ?_, hsum⟩)
    simpa using hTc
  · refine hno (PaperLib.Multiset.hasZeroSumSubseq_iff.mpr ⟨T, ?_, hTc, hTsum⟩)
    rw [le_iff_count]
    intro x
    by_cases hx : x = t - g
    · subst hx; simp [count_eq_zero.mpr hmem]
    · have hle := (le_iff_count.mp hTS) x
      rw [count_cons_of_ne hx] at hle
      exact hle.trans (count_le_of_le x (erase_le t S))

end Multiset

namespace AddCommGroup

open PaperLib.AddCommGroup

/-- The **last `n`-term sum conjecture** specialized to an additive commutative group `G`: every
`(exp G)`-zero-sum-free multiset over `G` of cardinality `egzConstant G - 1` realizes all nonzero
elements of `G` as `(exp G)`-term subsequence sums. -/
@[expose] def ZeroIsLastNSumConjectureFor (G : Type*) [AddCommGroup G] : Prop :=
  ∀ S : Multiset G, S.card = egzConstant G - 1 →
    ¬ PaperLib.Multiset.HasZeroSumSubseq (AddMonoid.exponent G) S →
    S.nTermSums (AddMonoid.exponent G) = {g : G | g ≠ 0}

/-- The **last `n`-term sum conjecture** for `C_n^r = (Fin r → ZMod n)` (`2 ≤ n`, `1 ≤ r`). -/
@[expose] def ZeroIsLastNSumConjecture : Prop :=
  ∀ (n r : ℕ) [NeZero n] [NeZero r], 2 ≤ n → ZeroIsLastNSumConjectureFor (Fin r → ZMod n)

theorem zeroIsLastNSumConjectureFor_def (G : Type*) [AddCommGroup G] :
    ZeroIsLastNSumConjectureFor G =
      (∀ S : Multiset G, S.card = egzConstant G - 1 →
        ¬ PaperLib.Multiset.HasZeroSumSubseq (AddMonoid.exponent G) S →
        S.nTermSums (AddMonoid.exponent G) = {g : G | g ≠ 0}) :=
  rfl

theorem zeroIsLastNSumConjectureFor_iff (G : Type*) [AddCommGroup G] :
    ZeroIsLastNSumConjectureFor G ↔
      ∀ S : Multiset G, S.card = egzConstant G - 1 →
        ¬ PaperLib.Multiset.HasZeroSumSubseq (AddMonoid.exponent G) S →
        ∀ g : G, g ≠ 0 → ∃ T ≤ S, T.card = AddMonoid.exponent G ∧ T.sum = g := by
  simp only [zeroIsLastNSumConjectureFor_def, Set.ext_iff, Multiset.mem_nTermSums,
    Set.mem_ofPred_eq]
  constructor
  · intro h S hSc hSno g hg
    exact (h S hSc hSno g).mpr hg
  · intro h S hSc hSno g
    refine ⟨?_, h S hSc hSno g⟩
    rintro ⟨T, hTS, hTc, rfl⟩ h0
    exact hSno ⟨T, hTS, hTc, h0⟩

theorem zeroIsLastNSumConjecture_def :
    ZeroIsLastNSumConjecture =
      (∀ (n r : ℕ) [NeZero n] [NeZero r], 2 ≤ n → ZeroIsLastNSumConjectureFor (Fin r → ZMod n)) :=
  rfl

theorem zeroIsLastNSumConjectureFor_congr {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) :
    ZeroIsLastNSumConjectureFor G ↔ ZeroIsLastNSumConjectureFor H := by
  have hexp : AddMonoid.exponent G = AddMonoid.exponent H := AddMonoid.exponent_eq_of_addEquiv e
  have hegz : egzConstant G = egzConstant H := egzConstant_congr e
  simp only [zeroIsLastNSumConjectureFor_def]
  refine ⟨fun h S hSc hSno ↦ ?_, fun h S hSc hSno ↦ ?_⟩
  · have hback : (S.map e.symm).map e = S := by simp
    have hG := h (S.map e.symm) (by simpa [hegz] using hSc) (by
      rw [PaperLib.Multiset.hasZeroSumSubseq_map_addEquiv_iff, hexp]; exact hSno)
    rw [← hback, Multiset.nTermSums_map_addEquiv, ← hexp, hG]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ by simpa using hx,
      fun hy ↦ ⟨e.symm y, by simpa using hy, by simp⟩⟩
  · have hH := h (S.map e) (by simpa [hegz] using hSc) (by
      rwa [PaperLib.Multiset.hasZeroSumSubseq_map_addEquiv_iff, ← hexp])
    rw [Multiset.nTermSums_map_addEquiv, ← hexp] at hH
    ext x
    have hmem := Set.ext_iff.mp hH (e x)
    simp only [Set.mem_image, Set.mem_ofPred_eq, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right, ne_eq, map_eq_zero_iff e e.injective] at hmem
    exact hmem

theorem zeroIsLastNSumConjectureFor_of_subsingleton {G : Type*} [AddCommGroup G]
    [Subsingleton G] : ZeroIsLastNSumConjectureFor G := by
  rw [zeroIsLastNSumConjectureFor_iff]
  intro S _ _ g hg
  exact absurd (Subsingleton.elim g 0) hg

theorem zeroIsLastNSumConjectureFor_of_exists_replicate {G : Type*} [AddCommGroup G] [Finite G]
    (h : ∀ S : Multiset G, S.card = egzConstant G - 1 →
      ¬ PaperLib.Multiset.HasZeroSumSubseq (AddMonoid.exponent G) S →
      ∃ t : G, Multiset.replicate (AddMonoid.exponent G - 1) t ≤ S) :
    ZeroIsLastNSumConjectureFor G := by
  rw [zeroIsLastNSumConjectureFor_def]
  intro S hSc hSno
  have hpos : 1 ≤ AddMonoid.exponent G := by
    have hfin := AddGroup.exponent_dvd_nat_card (G := G)
    have hne0 : AddMonoid.exponent G ≠ 0 := fun h0 ↦ by
      rw [h0, zero_dvd_iff] at hfin
      exact Nat.card_pos.ne' hfin
    omega
  refine Multiset.nTermSums_eq_compl_zero_of_maximal hpos hSno (fun x ↦ ?_) (h S hSc hSno)
  exact hasZeroSumSubseq_of_egzConstant_le
    (by rw [Multiset.card_cons, hSc]; have := egzConstant_pos G; omega)

/-- Property D implies `ZeroIsLastNSumConjectureFor G` for every finite abelian group `G`. -/
theorem HasPropertyD.zeroIsLastNSumConjectureFor {G : Type*} [AddCommGroup G] [Finite G]
    (hD : HasPropertyD G) : ZeroIsLastNSumConjectureFor G := by
  classical
  have hfin := AddGroup.exponent_dvd_nat_card (G := G)
  have hne0 : AddMonoid.exponent G ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hfin
    exact Nat.card_pos.ne' hfin
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne0)) with hexp1 | hexp2
  · have : Subsingleton G := AddMonoid.exp_eq_one_iff.mp hexp1.symm
    exact zeroIsLastNSumConjectureFor_of_subsingleton
  · refine zeroIsLastNSumConjectureFor_of_exists_replicate fun S hSc hSno ↦ ?_
    have hexp_le : AddMonoid.exponent G ≤ egzConstant G := exponent_le_egzConstant G
    have hSne : S ≠ 0 := Multiset.card_pos.mp (by omega)
    obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hSne
    rw [hasPropertyD_def] at hD
    have hrep := hD S hSc hSno
    have hcnt := Multiset.ofFormSetRep_iff_forall_count.mp hrep t ht
    exact ⟨t, Multiset.le_count_iff_replicate_le.mp hcnt.ge⟩

theorem zeroIsLastNSumConjectureFor_pi_zmod_two_pow {a r : ℕ} (ha : 1 ≤ a) [NeZero r] :
    ZeroIsLastNSumConjectureFor (Fin r → ZMod (2 ^ a)) :=
  (hasPropertyD_pi_zmod_two_pow ha).zeroIsLastNSumConjectureFor

theorem zeroIsLastNSumConjectureFor_pi_zmod_three (r : ℕ) [NeZero r] :
    ZeroIsLastNSumConjectureFor (Fin r → ZMod 3) :=
  (hasPropertyD_pi_zmod_three r).zeroIsLastNSumConjectureFor

theorem zeroIsLastNSumConjectureFor_isAddCyclic (G : Type*) [AddCommGroup G] [Finite G]
    [IsAddCyclic G] : ZeroIsLastNSumConjectureFor G :=
  (hasPropertyD_isAddCyclic G).zeroIsLastNSumConjectureFor

theorem zeroIsLastNSumConjectureFor_zmod (n : ℕ) [NeZero n] :
    ZeroIsLastNSumConjectureFor (ZMod n) :=
  zeroIsLastNSumConjectureFor_isAddCyclic (ZMod n)

end AddCommGroup

section Witnesses

namespace AddCommGroup

open PaperLib.AddCommGroup

/-- Concrete witness: `egzConstant (Fin 2 → ZMod 2) = 5` and `etaConstant (Fin 2 → ZMod 2) = 4`. -/
theorem egzConstant_and_etaConstant_fin_two_zmod_two :
    egzConstant (Fin 2 → ZMod 2) = 5 ∧ etaConstant (Fin 2 → ZMod 2) = 4 := by
  have hegz := egzConstant_pi_zmod_two_pow (a := 1) (r := 2) le_rfl
  have heta := etaConstant_pi_zmod_two_pow (a := 1) (r := 2) le_rfl
  norm_num at hegz heta
  exact ⟨hegz, heta⟩

/-- Concrete witness: `egzConstant (Fin 2 → ZMod 4) = 13` and
`etaConstant (Fin 2 → ZMod 4) = 10`. -/
theorem egzConstant_and_etaConstant_fin_two_zmod_four :
    egzConstant (Fin 2 → ZMod 4) = 13 ∧ etaConstant (Fin 2 → ZMod 4) = 10 := by
  have hegz := egzConstant_pi_zmod_two_pow (a := 2) (r := 2) (by decide)
  have heta := etaConstant_pi_zmod_two_pow (a := 2) (r := 2) (by decide)
  norm_num at hegz heta
  exact ⟨hegz, heta⟩

/-- Concrete non-vacuity witness for Property D and `ZeroIsLastNSumConjectureFor` on
`Fin 2 → ZMod 4`: the extremal binary box `(binaryBox 4 2)^3` has length `12`, has no `4`-term
zero-sum, and realizes every nonzero element of `Fin 2 → ZMod 4` as a `4`-term subsequence sum. -/
theorem exists_extremal_witness_fin_two_zmod_four :
    ∃ S : Multiset (Fin 2 → ZMod 4),
      S.card = egzConstant (Fin 2 → ZMod 4) - 1 ∧
      ¬ PaperLib.Multiset.HasZeroSumSubseq 4 S ∧
      S.nTermSums 4 = {g : Fin 2 → ZMod 4 | g ≠ 0} := by
  let S : Multiset (Fin 2 → ZMod 4) := (Finset.binaryBox 4 2).repeatElem 3
  have hSc : S.card = egzConstant (Fin 2 → ZMod 4) - 1 := by
    rw [Finset.card_repeatElem, Finset.card_binaryBox (by decide),
      egzConstant_and_etaConstant_fin_two_zmod_four.1]
    norm_num
  have hSno : ¬ PaperLib.Multiset.HasZeroSumSubseq 4 S := by
    have hgood := Finset.isMGood_binaryBox 4 2 (by decide)
    rw [Finset.isMGood_def] at hgood
    exact hgood
  have hconj := zeroIsLastNSumConjectureFor_pi_zmod_two_pow (a := 2) (r := 2) (by decide)
  rw [zeroIsLastNSumConjectureFor_def, AddMonoid.exponent_pi_zmod] at hconj
  exact ⟨S, hSc, hSno, hconj S hSc hSno⟩

end AddCommGroup

end Witnesses

