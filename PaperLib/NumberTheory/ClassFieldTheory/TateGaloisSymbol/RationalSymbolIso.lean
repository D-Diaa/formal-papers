/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.MilnorFiltration
public import Mathlib.GroupTheory.Divisible
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.RingTheory.QuotSMulTop

import Mathlib.GroupTheory.OrderOfElement

/-!
# Tate--Gauss--Milnor Determination of $K_2^{\mathrm{M}}(\mathbb{Q})$ and Mod-$2$ Structure

Building on `PaperLib.NumberTheory.KTheory.TateGaloisSymbol.MilnorFiltration`, we establish the
complete determination of $K_2^{\mathrm{M}}(\mathbb{Q})$ following J. Milnor (*Introduction to
Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton University Press, 1971,
Theorem 11.6) and J. Tate (*Relations between $K_2$ and Galois cohomology*, Invent. Math. 36,
1976, \S 1):

1. **Tate--Gauss--Milnor isomorphism**: descending along `milnorFiltration` proves injectivity of
   `tateGaussHom`, and triangular induction on odd primes proves surjectivity, yielding
   `tateGaussEquiv : MilnorKGroup ℚ 2 ≃+ ZMod 2 × (Π₀ p : OddPrime, Additive (ZMod p.1)ˣ)`.
2. **Unconditional torsion and divisible tensor vanishing**: every element of
   $K_2^{\mathrm{M}}(\mathbb{Q})$ has finite additive order (`isAddTorsion_milnorK2_rat`), so
   $K_2^{\mathrm{M}}(\mathbb{Q}) \otimes_{\mathbb{Z}} D$ is a subsingleton for every
   $\mathbb{N}$-divisible abelian group $D$ (`subsingleton_tensorProduct_milnorK2_rat`).
3. **Explicit mod-$2$ decomposition**: reducing modulo $2$ via the quadratic character at each odd
   prime yields `ratMilnorK2ModTwoEquiv` identifying $K_2^{\mathrm{M}}(\mathbb{Q}) / 2$ with
   $\mathbb{Z}/2\mathbb{Z} \times \bigoplus_{p \neq 2} \mathbb{Z}/2\mathbb{Z}$.
4. **Concrete witnesses and non-$2$-torsion sharpness**: we evaluate $\{-1, -1\}$ (order $2$),
   $\{2, 3\}$ (order $2$), and $\{2, 5\}$ (exact order $4$, witnessing $2 \cdot \{2, 5\} \neq 0$).

## Main declarations

- `PaperLib.TateGaloisSymbol.RationalIso.injective_tateGaussHom`,
  `PaperLib.TateGaloisSymbol.RationalIso.surjective_tateGaussHom`,
  `PaperLib.TateGaloisSymbol.RationalIso.bijective_tateGaussHom`,
  `PaperLib.TateGaloisSymbol.RationalIso.tateGaussEquiv`.
- `PaperLib.TateGaloisSymbol.RationalIso.isAddTorsion_milnorK2_rat`,
  `PaperLib.TateGaloisSymbol.RationalIso.subsingleton_tensorProduct_milnorK2_rat`,
  `PaperLib.TateGaloisSymbol.RationalIso.subsingleton_tensorProduct_milnorK2_rat_rat`,
  `PaperLib.TateGaloisSymbol.RationalIso.subsingleton_quotSMulTop_oddPrime_zmodTwo`.
- `PaperLib.TateGaloisSymbol.RationalIso.oddPrimeModTwoHom`,
  `PaperLib.TateGaloisSymbol.RationalIso.oddPrimeUnitsModTwoEquiv`,
  `PaperLib.TateGaloisSymbol.RationalIso.ratMilnorK2ModTwoEquiv`.
- `PaperLib.TateGaloisSymbol.RationalIso.addOrderOf_milnorSymbolTwo_two_five`,
  `PaperLib.TateGaloisSymbol.RationalIso.ratMilnorK2ModTwoEquiv_two_five_ne_zero`,
  `PaperLib.TateGaloisSymbol.RationalIso.exists_milnorK2_rat_two_smul_ne_zero`.
-/

public section

open scoped DirectSum Pointwise TensorProduct

namespace PaperLib.TateGaloisSymbol.RationalIso

open TauCeti

/-! ### Tate--Gauss--Milnor Isomorphism, Torsion, and Divisible Tensor Vanishing -/

section TateGaussEquiv

/-- Injectivity of `tateGaussHom`. -/
theorem injective_tateGaussHom : Function.Injective tateGaussHom := by
  rw [injective_iff_map_eq_zero]
  suffices hind : ∀ (m : ℕ) {x : MilnorKGroup ℚ 2},
      x ∈ milnorFiltration m → tateGaussHom x = 0 → x = 0 by
    intro x hx0
    obtain ⟨m, hm⟩ := exists_mem_milnorFiltration x
    exact hind m hm hx0
  intro m
  induction m with
  | zero =>
    intro x hx hx0
    have hx2 : x ∈ milnorFiltration 2 := milnorFiltration_mono (by decide) hx
    rw [milnorFiltration_two_eq_zmultiples, AddSubgroup.mem_zmultiples_iff] at hx2
    obtain ⟨n, rfl⟩ := hx2
    have hsign : ratArchimedeanSignHom (n • milnorSymbolTwo ℚ (-1) (-1)) = 0 :=
      congrArg Prod.fst hx0
    rcases zsmul_milnorSymbolTwo_neg_one_dichotomy n with hn0 | hn1
    · exact hn0
    · rw [hn1, ratArchimedeanSignHom_neg_one_neg_one] at hsign
      exact absurd hsign (by decide)
  | succ m ih =>
    intro x hx hx0
    by_cases hm2 : m < 2
    · interval_cases m
      · rw [milnorFiltration_one_eq_zmultiples, ← milnorFiltration_zero_eq_zmultiples] at hx
        exact ih hx hx0
      · rw [milnorFiltration_two_eq_zmultiples, ← milnorFiltration_one_eq_zmultiples] at hx
        exact ih hx hx0
    · by_cases hprime : (m + 1).Prime
      · let : Fact (m + 1).Prime := ⟨hprime⟩
        let p : OddPrime := ⟨m + 1, hprime, by omega⟩
        have htame : ratModPrimeTameHom (m + 1) x = 0 := by
          simpa [tateGaussHom_snd_apply, ratOddPrimeTameHom_def] using
            congrArg (fun g : Π₀ q : OddPrime, Additive (ZMod q.1)ˣ ↦ g p) (congrArg Prod.snd hx0)
        exact ih (mem_milnorFiltration_of_tame_eq_zero (by omega) hx htame) hx0
      · rw [milnorFiltration_succ_of_not_prime hprime] at hx
        exact ih hx hx0

private lemma dfinsupp_mem_range_of_lt_bound
    {H : AddSubgroup (ZMod 2 × (Π₀ p : OddPrime, Additive (ZMod p.1)ˣ))}
    (B : ℕ)
    (hsingle : ∀ (q : OddPrime), q.1 < B → ∀ w : Additive (ZMod q.1)ˣ,
      (0, DFinsupp.single q w) ∈ H)
    (g : Π₀ p : OddPrime, Additive (ZMod p.1)ˣ) :
    (∀ q : OddPrime, g q ≠ 0 → q.1 < B) → (0, g) ∈ H := by
  classical
  refine DFinsupp.induction (p := fun f ↦ (∀ q : OddPrime, f q ≠ 0 → q.1 < B) → (0, f) ∈ H) g
    (fun _ ↦ H.zero_mem) ?_
  intro q w f hqf hw0 ih hsupp
  have hqb : q.1 < B := by
    refine hsupp q ?_
    rw [DFinsupp.add_apply, DFinsupp.single_eq_same, hqf, add_zero]
    exact hw0
  have hf_supp : ∀ r : OddPrime, f r ≠ 0 → r.1 < B := by
    intro r hfr
    have hqr : q ≠ r := fun hqr ↦ hfr (hqr ▸ hqf)
    refine hsupp r ?_
    rw [DFinsupp.add_apply, DFinsupp.single_apply, dite_eq_right hqr, zero_add]
    exact hfr
  rw [show ((0 : ZMod 2), DFinsupp.single q w + f) = (0, DFinsupp.single q w) + (0, f) from
    Prod.ext (by simp) rfl]
  exact H.add_mem (hsingle q hqb w) (ih hf_supp)

/-- Surjectivity of `tateGaussHom`. -/
theorem surjective_tateGaussHom : Function.Surjective tateGaussHom := by
  classical
  have hsingle_all : ∀ (n : ℕ) (p : OddPrime), p.1 = n → ∀ y : Additive (ZMod p.1)ˣ,
      (0, DFinsupp.single p y) ∈ tateGaussHom.range := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro p rfl y
      let : Fact p.1.Prime := ⟨p.2.1⟩
      set u : (ZMod p.1)ˣ := Additive.toMul y
      set a : ℕ := (u : ZMod p.1).val
      have ha_cast : ((a : ℤ) : ZMod p.1) = (u : ZMod p.1) := by simp [a]
      have ha0_nat : a ≠ 0 := fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h0)
      have hal : a < p.1 := ZMod.val_lt (u : ZMod p.1)
      have ha0 : ((a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ha0_nat
      have haz : ((a : ℤ) : ZMod p.1) ≠ 0 := ha_cast ▸ u.ne_zero
      let z : MilnorKGroup ℚ 2 :=
        milnorSymbolTwo ℚ (Units.mk0 ((a : ℤ) : ℚ) ha0)
          (Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.mpr p.2.1.ne_zero))
      have hz_fst : (tateGaussHom z).1 = 0 := by
        rw [tateGaussHom_fst, ratArchimedeanSignHom_milnorSymbolTwo]
        have hapos : ¬ (((Units.mk0 ((a : ℤ) : ℚ) ha0 : ℚˣ) : ℚ) < 0) := by
          rw [not_lt, Units.val_mk0]
          positivity
        split_ifs with h
        · exact absurd h.1 hapos
        · rfl
      have hz_p : (tateGaussHom z).2 p = y := by
        rw [tateGaussHom_snd_apply, ratOddPrimeTameHom_def,
          ratModPrimeTameHom_int_prime p.1 ha0 haz,
          show Units.mk0 ((a : ℤ) : ZMod p.1) haz = u from Units.ext ha_cast, ofMul_toMul]
      let rem : Π₀ q : OddPrime, Additive (ZMod q.1)ˣ :=
        (tateGaussHom z).2 - DFinsupp.single p y
      have hrem_supp : ∀ q : OddPrime, rem q ≠ 0 → q.1 < p.1 := by
        intro q hq0
        rcases lt_trichotomy q.1 p.1 with hlt | heq | hgt
        · exact hlt
        · exfalso
          have hqp_eq : q = p := Subtype.ext heq
          subst hqp_eq
          exact hq0 (by simp [rem, hz_p])
        · exfalso
          apply hq0
          have hqp : p ≠ q := fun h ↦ lt_irrefl _ (h ▸ hgt)
          let : Fact q.1.Prime := ⟨q.2.1⟩
          have hqa : ¬ (q.1 : ℤ) ∣ (a : ℤ) := fun hdvd ↦
            not_le_of_gt (lt_trans hal hgt)
              (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0_nat) (Int.natCast_dvd_natCast.mp hdvd))
          have hqp_dvd : ¬ (q.1 : ℤ) ∣ (p.1 : ℤ) := fun hdvd ↦
            not_le_of_gt hgt (Nat.le_of_dvd p.2.1.pos (Int.natCast_dvd_natCast.mp hdvd))
          have hzq : (tateGaussHom z).2 q = 0 := by
            rw [tateGaussHom_snd_apply, ratOddPrimeTameHom_def]
            exact ratModPrimeTameHom_int_int_of_not_dvd q.1 ha0
              (Nat.cast_ne_zero.mpr p.2.1.ne_zero) hqa hqp_dvd
          rw [DFinsupp.sub_apply, hzq, DFinsupp.single_apply, dite_eq_right hqp, sub_zero]
      have hrem_mem : (0, rem) ∈ tateGaussHom.range :=
        dfinsupp_mem_range_of_lt_bound p.1 (fun q hq w ↦ ih q.1 hq q rfl w) rem hrem_supp
      have hdiff : ((0 : ZMod 2), DFinsupp.single p y) = tateGaussHom z - (0, rem) :=
        Prod.ext (by simp [hz_fst]) (by simp [rem])
      rw [hdiff]
      exact tateGaussHom.range.sub_mem ⟨z, rfl⟩ hrem_mem
  rintro ⟨s, g⟩
  have hs_mem : (s, (0 : Π₀ p : OddPrime, Additive (ZMod p.1)ˣ)) ∈ tateGaussHom.range := by
    rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) s with rfl | rfl
    · exact tateGaussHom.range.zero_mem
    · exact ⟨milnorSymbolTwo ℚ (-1) (-1), tateGaussHom_neg_one_neg_one⟩
  have hg_mem : ((0 : ZMod 2), g) ∈ tateGaussHom.range := by
    refine DFinsupp.induction (p := fun f ↦ ((0 : ZMod 2), f) ∈ tateGaussHom.range) g
      tateGaussHom.range.zero_mem ?_
    intro p y f _ _ ih
    rw [show ((0 : ZMod 2), DFinsupp.single p y + f) = (0, DFinsupp.single p y) + (0, f) from
      Prod.ext (by simp) rfl]
    exact tateGaussHom.range.add_mem (hsingle_all p.1 p rfl y) ih
  rw [show (s, g) = (s, 0) + (0, g) from Prod.ext (by simp) (by simp)]
  exact tateGaussHom.range.add_mem hs_mem hg_mem

/-- `tateGaussHom` is bijective. -/
theorem bijective_tateGaussHom : Function.Bijective tateGaussHom :=
  ⟨injective_tateGaussHom, surjective_tateGaussHom⟩

/-- **Tate--Gauss--Milnor Isomorphism** (Milnor 1971, Theorem 11.6, and Tate 1976, \S 1):
$K_2^{\mathrm{M}}(\mathbb{Q}) \simeq_+ \mathbb{Z}/2\mathbb{Z} \times
\bigoplus_{p \neq 2} \mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$. -/
@[expose]
noncomputable def tateGaussEquiv :
    MilnorKGroup ℚ 2 ≃+ ZMod 2 × (Π₀ p : OddPrime, Additive (ZMod p.1)ˣ) :=
  AddEquiv.ofBijective tateGaussHom bijective_tateGaussHom

/-- Underlying action of `tateGaussEquiv` equals `tateGaussHom`. -/
@[simp]
theorem tateGaussEquiv_apply (x : MilnorKGroup ℚ 2) :
    tateGaussEquiv x = tateGaussHom x := rfl

/-- `tateGaussEquiv` sends $\{-1, -1\}$ to $(1, 0)$. -/
theorem tateGaussEquiv_neg_one_neg_one :
    tateGaussEquiv (milnorSymbolTwo ℚ (-1) (-1)) = (1, 0) :=
  tateGaussHom_neg_one_neg_one

/-- `ratOddTameDirectSumHom` is surjective onto $\bigoplus_{p \neq 2}
\mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$. -/
theorem ratOddTameDirectSumHom_surjective :
    Function.Surjective ratOddTameDirectSumHom := by
  intro g
  obtain ⟨x, hx⟩ := surjective_tateGaussHom (0, g)
  exact ⟨x, congrArg Prod.snd hx⟩

private lemma two_nsmul_zmod_two (s : ZMod 2) : (2 : ℕ) • s = 0 := by
  rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) s with rfl | rfl
  · rfl
  · decide

/-- **Unconditional Torsion of $K_2^{\mathrm{M}}(\mathbb{Q})$**: every element of
$K_2^{\mathrm{M}}(\mathbb{Q})$ is annihilated by a positive natural number. -/
theorem isAddTorsion_milnorK2_rat (x : MilnorKGroup ℚ 2) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  classical
  have hdfin : ∀ g : Π₀ p : OddPrime, Additive (ZMod p.1)ˣ, ∃ m : ℕ, 0 < m ∧ m • g = 0 := by
    intro g
    refine DFinsupp.induction (p := fun f ↦ ∃ m : ℕ, 0 < m ∧ m • f = 0) g
      ⟨1, Nat.one_pos, smul_zero 1⟩ ?_
    intro p y f _ _ ⟨m₁, hm₁, hmf⟩
    let : Fact p.1.Prime := ⟨p.2.1⟩
    let k : ℕ := Fintype.card (Additive (ZMod p.1)ˣ)
    have hky : k • y = 0 := card_nsmul_eq_zero
    refine ⟨k * m₁, Nat.mul_pos Fintype.card_pos hm₁, ?_⟩
    rw [smul_add, mul_comm k m₁, mul_smul, ← DFinsupp.single_smul, hky, DFinsupp.single_zero,
      smul_zero, zero_add, mul_comm m₁ k, mul_smul, hmf, smul_zero]
  obtain ⟨m, hm_pos, hmg⟩ := hdfin (tateGaussEquiv x).2
  refine ⟨2 * m, Nat.mul_pos Nat.two_pos hm_pos, tateGaussEquiv.injective ?_⟩
  rw [map_nsmul, map_zero]
  refine Prod.ext ?_ ?_
  · change (2 * m) • (tateGaussEquiv x).1 = 0
    rw [mul_comm 2 m, mul_smul, two_nsmul_zmod_two, smul_zero]
  · change (2 * m) • (tateGaussEquiv x).2 = 0
    rw [mul_smul, hmg, smul_zero]

/-- **Unconditional Divisible Tensor Vanishing**: for any $\mathbb{N}$-divisible abelian group $D$,
$K_2^{\mathrm{M}}(\mathbb{Q}) \otimes_{\mathbb{Z}} D$ is trivial. -/
theorem subsingleton_tensorProduct_milnorK2_rat (D : Type*) [AddCommGroup D] [DivisibleBy D ℕ] :
    Subsingleton (MilnorKGroup ℚ 2 ⊗[ℤ] D) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  refine TensorProduct.inductionOn z (fun x d ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_)
  · obtain ⟨n, hn_pos, hnx⟩ := isAddTorsion_milnorK2_rat x
    let d' : D := DivisibleBy.div d n
    calc
      x ⊗ₜ[ℤ] d = x ⊗ₜ[ℤ] (n • d') := by rw [DivisibleBy.div_cancel d hn_pos.ne']
      _ = x ⊗ₜ[ℤ] ((n : ℤ) • d') := by rw [natCast_zsmul]
      _ = ((n : ℤ) • x) ⊗ₜ[ℤ] d' := (TensorProduct.smul_tmul (n : ℤ) x d').symm
      _ = (n • x) ⊗ₜ[ℤ] d' := by rw [natCast_zsmul]
      _ = 0 ⊗ₜ[ℤ] d' := by rw [hnx]
      _ = 0 := by simp
  · rw [ih₁, ih₂, add_zero]

/-- Concrete specialization: $K_2^{\mathrm{M}}(\mathbb{Q}) \otimes_{\mathbb{Z}} \mathbb{Q}$ is a
subsingleton. -/
theorem subsingleton_tensorProduct_milnorK2_rat_rat :
    Subsingleton (MilnorKGroup ℚ 2 ⊗[ℤ] ℚ) := by
  let : DivisibleBy ℚ ℕ := AddGroup.divisibleByNatOfDivisibleByInt ℚ
  exact subsingleton_tensorProduct_milnorK2_rat ℚ

/-- For every odd prime `p : OddPrime`, reducing $\mathbb{Z}/2\mathbb{Z}$ modulo $p$ produces a
subsingleton via `QuotSMulTop.subsingleton_of_isUnit`. -/
theorem subsingleton_quotSMulTop_oddPrime_zmodTwo (p : OddPrime) :
    Subsingleton (QuotSMulTop (p.1 : ℤ) (ZMod 2)) := by
  obtain ⟨k, hk⟩ := p.2.1.odd_of_ne_two p.2.2
  have hu : IsUnit ((p.1 : ℤ) : ZMod 2) := by
    have h1 : ((p.1 : ℤ) : ZMod 2) = 1 := by
      push_cast [hk]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add]
    rw [h1]
    exact isUnit_one
  exact (QuotSMulTop.restrictScalarsEquiv (A := ZMod 2) (N := ZMod 2)
    (p.1 : ℤ)).subsingleton_congr.mp (QuotSMulTop.subsingleton_of_isUnit hu)

end TateGaussEquiv

/-! ### Explicit Mod-$2$ Decomposition of $K_2^{\mathrm{M}}(\mathbb{Q}) / 2$ -/

section ModTwoDecomposition

/-- Quadratic-residue parity homomorphism $\mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times) \to
\mathbb{Z}/2\mathbb{Z}$ for an odd prime $p$, mapping squares to $0$ and nonsquares to $1$. -/
@[expose]
noncomputable def oddPrimeModTwoHom (p : OddPrime) : Additive (ZMod p.1)ˣ →+ ZMod 2 :=
  let : Fact p.1.Prime := ⟨p.2.1⟩
  AddMonoidHom.mk'
    (fun y ↦ if quadraticChar (ZMod p.1) ((Additive.toMul y : (ZMod p.1)ˣ) : ZMod p.1) = 1
      then 0 else 1)
    fun y₁ y₂ ↦ by
      set u : (ZMod p.1)ˣ := Additive.toMul y₁
      set v : (ZMod p.1)ˣ := Additive.toMul y₂
      change (if quadraticChar (ZMod p.1) (((u * v : (ZMod p.1)ˣ) : ZMod p.1)) = 1
        then (0 : ZMod 2) else 1) = _
      rw [Units.val_mul, map_mul]
      rcases quadraticChar_dichotomy (Units.ne_zero u) with hu | hu
      · rcases quadraticChar_dichotomy (Units.ne_zero v) with hv | hv
        · rw [hu, hv]
          decide
        · rw [hu, hv]
          decide
      · rcases quadraticChar_dichotomy (Units.ne_zero v) with hv | hv
        · rw [hu, hv]
          decide
        · rw [hu, hv]
          decide

/-- `oddPrimeModTwoHom p` sends $[u]$ to $0$ if and only if $u$ is a square in
$(\mathbb{Z}/p\mathbb{Z})^\times$. -/
@[simp]
theorem oddPrimeModTwoHom_ofMul_eq_zero_iff (p : OddPrime) (u : (ZMod p.1)ˣ) :
    oddPrimeModTwoHom p (Additive.ofMul u) = 0 ↔ IsSquare u := by
  let : Fact p.1.Prime := ⟨p.2.1⟩
  rw [oddPrimeModTwoHom, AddMonoidHom.mk'_apply, toMul_ofMul, ← Units.isSquare_coe_iff,
    ← quadraticChar_one_iff_isSquare (Units.ne_zero u)]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 h⟩

/-- `oddPrimeModTwoHom p` sends $[u]$ to $1$ if and only if $u$ is a nonsquare in
$(\mathbb{Z}/p\mathbb{Z})^\times$. -/
@[simp]
theorem oddPrimeModTwoHom_ofMul_eq_one_iff (p : OddPrime) (u : (ZMod p.1)ˣ) :
    oddPrimeModTwoHom p (Additive.ofMul u) = 1 ↔ ¬ IsSquare u := by
  rw [← oddPrimeModTwoHom_ofMul_eq_zero_iff]
  rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) (oddPrimeModTwoHom p (Additive.ofMul u)) with
    h | h
  · rw [h]
    decide
  · rw [h]
    decide

/-- For every odd prime `p : OddPrime`, `oddPrimeModTwoHom p` is surjective. -/
theorem oddPrimeModTwoHom_surjective (p : OddPrime) :
    Function.Surjective (oddPrimeModTwoHom p) := by
  let : Fact p.1.Prime := ⟨p.2.1⟩
  have hchar : ringChar (ZMod p.1) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact p.2.2
  obtain ⟨u₀, hu₀⟩ := quadraticChar_exists_neg_one' (F := ZMod p.1) hchar
  intro z
  rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) z with rfl | rfl
  · exact ⟨0, map_zero _⟩
  · refine ⟨Additive.ofMul u₀, ?_⟩
    rw [oddPrimeModTwoHom, AddMonoidHom.mk'_apply, toMul_ofMul, hu₀]
    decide

/-- Canonical additive equivalence $\mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times) / 2 \simeq_+
\mathbb{Z}/2\mathbb{Z}$ induced by `oddPrimeModTwoHom p`. -/
@[expose]
noncomputable def oddPrimeUnitsModTwoEquiv (p : OddPrime) :
    QuotSMulTop (2 : ℤ) (Additive (ZMod p.1)ˣ) ≃+ ZMod 2 :=
  (LinearEquiv.ofBijective
    (Submodule.liftQ ((2 : ℤ) • (⊤ : Submodule ℤ (Additive (ZMod p.1)ˣ)))
      (oddPrimeModTwoHom p).toIntLinearMap fun y hy ↦ by
        rw [Submodule.mem_smul_pointwise_iff_exists] at hy
        obtain ⟨w, _, rfl⟩ := hy
        rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, map_zsmul]
        change (2 : ℤ) • oddPrimeModTwoHom p w = 0
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul]
        exact two_nsmul_zmod_two (oddPrimeModTwoHom p w))
    ⟨by
      intro q₁ q₂ hq
      obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      change oddPrimeModTwoHom p y₁ = oddPrimeModTwoHom p y₂ at hq
      rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
      have h0 : oddPrimeModTwoHom p (y₁ - y₂) = 0 := by rw [map_sub, hq, sub_self]
      set u : (ZMod p.1)ˣ := Additive.toMul (y₁ - y₂)
      have hu : y₁ - y₂ = Additive.ofMul u := (ofMul_toMul _).symm
      rw [hu, oddPrimeModTwoHom_ofMul_eq_zero_iff] at h0
      obtain ⟨c, hc⟩ := h0
      refine ⟨Additive.ofMul c, Submodule.mem_top, ?_⟩
      rw [two_zsmul, ← ofMul_mul, ← hc, ← hu],
    fun z ↦ by
      obtain ⟨y, hy⟩ := oddPrimeModTwoHom_surjective p z
      exact ⟨Submodule.Quotient.mk y, hy⟩⟩).toAddEquiv

/-- Action of `oddPrimeUnitsModTwoEquiv p` on a quotient class. -/
@[simp]
theorem oddPrimeUnitsModTwoEquiv_mk (p : OddPrime) (y : Additive (ZMod p.1)ˣ) :
    oddPrimeUnitsModTwoEquiv p (Submodule.Quotient.mk y) = oddPrimeModTwoHom p y := rfl

/-- For every odd prime `p : OddPrime`, $\mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times) / 2$ has
cardinality $2$. -/
theorem card_quotSMulTop_two_oddPrimeUnits (p : OddPrime) :
    Nat.card (QuotSMulTop (2 : ℤ) (Additive (ZMod p.1)ˣ)) = 2 := by
  rw [Nat.card_congr (oddPrimeUnitsModTwoEquiv p).toEquiv, Nat.card_zmod]

/-- **Mod-$2$ Explicit Decomposition of $K_2^{\mathrm{M}}(\mathbb{Q})$**:
$K_2^{\mathrm{M}}(\mathbb{Q}) / 2 K_2^{\mathrm{M}}(\mathbb{Q}) \simeq_+
\mathbb{Z}/2\mathbb{Z} \times \bigoplus_{p \neq 2} \mathbb{Z}/2\mathbb{Z}$. -/
@[expose]
noncomputable def ratMilnorK2ModTwoEquiv :
    QuotSMulTop (2 : ℤ) (MilnorKGroup ℚ 2) ≃+ ZMod 2 × (Π₀ _ : OddPrime, ZMod 2) :=
  let φ : MilnorKGroup ℚ 2 →+ ZMod 2 × (Π₀ _ : OddPrime, ZMod 2) :=
    ratArchimedeanSignHom.prod
      ((DFinsupp.mapRange.addMonoidHom oddPrimeModTwoHom).comp ratOddTameDirectSumHom)
  (LinearEquiv.ofBijective
    (Submodule.liftQ ((2 : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup ℚ 2))) φ.toIntLinearMap fun x hx ↦ by
      rw [Submodule.mem_smul_pointwise_iff_exists] at hx
      obtain ⟨w, _, rfl⟩ := hx
      rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, map_zsmul,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul]
      refine Prod.ext (two_nsmul_zmod_two (φ w).1) (DFinsupp.ext fun p ↦ ?_)
      rw [Prod.smul_snd, DFinsupp.nsmul_apply, Prod.snd_zero, DFinsupp.zero_apply]
      exact two_nsmul_zmod_two ((φ w).2 p))
    ⟨by
      classical
      intro q₁ q₂ hq
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      change φ x₁ = φ x₂ at hq
      rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
      have h0 : φ (x₁ - x₂) = 0 := by rw [map_sub, hq, sub_self]
      have hs0 : ratArchimedeanSignHom (x₁ - x₂) = 0 := congrArg Prod.fst h0
      let g := (tateGaussEquiv (x₁ - x₂)).2
      have hex : ∀ p : OddPrime, ∃ w : Additive (ZMod p.1)ˣ, (2 : ℤ) • w = g p := by
        intro p
        have hp0 : oddPrimeModTwoHom p (g p) = 0 :=
          congrArg (fun f : Π₀ _ : OddPrime, ZMod 2 ↦ f p) (congrArg Prod.snd h0)
        set u : (ZMod p.1)ˣ := Additive.toMul (g p)
        have hu : g p = Additive.ofMul u := (ofMul_toMul _).symm
        rw [hu, oddPrimeModTwoHom_ofMul_eq_zero_iff] at hp0
        obtain ⟨c, hc⟩ := hp0
        exact ⟨Additive.ofMul c, by rw [two_zsmul, ← ofMul_mul, ← hc, ← hu]⟩
      choose wFn hwFn using hex
      let w : Π₀ p : OddPrime, Additive (ZMod p.1)ˣ :=
        ⟨fun p ↦ if g p = 0 then 0 else wFn p,
          g.support'.map fun xs ↦ ⟨xs.1, fun p ↦ (xs.2 p).imp_right fun hp ↦ ite_eq_left hp⟩⟩
      refine ⟨tateGaussEquiv.symm (0, w), Submodule.mem_top, tateGaussEquiv.injective ?_⟩
      rw [map_zsmul, AddEquiv.apply_symm_apply]
      refine Prod.ext ?_ (DFinsupp.ext fun p ↦ ?_)
      · change (2 : ℤ) • (0 : ZMod 2) = ratArchimedeanSignHom (x₁ - x₂)
        rw [smul_zero, hs0]
      · change (2 : ℤ) • (if g p = 0 then 0 else wFn p) = g p
        by_cases hp : g p = 0
        · simp [hp]
        · simp [hp, hwFn p],
    fun ⟨s, h⟩ ↦ by
      classical
      have hsurj : ∃ g : Π₀ p : OddPrime, Additive (ZMod p.1)ˣ,
          DFinsupp.mapRange.addMonoidHom oddPrimeModTwoHom g = h := by
        refine DFinsupp.induction (p := fun f ↦ ∃ g : Π₀ p : OddPrime, Additive (ZMod p.1)ˣ,
          DFinsupp.mapRange.addMonoidHom oddPrimeModTwoHom g = f) h ⟨0, map_zero _⟩ ?_
        intro p z f _ _ ⟨g₀, hg₀⟩
        obtain ⟨y, hy⟩ := oddPrimeModTwoHom_surjective p z
        refine ⟨DFinsupp.single p y + g₀, ?_⟩
        rw [map_add, hg₀]
        congr 1
        refine DFinsupp.ext fun q ↦ ?_
        simp [DFinsupp.single_apply, hy]
      obtain ⟨g, hg⟩ := hsurj
      refine ⟨Submodule.Quotient.mk (tateGaussEquiv.symm (s, g)), ?_⟩
      change φ (tateGaussEquiv.symm (s, g)) = (s, h)
      have heq : tateGaussHom (tateGaussEquiv.symm (s, g)) = (s, g) :=
        tateGaussEquiv.apply_symm_apply (s, g)
      refine Prod.ext ?_ ?_
      · exact congrArg
          (Prod.fst : ZMod 2 × (Π₀ p : OddPrime, Additive (ZMod p.1)ˣ) → ZMod 2) heq
      · exact (congrArg (DFinsupp.mapRange.addMonoidHom oddPrimeModTwoHom)
          (congrArg Prod.snd heq)).trans hg⟩).toAddEquiv

/-- First coordinate of `ratMilnorK2ModTwoEquiv` on $[x]$ equals `ratArchimedeanSignHom x`. -/
@[simp]
theorem ratMilnorK2ModTwoEquiv_mk_fst (x : MilnorKGroup ℚ 2) :
    (ratMilnorK2ModTwoEquiv (Submodule.Quotient.mk x)).1 = ratArchimedeanSignHom x := rfl

/-- Odd-prime coordinate of `ratMilnorK2ModTwoEquiv` on $[x]$ equals the quadratic-residue parity
of `ratOddPrimeTameHom p x`. -/
@[simp]
theorem ratMilnorK2ModTwoEquiv_mk_snd (x : MilnorKGroup ℚ 2) (p : OddPrime) :
    (ratMilnorK2ModTwoEquiv (Submodule.Quotient.mk x)).2 p =
      oddPrimeModTwoHom p (ratOddPrimeTameHom p x) := rfl

/-- `ratMilnorK2ModTwoEquiv` sends $[\{-1, -1\}]$ to $(1, 0)$. -/
@[simp]
theorem ratMilnorK2ModTwoEquiv_neg_one_neg_one :
    ratMilnorK2ModTwoEquiv (Submodule.Quotient.mk (milnorSymbolTwo ℚ (-1) (-1))) = (1, 0) := by
  refine Prod.ext ?_ (DFinsupp.ext fun p ↦ ?_)
  · rw [ratMilnorK2ModTwoEquiv_mk_fst]
    exact ratArchimedeanSignHom_neg_one_neg_one
  · rw [ratMilnorK2ModTwoEquiv_mk_snd, ← ratOddTameDirectSumHom_apply,
      ratOddTameDirectSumHom_neg_one_neg_one, DFinsupp.zero_apply, map_zero]
    rfl

end ModTwoDecomposition

/-! ### Concrete Witnesses and Sharpness of Non-$2$-Torsion -/

section WitnessesAndSharpness

/-- Explicit archimedean witness: $\{-1, -1\} \neq 0$ in $K_2^{\mathrm{M}}(\mathbb{Q})$. -/
theorem milnorSymbolTwo_neg_one_neg_one_ne_zero :
    milnorSymbolTwo ℚ (-1) (-1) ≠ 0 := by
  intro h
  have hs := congrArg ratArchimedeanSignHom h
  rw [ratArchimedeanSignHom_neg_one_neg_one, map_zero] at hs
  exact absurd hs (by decide)

/-- The symbol $\{-1, -1\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ has exponent dividing $2$. -/
@[scoped simp]
theorem two_smul_milnorSymbolTwo_neg_one_neg_one :
    (2 : ℕ) • milnorSymbolTwo ℚ (-1) (-1) = 0 :=
  two_nsmul_milnorSymbolTwo_neg_one_left (-1 : ℚˣ)

/-- Explicit $3$-adic tame witness: $\{2, 3\} \neq 0$ in $K_2^{\mathrm{M}}(\mathbb{Q})$. -/
theorem milnorSymbolTwo_two_three_ne_zero :
    milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) (by norm_num)) ≠ 0 := by
  intro h
  let p₃ : OddPrime := ⟨3, by decide, by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ht := congrArg (ratOddPrimeTameHom p₃) h
  rw [map_zero, ratOddPrimeTameHom_def,
    show Units.mk0 (2 : ℚ) two_ne_zero = Units.mk0 ((2 : ℤ) : ℚ) (by norm_num) from
      Units.ext (by norm_num),
    show Units.mk0 (3 : ℚ) (by norm_num) = Units.mk0 ((3 : ℕ) : ℚ)
      (Nat.cast_ne_zero.mpr (by decide)) from Units.ext (by norm_num),
    ratModPrimeTameHom_int_prime 3 (by norm_num) (by decide)] at ht
  exact absurd (congrArg Units.val (Additive.ofMul.injective ht)) (by decide)

/-- The symbol $\{2, 3\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ satisfies $2 \cdot \{2, 3\} = 0$. -/
@[scoped simp]
theorem two_smul_milnorSymbolTwo_two_three :
    (2 : ℕ) • milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
      (Units.mk0 (3 : ℚ) (by norm_num)) = 0 := by
  have hrel := milnorSymbolTwo_pred_prime_add_neg_one_prime (m := 2) (by decide)
  rw [show Units.mk0 ((2 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (by decide)) =
      Units.mk0 (2 : ℚ) two_ne_zero from Units.ext (by norm_num),
    show Units.mk0 ((2 + 1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero 2)) =
      Units.mk0 (3 : ℚ) (by norm_num) from Units.ext (by norm_num)] at hrel
  rw [eq_neg_of_add_eq_zero_left hrel, smul_neg, two_nsmul_milnorSymbolTwo_neg_one_left, neg_zero]

/-- Sharpness witness against $2$-torsion: $2 \cdot \{2, 5\} \neq 0$ in
$K_2^{\mathrm{M}}(\mathbb{Q})$ because $2^2 \equiv 4 \not\equiv 1 \pmod{5}$. -/
theorem two_smul_milnorSymbolTwo_two_five_ne_zero :
    (2 : ℕ) • milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
      (Units.mk0 (5 : ℚ) (by norm_num)) ≠ 0 := by
  intro h
  let p₅ : OddPrime := ⟨5, by decide, by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht := congrArg (ratOddPrimeTameHom p₅) h
  rw [map_nsmul, map_zero, ratOddPrimeTameHom_def,
    show Units.mk0 (2 : ℚ) two_ne_zero = Units.mk0 ((2 : ℤ) : ℚ) (by norm_num) from
      Units.ext (by norm_num),
    show Units.mk0 (5 : ℚ) (by norm_num) = Units.mk0 ((5 : ℕ) : ℚ)
      (Nat.cast_ne_zero.mpr (by decide)) from Units.ext (by norm_num),
    ratModPrimeTameHom_int_prime 5 (by norm_num) (by decide)] at ht
  exact absurd (congrArg Units.val (Additive.ofMul.injective ht)) (by decide)

/-- Immediate consequence: $\{2, 5\} \neq 0$ in $K_2^{\mathrm{M}}(\mathbb{Q})$. -/
theorem milnorSymbolTwo_two_five_ne_zero :
    milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (5 : ℚ) (by norm_num)) ≠ 0 :=
  fun h ↦ two_smul_milnorSymbolTwo_two_five_ne_zero (by rw [h, smul_zero])

/-- $4 \cdot \{2, 5\} = 0$ in $K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[scoped simp]
theorem four_smul_milnorSymbolTwo_two_five :
    (4 : ℕ) • milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
      (Units.mk0 (5 : ℚ) (by norm_num)) = 0 := by
  refine injective_tateGaussHom ?_
  rw [map_nsmul, map_zero]
  let z := milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (5 : ℚ) (by norm_num))
  refine Prod.ext ?_ (DFinsupp.ext fun p ↦ ?_)
  · change (4 : ℕ) • ratArchimedeanSignHom z = 0
    have hs : ratArchimedeanSignHom z = 0 := by
      rw [ratArchimedeanSignHom_milnorSymbolTwo]
      norm_num
    rw [hs, smul_zero]
  · rw [Prod.smul_snd, DFinsupp.nsmul_apply, Prod.snd_zero, DFinsupp.zero_apply,
      tateGaussHom_snd_apply]
    by_cases hp5 : p.1 = 5
    · have hp_eq : p = ⟨5, by decide, by decide⟩ := Subtype.ext hp5
      subst hp_eq
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      rw [ratOddPrimeTameHom_def,
        show Units.mk0 (2 : ℚ) two_ne_zero = Units.mk0 ((2 : ℤ) : ℚ) (by norm_num) from
          Units.ext (by norm_num),
        show Units.mk0 (5 : ℚ) (by norm_num) = Units.mk0 ((5 : ℕ) : ℚ)
          (Nat.cast_ne_zero.mpr (by decide)) from Units.ext (by norm_num),
        ratModPrimeTameHom_int_prime 5 (by norm_num) (by decide)]
      change Additive.ofMul ((Units.mk0 ((2 : ℤ) : ZMod 5) (by decide)) ^ 4) = 0
      rw [show (Units.mk0 ((2 : ℤ) : ZMod 5) (by decide)) ^ 4 = 1 from Units.ext (by decide),
        ofMul_one]
    · let : Fact p.1.Prime := ⟨p.2.1⟩
      have hp2 : ¬ (p.1 : ℤ) ∣ (2 : ℤ) := by
        intro h
        rcases (Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h) with h1 | h2eq
        · exact p.2.1.ne_one h1
        · exact p.2.2 h2eq
      have hp5_dvd : ¬ (p.1 : ℤ) ∣ (5 : ℤ) := by
        intro h
        rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (Int.natCast_dvd_natCast.mp h) with
          h1 | h5eq
        · exact p.2.1.ne_one h1
        · exact hp5 h5eq
      rw [ratOddPrimeTameHom_def,
        show Units.mk0 (2 : ℚ) two_ne_zero = Units.mk0 ((2 : ℤ) : ℚ) (by norm_num) from
          Units.ext (by norm_num),
        show Units.mk0 (5 : ℚ) (by norm_num) = Units.mk0 ((5 : ℤ) : ℚ) (by norm_num) from
          Units.ext (by norm_num),
        ratModPrimeTameHom_int_int_of_not_dvd p.1 _ _ hp2 hp5_dvd, smul_zero]

/-- The pure symbol $\{2, 5\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ has exact additive order $4$. -/
theorem addOrderOf_milnorSymbolTwo_two_five :
    addOrderOf (milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
      (Units.mk0 (5 : ℚ) (by norm_num))) = 4 := by
  let z := milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (5 : ℚ) (by norm_num))
  have hdvd : addOrderOf z ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero four_smul_milnorSymbolTwo_two_five
  have hle : addOrderOf z ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < addOrderOf z :=
    addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨4, by decide, four_smul_milnorSymbolTwo_two_five⟩)
  interval_cases hord : addOrderOf z
  · exact absurd (by simpa [hord] using addOrderOf_nsmul_eq_zero z) milnorSymbolTwo_two_five_ne_zero
  · exact absurd (by simpa [hord] using addOrderOf_nsmul_eq_zero z)
      two_smul_milnorSymbolTwo_two_five_ne_zero
  · omega
  · rfl

/-- In $K_2^{\mathrm{M}}(\mathbb{Q}) / 2$, the class of $\{2, 5\}$ is nonzero because $2$ is a
quadratic nonresidue modulo $5$. -/
theorem ratMilnorK2ModTwoEquiv_two_five_ne_zero :
    ratMilnorK2ModTwoEquiv (Submodule.Quotient.mk
      (milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (5 : ℚ) (by norm_num)))) ≠
      0 := by
  intro h
  let p₅ : OddPrime := ⟨5, by decide, by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp := congrArg (fun f : Π₀ _ : OddPrime, ZMod 2 ↦ f p₅) (congrArg Prod.snd h)
  change (ratMilnorK2ModTwoEquiv (Submodule.Quotient.mk _)).2 p₅ = 0 at hp
  rw [ratMilnorK2ModTwoEquiv_mk_snd, ratOddPrimeTameHom_def,
    show Units.mk0 (2 : ℚ) two_ne_zero = Units.mk0 ((2 : ℤ) : ℚ) (by norm_num) from
      Units.ext (by norm_num),
    show Units.mk0 (5 : ℚ) (by norm_num) = Units.mk0 ((5 : ℕ) : ℚ)
      (Nat.cast_ne_zero.mpr (by decide)) from Units.ext (by norm_num),
    ratModPrimeTameHom_int_prime 5 (by norm_num) (by decide),
    oddPrimeModTwoHom_ofMul_eq_zero_iff] at hp
  obtain ⟨c, hc⟩ := hp
  revert c hc
  decide

/-- Sharpness of general torsion vs. $2$-torsion: $K_2^{\mathrm{M}}(\mathbb{Q})$ contains elements
whose double is nonzero. -/
theorem exists_milnorK2_rat_two_smul_ne_zero :
    ∃ x : MilnorKGroup ℚ 2, (2 : ℕ) • x ≠ 0 :=
  ⟨milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (5 : ℚ) (by norm_num)),
    two_smul_milnorSymbolTwo_two_five_ne_zero⟩

end WitnessesAndSharpness

end PaperLib.TateGaloisSymbol.RationalIso
