module

public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.StickelbergerSeries

/-!
# Explicit Level-`n` Half-System Coefficient Formulas and Single-Flip Unit Jumps

Building upon `PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.StickelbergerSeries`, this module
evaluates the finite-level diamond-fiber coefficients of the regularized and unregularized
Stickelberger power series over the canonical half-system `halfSystem p ⊂ (ZMod p)ˣ` and proves
the single-flip cross-level unit jump criteria for `μ = 0`:

1. **Conductor `p` (`d = 1`, `c = 2`, odd `p`)**:
   `coeff_stickelbergerLevel_conductor_prime` expresses the coefficient of
   `diamondProj hp2 n (unitModPow p (n + 1) (u₂ * u))` in `stickelbergerLevel` as a half-system
   sum weighted by `1 - 2 * ⌊2 * (u * ω_p(a)).appr (n + 1) / p ^ (n + 1)⌋`, and
   `muInvariant_stickelbergerSeries_eq_zero_of_single_flip` proves `μ(F_2(χ, X)) = 0` whenever a
   single branch `a₀ ∈ halfSystem p` flips its floor bit from `0` at `n₀` to `1` at `n₁`.
2. **Composite conductor `d * p` (`gcd(d, p) = 1`, `χ_d ≠ 1`, odd `χ`)**:
   `weightedCharShift` and `weightedCharShift_one_sub_zero` establish the shift identity
   `S_{χ_d}(1) - S_{χ_d}(0) = -(d : O) * χ_d (-1)`, cancelling `(d : O)⁻¹` in the cross-level
   difference `cross_level_diff_unregStickelbergerSeries` (`= -2 * χ_d (-1) * χ_p (v_mod_p * a₀)`)
   and yielding `μ(F^{unreg}(χ, X)) = μ(F_c(χ, X)) = 0` under a single half-system floor flip.
3. **Concrete non-vacuity witnesses and sharpness counterexamples**:
   explicit single-flip witnesses at prime conductor `p = 5` (`H_5 = {1, 2}`, `u = 16`) and
   composite conductor `12 = 4 * 3` (`η' = 10`), together with sharpness counterexamples for
   `χ_d = 1` (`weightedCharShift_trivial_char_counterexample`) and even composite characters
   (`nontrivial_even_composite_twelve_sharpness`).

## Main declarations

* `Iwasawa.DigitMuVanishing.coprime_two_of_ne_two`,
  `Iwasawa.DigitMuVanishing.coeff_stickelbergerLevel_conductor_prime`,
  `Iwasawa.DigitMuVanishing.coeff_levelCoordinate_stickelbergerSeries_conductor_prime`,
  `Iwasawa.DigitMuVanishing.coeff_sub_conductor_prime_of_single_flip`,
  `Iwasawa.DigitMuVanishing.notMem_maximalIdeal_coeff_sub_conductor_prime`,
  `Iwasawa.DigitMuVanishing.muInvariant_stickelbergerSeries_eq_zero_of_single_flip`.
* `Iwasawa.DigitMuVanishing.weightedCharShift`,
  `Iwasawa.DigitMuVanishing.weightedCharShift_add_one_sub`,
  `Iwasawa.DigitMuVanishing.weightedCharShift_one_sub_zero`,
  `Iwasawa.DigitMuVanishing.coeff_unregStickelbergerLevel_eq_sum_halfSystem`,
  `Iwasawa.DigitMuVanishing.appr_mul_natCast_mod_eq_neg_div_mul_pow`,
  `Iwasawa.DigitMuVanishing.unit_inv_mul_coeff_unregStickelbergerLevel`,
  `Iwasawa.DigitMuVanishing.cross_level_diff_unregStickelbergerSeries`,
  `Iwasawa.DigitMuVanishing.notMem_maximalIdeal_cross_level_diff_unreg`,
  `Iwasawa.DigitMuVanishing.muInvariant_unregStickelbergerSeries_eq_zero_of_single_flip`,
  `Iwasawa.DigitMuVanishing.muInvariant_stickelbergerSeries_eq_zero_of_composite_single_flip`.
* `Iwasawa.DigitMuVanishing.conductor_five_single_flip_witness`,
  `Iwasawa.DigitMuVanishing.modFourOddChar`, `Iwasawa.DigitMuVanishing.modTwelveOddChar`,
  `Iwasawa.DigitMuVanishing.constantCoeff_unregStickelbergerSeries_twelve`,
  `Iwasawa.DigitMuVanishing.composite_twelve_single_flip_witness`,
  `Iwasawa.DigitMuVanishing.weightedCharShift_trivial_char_counterexample`,
  `Iwasawa.DigitMuVanishing.nontrivial_even_composite_twelve_sharpness`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer, 1997,
  §§7.2 and 7.5.
* B. Ferrero and L. C. Washington, *The Iwasawa invariant $\mu_p$ vanishes for abelian number
  fields*, Ann. of Math. (2) **109** (1979), 377–395.
-/

@[expose] public section

open IsLocalRing PowerSeries

namespace Iwasawa.DigitMuVanishing

private lemma coeff_finset_sum' {α O G : Type*} [Semiring O] (s : Finset α)
    (f : α → MonoidAlgebra O G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma toZModPow_eq_natCast_appr {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow n x = (x.appr n : ZMod (p ^ n)) := by
  have hmem : x - (x.appr n : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [PadicInt.ker_toZModPow]
    exact PadicInt.appr_spec n x
  rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at hmem
  exact hmem

private lemma val_toZModPow_eq_appr {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    (PadicInt.toZModPow n x).val = x.appr n := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp_prime.ne_zero⟩
  rw [toZModPow_eq_natCast_appr, ZMod.val_natCast_of_lt (x.appr_lt n)]

private lemma appr_natCast_of_lt {p : ℕ} [Fact p.Prime] {m n : ℕ} (hm : m < p ^ n) :
    (m : ℤ_[p]).appr n = m := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp_prime.ne_zero⟩
  rw [← val_toZModPow_eq_appr, map_natCast, ZMod.val_natCast_of_lt hm]

private lemma injective_unitModPow_mul_teichmuller {p : ℕ} [Fact p.Prime] (n : ℕ) (v : ℤ_[p]ˣ) :
    Function.Injective (fun a : (ZMod p)ˣ ↦ unitModPow p (n + 1) (v * teichmullerPadic p a)) := by
  intro a₁ a₂ heq
  dsimp only at heq
  rw [map_mul, map_mul, mul_right_inj] at heq
  have hval := congrArg (fun x : (ZMod (p ^ (n + 1)))ˣ ↦
    ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p) (x : ZMod (p ^ (n + 1)))) heq
  simp only [coe_unitModPow_apply, ZMod.castHom_apply,
    PadicInt.cast_toZModPow_eq_toZMod (Nat.succ_ne_zero n), toZMod_teichmullerPadic] at hval
  exact Units.ext hval

private lemma sum_diamond_fiber_units {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {O : Type*}
    [AddCommMonoid O] (n : ℕ) (v : ℤ_[p]ˣ) (f : (ZMod (p ^ (n + 1)))ˣ → O) :
    ∑ u ∈ Finset.univ.filter (fun u : (ZMod (p ^ (n + 1)))ˣ ↦
        diamondProj hp2 n u = diamondProj hp2 n (unitModPow p (n + 1) v)), f u =
      ∑ a : (ZMod p)ˣ, f (unitModPow p (n + 1) (v * teichmullerPadic p a)) := by
  classical
  set emb : (ZMod p)ˣ ↪ (ZMod (p ^ (n + 1)))ˣ :=
    ⟨fun a ↦ unitModPow p (n + 1) (v * teichmullerPadic p a),
      injective_unitModPow_mul_teichmuller n v⟩
  have hfilter :
      Finset.univ.filter (fun u : (ZMod (p ^ (n + 1)))ˣ ↦
          diamondProj hp2 n u = diamondProj hp2 n (unitModPow p (n + 1) v)) =
        Finset.univ.map emb := by
    ext u
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · intro hu
      obtain ⟨a, ha, -⟩ := (diamondProj_eq_iff_existsUnique_teichmuller hp2 n v u).mp hu.2
      exact ⟨a, Finset.mem_univ a, ha.symm⟩
    · rintro ⟨a, -, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (diamondProj_eq_iff_existsUnique_teichmuller hp2 n v (emb a)).mpr
        ⟨a, rfl, fun b hb ↦ injective_unitModPow_mul_teichmuller n v hb.symm⟩
  rw [hfilter, Finset.sum_map]
  rfl

private lemma isUnit_mulChar_of_coprime {M : ℕ} {O : Type*} [CommRing O] (χ : MulChar (ZMod M) O)
    {k : ℕ} (hk : Nat.Coprime k M) :
    IsUnit (χ (k : ZMod M)) := by
  have heq : (k : ZMod M) = (ZMod.unitOfCoprime k hk : ZMod M) :=
    (ZMod.coe_unitOfCoprime k hk).symm
  rw [heq, ← MulChar.coe_toUnitHom]
  exact (χ.toUnitHom (ZMod.unitOfCoprime k hk)).isUnit

/-! ### 1. Conductor `p` (`d = 1, c = 2`) Half-System Formula and Single-Flip Jump -/

section ConductorPrimeJump

/-- Every odd prime `p ≠ 2` satisfies `Nat.Coprime 2 p`. -/
theorem coprime_two_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : Nat.Coprime 2 p := by
  have hp_prime : p.Prime := Fact.out
  rw [Nat.prime_two.coprime_iff_not_dvd]
  intro hdvd
  rcases hp_prime.eq_one_or_self_of_dvd 2 hdvd with h1 | h2
  · exact absurd h1 (by decide)
  · exact hp2 h2.symm

/-- Explicit half-system coefficient formula for `stickelbergerLevel` at prime conductor `p`
(`d = 1, c = 2`) for an odd character `χ (-1) = -1`. -/
theorem coeff_stickelbergerLevel_conductor_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (1 * p)) O} (hχ_odd : χ (-1) = -1) (u : ℤ_[p]ˣ) (n : ℕ) :
    (stickelbergerLevel hp2 hp χ (coprime_two_of_ne_two hp2) n).coeff
        (diamondProj hp2 n (unitModPow p (n + 1) ((PadicInt.isUnit_two hp2).unit * u))) =
      χ 2 * ∑ a ∈ halfSystem p,
        χ (((PadicInt.toZMod (u : ℤ_[p]) * (a : ZMod p)).val : ℕ) : ZMod (1 * p)) *
          (1 - 2 *
            ((((2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n + 1)) /
              p ^ (n + 1)) : ℕ) : O)) := by
  classical
  have hp_prime : p.Prime := Fact.out
  set P := p ^ (n + 1)
  have hP_pos : 0 < P := pow_pos hp_prime.pos (n + 1)
  have : Fact (1 < P) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) hp_prime.one_lt⟩
  have : NeZero P := ⟨hP_pos.ne'⟩
  have : NeZero (1 * P) := ⟨Nat.mul_ne_zero one_ne_zero hP_pos.ne'⟩
  set hc := coprime_two_of_ne_two hp2
  set h2 := isUnit_two_of_mem_maximalIdeal hp2 hp
  set u₂ := (PadicInt.isUnit_two hp2).unit
  set g₀ := diamondProj hp2 n (unitModPow p (n + 1) (u₂ * u))
  have hcop_x (x : (ZMod P)ˣ) : (((x : ZMod P).val : ℕ) : ZMod (1 * P)).val.Coprime p := by
    have hlt : (x : ZMod P).val < 1 * P := (x : ZMod P).val_lt.trans_eq (one_mul P).symm
    rw [ZMod.val_natCast_of_lt hlt]
    have hcP : (x : ZMod P).val.Coprime P :=
      (ZMod.isUnit_iff_coprime _ P).mp (by
        rw [ZMod.natCast_zmod_val]
        exact x.isUnit)
    exact (Nat.coprime_pow_right_iff (Nat.succ_pos n) _ p).mp hcP
  have hcop_z (z : {z : ZMod (1 * P) // z.val.Coprime p}) : z.1.val.Coprime P :=
    z.2.pow_right (n + 1)
  have hu₂_mod : ZMod.unitOfCoprime 2 (hc.pow_right (n + 1)) = unitModPow p (n + 1) u₂ := by
    ext
    rw [ZMod.coe_unitOfCoprime, coe_unitModPow_apply]
    change (2 : ZMod P) = PadicInt.toZModPow (n + 1) (2 : ℤ_[p])
    rw [map_ofNat]
  rw [stickelbergerLevel_def, coeff_finset_sum']
  have hbij_units :
      ∑ z : {z : ZMod (1 * P) // z.val.Coprime p},
          (MonoidAlgebra.single (diamondProj hp2 n (mulUnitModPow hc n z.1 z.2))
            (χ ((2 * z.1.val : ℕ) : ZMod (1 * p)) *
              regBernoulliWeight O h2 (1 * P) 2 z.1)).coeff g₀ =
        ∑ x : (ZMod P)ˣ,
          if diamondProj hp2 n x = diamondProj hp2 n (unitModPow p (n + 1) u) then
            χ ((2 * (x : ZMod P).val : ℕ) : ZMod (1 * p)) *
              regBernoulliWeight O h2 (1 * P) 2 (((x : ZMod P).val : ℕ) : ZMod (1 * P))
          else 0 := by
    symm
    refine Finset.sum_nbij'
      (fun x ↦ ⟨(((x : ZMod P).val : ℕ) : ZMod (1 * P)), hcop_x x⟩)
      (fun z ↦ ZMod.unitOfCoprime z.1.val (hcop_z z))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ ?_)
      (fun z _ ↦ ?_)
      (fun x _ ↦ ?_)
    · ext
      have hlt : (x : ZMod P).val < 1 * P := (x : ZMod P).val_lt.trans_eq (one_mul P).symm
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
    · apply Subtype.ext
      dsimp only
      have hlt : z.1.val < P := z.1.val_lt.trans_eq (one_mul P)
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
    · have hlt : (x : ZMod P).val < 1 * P := (x : ZMod P).val_lt.trans_eq (one_mul P).symm
      have hmul_eq :
          mulUnitModPow hc n (((x : ZMod P).val : ℕ) : ZMod (1 * P)) (hcop_x x) =
            unitModPow p (n + 1) u₂ * x := by
        ext
        rw [coe_mulUnitModPow, ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val,
          Units.val_mul, ← hu₂_mod, ZMod.coe_unitOfCoprime]
      have hproj_iff :
          diamondProj hp2 n (unitModPow p (n + 1) u₂ * x) = g₀ ↔
            diamondProj hp2 n x = diamondProj hp2 n (unitModPow p (n + 1) u) := by
        change diamondProj hp2 n (unitModPow p (n + 1) u₂ * x) =
            diamondProj hp2 n (unitModPow p (n + 1) (u₂ * u)) ↔ _
        rw [map_mul (unitModPow p (n + 1)), map_mul (diamondProj hp2 n),
          map_mul (diamondProj hp2 n), mul_right_inj]
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, hmul_eq, ZMod.val_natCast_of_lt hlt]
      by_cases hx : diamondProj hp2 n x = diamondProj hp2 n (unitModPow p (n + 1) u)
      · have hg : diamondProj hp2 n (unitModPow p (n + 1) u₂ * x) = g₀ :=
          hproj_iff.mpr hx
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hg hnot]
      · have hg : ¬ (diamondProj hp2 n (unitModPow p (n + 1) u₂ * x) = g₀) :=
          fun h ↦ hx (hproj_iff.mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
          ite_eq_right_iff.mpr fun h ↦ absurd h hg]
  rw [hbij_units, ← Finset.sum_filter, sum_diamond_fiber_units hp2 n u,
    sum_units_eq_sum_halfSystem hp2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  set η_a : ℤ_[p]ˣ := u * teichmullerPadic p a
  set x_a : (ZMod P)ˣ := unitModPow p (n + 1) η_a
  set z_a : ZMod (1 * P) := (((x_a : ZMod P).val : ℕ) : ZMod (1 * P))
  have hx_neg : unitModPow p (n + 1) (u * teichmullerPadic p (-a)) = -x_a := by
    rw [teichmullerPadic_neg_units hp2, mul_neg]
    ext
    rw [coe_unitModPow_apply, Units.val_neg, Units.val_neg, map_neg, coe_unitModPow_apply]
  have hx_lt : (x_a : ZMod P).val < 1 * P := (x_a : ZMod P).val_lt.trans_eq (one_mul P).symm
  have hz_val : z_a.val = (x_a : ZMod P).val := ZMod.val_natCast_of_lt hx_lt
  have hx_pos : 0 < (x_a : ZMod P).val :=
    Nat.pos_of_ne_zero fun h0 ↦ x_a.ne_zero (ZMod.val_eq_zero (x_a : ZMod P) |>.mp h0)
  have hneg_z : ((((-x_a : (ZMod P)ˣ) : ZMod P).val : ℕ) : ZMod (1 * P)) = -z_a := by
    have hneg_v : ((-x_a : (ZMod P)ˣ) : ZMod P).val = P - (x_a : ZMod P).val := by
      rw [Units.val_neg, ZMod.neg_val, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 x_a.ne_zero]
    rw [hneg_v, Nat.cast_sub (x_a : ZMod P).val_lt.le]
    have hP0 : (P : ZMod (1 * P)) = 0 :=
      (ZMod.natCast_eq_zero_iff P (1 * P)).mpr (dvd_of_eq (one_mul P))
    rw [hP0, zero_sub]
  have hchar_neg :
      χ ((2 * ((-x_a : (ZMod P)ˣ) : ZMod P).val : ℕ) : ZMod (1 * p)) =
        -χ ((2 * (x_a : ZMod P).val : ℕ) : ZMod (1 * p)) := by
    have hneg_v : ((-x_a : (ZMod P)ˣ) : ZMod P).val = P - (x_a : ZMod P).val := by
      rw [Units.val_neg, ZMod.neg_val, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 x_a.ne_zero]
    have hP0 : (P : ZMod (1 * p)) = 0 :=
      (ZMod.natCast_eq_zero_iff P (1 * p)).mpr
        ((one_mul p).symm ▸ dvd_pow_self p (Nat.succ_ne_zero n))
    have hcast :
        ((2 * ((-x_a : (ZMod P)ˣ) : ZMod P).val : ℕ) : ZMod (1 * p)) =
          (-1 : ZMod (1 * p)) * ((2 * (x_a : ZMod P).val : ℕ) : ZMod (1 * p)) := by
      rw [hneg_v, Nat.cast_mul, Nat.cast_sub (x_a : ZMod P).val_lt.le, hP0, zero_sub,
        Nat.cast_mul]
      ring
    rw [hcast, map_mul, hχ_odd, neg_one_mul]
  have hchar_pos :
      χ ((2 * (x_a : ZMod P).val : ℕ) : ZMod (1 * p)) =
        χ 2 * χ (((PadicInt.toZMod (u : ℤ_[p]) * (a : ZMod p)).val : ℕ) : ZMod (1 * p)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, map_mul]
    congr 2
    have hmod_p :
        ((x_a : ZMod P).val : ZMod p) = PadicInt.toZMod (u : ℤ_[p]) * (a : ZMod p) := by
      have h1 : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p) (x_a : ZMod P) =
          ((x_a : ZMod P).val : ZMod p) := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [← h1, coe_unitModPow_apply, ZMod.castHom_apply,
        PadicInt.cast_toZModPow_eq_toZMod (Nat.succ_ne_zero n), Units.val_mul, map_mul,
        toZMod_teichmullerPadic]
    have heq_mod : (x_a : ZMod P).val % p = (PadicInt.toZMod (u : ℤ_[p]) * (a : ZMod p)).val := by
      rw [← ZMod.val_natCast, hmod_p]
    have hcongr_1p (m : ℕ) : (m : ZMod (1 * p)) = ((m % p : ℕ) : ZMod (1 * p)) := by
      apply (ZMod.ringEquivCongr (one_mul p)).injective
      rw [map_natCast, map_natCast, ZMod.natCast_mod]
    rw [hcongr_1p (x_a : ZMod P).val, heq_mod]
  have hModd : ¬ 2 ∣ 1 * P := by
    rw [one_mul]
    intro hdvd2
    exact (coprime_two_of_ne_two hp2).pow_right (n + 1)
      |> Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) dvd_rfl hdvd2
  have happr : (x_a : ZMod P).val = (η_a : ℤ_[p]).appr (n + 1) := by
    rw [coe_unitModPow_apply]
    exact val_toZModPow_eq_appr (n + 1) (η_a : ℤ_[p])
  rw [hx_neg, hchar_neg, hneg_z]
  have hdiff :
      χ ((2 * (x_a : ZMod P).val : ℕ) : ZMod (1 * p)) * regBernoulliWeight O h2 (1 * P) 2 z_a +
          -χ ((2 * (x_a : ZMod P).val : ℕ) : ZMod (1 * p)) *
            regBernoulliWeight O h2 (1 * P) 2 (-z_a) =
        χ ((2 * (x_a : ZMod P).val : ℕ) : ZMod (1 * p)) *
          (regBernoulliWeight O h2 (1 * P) 2 z_a - regBernoulliWeight O h2 (1 * P) 2 (-z_a)) := by
    ring
  rw [hdiff, regBernoulliWeight_sub_neg_two h2 hModd (hz_val.symm ▸ hx_pos), hchar_pos,
    hz_val, happr, one_mul P, mul_assoc]

/-- Half-system coefficient formula for `levelCoordinate` of `stickelbergerSeries` at `d = 1`. -/
theorem coeff_levelCoordinate_stickelbergerSeries_conductor_prime
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (1 * p)) O} (hχ_odd : χ (-1) = -1) (u : ℤ_[p]ˣ) (n : ℕ) :
    (TauCeti.Iwasawa.levelCoordinate hp n
        (stickelbergerSeries hp2 hp χ (coprime_two_of_ne_two hp2))).coeff
        (diamondProj hp2 n (unitModPow p (n + 1) ((PadicInt.isUnit_two hp2).unit * u))) =
      χ 2 * ∑ a ∈ halfSystem p,
        χ (((PadicInt.toZMod (u : ℤ_[p]) * (a : ZMod p)).val : ℕ) : ZMod (1 * p)) *
          (1 - 2 *
            ((((2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n + 1)) /
              p ^ (n + 1)) : ℕ) : O)) := by
  rw [levelCoordinate_stickelbergerSeries]
  exact coeff_stickelbergerLevel_conductor_prime hp2 hp hχ_odd u n

/-- Single-flip cross-level difference formula at prime conductor `p`: when `a₀ ∈ halfSystem p`
flips from `0` at `n₀` to `1` at `n₁` while all `a ≠ a₀` keep equal floor bits, the cross-level
coefficient difference equals `-2 * χ 2 * χ (u_mod_p * a₀)`. -/
theorem coeff_sub_conductor_prime_of_single_flip {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (1 * p)) O} (hχ_odd : χ (-1) = -1) {n₀ n₁ : ℕ} {u : ℤ_[p]ˣ}
    {a₀ : (ZMod p)ˣ} (ha₀ : a₀ ∈ halfSystem p)
    (h0 : (2 * ((u * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = 0)
    (h1 : (2 * ((u * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) = 1)
    (hrest : ∀ a ∈ halfSystem p, a ≠ a₀ →
      (2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) =
        (2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1)) :
    (stickelbergerLevel hp2 hp χ (coprime_two_of_ne_two hp2) n₁).coeff
        (diamondProj hp2 n₁ (unitModPow p (n₁ + 1) ((PadicInt.isUnit_two hp2).unit * u))) -
      (stickelbergerLevel hp2 hp χ (coprime_two_of_ne_two hp2) n₀).coeff
        (diamondProj hp2 n₀ (unitModPow p (n₀ + 1) ((PadicInt.isUnit_two hp2).unit * u))) =
      -2 * χ 2 * χ (((PadicInt.toZMod (u : ℤ_[p]) * (a₀ : ZMod p)).val : ℕ) : ZMod (1 * p)) := by
  classical
  rw [coeff_stickelbergerLevel_conductor_prime hp2 hp hχ_odd u n₁,
    coeff_stickelbergerLevel_conductor_prime hp2 hp hχ_odd u n₀, ← mul_sub,
    ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ ha₀, h1, h0]
  have herase :
      ∑ a ∈ (halfSystem p).erase a₀,
        (χ (((PadicInt.toZMod (u : ℤ_[p]) * (a : ZMod p)).val : ℕ) : ZMod (1 * p)) *
          (1 - 2 * ((((2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) /
            p ^ (n₁ + 1)) : ℕ) : O)) -
        χ (((PadicInt.toZMod (u : ℤ_[p]) * (a : ZMod p)).val : ℕ) : ZMod (1 * p)) *
          (1 - 2 * ((((2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) /
            p ^ (n₀ + 1)) : ℕ) : O))) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ha
    rw [hrest a hmem hne, sub_self]
  rw [herase, add_zero, Nat.cast_one, Nat.cast_zero]
  ring

/-- The single-flip cross-level coefficient difference at prime conductor `p` is outside
`maximalIdeal O`. -/
theorem notMem_maximalIdeal_coeff_sub_conductor_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (1 * p)) O} (hχ_odd : χ (-1) = -1) {n₀ n₁ : ℕ} {u : ℤ_[p]ˣ}
    {a₀ : (ZMod p)ˣ} (ha₀ : a₀ ∈ halfSystem p)
    (h0 : (2 * ((u * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = 0)
    (h1 : (2 * ((u * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) = 1)
    (hrest : ∀ a ∈ halfSystem p, a ≠ a₀ →
      (2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) =
        (2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1)) :
    (stickelbergerLevel hp2 hp χ (coprime_two_of_ne_two hp2) n₁).coeff
        (diamondProj hp2 n₁ (unitModPow p (n₁ + 1) ((PadicInt.isUnit_two hp2).unit * u))) -
      (stickelbergerLevel hp2 hp χ (coprime_two_of_ne_two hp2) n₀).coeff
        (diamondProj hp2 n₀ (unitModPow p (n₀ + 1) ((PadicInt.isUnit_two hp2).unit * u))) ∉
      maximalIdeal O := by
  rw [coeff_sub_conductor_prime_of_single_flip hp2 hp hχ_odd ha₀ h0 h1 hrest, notMem_maximalIdeal]
  have h2_unit : IsUnit (-2 : O) := (isUnit_two_of_mem_maximalIdeal hp2 hp).neg
  have hχ2_unit : IsUnit (χ 2) := by
    have hc2 : Nat.Coprime 2 (1 * p) := by
      rw [one_mul]
      exact coprime_two_of_ne_two hp2
    simpa using isUnit_mulChar_of_coprime χ hc2
  have hu_unit : IsUnit (PadicInt.toZMod (u : ℤ_[p]) * (a₀ : ZMod p)) :=
    ((Units.map PadicInt.toZMod.toMonoidHom u).isUnit).mul a₀.isUnit
  have hcop_ua : (PadicInt.toZMod (u : ℤ_[p]) * (a₀ : ZMod p)).val.Coprime (1 * p) := by
    rw [one_mul, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hu_unit
  exact (h2_unit.mul hχ2_unit).mul (isUnit_mulChar_of_coprime χ hcop_ua)

/-- Single-flip `μ = 0` criterion at prime conductor `p`: over a complete DVR `O`, a single
half-system floor flip from `0` to `1` forces `μ(F_2(χ, X)) = 0`. -/
theorem muInvariant_stickelbergerSeries_eq_zero_of_single_flip {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (1 * p)) O} (hχ_odd : χ (-1) = -1) {n₀ n₁ : ℕ} {u : ℤ_[p]ˣ}
    {a₀ : (ZMod p)ˣ} (ha₀ : a₀ ∈ halfSystem p)
    (h0 : (2 * ((u * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = 0)
    (h1 : (2 * ((u * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) = 1)
    (hrest : ∀ a ∈ halfSystem p, a ≠ a₀ →
      (2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) =
        (2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1)) :
    (stickelbergerSeries hp2 hp χ (coprime_two_of_ne_two hp2)).muInvariant = 0 := by
  have hnot := notMem_maximalIdeal_coeff_sub_conductor_prime hp2 hp hχ_odd ha₀ h0 h1 hrest
  by_cases hc1 :
      (stickelbergerLevel hp2 hp χ (coprime_two_of_ne_two hp2) n₁).coeff
        (diamondProj hp2 n₁ (unitModPow p (n₁ + 1) ((PadicInt.isUnit_two hp2).unit * u))) ∉
      maximalIdeal O
  · refine muInvariant_eq_zero_of_coeff_levelCoordinate_notMem_maximalIdeal hp (n := n₁)
      (g := diamondProj hp2 n₁ (unitModPow p (n₁ + 1) ((PadicInt.isUnit_two hp2).unit * u))) ?_
    rwa [levelCoordinate_stickelbergerSeries]
  · rw [not_not] at hc1
    have hc0 :
        (stickelbergerLevel hp2 hp χ (coprime_two_of_ne_two hp2) n₀).coeff
          (diamondProj hp2 n₀ (unitModPow p (n₀ + 1) ((PadicInt.isUnit_two hp2).unit * u))) ∉
        maximalIdeal O :=
      fun hmem0 ↦ hnot ((maximalIdeal O).sub_mem hc1 hmem0)
    refine muInvariant_eq_zero_of_coeff_levelCoordinate_notMem_maximalIdeal hp (n := n₀)
      (g := diamondProj hp2 n₀ (unitModPow p (n₀ + 1) ((PadicInt.isUnit_two hp2).unit * u))) ?_
    rwa [levelCoordinate_stickelbergerSeries]

end ConductorPrimeJump

/-! ### 2. Weighted Character Shift and Composite-Conductor Single-Flip Jump -/

section CompositeConductorJump

/-- The weighted character shift `S_{χ_d}(k) = ∑ j : Fin d, j * χ_d (j - k)` on `ZMod d`. -/
def weightedCharShift {d : ℕ} {O : Type*} [CommRing O] (χ_d : MulChar (ZMod d) O)
    (k : ZMod d) : O :=
  ∑ j : Fin d, (j.val : O) * χ_d ((j.val : ZMod d) - k)

/-- Step identity `S_{χ_d}(k + 1) - S_{χ_d}(k) = -(d : O) * χ_d (-1 - k)` for `χ_d ≠ 1`. -/
theorem weightedCharShift_add_one_sub {d : ℕ} [NeZero d] {O : Type*} [CommRing O] [IsDomain O]
    {χ_d : MulChar (ZMod d) O} (hχd : χ_d ≠ 1) (k : ZMod d) :
    weightedCharShift χ_d (k + 1) - weightedCharShift χ_d k =
      -(d : O) * χ_d (-1 - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have hsum_zero : ∑ x : Fin (m + 1), χ_d ((x.val : ZMod (m + 1)) - k) = 0 := by
    have hbij :
        ∑ x : Fin (m + 1), χ_d ((x.val : ZMod (m + 1)) - k) =
          ∑ y : ZMod (m + 1), χ_d y := by
      refine Finset.sum_nbij'
        (fun x ↦ (x.val : ZMod (m + 1)) - k)
        (fun y ↦ ⟨(y + k).val, (y + k).val_lt⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x _ ↦ ?_)
        (fun y _ ↦ ?_)
        (fun _ _ ↦ rfl)
      · ext
        dsimp only
        rw [sub_add_cancel, ZMod.val_natCast_of_lt x.isLt]
      · dsimp only
        rw [ZMod.natCast_zmod_val, add_sub_cancel_right]
    rw [hbij]
    exact χ_d.sum_eq_zero_of_ne_one hχd
  rw [weightedCharShift, weightedCharShift, Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero,
    zero_mul, zero_add]
  have hshift (i : Fin m) :
      ((i.succ.val : ZMod (m + 1)) - (k + 1)) = (i.castSucc.val : ZMod (m + 1)) - k := by
    rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have hcast_succ (i : Fin m) : ((i.succ.val : ℕ) : O) = (i.castSucc.val : O) + 1 := by
    rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  simp only [hshift, hcast_succ, add_mul, one_mul, Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (n := m)] at hsum_zero ⊢
  rw [Fin.val_last] at hsum_zero ⊢
  have hpart :
      ∑ i : Fin m, χ_d ((i.castSucc.val : ZMod (m + 1)) - k) =
        -χ_d ((m : ZMod (m + 1)) - k) :=
    eq_neg_of_add_eq_zero_left hsum_zero
  have hm_eq : (m : ZMod (m + 1)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have h1 : (m : ZMod (m + 1)) + 1 = ((m + 1 : ℕ) : ZMod (m + 1)) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [h1, ZMod.natCast_self]
  rw [hpart, hm_eq, Nat.cast_succ]
  ring

/-- Specialization at `k = 0`: `S_{χ_d}(1) - S_{χ_d}(0) = -(d : O) * χ_d (-1)` for `χ_d ≠ 1`. -/
theorem weightedCharShift_one_sub_zero {d : ℕ} [NeZero d] {O : Type*} [CommRing O] [IsDomain O]
    {χ_d : MulChar (ZMod d) O} (hχd : χ_d ≠ 1) :
    weightedCharShift χ_d 1 - weightedCharShift χ_d 0 = -(d : O) * χ_d (-1) := by
  simpa using weightedCharShift_add_one_sub hχd 0

/-- Half-system doubling formula for the diamond-fiber coefficients of `unregStickelbergerLevel`
when `χ` is odd (`χ (-1) = -1`) and `χ_d ≠ 1`. -/
theorem coeff_unregStickelbergerLevel_eq_sum_halfSystem
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1) (hχd : charModD hd_cop χ ≠ 1)
    (v : ℤ_[p]ˣ) (n : ℕ) :
    (unregStickelbergerLevel hp2 hd_cop hp χ n).coeff
        (diamondProj hp2 n (unitModPow p (n + 1) v)) =
      2 * ∑ a ∈ halfSystem p,
        unregFiberWeight hd_cop hp χ n
          (((v * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n + 1)) := by
  classical
  have hp_prime : p.Prime := Fact.out
  set P := p ^ (n + 1)
  have : Fact (1 < P) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) hp_prime.one_lt⟩
  have : NeZero P := ⟨pow_ne_zero (n + 1) hp_prime.ne_zero⟩
  set g₀ := diamondProj hp2 n (unitModPow p (n + 1) v)
  rw [unregStickelbergerLevel_def, coeff_finset_sum']
  have hsingle (u : (ZMod P)ˣ) :
      (MonoidAlgebra.single (diamondProj hp2 n u)
          (unregFiberWeight hd_cop hp χ n (u : ZMod P).val)).coeff g₀ =
        if diamondProj hp2 n u = g₀ then
          unregFiberWeight hd_cop hp χ n (u : ZMod P).val
        else 0 := by
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [hsingle, ← Finset.sum_filter]
  rw [sum_diamond_fiber_units hp2 n v, sum_units_eq_sum_halfSystem hp2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  set η_a : ℤ_[p]ˣ := v * teichmullerPadic p a
  set u_a : (ZMod P)ˣ := unitModPow p (n + 1) η_a
  have hu_neg : unitModPow p (n + 1) (v * teichmullerPadic p (-a)) = -u_a := by
    rw [teichmullerPadic_neg_units hp2, mul_neg]
    ext
    rw [coe_unitModPow_apply, Units.val_neg, Units.val_neg, map_neg, coe_unitModPow_apply]
  have hs_neg : ((-u_a : (ZMod P)ˣ) : ZMod P).val = P - (u_a : ZMod P).val := by
    rw [Units.val_neg, ZMod.neg_val, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 u_a.ne_zero]
  have hw_eq :
      unregFiberWeight hd_cop hp χ n ((-u_a : (ZMod P)ˣ) : ZMod P).val =
        unregFiberWeight hd_cop hp χ n (u_a : ZMod P).val := by
    apply (isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop hp).mul_left_cancel
    rw [mul_d_unregFiberWeight, mul_d_unregFiberWeight, hs_neg]
    have hrev :
        ∑ j : Fin d,
            (j.val : O) *
              χ ((P - (u_a : ZMod P).val + j.val * P : ℕ) : ZMod (d * p)) =
          ∑ j : Fin d,
            (-(((d - 1 - j.val) : ℕ) : O)) *
              χ (((u_a : ZMod P).val + j.val * P : ℕ) : ZMod (d * p)) := by
      refine Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun j ↦ ?_
      set k := d - 1 - j.val
      have hrev_val : (Fin.rev j).val = k := by
        rw [Fin.val_rev]
        omega
      have hk_sub : d - 1 - k = j.val := by omega
      rw [hrev_val, hk_sub]
      have hlt : (u_a : ZMod P).val ≤ P := (u_a : ZMod P).val_lt.le
      have hsum_d :
          (P - (u_a : ZMod P).val + j.val * P) + ((u_a : ZMod P).val + k * P) =
            d * P := by
        have hd1 : 1 + j.val + k = d := by omega
        calc
          (P - (u_a : ZMod P).val + j.val * P) + ((u_a : ZMod P).val + k * P) =
              (P - (u_a : ZMod P).val + (u_a : ZMod P).val) +
                (j.val + k) * P := by ring
          _ = (1 + j.val + k) * P := by
            rw [Nat.sub_add_cancel hlt]
            ring
          _ = d * P := by rw [hd1]
      have hzero :
          ((P - (u_a : ZMod P).val + j.val * P : ℕ) : ZMod (d * p)) +
            (((u_a : ZMod P).val + k * P : ℕ) : ZMod (d * p)) = 0 := by
        have hdvd_dp : d * p ∣ d * P :=
          Nat.mul_dvd_mul_left d (dvd_pow_self p (Nat.succ_ne_zero n))
        rw [← Nat.cast_add, hsum_d]
        exact (ZMod.natCast_eq_zero_iff (d * P) (d * p)).mpr hdvd_dp
      have hcast_neg :
          ((P - (u_a : ZMod P).val + j.val * P : ℕ) : ZMod (d * p)) =
            (-1 : ZMod (d * p)) * (((u_a : ZMod P).val + k * P : ℕ) : ZMod (d * p)) := by
        rw [eq_neg_of_add_eq_zero_left hzero, neg_one_mul]
      rw [hcast_neg, map_mul, hχ_odd]
      ring
    rw [hrev]
    have hsum_zero :
        ∑ j : Fin d, χ (((u_a : ZMod P).val + j.val * P : ℕ) : ZMod (d * p)) = 0 := by
      have h1 (j : Fin d) :
          χ (((u_a : ZMod P).val + j.val * P : ℕ) : ZMod (d * p)) =
            charModP hd_cop χ ((u_a : ZMod P).val : ZMod p) *
              charModD hd_cop χ (((u_a : ZMod P).val + j.val * P : ℕ) : ZMod d) := by
        rw [mulChar_natCast_eq_charModD_mul_charModP hd_cop χ, mul_comm]
        congr 2
        change (((u_a : ZMod P).val + j.val * p ^ (n + 1) : ℕ) : ZMod p) = _
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self,
          zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero]
      simp only [h1, ← Finset.mul_sum]
      change charModP hd_cop χ _ *
          ∑ j : Fin d, charModD hd_cop χ (((u_a : ZMod P).val + j.val * p ^ (n + 1) : ℕ) : ZMod d) =
        0
      rw [sum_charModD_lifts_eq_zero hd_cop hχd, mul_zero]
    have hdiff_sum :
        ∑ j : Fin d,
            ((-(((d - 1 - j.val) : ℕ) : O)) *
                χ (((u_a : ZMod P).val + j.val * P : ℕ) : ZMod (d * p)) -
              (j.val : O) * χ (((u_a : ZMod P).val + j.val * P : ℕ) : ZMod (d * p))) =
          (-((d - 1 : ℕ) : O)) *
            ∑ j : Fin d, χ (((u_a : ZMod P).val + j.val * P : ℕ) : ZMod (d * p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_le : j.val ≤ d - 1 := Nat.le_pred_of_lt j.isLt
      have hnat : ((d - 1 - j.val : ℕ) : O) + (j.val : O) = ((d - 1 : ℕ) : O) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hj_le]
      linear_combination -χ (((u_a : ZMod P).val + j.val * P : ℕ) : ZMod (d * p)) * hnat
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, hdiff_sum, hsum_zero, mul_zero]
  have happr : (u_a : ZMod P).val = (η_a : ℤ_[p]).appr (n + 1) := by
    rw [coe_unitModPow_apply]
    exact val_toZModPow_eq_appr (n + 1) (η_a : ℤ_[p])
  rw [hu_neg, hw_eq, happr, two_mul]

/-- Exact modular floor identity in `ZMod d`: for `v = u_d * η'`, `(v * ω_p(a)).appr (n + 1)`
modulo `d` equals `-⌊d * (η' * ω_p(a)).appr (n + 1) / p ^ (n + 1)⌋ * p ^ (n + 1)`. -/
theorem appr_mul_natCast_mod_eq_neg_div_mul_pow
    {p d : ℕ} [Fact p.Prime] (hd_cop : Nat.Coprime d p) (η' : ℤ_[p]ˣ) (a : (ZMod p)ˣ)
    (n : ℕ) :
    ((((isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop
        (prime_mem_maximalIdeal_padicInt p)).unit * η' *
          teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n + 1) : ZMod d) =
      -((((d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n + 1)) /
          p ^ (n + 1)) : ℕ) : ZMod d) * (p : ZMod d) ^ (n + 1) := by
  have hp_prime : p.Prime := Fact.out
  set P := p ^ (n + 1)
  have : NeZero P := ⟨pow_ne_zero (n + 1) hp_prime.ne_zero⟩
  set ud := (isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop
    (prime_mem_maximalIdeal_padicInt p)).unit
  set r := ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n + 1)
  set s := ((ud * η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n + 1)
  have hs_mod : s = (d * r) % P := by
    have h1 :
        PadicInt.toZModPow (n + 1) ((ud * η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]) =
          ((d * r : ℕ) : ZMod P) := by
      have hmul : ((ud * η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]) =
          (d : ℤ_[p]) * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]) := by
        rw [mul_assoc, Units.val_mul]
        rfl
      rw [hmul, map_mul, map_natCast, toZModPow_eq_natCast_appr, Nat.cast_mul]
    exact (val_toZModPow_eq_appr (n + 1)
      ((ud * η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p])).symm.trans
      ((congrArg ZMod.val h1).trans (ZMod.val_natCast P (d * r)))
  have heucl := Nat.div_add_mod (d * r) P
  rw [← hs_mod] at heucl
  have hcast := congrArg (Nat.cast (R := ZMod d)) heucl
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, Nat.cast_pow] at hcast
  linear_combination hcast

/-- Unit-normalized coefficient formula for `unregStickelbergerLevel` in terms of
`weightedCharShift` at composite conductor `d * p`. -/
theorem unit_inv_mul_coeff_unregStickelbergerLevel
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1) (hχd : charModD hd_cop χ ≠ 1)
    (η' : ℤ_[p]ˣ) (n : ℕ) :
    let ud := (isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop
      (prime_mem_maximalIdeal_padicInt p)).unit
    charModD hd_cop χ ((((ZMod.unitOfCoprime p hd_cop.symm)⁻¹ : (ZMod d)ˣ) : ZMod d) ^ (n + 1)) *
        (unregStickelbergerLevel hp2 hd_cop hp χ n).coeff
          (diamondProj hp2 n (unitModPow p (n + 1) (ud * η'))) =
      2 * (↑(isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop hp).unit⁻¹ : O) *
        ∑ a ∈ halfSystem p,
          charModP hd_cop χ (PadicInt.toZMod ((ud * η' : ℤ_[p]ˣ) : ℤ_[p]) * (a : ZMod p)) *
            weightedCharShift (charModD hd_cop χ)
              ((((d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n + 1)) /
                p ^ (n + 1)) : ℕ) : ZMod d) := by
  intro ud
  rw [coeff_unregStickelbergerLevel_eq_sum_halfSystem hp2 hd_cop hp hχ_odd hχd (ud * η') n]
  set up_inv : ZMod d := (((ZMod.unitOfCoprime p hd_cop.symm)⁻¹ : (ZMod d)ˣ) : ZMod d)
  have hup_cancel : up_inv * (p : ZMod d) = 1 := by
    have hp_coe : (p : ZMod d) = (ZMod.unitOfCoprime p hd_cop.symm : ZMod d) :=
      (ZMod.coe_unitOfCoprime p hd_cop.symm).symm
    rw [hp_coe, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  set d_inv : O := ↑(isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop hp).unit⁻¹
  rw [mul_left_comm _ (2 : O), mul_assoc (2 : O)]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [unregFiberWeight_def, mul_left_comm _ d_inv]
  congr 1
  rw [weightedCharShift, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set s := ((ud * η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n + 1)
  set q := (d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n + 1)) / p ^ (n + 1)
  have hmod_p :
      ((s + j.val * p ^ (n + 1) : ℕ) : ZMod p) =
        PadicInt.toZMod ((ud * η' : ℤ_[p]ˣ) : ℤ_[p]) * (a : ZMod p) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self,
      zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero]
    have h1 :
        ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p)
          (PadicInt.toZModPow (n + 1) ((ud * η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p])) =
        (s : ZMod p) := by
      rw [toZModPow_eq_natCast_appr, map_natCast]
    rw [← h1, ZMod.castHom_apply, PadicInt.cast_toZModPow_eq_toZMod (Nat.succ_ne_zero n),
      Units.val_mul, map_mul, toZMod_teichmullerPadic]
  have hmod_d :
      ((s + j.val * p ^ (n + 1) : ℕ) : ZMod d) =
        ((j.val : ZMod d) - (q : ZMod d)) * (p : ZMod d) ^ (n + 1) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      appr_mul_natCast_mod_eq_neg_div_mul_pow hd_cop η' a n]
    ring
  rw [mulChar_natCast_eq_charModD_mul_charModP hd_cop χ, hmod_p, hmod_d, map_mul]
  have hcancel_p :
      charModD hd_cop χ (up_inv ^ (n + 1)) * charModD hd_cop χ ((p : ZMod d) ^ (n + 1)) = 1 := by
    rw [← map_mul, ← mul_pow, hup_cancel, one_pow, MulChar.map_one]
  calc
    charModD hd_cop χ (up_inv ^ (n + 1)) *
        ((j.val : O) *
          (charModD hd_cop χ ((j.val : ZMod d) - (q : ZMod d)) *
            charModD hd_cop χ ((p : ZMod d) ^ (n + 1)) *
            charModP hd_cop χ (PadicInt.toZMod ((ud * η' : ℤ_[p]ˣ) : ℤ_[p]) * (a : ZMod p)))) =
      charModP hd_cop χ (PadicInt.toZMod ((ud * η' : ℤ_[p]ˣ) : ℤ_[p]) * (a : ZMod p)) *
        ((j.val : O) * charModD hd_cop χ ((j.val : ZMod d) - (q : ZMod d))) *
        (charModD hd_cop χ (up_inv ^ (n + 1)) *
          charModD hd_cop χ ((p : ZMod d) ^ (n + 1))) := by ring
    _ = charModP hd_cop χ (PadicInt.toZMod ((ud * η' : ℤ_[p]ˣ) : ℤ_[p]) * (a : ZMod p)) *
          ((j.val : O) * charModD hd_cop χ ((j.val : ZMod d) - (q : ZMod d))) := by
        rw [hcancel_p, mul_one]

/-- Exact single-flip cross-level difference formula for `unregStickelbergerLevel`: when a single
branch `a₀ ∈ halfSystem p` flips its `d`-scaled floor bit from `0` at `n₀` to `1` at `n₁`, the
unit-normalized cross-level difference equals `-2 * χ_d (-1) * χ_p (v_mod_p * a₀)`. -/
theorem cross_level_diff_unregStickelbergerSeries
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1) (hχd : charModD hd_cop χ ≠ 1)
    {n₀ n₁ : ℕ} {η' : ℤ_[p]ˣ} {a₀ : (ZMod p)ˣ} (ha₀ : a₀ ∈ halfSystem p)
    (h0 : (d * ((η' * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = 0)
    (h1 : (d * ((η' * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) = 1)
    (hrest : ∀ a ∈ halfSystem p, a ≠ a₀ →
      (d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) =
        (d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1)) :
    let ud := (isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop
      (prime_mem_maximalIdeal_padicInt p)).unit
    charModD hd_cop χ ((((ZMod.unitOfCoprime p hd_cop.symm)⁻¹ : (ZMod d)ˣ) : ZMod d) ^ (n₁ + 1)) *
        (unregStickelbergerLevel hp2 hd_cop hp χ n₁).coeff
          (diamondProj hp2 n₁ (unitModPow p (n₁ + 1) (ud * η'))) -
      charModD hd_cop χ ((((ZMod.unitOfCoprime p hd_cop.symm)⁻¹ : (ZMod d)ˣ) : ZMod d) ^ (n₀ + 1)) *
        (unregStickelbergerLevel hp2 hd_cop hp χ n₀).coeff
          (diamondProj hp2 n₀ (unitModPow p (n₀ + 1) (ud * η'))) =
      -2 * charModD hd_cop χ (-1) *
        charModP hd_cop χ (PadicInt.toZMod ((ud * η' : ℤ_[p]ˣ) : ℤ_[p]) * (a₀ : ZMod p)) := by
  classical
  intro ud
  rw [unit_inv_mul_coeff_unregStickelbergerLevel hp2 hd_cop hp hχ_odd hχd η' n₁,
    unit_inv_mul_coeff_unregStickelbergerLevel hp2 hd_cop hp hχ_odd hχd η' n₀, ← mul_sub,
    ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ ha₀, h1, h0]
  have herase :
      ∑ a ∈ (halfSystem p).erase a₀,
        (charModP hd_cop χ (PadicInt.toZMod ((ud * η' : ℤ_[p]ˣ) : ℤ_[p]) * (a : ZMod p)) *
          weightedCharShift (charModD hd_cop χ)
            ((((d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) /
              p ^ (n₁ + 1)) : ℕ) : ZMod d) -
        charModP hd_cop χ (PadicInt.toZMod ((ud * η' : ℤ_[p]ˣ) : ℤ_[p]) * (a : ZMod p)) *
          weightedCharShift (charModD hd_cop χ)
            ((((d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) /
              p ^ (n₀ + 1)) : ℕ) : ZMod d)) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ha
    rw [hrest a hmem hne, sub_self]
  rw [herase, add_zero, Nat.cast_one, Nat.cast_zero, ← mul_sub,
    weightedCharShift_one_sub_zero hχd]
  set hd_unit := isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop hp
  have hd_cancel : (↑hd_unit.unit⁻¹ : O) * (d : O) = 1 := IsUnit.val_inv_mul hd_unit
  linear_combination
    -2 * charModD hd_cop χ (-1) *
      charModP hd_cop χ (PadicInt.toZMod ((ud * η' : ℤ_[p]ˣ) : ℤ_[p]) * (a₀ : ZMod p)) * hd_cancel

/-- Under a single half-system floor flip at composite conductor `d * p`, the unit-normalized
cross-level difference lies outside `maximalIdeal O`. -/
theorem notMem_maximalIdeal_cross_level_diff_unreg
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1) (hχd : charModD hd_cop χ ≠ 1)
    {n₀ n₁ : ℕ} {η' : ℤ_[p]ˣ} {a₀ : (ZMod p)ˣ} (ha₀ : a₀ ∈ halfSystem p)
    (h0 : (d * ((η' * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = 0)
    (h1 : (d * ((η' * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) = 1)
    (hrest : ∀ a ∈ halfSystem p, a ≠ a₀ →
      (d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) =
        (d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1)) :
    let ud := (isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop
      (prime_mem_maximalIdeal_padicInt p)).unit
    charModD hd_cop χ ((((ZMod.unitOfCoprime p hd_cop.symm)⁻¹ : (ZMod d)ˣ) : ZMod d) ^ (n₁ + 1)) *
        (unregStickelbergerLevel hp2 hd_cop hp χ n₁).coeff
          (diamondProj hp2 n₁ (unitModPow p (n₁ + 1) (ud * η'))) -
      charModD hd_cop χ ((((ZMod.unitOfCoprime p hd_cop.symm)⁻¹ : (ZMod d)ˣ) : ZMod d) ^ (n₀ + 1)) *
        (unregStickelbergerLevel hp2 hd_cop hp χ n₀).coeff
          (diamondProj hp2 n₀ (unitModPow p (n₀ + 1) (ud * η'))) ∉
      maximalIdeal O := by
  intro ud
  rw [cross_level_diff_unregStickelbergerSeries hp2 hd_cop hp hχ_odd hχd ha₀ h0 h1 hrest,
    notMem_maximalIdeal]
  have h2_unit : IsUnit (-2 : O) := (isUnit_two_of_mem_maximalIdeal hp2 hp).neg
  have hχd_neg : IsUnit (charModD hd_cop χ (-1)) := by
    have heq : (-1 : ZMod d) = ((-1 : (ZMod d)ˣ) : ZMod d) := by simp
    rw [heq, ← MulChar.coe_toUnitHom]
    exact ((charModD hd_cop χ).toUnitHom (-1)).isUnit
  set va : (ZMod p)ˣ := Units.map PadicInt.toZMod.toMonoidHom (ud * η') * a₀
  have hχp_va :
      IsUnit (charModP hd_cop χ
        (PadicInt.toZMod ((ud * η' : ℤ_[p]ˣ) : ℤ_[p]) * (a₀ : ZMod p))) := by
    have heq : PadicInt.toZMod ((ud * η' : ℤ_[p]ˣ) : ℤ_[p]) * (a₀ : ZMod p) = (va : ZMod p) := rfl
    rw [heq, ← MulChar.coe_toUnitHom]
    exact ((charModP hd_cop χ).toUnitHom va).isUnit
  exact (h2_unit.mul hχd_neg).mul hχp_va

/-- Single-flip `μ = 0` criterion for `unregStickelbergerSeries` at composite conductor `d * p`. -/
theorem muInvariant_unregStickelbergerSeries_eq_zero_of_single_flip
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1) (hχd : charModD hd_cop χ ≠ 1)
    {n₀ n₁ : ℕ} {η' : ℤ_[p]ˣ} {a₀ : (ZMod p)ˣ} (ha₀ : a₀ ∈ halfSystem p)
    (h0 : (d * ((η' * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = 0)
    (h1 : (d * ((η' * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) = 1)
    (hrest : ∀ a ∈ halfSystem p, a ≠ a₀ →
      (d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) =
        (d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1)) :
    (unregStickelbergerSeries hp2 hd_cop hp hχd).muInvariant = 0 := by
  set ud := (isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop
    (prime_mem_maximalIdeal_padicInt p)).unit
  have hnot := notMem_maximalIdeal_cross_level_diff_unreg hp2 hd_cop hp hχ_odd hχd ha₀ h0 h1 hrest
  by_cases hc1 :
      (unregStickelbergerLevel hp2 hd_cop hp χ n₁).coeff
        (diamondProj hp2 n₁ (unitModPow p (n₁ + 1) (ud * η'))) ∉ maximalIdeal O
  · refine muInvariant_eq_zero_of_coeff_levelCoordinate_notMem_maximalIdeal hp (n := n₁)
      (g := diamondProj hp2 n₁ (unitModPow p (n₁ + 1) (ud * η'))) ?_
    rwa [levelCoordinate_unregStickelbergerSeries]
  · rw [not_not] at hc1
    have hc0 :
        (unregStickelbergerLevel hp2 hd_cop hp χ n₀).coeff
          (diamondProj hp2 n₀ (unitModPow p (n₀ + 1) (ud * η'))) ∉ maximalIdeal O := by
      intro hmem0
      exact hnot ((maximalIdeal O).sub_mem ((maximalIdeal O).mul_mem_left _ hc1)
        ((maximalIdeal O).mul_mem_left _ hmem0))
    refine muInvariant_eq_zero_of_coeff_levelCoordinate_notMem_maximalIdeal hp (n := n₀)
      (g := diamondProj hp2 n₀ (unitModPow p (n₀ + 1) (ud * η'))) ?_
    rwa [levelCoordinate_unregStickelbergerSeries]

/-- Single-flip `μ = 0` criterion for `stickelbergerSeries` at composite conductor `d * p`
for every regularizing parameter `c` with `gcd(c, d * p) = 1` and `μ(R_c(χ, X)) = 0`. -/
theorem muInvariant_stickelbergerSeries_eq_zero_of_composite_single_flip
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1) (hχd : charModD hd_cop χ ≠ 1)
    {c : ℕ} (hc_dp : Nat.Coprime c (d * p))
    (hμR : (regularizerSeries hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2).muInvariant = 0)
    {n₀ n₁ : ℕ} {η' : ℤ_[p]ˣ} {a₀ : (ZMod p)ˣ} (ha₀ : a₀ ∈ halfSystem p)
    (h0 : (d * ((η' * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = 0)
    (h1 : (d * ((η' * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) = 1)
    (hrest : ∀ a ∈ halfSystem p, a ≠ a₀ →
      (d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) =
        (d * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1)) :
    (stickelbergerSeries hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2).muInvariant = 0 := by
  rw [muInvariant_stickelbergerSeries_eq_unreg hp2 hd_cop hp hχd hc_dp hμR]
  exact muInvariant_unregStickelbergerSeries_eq_zero_of_single_flip
    hp2 hd_cop hp hχ_odd hχd ha₀ h0 h1 hrest

end CompositeConductorJump

/-! ### 3. Concrete Non-Vacuity Witnesses and Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- Concrete single-flip witness at prime conductor `p = 5`: over `ℤ_[5]`, the half-system
`H_5 = {1, 2}` has cardinality `2`, and at `u = 16 ∈ ℤ_[5]ˣ`, `n₀ = 0`, `n₁ = 1`, `a₀ = 1`
switches its floor bit from `0` to `1` while `a = 2` keeps floor bit `0 = 0`, yielding
`μ(F_2(ω_5, X)) = 0`. -/
theorem conductor_five_single_flip_witness :
    ∃ (hp5 : Fact (Nat.Prime 5)) (u : @Units (@PadicInt 5 hp5) _) (a₀ : (ZMod 5)ˣ),
      a₀ ∈ @halfSystem 5 hp5 ∧
      (2 * ((u * @teichmullerPadic 5 hp5 a₀ : @Units (@PadicInt 5 hp5) _) :
        @PadicInt 5 hp5).appr 1) / 5 ^ 1 = 0 ∧
      (2 * ((u * @teichmullerPadic 5 hp5 a₀ : @Units (@PadicInt 5 hp5) _) :
        @PadicInt 5 hp5).appr 2) / 5 ^ 2 = 1 ∧
      (∀ a ∈ @halfSystem 5 hp5, a ≠ a₀ →
        (2 * ((u * @teichmullerPadic 5 hp5 a : @Units (@PadicInt 5 hp5) _) :
          @PadicInt 5 hp5).appr 1) / 5 ^ 1 =
        (2 * ((u * @teichmullerPadic 5 hp5 a : @Units (@PadicInt 5 hp5) _) :
          @PadicInt 5 hp5).appr 2) / 5 ^ 2) ∧
      (@stickelbergerSeries 5 1 hp5 inferInstance (by decide) (@PadicInt 5 hp5) _ _ _ _
        (@prime_mem_maximalIdeal_padicInt 5 hp5) (@teichmullerMulChar 5 hp5) 2
          (@coprime_two_of_ne_two 5 hp5 (by decide))).muInvariant = 0 := by
  have hH5 : ∀ a : (ZMod 5)ˣ, 2 * (a : ZMod 5).val < 5 → a ≠ 1 →
      a = ZMod.unitOfCoprime 2 (by decide) := by decide
  have ht7 : ∀ x : (ZMod (5 ^ 2))ˣ, x ^ 4 = 1 → ZMod.cast (x : ZMod (5 ^ 2)) = (2 : ZMod 5) →
      (x : ZMod (5 ^ 2)) = 7 := by decide
  have hmul16_7 : ((16 : ZMod (5 ^ 2)) * 7).val = 12 := by decide
  have hmul16_2 : ((16 : ZMod (5 ^ 1)) * 2).val = 2 := by decide
  have h1_lt5 : 2 * ((1 : (ZMod 5)ˣ) : ZMod 5).val < 5 := by decide
  have h16_mod5 : (16 : ZMod (5 ^ 1)).val = 1 := by decide
  have h16_lt25 : 16 < 5 ^ 2 := by decide
  have hdiv0 : (2 * 1) / 5 ^ 1 = 0 := by decide
  have hdiv1 : (2 * 16) / 5 ^ 2 = 1 := by decide
  have hdiv_rest : (2 * 2) / 5 ^ 1 = (2 * 12) / 5 ^ 2 := by decide
  have hcop16 : Nat.Coprime 16 5 := by decide
  have hcop2 : Nat.Coprime 2 5 := by decide
  have h5_ne2 : (5 : ℕ) ≠ 2 := by decide
  have h2_ne0 : (2 : ℕ) ≠ 0 := by decide
  have hcast_pow1 : ∀ y : ZMod (5 ^ 1), ZMod.cast y = (2 : ZMod 5) → y = 2 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hu16 : IsUnit (16 : ℤ_[5]) :=
    isUnit_natCast_of_coprime_of_mem_maximalIdeal hcop16 (prime_mem_maximalIdeal_padicInt 5)
  set u : ℤ_[5]ˣ := hu16.unit
  have hu_val : (u : ℤ_[5]) = 16 := rfl
  have h1_mem : (1 : (ZMod 5)ˣ) ∈ halfSystem 5 := by
    rw [mem_halfSystem_iff]
    exact h1_lt5
  have happr1_0 : ((u * teichmullerPadic 5 1 : ℤ_[5]ˣ) : ℤ_[5]).appr 1 = 1 := by
    rw [map_one, mul_one, ← val_toZModPow_eq_appr 1, hu_val, map_ofNat]
    exact h16_mod5
  have happr1_1 : ((u * teichmullerPadic 5 1 : ℤ_[5]ˣ) : ℤ_[5]).appr 2 = 16 := by
    rw [map_one, mul_one, hu_val]
    exact appr_natCast_of_lt h16_lt25
  have h0 : (2 * ((u * teichmullerPadic 5 1 : ℤ_[5]ˣ) : ℤ_[5]).appr 1) / 5 ^ 1 = 0 := by
    rw [happr1_0]
    exact hdiv0
  have h1 : (2 * ((u * teichmullerPadic 5 1 : ℤ_[5]ˣ) : ℤ_[5]).appr 2) / 5 ^ 2 = 1 := by
    rw [happr1_1]
    exact hdiv1
  have hrest : ∀ a ∈ halfSystem 5, a ≠ 1 →
      (2 * ((u * teichmullerPadic 5 a : ℤ_[5]ˣ) : ℤ_[5]).appr 1) / 5 ^ 1 =
        (2 * ((u * teichmullerPadic 5 a : ℤ_[5]ˣ) : ℤ_[5]).appr 2) / 5 ^ 2 := by
    intro a ha hne
    rw [mem_halfSystem_iff] at ha
    set a₂ : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 hcop2
    have ha_eq : a = a₂ := hH5 a ha hne
    subst ha_eq
    have ht_mod5 : PadicInt.toZModPow 1 (teichmullerPadic 5 a₂ : ℤ_[5]) = 2 := by
      apply hcast_pow1
      rw [PadicInt.cast_toZModPow_eq_toZMod one_ne_zero, toZMod_teichmullerPadic,
        ZMod.coe_unitOfCoprime]
      rfl
    have ht_mod25 : PadicInt.toZModPow 2 (teichmullerPadic 5 a₂ : ℤ_[5]) = 7 := by
      set x₂₅ : (ZMod (5 ^ 2))ˣ := unitModPow 5 2 (teichmullerPadic 5 a₂)
      have hx_pow : x₂₅ ^ 4 = 1 := by
        rw [← map_pow, teichmullerPadic_pow_sub_one a₂, map_one]
      have hx_cast : ZMod.cast (x₂₅ : ZMod (5 ^ 2)) = (2 : ZMod 5) := by
        rw [coe_unitModPow_apply, PadicInt.cast_toZModPow_eq_toZMod h2_ne0,
          toZMod_teichmullerPadic, ZMod.coe_unitOfCoprime]
        rfl
      rw [← coe_unitModPow_apply]
      exact ht7 x₂₅ hx_pow hx_cast
    have happr2_1 : ((u * teichmullerPadic 5 a₂ : ℤ_[5]ˣ) : ℤ_[5]).appr 1 = 2 := by
      rw [← val_toZModPow_eq_appr 1, Units.val_mul, map_mul, hu_val, map_ofNat, ht_mod5]
      exact hmul16_2
    have happr2_2 : ((u * teichmullerPadic 5 a₂ : ℤ_[5]ˣ) : ℤ_[5]).appr 2 = 12 := by
      rw [← val_toZModPow_eq_appr 2, Units.val_mul, map_mul, hu_val, map_ofNat, ht_mod25]
      exact hmul16_7
    rw [happr2_1, happr2_2]
    exact hdiv_rest
  have hμ :
      (stickelbergerSeries h5_ne2 (prime_mem_maximalIdeal_padicInt 5)
        (teichmullerMulChar 5) (coprime_two_of_ne_two h5_ne2)).muInvariant = 0 :=
    muInvariant_stickelbergerSeries_eq_zero_of_single_flip h5_ne2
      (prime_mem_maximalIdeal_padicInt 5) (teichmullerMulChar_neg_one h5_ne2) h1_mem h0 h1
      hrest
  exact ⟨hp5, u, 1, h1_mem, h0, h1, hrest, hμ⟩

/-- The unique nontrivial odd Dirichlet character `χ_4 : MulChar (ZMod 4) O` sending `1 ↦ 1`
and `3 ↦ -1`. -/
noncomputable def modFourOddChar {O : Type*} [CommRing O] : MulChar (ZMod 4) O :=
  MulChar.ofUnitHom
    { toFun u := if u = 1 then 1 else -1
      map_one' := ite_eq_left rfl
      map_mul' u v := by
        have hunits : ∀ x : (ZMod 4)ˣ, x = 1 ∨ x = -1 := by decide
        have hne : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
        have hneg_mul : (-1 : (ZMod 4)ˣ) * (-1) = 1 := by decide
        have hneg_O : (-1 : Oˣ) * (-1) = 1 := Units.ext (by simp)
        rcases hunits u with rfl | rfl
        · rw [one_mul, ite_eq_left rfl, one_mul]
        · rcases hunits v with rfl | rfl
          · rw [mul_one, ite_eq_right hne, ite_eq_left rfl, mul_one]
          · rw [hneg_mul, ite_eq_left rfl, ite_eq_right hne, hneg_O] }

/-- `modFourOddChar` is odd (`χ_4 (-1) = -1`). -/
@[scoped simp]
theorem modFourOddChar_neg_one {O : Type*} [CommRing O] :
    (modFourOddChar : MulChar (ZMod 4) O) (-1) = -1 := by
  have heq : (-1 : ZMod 4) = ((-1 : (ZMod 4)ˣ) : ZMod 4) := by simp
  have hne : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
  rw [heq, modFourOddChar, MulChar.ofUnitHom_coe]
  change (↑(if (-1 : (ZMod 4)ˣ) = 1 then (1 : Oˣ) else -1) : O) = -1
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Units.val_neg, Units.val_one]

/-- Over a nontrivial ring `O` in which `2 ≠ 0` (such as any domain with `(p : O) ∈ maximalIdeal O`
for odd `p`), `modFourOddChar` is nontrivial (`χ_4 ≠ 1`). -/
theorem modFourOddChar_ne_one {O : Type*} [CommRing O] (h2 : (2 : O) ≠ 0) :
    (modFourOddChar : MulChar (ZMod 4) O) ≠ 1 := by
  intro h1
  have hneg := congrArg (fun χ : MulChar (ZMod 4) O ↦ χ (-1)) h1
  rw [modFourOddChar_neg_one, MulChar.one_apply isUnit_one.neg] at hneg
  apply h2
  linear_combination -hneg

/-- The odd character `χ_{12} : MulChar (ZMod (4 * 3)) O` with Chinese remainder components
`(modFourOddChar, 1)`. -/
noncomputable def modTwelveOddChar {O : Type*} [CommRing O] : MulChar (ZMod (4 * 3)) O :=
  MulChar.ofUnitHom <|
    modFourOddChar.toUnitHom.comp <|
      (MonoidHom.fst (ZMod 4)ˣ (ZMod 3)ˣ).comp <|
        MulEquiv.prodUnits.toMonoidHom.comp <|
          Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).toMonoidHom

/-- The `ZMod 4`-component of `modTwelveOddChar` is `modFourOddChar`. -/
@[scoped simp]
theorem charModD_modTwelveOddChar {O : Type*} [CommRing O] :
    charModD (by decide : Nat.Coprime 4 3) (modTwelveOddChar : MulChar (ZMod (4 * 3)) O) =
      modFourOddChar := by
  refine MulChar.ext fun u ↦ ?_
  rw [charModD_unit_apply, modTwelveOddChar]
  set w : (ZMod (4 * 3))ˣ :=
    Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).symm.toMonoidHom
      (MulEquiv.prodUnits.symm (u, 1))
  have hw' :
      (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).symm ((u : ZMod 4), 1) =
        (w : ZMod (4 * 3)) := rfl
  rw [hw', MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.comp_apply]
  have hw_fst :
      (MulEquiv.prodUnits
        (Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).toMonoidHom
          w)).1 = u := by
    ext
    change ((ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)) (w : ZMod (4 * 3))).1 = u
    rw [← hw', RingEquiv.apply_symm_apply]
  change (((modFourOddChar : MulChar (ZMod 4) O).toUnitHom
    (MulEquiv.prodUnits
      (Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).toMonoidHom w)).1) : O) =
    modFourOddChar (u : ZMod 4)
  rw [hw_fst, MulChar.coe_toUnitHom]

/-- The `ZMod 3`-component of `modTwelveOddChar` is `1`. -/
@[scoped simp]
theorem charModP_modTwelveOddChar {O : Type*} [CommRing O] :
    charModP (by decide : Nat.Coprime 4 3) (modTwelveOddChar : MulChar (ZMod (4 * 3)) O) = 1 := by
  refine MulChar.ext fun v ↦ ?_
  rw [charModP_unit_apply, MulChar.one_apply v.isUnit, modTwelveOddChar]
  set w : (ZMod (4 * 3))ˣ :=
    Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).symm.toMonoidHom
      (MulEquiv.prodUnits.symm (1, v))
  have hw' :
      (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).symm (1, (v : ZMod 3)) =
        (w : ZMod (4 * 3)) := rfl
  rw [hw', MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.comp_apply]
  have hw_fst :
      (MulEquiv.prodUnits
        (Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).toMonoidHom
          w)).1 = 1 := by
    ext
    change ((ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)) (w : ZMod (4 * 3))).1 = 1
    rw [← hw', RingEquiv.apply_symm_apply]
  change (((modFourOddChar : MulChar (ZMod 4) O).toUnitHom
    (MulEquiv.prodUnits
      (Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).toMonoidHom w)).1) : O) =
    (1 : O)
  rw [hw_fst, map_one, Units.val_one]

/-- `modTwelveOddChar` is odd (`χ_{12} (-1) = -1`). -/
@[scoped simp]
theorem modTwelveOddChar_neg_one {O : Type*} [CommRing O] :
    (modTwelveOddChar : MulChar (ZMod (4 * 3)) O) (-1) = -1 := by
  rw [mulChar_eq_charModD_mul_charModP (by decide : Nat.Coprime 4 3),
    RingHom.map_neg, RingHom.map_one, RingHom.map_neg, RingHom.map_one,
    charModD_modTwelveOddChar, charModP_modTwelveOddChar,
    modFourOddChar_neg_one, MulChar.one_apply isUnit_one.neg, mul_one]

/-- Concrete evaluation at composite conductor `12 = 4 * 3` over `ℤ_[3]`:
`constantCoeff (unregStickelbergerSeries ...) = -1`. -/
theorem constantCoeff_unregStickelbergerSeries_twelve :
    constantCoeff
        (unregStickelbergerSeries (by decide : (3 : ℕ) ≠ 2) (by decide : Nat.Coprime 4 3)
          (prime_mem_maximalIdeal_padicInt 3)
          (by
            rw [charModD_modTwelveOddChar]
            exact modFourOddChar_ne_one (PadicInt.isUnit_two (by decide : (3 : ℕ) ≠ 2)).ne_zero :
              charModD (by decide : Nat.Coprime 4 3)
                (modTwelveOddChar : MulChar (ZMod (4 * 3)) ℤ_[3]) ≠ 1)) =
      -1 := by
  set hχd :
      charModD (by decide : Nat.Coprime 4 3)
        (modTwelveOddChar : MulChar (ZMod (4 * 3)) ℤ_[3]) ≠ 1 := by
    rw [charModD_modTwelveOddChar]
    exact modFourOddChar_ne_one (PadicInt.isUnit_two (by decide : (3 : ℕ) ≠ 2)).ne_zero
  set hp3 := prime_mem_maximalIdeal_padicInt 3
  have h0 :=
    TauCeti.Iwasawa.levelCoordinate_zero_eq_single_constantCoeff hp3
      (unregStickelbergerSeries (by decide : (3 : ℕ) ≠ 2) (by decide : Nat.Coprime 4 3) hp3 hχd)
  rw [levelCoordinate_unregStickelbergerSeries] at h0
  have hcoeff := congrArg (fun x ↦ x.coeff 1) h0.symm
  rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff
  rw [hcoeff, unregStickelbergerLevel_def, coeff_finset_sum']
  have hsub : Subsingleton (Multiplicative (ZMod (3 ^ 0))) := by
    rw [pow_zero]
    exact Multiplicative.toAdd.subsingleton
  have h1 (u : (ZMod (3 ^ 1))ˣ) :
      (MonoidAlgebra.single (diamondProj (by decide) 0 u)
        (unregFiberWeight (by decide : Nat.Coprime 4 3) hp3 modTwelveOddChar 0
          (u : ZMod (3 ^ 1)).val)).coeff 1 =
      unregFiberWeight (by decide : Nat.Coprime 4 3) hp3 modTwelveOddChar 0
        (u : ZMod (3 ^ 1)).val := by
    rw [Subsingleton.elim (diamondProj (by decide) 0 u) 1, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
  simp only [h1]
  have hunits :
      (Finset.univ : Finset (ZMod (3 ^ 1))ˣ) =
        {1, ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 (3 ^ 1))} := by decide
  rw [hunits, Finset.sum_pair (by decide)]
  apply (isUnit_natCast_of_coprime_of_mem_maximalIdeal (by decide : Nat.Coprime 4 3)
    hp3).mul_left_cancel
  rw [mul_add, mul_d_unregFiberWeight, mul_d_unregFiberWeight]
  have hv1 : ((1 : (ZMod (3 ^ 1))ˣ) : ZMod (3 ^ 1)).val = 1 := rfl
  have hv2 :
      ((ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 (3 ^ 1)) : (ZMod (3 ^ 1))ˣ) :
        ZMod (3 ^ 1)).val = 2 := rfl
  rw [hv1, hv2, Fin.sum_univ_four, Fin.sum_univ_four]
  have hchar (m : ℕ) :
      (modTwelveOddChar : MulChar (ZMod (4 * 3)) ℤ_[3]) m =
        (modFourOddChar : MulChar (ZMod 4) ℤ_[3]) m *
          (1 : MulChar (ZMod 3) ℤ_[3]) m := by
    rw [mulChar_natCast_eq_charModD_mul_charModP (by decide : Nat.Coprime 4 3),
      charModD_modTwelveOddChar, charModP_modTwelveOddChar]
  have hval3 : (3 : Fin 4).val = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hval3, Nat.reduceAdd, Nat.reducePow,
    Nat.reduceMul, Nat.cast_zero, zero_mul, zero_add, hchar]
  have hc0 : (modFourOddChar : MulChar (ZMod 4) ℤ_[3]) (4 : ℕ) = 0 :=
    MulChar.map_nonunit _ (by decide)
  have hc7 : (modFourOddChar : MulChar (ZMod 4) ℤ_[3]) (7 : ℕ) = -1 := by
    have heq7 : ((7 : ℕ) : ZMod 4) = -1 := by decide
    rw [heq7, modFourOddChar_neg_one]
  have hc10 : (modFourOddChar : MulChar (ZMod 4) ℤ_[3]) (10 : ℕ) = 0 :=
    MulChar.map_nonunit _ (by decide)
  have hc5 : (modFourOddChar : MulChar (ZMod 4) ℤ_[3]) (5 : ℕ) = 1 := by
    have heq5 : ((5 : ℕ) : ZMod 4) = 1 := by decide
    rw [heq5, MulChar.map_one]
  have hc8 : (modFourOddChar : MulChar (ZMod 4) ℤ_[3]) (8 : ℕ) = 0 :=
    MulChar.map_nonunit _ (by decide)
  have hc11 : (modFourOddChar : MulChar (ZMod 4) ℤ_[3]) (11 : ℕ) = -1 := by
    have heq11 : ((11 : ℕ) : ZMod 4) = -1 := by decide
    rw [heq11, modFourOddChar_neg_one]
  have hp7 : (1 : MulChar (ZMod 3) ℤ_[3]) (7 : ℕ) = 1 := MulChar.one_apply (by decide)
  have hp5 : (1 : MulChar (ZMod 3) ℤ_[3]) (5 : ℕ) = 1 := MulChar.one_apply (by decide)
  have hp11 : (1 : MulChar (ZMod 3) ℤ_[3]) (11 : ℕ) = 1 := MulChar.one_apply (by decide)
  rw [hc0, hc7, hc10, hc5, hc8, hc11, hp7, hp5, hp11]
  norm_num

/-- Concrete composite-conductor single-flip witness at modulus `12 = 4 * 3` over `ℤ_[3]`:
at `η' = 10 ∈ ℤ_[3]ˣ`, `n₀ = 1`, `n₁ = 2`, `a₀ = 1 ∈ halfSystem 3`, the `4`-scaled floor bit
switches from `0` to `1`, confirming `μ(F^{unreg}(χ_{12}, X)) = μ(F_{13}(χ_{12}, X)) = 0`. -/
theorem composite_twelve_single_flip_witness :
    ∃ (η' : ℤ_[3]ˣ) (a₀ : (ZMod 3)ˣ)
      (hχd : charModD (by decide : Nat.Coprime 4 3)
        (modTwelveOddChar : MulChar (ZMod (4 * 3)) ℤ_[3]) ≠ 1),
      a₀ ∈ halfSystem 3 ∧
      (4 * ((η' * teichmullerPadic 3 a₀ : ℤ_[3]ˣ) : ℤ_[3]).appr 2) / 3 ^ 2 = 0 ∧
      (4 * ((η' * teichmullerPadic 3 a₀ : ℤ_[3]ˣ) : ℤ_[3]).appr 3) / 3 ^ 3 = 1 ∧
      (∀ a ∈ halfSystem 3, a ≠ a₀ →
        (4 * ((η' * teichmullerPadic 3 a : ℤ_[3]ˣ) : ℤ_[3]).appr 2) / 3 ^ 2 =
          (4 * ((η' * teichmullerPadic 3 a : ℤ_[3]ˣ) : ℤ_[3]).appr 3) / 3 ^ 3) ∧
      (unregStickelbergerSeries (by decide : (3 : ℕ) ≠ 2) (by decide : Nat.Coprime 4 3)
        (prime_mem_maximalIdeal_padicInt 3) hχd).muInvariant = 0 ∧
      (stickelbergerSeries (by decide : (3 : ℕ) ≠ 2) (prime_mem_maximalIdeal_padicInt 3)
        modTwelveOddChar (coprime_one_add_mul_prime 4 3)).muInvariant = 0 := by
  have hu10 : IsUnit (10 : ℤ_[3]) :=
    isUnit_natCast_of_coprime_of_mem_maximalIdeal (by decide : Nat.Coprime 10 3)
      (prime_mem_maximalIdeal_padicInt 3)
  set η' : ℤ_[3]ˣ := hu10.unit
  have hη_val : (η' : ℤ_[3]) = 10 := rfl
  have hχd :
      charModD (by decide : Nat.Coprime 4 3)
        (modTwelveOddChar : MulChar (ZMod (4 * 3)) ℤ_[3]) ≠ 1 := by
    rw [charModD_modTwelveOddChar]
    exact modFourOddChar_ne_one (PadicInt.isUnit_two (by decide : (3 : ℕ) ≠ 2)).ne_zero
  have h1_mem : (1 : (ZMod 3)ˣ) ∈ halfSystem 3 := by
    rw [halfSystem_three_eq, Finset.mem_singleton]
  have happr2 : ((η' * teichmullerPadic 3 1 : ℤ_[3]ˣ) : ℤ_[3]).appr 2 = 1 := by
    rw [map_one, mul_one, ← val_toZModPow_eq_appr 2, hη_val, map_ofNat]
    decide
  have happr3 : ((η' * teichmullerPadic 3 1 : ℤ_[3]ˣ) : ℤ_[3]).appr 3 = 10 := by
    rw [map_one, mul_one, hη_val]
    exact appr_natCast_of_lt (by decide : 10 < 3 ^ 3)
  have h0 : (4 * ((η' * teichmullerPadic 3 1 : ℤ_[3]ˣ) : ℤ_[3]).appr 2) / 3 ^ 2 = 0 := by
    rw [happr2]
    decide
  have h1 : (4 * ((η' * teichmullerPadic 3 1 : ℤ_[3]ˣ) : ℤ_[3]).appr 3) / 3 ^ 3 = 1 := by
    rw [happr3]
    decide
  have hrest : ∀ a ∈ halfSystem 3, a ≠ 1 →
      (4 * ((η' * teichmullerPadic 3 a : ℤ_[3]ˣ) : ℤ_[3]).appr 2) / 3 ^ 2 =
        (4 * ((η' * teichmullerPadic 3 a : ℤ_[3]ˣ) : ℤ_[3]).appr 3) / 3 ^ 3 := by
    intro a ha hne
    rw [halfSystem_three_eq, Finset.mem_singleton] at ha
    exact absurd ha hne
  have hμ_unreg :
      (unregStickelbergerSeries (by decide : (3 : ℕ) ≠ 2) (by decide : Nat.Coprime 4 3)
        (prime_mem_maximalIdeal_padicInt 3) hχd).muInvariant = 0 :=
    muInvariant_unregStickelbergerSeries_eq_zero_of_single_flip (by decide) (by decide)
      (prime_mem_maximalIdeal_padicInt 3) modTwelveOddChar_neg_one hχd h1_mem h0 h1 hrest
  have hμ_reg :
      (stickelbergerSeries (by decide : (3 : ℕ) ≠ 2) (prime_mem_maximalIdeal_padicInt 3)
        modTwelveOddChar (coprime_one_add_mul_prime 4 3)).muInvariant = 0 := by
    rw [muInvariant_stickelbergerSeries_one_add_mul_prime_eq_unreg (by decide) (by decide)
      (prime_mem_maximalIdeal_padicInt 3) hχd]
    exact hμ_unreg
  exact ⟨η', 1, hχd, h1_mem, h0, h1, hrest, hμ_unreg, hμ_reg⟩

/-- Sharpness of `χ_d ≠ 1` in `weightedCharShift_one_sub_zero`: at `d = 3` and the trivial
character `1 : MulChar (ZMod 3) ℤ`, `S_1(1) - S_1(0) = -1 ≠ -3 * 1 (-1)`. -/
theorem weightedCharShift_trivial_char_counterexample :
    weightedCharShift (1 : MulChar (ZMod 3) ℤ) 1 -
        weightedCharShift (1 : MulChar (ZMod 3) ℤ) 0 = -1 ∧
      weightedCharShift (1 : MulChar (ZMod 3) ℤ) 1 -
        weightedCharShift (1 : MulChar (ZMod 3) ℤ) 0 ≠
        -(3 : ℤ) * (1 : MulChar (ZMod 3) ℤ) (-1) := by
  have hS0 : weightedCharShift (1 : MulChar (ZMod 3) ℤ) 0 = 3 := by
    rw [weightedCharShift, Fin.sum_univ_three]
    have h0 : (1 : MulChar (ZMod 3) ℤ) (((0 : Fin 3).val : ZMod 3) - 0) = 0 :=
      MulChar.map_nonunit _ (by decide)
    have h1 : (1 : MulChar (ZMod 3) ℤ) (((1 : Fin 3).val : ZMod 3) - 0) = 1 :=
      MulChar.one_apply (by decide)
    have h2 : (1 : MulChar (ZMod 3) ℤ) (((2 : Fin 3).val : ZMod 3) - 0) = 1 :=
      MulChar.one_apply (by decide)
    rw [h0, h1, h2]
    decide
  have hS1 : weightedCharShift (1 : MulChar (ZMod 3) ℤ) 1 = 2 := by
    rw [weightedCharShift, Fin.sum_univ_three]
    have h0 : (1 : MulChar (ZMod 3) ℤ) (((0 : Fin 3).val : ZMod 3) - 1) = 1 :=
      MulChar.one_apply (by decide)
    have h1 : (1 : MulChar (ZMod 3) ℤ) (((1 : Fin 3).val : ZMod 3) - 1) = 0 :=
      MulChar.map_nonunit _ (by decide)
    have h2 : (1 : MulChar (ZMod 3) ℤ) (((2 : Fin 3).val : ZMod 3) - 1) = 1 :=
      MulChar.one_apply (by decide)
    rw [h0, h1, h2]
    decide
  have hneg1 : (1 : MulChar (ZMod 3) ℤ) (-1) = 1 := MulChar.one_apply isUnit_one.neg
  rw [hS1, hS0, hneg1]
  decide

/-- Sharpness of odd parity at composite conductor `12 = 4 * 3`: the character `ψ_{12}` with
CRT components `(modFourOddChar, ω_3)` satisfies `ψ_{12} ≠ 1` and `charModD = modFourOddChar ≠ 1`,
yet `ψ_{12} (-1) = 1`, so `unregStickelbergerSeries = 0` and `muInvariant = ⊤`. -/
theorem nontrivial_even_composite_twelve_sharpness :
    ∃ (ψ₁₂ : MulChar (ZMod (4 * 3)) ℤ_[3])
      (hχd : charModD (by decide : Nat.Coprime 4 3) ψ₁₂ ≠ 1),
      ψ₁₂ ≠ 1 ∧ ψ₁₂ (-1) = 1 ∧
      unregStickelbergerSeries (by decide : (3 : ℕ) ≠ 2) (by decide : Nat.Coprime 4 3)
        (prime_mem_maximalIdeal_padicInt 3) hχd = 0 ∧
      (unregStickelbergerSeries (by decide : (3 : ℕ) ≠ 2) (by decide : Nat.Coprime 4 3)
        (prime_mem_maximalIdeal_padicInt 3) hχd).muInvariant = ⊤ := by
  let ω₁₂ : MulChar (ZMod (4 * 3)) ℤ_[3] :=
    MulChar.ofUnitHom
      ((teichmullerPadic 3).comp (Units.map (ZMod.castHom (dvd_mul_left 3 4) (ZMod 3)).toMonoidHom))
  let ψ₁₂ : MulChar (ZMod (4 * 3)) ℤ_[3] :=
    (modTwelveOddChar : MulChar (ZMod (4 * 3)) ℤ_[3]) * ω₁₂
  have hcharD : charModD (by decide : Nat.Coprime 4 3) ψ₁₂ = modFourOddChar := by
    refine MulChar.ext fun u ↦ ?_
    set w : (ZMod (4 * 3))ˣ :=
      Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).symm.toMonoidHom
        (MulEquiv.prodUnits.symm (u, 1))
    have hw' :
        (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).symm ((u : ZMod 4), 1) =
          (w : ZMod (4 * 3)) := rfl
    have hmap1 :
        Units.map (ZMod.castHom (dvd_mul_left 3 4) (ZMod 3)).toMonoidHom w = 1 := by
      ext
      change ZMod.castHom (dvd_mul_left 3 4) (ZMod 3) (w : ZMod (4 * 3)) = 1
      have hsnd :
          ((ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)) (w : ZMod (4 * 3))).2 =
            ZMod.castHom (dvd_mul_left 3 4) (ZMod 3) (w : ZMod (4 * 3)) := by
        change (ZMod.cast (w : ZMod (4 * 3)) : ZMod 4 × ZMod 3).2 = _
        rw [Prod.snd_zmod_cast, ZMod.castHom_apply]
      rw [← hsnd, ← hw', RingEquiv.apply_symm_apply]
    have hmodD_eq :
        (modTwelveOddChar : MulChar (ZMod (4 * 3)) ℤ_[3]) (w : ZMod (4 * 3)) =
          modFourOddChar (u : ZMod 4) := by
      rw [← hw', ← charModD_unit_apply, charModD_modTwelveOddChar]
    rw [charModD_unit_apply, hw', MulChar.mul_apply, hmodD_eq, MulChar.ofUnitHom_coe,
      MonoidHom.comp_apply, hmap1, map_one, Units.val_one, mul_one]
  have hχd : charModD (by decide : Nat.Coprime 4 3) ψ₁₂ ≠ 1 := by
    rw [hcharD]
    exact modFourOddChar_ne_one (PadicInt.isUnit_two (by decide : (3 : ℕ) ≠ 2)).ne_zero
  have hne1 : ψ₁₂ ≠ 1 := by
    intro h1
    apply hχd
    rw [h1]
    refine MulChar.ext fun u ↦ ?_
    set w : (ZMod (4 * 3))ˣ :=
      Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).symm.toMonoidHom
        (MulEquiv.prodUnits.symm (u, 1))
    have hw' :
        (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).symm ((u : ZMod 4), 1) =
          (w : ZMod (4 * 3)) := rfl
    rw [charModD_unit_apply, hw', MulChar.one_apply w.isUnit, MulChar.one_apply u.isUnit]
  have heven : ψ₁₂ (-1) = 1 := by
    rw [MulChar.mul_apply, modTwelveOddChar_neg_one]
    have hω_neg : ω₁₂ (-1) = -1 := by
      have heq : (-1 : ZMod (4 * 3)) = ((-1 : (ZMod (4 * 3))ˣ) : ZMod (4 * 3)) := by simp
      have hmap_neg :
          Units.map (ZMod.castHom (dvd_mul_left 3 4) (ZMod 3)).toMonoidHom
            (-1 : (ZMod (4 * 3))ˣ) = (-1 : (ZMod 3)ˣ) := by decide
      rw [heq, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, hmap_neg,
        teichmullerPadic_neg_one (by decide : (3 : ℕ) ≠ 2), Units.val_neg, Units.val_one]
    rw [hω_neg]
    ring
  have hzero :
      unregStickelbergerSeries (by decide : (3 : ℕ) ≠ 2) (by decide : Nat.Coprime 4 3)
        (prime_mem_maximalIdeal_padicInt 3) hχd = 0 :=
    unregStickelbergerSeries_eq_zero_of_even (by decide) (by decide)
      (prime_mem_maximalIdeal_padicInt 3) heven hχd
  exact ⟨ψ₁₂, hχd, hne1, heven, hzero, by rw [hzero, PowerSeries.muInvariant_zero]⟩

end ConcreteWitnessesAndSharpness

end Iwasawa.DigitMuVanishing
