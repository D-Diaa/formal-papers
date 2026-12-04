module

public import PaperLib.GroupTheory.SpecificGroups.WeylHeisenbergTorsion.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repaired Rank-One Modular Retraction and Global $p$-Torsion Wigner Morphism

Establishes the repaired rank-one modular retraction $\varphi_1 : E_1(p^m) \to E_1^+$ splitting
$E_1^+ \hookrightarrow E_1(p^m)$ and preserving products of $p$-torsion pairs with central
$J^\kappa$ commutator, together with the unconditional global $\mathrm{Grp}_{(p)}$-morphism
$\psi_n : E_n(p^m)_{(p)} \to \mathbb{Z}/p\mathbb{Z}$ sending $J \mapsto 1$ for all odd primes
$p$ and $m, n \ge 1$.

## Main declarations

- `WeylHeisenberg.topDigit`, `WeylHeisenberg.nu10`, `WeylHeisenberg.nu11`,
  `WeylHeisenberg.phi1Coords`, `WeylHeisenberg.phi1`, `WeylHeisenberg.phi1_one`,
  `WeylHeisenberg.phi1_centralJ`, `WeylHeisenberg.phi1_splits_plus`,
  `WeylHeisenberg.phi1_mul_of_commutator_eq_centralJ_pow`.
- `WeylHeisenberg.wignerE1`, `WeylHeisenberg.psiNCoords`, `WeylHeisenberg.psiN`,
  `WeylHeisenberg.psiN_one`, `WeylHeisenberg.psiN_centralJ`,
  `WeylHeisenberg.psiN_mul_of_commute`.
-/

public section

namespace WeylHeisenberg

/-! ### Section 5: Repaired `n = 1` Modular Retraction `φ₁ : E₁(p^m) → E₁⁺` -/

/-- Top base-`p` digit `f₁(x) = (x.val / p^(m-1)) mod p` for `x : ZMod (p^m)`. -/
def topDigit {p m : ℕ} (x : ZMod (p ^ m)) : ZMod p :=
  ((x.val / p ^ (m - 1) : ℕ) : ZMod p)

theorem topDigit_def {p m : ℕ} (x : ZMod (p ^ m)) :
    topDigit x = ((x.val / p ^ (m - 1) : ℕ) : ZMod p) := by rfl

@[simp, grind =]
theorem topDigit_zero (p m : ℕ) : topDigit (p := p) (m := m) 0 = 0 := by simp [topDigit]

private theorem sum_subRight_eq {p m : ℕ} [NeZero p] (f : ZMod p → ZMod (p ^ m)) (s : ZMod p) :
    ∑ q : ZMod p, f (q - s) = ∑ q : ZMod p, f q :=
  Fintype.sum_equiv (Equiv.subRight s) _ f (fun _ ↦ rfl)

theorem topDigit_embedPhase {p m : ℕ} [NeZero p] (hm : 1 ≤ m) (c : ZMod p) :
    topDigit (embedPhase (p := p) (m := m) c) = c := by
  have hp : p ≠ 0 := NeZero.ne p
  have hpos : 0 < p ^ (m - 1) := Nat.pow_pos (Nat.pos_of_ne_zero hp)
  have hpm : p ^ m = p * p ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hlt : c.val * p ^ (m - 1) < p ^ m := hpm ▸ Nat.mul_lt_mul_of_pos_right (ZMod.val_lt c) hpos
  rw [topDigit, embedPhase_def, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
    Nat.mul_div_cancel _ hpos, ZMod.natCast_zmod_val]

theorem p_nsmul_eq_zero_iff_exists_embedPhase {p m : ℕ} [NeZero p] (hm : 1 ≤ m)
    (x : ZMod (p ^ m)) : p • x = 0 ↔ ∃ c : ZMod p, x = embedPhase (m := m) c := by
  have hp : p ≠ 0 := NeZero.ne p
  have hpos : 0 < p ^ (m - 1) := Nat.pow_pos (Nat.pos_of_ne_zero hp)
  have hpm : p ^ m = p * p ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp⟩
  constructor
  · intro hx
    have hdvd0 : p ^ m ∣ p * x.val := (ZMod.natCast_eq_zero_iff _ _).mp <| by
      simpa [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hx
    have hdvd1 : p * p ^ (m - 1) ∣ p * x.val := hpm ▸ hdvd0
    obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hp)).mp hdvd1
    have hklt : k < p := (Nat.mul_lt_mul_right hpos).mp <| by
      rw [mul_comm, ← hk]; exact hpm ▸ ZMod.val_lt x
    refine ⟨(k : ZMod p), ?_⟩
    rw [embedPhase_def, ZMod.val_natCast, Nat.mod_eq_of_lt hklt, mul_comm, ← hk,
      ZMod.natCast_zmod_val]
  · rintro ⟨c, rfl⟩; exact p_nsmul_embedPhase hm c

theorem topDigit_eq_of_p_nsmul {p m : ℕ} [NeZero p] (hm : 1 ≤ m) {x : ZMod (p ^ m)}
    (hx : p • x = 0) : embedPhase (m := m) (topDigit x) = x := by
  obtain ⟨c, rfl⟩ := (p_nsmul_eq_zero_iff_exists_embedPhase hm x).mp hx; rw [topDigit_embedPhase hm]

theorem topDigit_add_of_p_nsmul {p m : ℕ} [NeZero p] (hm : 1 ≤ m) {x y : ZMod (p ^ m)}
    (hx : p • x = 0) : topDigit (x + y) = topDigit x + topDigit y := by
  obtain ⟨c, rfl⟩ := (p_nsmul_eq_zero_iff_exists_embedPhase hm x).mp hx
  have hp : p ≠ 0 := NeZero.ne p
  have hpos : 0 < p ^ (m - 1) := Nat.pow_pos (Nat.pos_of_ne_zero hp)
  have hpm : p ^ m = p * p ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp⟩
  have hlt : c.val * p ^ (m - 1) < p ^ m := hpm ▸ Nat.mul_lt_mul_of_pos_right (ZMod.val_lt c) hpos
  have hval : (embedPhase (m := m) c).val = c.val * p ^ (m - 1) := by
    rw [embedPhase_def, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hdiv : ((embedPhase (m := m) c + y).val / p ^ (m - 1)) % p =
      (c.val + y.val / p ^ (m - 1)) % p := by
    rw [ZMod.val_add, hval]
    have hsum : (c.val * p ^ (m - 1) + y.val) / p ^ (m - 1) = c.val + y.val / p ^ (m - 1) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
    by_cases hle : c.val * p ^ (m - 1) + y.val < p ^ m
    · rw [Nat.mod_eq_of_lt hle, hsum]
    · have hlt2 : c.val * p ^ (m - 1) + y.val < 2 * p ^ m := by have := ZMod.val_lt y; omega
      have hmod : (c.val * p ^ (m - 1) + y.val) % p ^ m = c.val * p ^ (m - 1) + y.val - p ^ m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hsub : (c.val * p ^ (m - 1) + y.val - p ^ m) / p ^ (m - 1) + p =
          (c.val * p ^ (m - 1) + y.val) / p ^ (m - 1) := by
        conv_rhs => rw [show c.val * p ^ (m - 1) + y.val =
          (c.val * p ^ (m - 1) + y.val - p ^ m) + p * p ^ (m - 1) by omega]
        rw [Nat.add_mul_div_right _ _ hpos]
      rw [← hsum, ← hsub, Nat.add_mod_right]
  rw [topDigit_embedPhase hm, topDigit, topDigit]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  exact hdiv

/-- Constant coefficient extractor `ν_{1,0}(A) = f₁(A 0) ∈ ZMod p`. -/
def nu10 {p m : ℕ} (A : ZMod p → ZMod (p ^ m)) : ZMod p := topDigit (A 0)

/-- Linear coefficient extractor `ν_{1,1}(A) = -∑_{q ≠ 0} f₁(A q) * q^(p-2) ∈ ZMod p`. -/
def nu11 {p m : ℕ} [NeZero p] (A : ZMod p → ZMod (p ^ m)) : ZMod p :=
  -∑ q : ZMod p, if q = 0 then 0 else topDigit (A q) * q ^ (p - 2)

private theorem sum_zmod_pow_eq_zero {p : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) :
    ∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else q ^ (p - 2)) = 0 := by
  have hp : Nat.Prime p := Fact.out
  have hodd2 : Odd (p - 2) := by obtain ⟨s, hs⟩ := hodd; have := hp.two_le; exact ⟨s - 1, by omega⟩
  have hneg : ∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else q ^ (p - 2)) =
      -(∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else q ^ (p - 2))) := by
    have hperm : ∑ q : ZMod p, (if -q = 0 then (0 : ZMod p) else (-q) ^ (p - 2)) =
        ∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else q ^ (p - 2)) :=
      Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ ↦ rfl)
    conv_lhs => rw [← hperm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q = 0
    · simp [hq]
    · simp only [hq, neg_ne_zero.mpr hq, ↓reduceIte, hodd2.neg_pow]
  have h2 : (2 : ZMod p) * ∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else q ^ (p - 2)) = 0 := by
    rw [two_mul]; linear_combination hneg
  exact ((ZMod.isUnit_iff_coprime 2 p).mpr hodd.coprime_two_left).mul_right_eq_zero.mp h2

private theorem sum_zmod_mul_pow_eq_neg_one {p : ℕ} [Fact (Nat.Prime p)] :
    ∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else q * q ^ (p - 2)) = -1 := by
  have hp : Nat.Prime p := Fact.out
  have hsum : ∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else q * q ^ (p - 2)) =
      ∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else 1) :=
    Finset.sum_congr rfl fun q _ ↦ by
      by_cases hq : q = 0
      · simp [hq]
      · simp only [hq, ↓reduceIte, ← pow_succ', show p - 2 + 1 = p - 1 by have := hp.two_le; omega,
          ZMod.pow_card_sub_one_eq_one hq]
  have hsplit : ∑ q : ZMod p, (1 : ZMod p) =
      1 + ∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else 1) := by
    have h1 : (1 : ZMod p) = ∑ q : ZMod p, (if q = 0 then (1 : ZMod p) else 0) := by
      simp [Finset.sum_ite_eq']
    rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp
  rw [hsum, show (∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else 1)) =
      (∑ _q : ZMod p, (1 : ZMod p)) - 1 by linear_combination -hsplit]
  simp [Finset.sum_const, ZMod.card p, CharP.cast_eq_zero]

theorem nu10_affine {p m : ℕ} [NeZero p] (hm : 1 ≤ m) (c d : ZMod p) :
    nu10 (fun q ↦ embedPhase (p := p) (m := m) (c + d * q)) = c := by
  simp [nu10, topDigit_embedPhase hm]

theorem nu11_affine {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (hm : 1 ≤ m) (c d : ZMod p) :
    nu11 (fun q ↦ embedPhase (p := p) (m := m) (c + d * q)) = d := by
  rw [nu11]
  have hrew : ∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else
      topDigit (embedPhase (p := p) (m := m) (c + d * q)) * q ^ (p - 2)) =
      c * (∑ q : ZMod p, if q = 0 then (0 : ZMod p) else q ^ (p - 2)) +
      d * (∑ q : ZMod p, if q = 0 then (0 : ZMod p) else q * q ^ (p - 2)) := by
    simp_rw [topDigit_embedPhase hm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
  rw [hrew, sum_zmod_pow_eq_zero hodd, sum_zmod_mul_pow_eq_neg_one]; ring

/-- Coordinate-level repaired `n = 1` map `φ₁(A, b)` returning `(c, d, b) ∈ (ZMod p)³`
(dropping the erroneous `ν_{2,0}` term from the literature formula). -/
noncomputable def phi1Coords {p m : ℕ} [Fact (Nat.Prime p)] (A : ZMod p → ZMod (p ^ m))
    (b : ZMod p) : ZMod p × ZMod p × ZMod p :=
  if b = 0 then (nu10 A, nu11 A, 0)
  else if b = 1 then (nu10 A, nu11 A, 1)
  else
    let k : ℕ := (b⁻¹).val
    let Ainv : ZMod p → ZMod (p ^ m) := fun q ↦ ∑ t ∈ Finset.range k, A (q - (t : ZMod p) * b)
    let c0 := nu10 Ainv
    let d0 := nu11 Ainv
    let r : ℕ := b.val
    ((r : ZMod p) * c0 - ((r * (r - 1) / 2 : ℕ) : ZMod p) * d0, (r : ZMod p) * d0, b)

/-- Repaired `n = 1` modular retraction `φ₁ : E₁(p^m) → E₁⁺` (defined via the unique coordinate
representative `(A, b)` for `n = 1`). -/
noncomputable def phi1 {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p)
    (M : WeylHeisenbergMod p m 1 hodd) : WeylHeisenbergPlus p 1 hodd (by omega) :=
  let hM := exists_mkMod M
  let A := Classical.choose hM
  let b := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
  let res := phi1Coords (A 0) (b 0)
  mkPlus hodd (by omega) res.1 (fun _ ↦ res.2.1) (fun _ ↦ res.2.2)

theorem phi1_mkMod {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p)
    (A : ZMod p → ZMod (p ^ m)) (hA : ∑ q : ZMod p, A q = 0) (b : ZMod p) :
    phi1 hodd (mkMod (n := 1) hodd (fun _ ↦ A) (fun _ ↦ hA) (fun _ ↦ b)) =
      let res := phi1Coords A b
      mkPlus hodd (by omega) res.1 (fun _ ↦ res.2.1) (fun _ ↦ res.2.2) := by
  let M := mkMod (n := 1) hodd (fun _ ↦ A) (fun _ ↦ hA) (fun _ ↦ b)
  have hA' := Classical.choose_spec (exists_mkMod M)
  have heq : M = mkMod hodd (Classical.choose (exists_mkMod M)) (Classical.choose hA')
      (Classical.choose (Classical.choose_spec hA')) :=
    Classical.choose_spec (Classical.choose_spec hA')
  rw [mkMod_eq_iff] at heq
  have hb : b = Classical.choose (Classical.choose_spec hA') 0 := congr_fun heq.1 0
  have hAf : A = Classical.choose (exists_mkMod M) 0 := funext fun q ↦ by
    simpa [Finset.univ_unique, Fin.default_eq_zero] using heq.2 (fun _ ↦ q)
  dsimp only [phi1]; rw [← hb, ← hAf]

theorem phi1_one {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) :
    phi1 hodd (1 : WeylHeisenbergMod p m 1 hodd) = 1 := by
  rw [show (1 : WeylHeisenbergMod p m 1 hodd) =
      mkMod (n := 1) hodd (fun _ ↦ 0) (fun _ ↦ by simp) (fun _ ↦ 0) from (mkMod_one hodd).symm,
    phi1_mkMod]
  simp only [phi1Coords, ↓reduceIte, nu10, nu11, Pi.zero_apply, topDigit_zero, zero_mul,
    ite_self, Finset.sum_const_zero, neg_zero]
  exact mkPlus_one hodd (by omega)

theorem phi1_centralJ {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (hm : 1 ≤ m) :
    phi1 hodd (centralJ (p := p) (m := m) (n := 1) hodd hm (by omega)) =
      centralJPlus hodd (by omega) := by
  rw [show centralJ (p := p) (m := m) (n := 1) hodd hm (by omega) =
      mkMod (n := 1) hodd (fun _ q ↦ embedPhase (m := m) (1 + 0 * q))
        (fun _ ↦ sum_embedPhase_affine_eq_zero hodd hm 1 0) (fun _ ↦ 0) by
    rw [centralJ_def, mkMod_eq_iff]
    exact ⟨rfl, fun q ↦ by simp [affineFactorPhase_apply, Fin.eq_zero]⟩,
    phi1_mkMod]
  simp only [phi1Coords, ↓reduceIte, nu10_affine hm, nu11_affine hodd hm]
  rw [centralJPlus_def]; rfl

private theorem tri_cast_zmod {p : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (k : ℕ) :
    ((k * (k - 1) / 2 : ℕ) : ZMod p) = (2 : ZMod p)⁻¹ * (k : ZMod p) * ((k : ZMod p) - 1) := by
  have h2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hodd.coprime_two_left
  have h2k : (2 : ZMod p) * ((k * (k - 1) / 2 : ℕ) : ZMod p) =
      (k : ZMod p) * ((k : ZMod p) - 1) := by
    rw [show (2 : ZMod p) * ((k * (k - 1) / 2 : ℕ) : ZMod p) =
        ((2 * (k * (k - 1) / 2) : ℕ) : ZMod p) by push_cast; rfl,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    cases k with
    | zero => simp
    | succ k => simp [Nat.cast_succ]
  rw [← inv_mul_cancel_left₀ h2.ne_zero ((k * (k - 1) / 2 : ℕ) : ZMod p), h2k]; ring

private theorem sum_range_affine_shift {p m : ℕ} [NeZero p] (hm : 1 ≤ m)
    (c d b : ZMod p) (k : ℕ) (q : ZMod p) :
    (∑ t ∈ Finset.range k, embedPhase (m := m) (c + d * (q - (t : ZMod p) * b))) =
      embedPhase (m := m) (((k : ZMod p) * c - ((k * (k - 1) / 2 : ℕ) : ZMod p) * (d * b)) +
        ((k : ZMod p) * d) * q) := by
  rw [← embedPhase_sum hm]; congr 1
  have htri : ∑ t ∈ Finset.range k, (t : ZMod p) = ((k * (k - 1) / 2 : ℕ) : ZMod p) := by
    rw [← Nat.cast_sum, Finset.sum_range_id]
  have hmul : ∑ x ∈ Finset.range k, d * ((x : ZMod p) * b) =
      (∑ x ∈ Finset.range k, (x : ZMod p)) * (d * b) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [mul_sub, ← add_sub_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hmul, htri]
  ring

private theorem nu10_add_embedPhase {p m : ℕ} [NeZero p] (hm : 1 ≤ m)
    (A : ZMod p → ZMod (p ^ m)) (c d : ZMod p) :
    nu10 (fun q ↦ embedPhase (m := m) (c + d * q) + A q) = c + nu10 A := by
  simp only [nu10, mul_zero, add_zero, topDigit_add_of_p_nsmul hm (p_nsmul_embedPhase hm c),
    topDigit_embedPhase hm]

private theorem nu11_add_embedPhase {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (hm : 1 ≤ m)
    (A : ZMod p → ZMod (p ^ m)) (c d : ZMod p) :
    nu11 (fun q ↦ embedPhase (m := m) (c + d * q) + A q) = d + nu11 A := by
  rw [nu11, nu11]
  have hsum : ∑ q : ZMod p, (if q = 0 then (0 : ZMod p) else
      topDigit (embedPhase (m := m) (c + d * q) + A q) * q ^ (p - 2)) =
      (∑ q : ZMod p, if q = 0 then (0 : ZMod p) else
        topDigit (embedPhase (m := m) (c + d * q)) * q ^ (p - 2)) +
      (∑ q : ZMod p, if q = 0 then (0 : ZMod p) else topDigit (A q) * q ^ (p - 2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      split_ifs
      · simp
      · rw [topDigit_add_of_p_nsmul hm (p_nsmul_embedPhase hm _), add_mul]
  have haff := nu11_affine (m := m) hodd hm c d; rw [nu11] at haff
  rw [hsum, neg_add, haff]

private theorem phi1Coords_add_embedPhase {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p)
    (hm : 1 ≤ m) (A : ZMod p → ZMod (p ^ m)) (c d b : ZMod p) :
    let res := phi1Coords A b
    phi1Coords (fun q ↦ embedPhase (m := m) (c + d * q) + A q) b =
      (c + res.1, d + res.2.1, b) := by
  dsimp only
  by_cases hb0 : b = 0
  · subst hb0
    simp only [phi1Coords, ↓reduceIte, nu10_add_embedPhase hm, nu11_add_embedPhase hodd hm]
  · by_cases hb1 : b = 1
    · subst hb1
      simp only [phi1Coords, one_ne_zero, ↓reduceIte, nu10_add_embedPhase hm,
        nu11_add_embedPhase hodd hm]
    · simp only [phi1Coords, hb0, hb1, ↓reduceIte]
      have hAinv : (fun q ↦ ∑ t ∈ Finset.range (b⁻¹).val,
          (embedPhase (m := m) (c + d * (q - (t : ZMod p) * b)) + A (q - (t : ZMod p) * b))) =
          fun q ↦ embedPhase (m := m)
            ((((b⁻¹).val : ZMod p) * c - (((b⁻¹).val * ((b⁻¹).val - 1) / 2 : ℕ) : ZMod p) *
              (d * b)) + (((b⁻¹).val : ZMod p) * d) * q) +
            ∑ t ∈ Finset.range (b⁻¹).val, A (q - (t : ZMod p) * b) := funext fun q ↦ by
        rw [Finset.sum_add_distrib, sum_range_affine_shift hm]
      rw [hAinv, nu10_add_embedPhase hm, nu11_add_embedPhase hodd hm]
      have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
      have hb'b : b⁻¹ * b = 1 := inv_mul_cancel₀ hb0
      set Ainv : ZMod p → ZMod (p ^ m) :=
        fun q ↦ ∑ t ∈ Finset.range (b⁻¹).val, A (q - (t : ZMod p) * b)
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · rw [tri_cast_zmod hodd b.val, tri_cast_zmod hodd (b⁻¹).val,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        calc b * ((b⁻¹ * c - (2 : ZMod p)⁻¹ * b⁻¹ * (b⁻¹ - 1) * (d * b)) + nu10 Ainv) -
              (2 : ZMod p)⁻¹ * b * (b - 1) * (b⁻¹ * d + nu11 Ainv)
            = (b * b⁻¹) * c - (2 : ZMod p)⁻¹ * (b * b⁻¹) * ((b⁻¹ * b) - b) * d -
              (2 : ZMod p)⁻¹ * (b * b⁻¹) * (b - 1) * d +
              (b * nu10 Ainv - (2 : ZMod p)⁻¹ * b * (b - 1) * nu11 Ainv) := by ring
          _ = c + (b * nu10 Ainv - (2 : ZMod p)⁻¹ * b * (b - 1) * nu11 Ainv) := by
              rw [hbb, hb'b]; ring
      · rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        calc b * (b⁻¹ * d + nu11 Ainv) = (b * b⁻¹) * d + b * nu11 Ainv := by ring
          _ = d + b * nu11 Ainv := by rw [hbb, one_mul]

/-- `φ₁` splits the canonical inclusion `E₁⁺ ↪ E₁(p^m)`. -/
theorem phi1_splits_plus {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (hm : 1 ≤ m)
    (c d b : ZMod p) :
    phi1 hodd (mkMod (n := 1) hodd (fun _ q ↦ embedPhase (m := m) (c + d * q))
        (fun _ ↦ sum_embedPhase_affine_eq_zero hodd hm c d) (fun _ ↦ b)) =
      mkPlus hodd (by omega) c (fun _ ↦ d) (fun _ ↦ b) := by
  rw [phi1_mkMod]
  have h0 : phi1Coords (p := p) (m := m) 0 b = (0, 0, b) := by
    by_cases hb0 : b = 0
    · subst hb0; simp [phi1Coords, nu10, nu11]
    · by_cases hb1 : b = 1
      · subst hb1; simp [phi1Coords, nu10, nu11]
      · simp [phi1Coords, hb0, hb1, nu10, nu11]
  have hadd := phi1Coords_add_embedPhase hodd hm (0 : ZMod p → ZMod (p ^ m)) c d b
  simp only [Pi.zero_apply, add_zero, h0] at hadd; rw [hadd]

/-- Key Wigner-phase invariant on `E₁⁺`: for `D(c + d q) X^b`, `wignerE1 c d b = c + 2⁻¹ * b * d`,
which equals the exponent `α` in `ω_p^α T_{(d, b)}` where `T_{(d, b)} = ω_p^{-2⁻¹ d b} Z^d X^b`. -/
def wignerE1 {p : ℕ} (c d b : ZMod p) : ZMod p :=
  c + (2 : ZMod p)⁻¹ * b * d

theorem wignerE1_def {p : ℕ} (c d b : ZMod p) :
    wignerE1 c d b = c + (2 : ZMod p)⁻¹ * b * d := by rfl

private theorem phi1Coords_snd_snd {p m : ℕ} [Fact (Nat.Prime p)]
    (F : ZMod p → ZMod (p ^ m)) (s : ZMod p) : (phi1Coords F s).2.2 = s := by
  simp only [phi1Coords]
  by_cases h1 : s = 0
  · simp [h1]
  · by_cases h2 : s = 1 <;> simp [h1, h2]

/-- Key `n = 1` power property: for any `M = (A, b) ∈ E₁(p^m)_(p)` and `k : ℕ`,
`phi1 (M ^ k) = (phi1 M) ^ k`. -/
@[simp, grind =]
theorem phi1Coords_zero_shift {p m : ℕ} [Fact (Nat.Prime p)] (A : ZMod p → ZMod (p ^ m)) :
    phi1Coords A 0 = (topDigit (A 0), nu11 A, 0) := by simp [phi1Coords, nu10]

theorem phi1Coords_pow {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (hm : 1 ≤ m)
    (A : ZMod p → ZMod (p ^ m)) (b : ZMod p)
    (htor : ∀ q : ZMod p, ∑ t ∈ Finset.range p, A (q - (t : ZMod p) * b) = 0) (k : ℕ) :
    let Ak : ZMod p → ZMod (p ^ m) := fun q ↦ ∑ t ∈ Finset.range k, A (q - (t : ZMod p) * b)
    let res := phi1Coords A b
    phi1Coords Ak ((k : ZMod p) * b) =
      ((k : ZMod p) * res.1 - ((k * (k - 1) / 2 : ℕ) : ZMod p) * (res.2.1 * b),
        (k : ZMod p) * res.2.1, (k : ZMod p) * b) := by
  intro Ak res
  have hmod_Ak : ∀ r : ℕ, (fun q ↦ ∑ t ∈ Finset.range (r + p), A (q - (t : ZMod p) * b)) =
      fun q ↦ ∑ t ∈ Finset.range r, A (q - (t : ZMod p) * b) := fun r ↦ funext fun q ↦ by
    rw [Finset.sum_range_add]
    have hshift : ∑ t ∈ Finset.range p, A (q - ((r + t : ℕ) : ZMod p) * b) = 0 := by
      simp_rw [show ∀ t : ℕ, q - ((r + t : ℕ) : ZMod p) * b =
        (q - (r : ZMod p) * b) - (t : ZMod p) * b by intro t; push_cast; ring]
      exact htor _
    rw [hshift, add_zero]
  have hrem : ∀ n : ℕ, (fun q ↦ ∑ t ∈ Finset.range n, A (q - (t : ZMod p) * b)) =
      fun q ↦ ∑ t ∈ Finset.range (n % p), A (q - (t : ZMod p) * b) := fun n ↦ by
    have hind : ∀ s : ℕ, (fun q ↦ ∑ t ∈ Finset.range (n % p + p * s), A (q - (t : ZMod p) * b)) =
        fun q ↦ ∑ t ∈ Finset.range (n % p), A (q - (t : ZMod p) * b) := fun s ↦ by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [show n % p + p * (s + 1) = (n % p + p * s) + p by ring, hmod_Ak, ih]
    simpa only [← (Nat.mod_add_div n p).symm] using hind (n / p)
  by_cases hb0 : b = 0
  · subst hb0
    have hpA : ∀ q, p • A q = 0 := fun q ↦ by simpa [Finset.sum_const] using htor q
    have hAk0 : Ak = fun q ↦ k • A q := funext fun q ↦ by simp [Ak, Finset.sum_const]
    have htop_k : ∀ q : ZMod p, topDigit (k • A q) = (k : ZMod p) * topDigit (A q) := fun q ↦ by
      conv_lhs => rw [← topDigit_eq_of_p_nsmul hm (hpA q)]
      rw [nsmul_embedPhase hm, topDigit_embedPhase hm]
    simp only [res, phi1Coords, mul_zero, ↓reduceIte, nu10, nu11, hAk0, htop_k, sub_zero]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only; rw [mul_neg]; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
  · by_cases hk0 : (k : ZMod p) = 0
    · have hkp : k % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff k p).mp hk0)
      rw [show Ak = fun q ↦ ∑ t ∈ Finset.range (k % p), A (q - (t : ZMod p) * b) from hrem k, hkp]
      simp only [Finset.range_zero, Finset.sum_empty, hk0, zero_mul, phi1Coords, ↓reduceIte,
        nu10, nu11, topDigit_zero, ite_self, Finset.sum_const_zero, neg_zero]
      rw [tri_cast_zmod hodd k, hk0]; simp
    · have hu : (k : ZMod p) * b ≠ 0 := mul_ne_zero hk0 hb0
      have hpow_comp : ∀ r₁ r₂ : ℕ,
          (fun q ↦ ∑ s ∈ Finset.range r₂, ∑ t ∈ Finset.range r₁,
            A ((q - (s : ZMod p) * ((r₁ : ZMod p) * b)) - (t : ZMod p) * b)) =
          fun q ↦ ∑ t ∈ Finset.range (r₁ * r₂), A (q - (t : ZMod p) * b) := fun r₁ r₂ ↦ by
        have hmat : factorMatrix (n := 1) (fun _ ↦ A) (fun _ ↦ b) ^ (r₁ * r₂) =
            (factorMatrix (n := 1) (fun _ ↦ A) (fun _ ↦ b) ^ r₁) ^ r₂ := pow_mul _ r₁ r₂
        rw [factorMatrix_pow, factorMatrix_pow, factorMatrix_pow, factorMatrix_eq_iff] at hmat
        funext q
        have hq := hmat.2 (fun _ ↦ q)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Pi.smul_apply] at hq
        exact hq.symm
      have hinv_eq : (fun q ↦ ∑ s ∈ Finset.range (((k : ZMod p) * b)⁻¹).val,
          Ak (q - (s : ZMod p) * ((k : ZMod p) * b))) =
          fun q ↦ ∑ t ∈ Finset.range (b⁻¹).val, A (q - (t : ZMod p) * b) := by
        have hmod_eq : (k * (((k : ZMod p) * b)⁻¹).val) % p = (b⁻¹).val := by
          have hz : ((k * (((k : ZMod p) * b)⁻¹).val : ℕ) : ZMod p) = b⁻¹ := by
            push_cast
            rw [ZMod.natCast_zmod_val, mul_inv, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
          have hv := congr_arg ZMod.val hz; rwa [ZMod.val_natCast] at hv
        exact (hpow_comp k _).trans ((hrem _).trans (by rw [hmod_eq]))
      have hphi_formula : ∀ (F : ZMod p → ZMod (p ^ m)) (u : ZMod p), u ≠ 0 →
          let Finv : ZMod p → ZMod (p ^ m) :=
            fun q ↦ ∑ s ∈ Finset.range (u⁻¹).val, F (q - (s : ZMod p) * u)
          phi1Coords F u =
            (u * nu10 Finv - (2 : ZMod p)⁻¹ * u * (u - 1) * nu11 Finv, u * nu11 Finv, u) := by
        intro F u hu0 Finv
        by_cases hu1 : u = 1
        · subst hu1
          have h1v : (1 : ZMod p).val = 1 := ZMod.val_one p
          have hF : Finv = F := funext fun q ↦ by simp [Finv, h1v]
          simp [phi1Coords, hF]
        · simp only [phi1Coords, hu0, hu1, ↓reduceIte, tri_cast_zmod hodd u.val,
            ZMod.natCast_zmod_val, Finv]
      rw [hphi_formula Ak ((k : ZMod p) * b) hu]; simp only [hinv_eq]
      dsimp only [res]; rw [hphi_formula A b hb0, tri_cast_zmod hodd k]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring

/-- **Repaired `n = 1` Theorem (`thm:Markus-paper`)**: For any odd prime `p`, `m ≥ 1`, and any
two `p`-torsion elements `M, N ∈ E₁(p^m)` whose commutator equals `J^κ` for some `κ : ZMod p`
(in particular for all commuting `p`-torsion pairs `κ = 0`), `phi1 (M * N) = phi1 M * phi1 N`. -/
theorem phi1_mul_of_commutator_eq_centralJ_pow {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p)
    (hm : 1 ≤ m) (A B : ZMod p → ZMod (p ^ m))
    (hA : ∑ q : ZMod p, A q = 0) (hB : ∑ q : ZMod p, B q = 0) (b c : ZMod p)
    (hM : (mkMod (n := 1) hodd (fun _ ↦ A) (fun _ ↦ hA) (fun _ ↦ b)) ^ p = 1)
    (hN : (mkMod (n := 1) hodd (fun _ ↦ B) (fun _ ↦ hB) (fun _ ↦ c)) ^ p = 1)
    (κ : ZMod p) (hcomm : ∀ q : ZMod p, (A q + B (q - b)) - (B q + A (q - c)) =
      embedPhase (m := m) κ) :
    phi1 hodd (mkMod (n := 1) hodd (fun _ ↦ A) (fun _ ↦ hA) (fun _ ↦ b) *
      mkMod (n := 1) hodd (fun _ ↦ B) (fun _ ↦ hB) (fun _ ↦ c)) =
      phi1 hodd (mkMod (n := 1) hodd (fun _ ↦ A) (fun _ ↦ hA) (fun _ ↦ b)) *
      phi1 hodd (mkMod (n := 1) hodd (fun _ ↦ B) (fun _ ↦ hB) (fun _ ↦ c)) := by
  have htorM : ∀ q, ∑ t ∈ Finset.range p, A (q - (t : ZMod p) * b) = 0 := fun q ↦ by
    simpa [Finset.univ_unique, Fin.default_eq_zero] using
      (pow_prime_eq_one_iff hodd _ _ _).mp hM (fun _ ↦ q)
  have htorN : ∀ q, ∑ t ∈ Finset.range p, B (q - (t : ZMod p) * c) = 0 := fun q ↦ by
    simpa [Finset.univ_unique, Fin.default_eq_zero] using
      (pow_prime_eq_one_iff hodd _ _ _).mp hN (fun _ ↦ q)
  have hAB : ∑ q : ZMod p, (A q + B (q - b)) = 0 := by
    rw [Finset.sum_add_distrib, hA, zero_add, sum_subRight_eq, hB]
  rw [show mkMod (n := 1) hodd (fun _ ↦ A) (fun _ ↦ hA) (fun _ ↦ b) *
      mkMod (n := 1) hodd (fun _ ↦ B) (fun _ ↦ hB) (fun _ ↦ c) =
      mkMod (n := 1) hodd (fun _ ↦ fun q ↦ A q + B (q - b)) (fun _ ↦ hAB) (fun _ ↦ b + c) by
      rw [mkMod_mul, mkMod_eq_iff]; exact ⟨rfl, fun _ ↦ rfl⟩,
    phi1_mkMod, phi1_mkMod, phi1_mkMod, mkPlus_mul, mkPlus_eq_iff]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hzero_affine : ∀ (X : ZMod p → ZMod (p ^ m)) (v κ' : ZMod p),
      v ≠ 0 → (∀ q, X q - X (q - v) = embedPhase (m := m) κ') → (∀ q, p • X q = 0) →
      ∀ q : ZMod p, X q = embedPhase (m := m) (nu10 X + (κ' * v⁻¹) * q) := by
    intro X v κ' hv hstep hpX
    have hiter : ∀ t : ℕ, X ((t : ZMod p) * v) = X 0 + t • embedPhase (m := m) κ' := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have hs := hstep (((t + 1 : ℕ) : ZMod p) * v)
        rw [show ((t + 1 : ℕ) : ZMod p) * v - v = (t : ZMod p) * v by push_cast; ring] at hs
        rw [succ_nsmul]; linear_combination hs + ih
    intro q; have hq := hiter (q * v⁻¹).val
    rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hv] at hq
    rw [hq, ← topDigit_eq_of_p_nsmul hm (hpX 0), nsmul_embedPhase hm, ZMod.natCast_zmod_val,
      ← embedPhase_add hm]; congr 1; simp only [nu10]; ring
  by_cases hb0 : b = 0
  · subst hb0
    have hpA : ∀ q, p • A q = 0 := fun q ↦ by simpa [Finset.sum_const] using htorM q
    by_cases hc0 : c = 0
    · subst hc0
      simp only [phi1Coords, add_zero, sub_zero, mul_zero, ↓reduceIte, nu10, nu11,
        topDigit_add_of_p_nsmul hm (hpA _)]
      refine ⟨trivial, funext fun _ ↦ ?_, funext fun _ ↦ by simp⟩
      simp only [Pi.add_apply]; rw [← neg_add, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
    · have hA_aff : A = fun q ↦ embedPhase (m := m) (nu10 A + (κ * c⁻¹) * q) :=
        funext (hzero_affine A c κ hc0 (fun q ↦ by
          have h := hcomm q; rw [sub_zero] at h; linear_combination h) hpA)
      rw [show (fun q ↦ A q + B (q - 0)) =
          fun q ↦ embedPhase (m := m) (nu10 A + (κ * c⁻¹) * q) + B q by
          funext q; rw [sub_zero, congr_fun hA_aff q],
        zero_add, phi1Coords_add_embedPhase hodd hm]
      have hnu : nu11 A = κ * c⁻¹ := by conv_lhs => rw [hA_aff]; exact nu11_affine hodd hm ..
      rw [show phi1Coords A 0 = (nu10 A, nu11 A, 0) by simp [phi1Coords], hnu]
      refine ⟨by ring, funext fun _ ↦ by simp,
        funext fun _ ↦ by simp [phi1Coords_snd_snd]⟩
  · by_cases hc0 : c = 0
    · subst hc0
      have hpB : ∀ q, p • B q = 0 := fun q ↦ by simpa [Finset.sum_const] using htorN q
      have hB_aff : B = fun q ↦ embedPhase (m := m) (nu10 B + (-κ * b⁻¹) * q) :=
        funext (hzero_affine B b (-κ) hb0 (fun q ↦ by
          have h := hcomm q; rw [sub_zero] at h; rw [embedPhase_neg hm]; linear_combination -h) hpB)
      rw [show (fun q ↦ A q + B (q - b)) =
          fun q ↦ embedPhase (m := m) ((nu10 B - (-κ * b⁻¹) * b) + (-κ * b⁻¹) * q) + A q by
          funext q; rw [add_comm, congr_fun hB_aff (q - b)]; congr 2; ring,
        add_zero, phi1Coords_add_embedPhase hodd hm]
      have hnu : nu11 B = -κ * b⁻¹ := by conv_lhs => rw [hB_aff]; exact nu11_affine hodd hm ..
      rw [show phi1Coords B 0 = (nu10 B, nu11 B, 0) by simp [phi1Coords], hnu, phi1Coords_snd_snd]
      refine ⟨by ring, funext fun _ ↦ by simp [add_comm], funext fun _ ↦ by simp⟩
    · let k : ℕ := (c * b⁻¹).val
      have hk_eq : (k : ZMod p) * b = c := by rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hb0]
      let Ak : ZMod p → ZMod (p ^ m) := fun q ↦ ∑ t ∈ Finset.range k, A (q - (t : ZMod p) * b)
      let E : ZMod p → ZMod (p ^ m) := fun q ↦ B q - Ak q
      have hAk_step : ∀ q : ZMod p, Ak q - Ak (q - b) = A q - A (q - c) := fun q ↦ by
        simp only [Ak]
        rw [Finset.sum_congr rfl fun (t : ℕ) _ ↦ show A (q - b - (t : ZMod p) * b) =
            A (q - ((t + 1 : ℕ) : ZMod p) * b) by congr 1; push_cast; ring]
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · simp [hk0] at hk_eq; exact (hc0 hk_eq.symm).elim
        · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
          rw [← hk_eq, hk', Finset.sum_range_succ', Finset.sum_range_succ]; simp
      have hE_step : ∀ q : ZMod p, E q - E (q - b) = embedPhase (m := m) (-κ) := fun q ↦ by
        have h1 := hcomm q; have h2 := hAk_step q; rw [embedPhase_neg hm]
        simp only [E]; linear_combination -h1 - h2
      have hE_sum : ∑ q : ZMod p, E q = 0 := by
        simp only [E, Finset.sum_sub_distrib, hB, zero_sub, neg_eq_zero, Ak]
        rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun t _ ↦ by rw [sum_subRight_eq, hA]
      have hE_aff := hzero_affine E b (-κ) hb0 hE_step
        (shift_zero_torsion_of_const_step hodd E hE_sum hb0 _ (p_nsmul_embedPhase hm (-κ)) hE_step)
      have hB_eq : B = fun q ↦ embedPhase (m := m) (nu10 E + (-κ * b⁻¹) * q) + Ak q :=
        funext fun q ↦ by have := hE_aff q; simp only [E] at this; linear_combination this
      have hAB_eq : (fun q ↦ A q + B (q - b)) =
          fun q ↦ embedPhase (m := m) ((nu10 E - (-κ * b⁻¹) * b) + (-κ * b⁻¹) * q) +
            ∑ t ∈ Finset.range (k + 1), A (q - (t : ZMod p) * b) := funext fun q ↦ by
        rw [congr_fun hB_eq (q - b), Finset.sum_range_succ']
        have hshift : Ak (q - b) = ∑ t ∈ Finset.range k, A (q - ((t + 1 : ℕ) : ZMod p) * b) :=
          Finset.sum_congr rfl fun (t : ℕ) _ ↦ by congr 1; push_cast; ring
        rw [hshift, Nat.cast_zero, zero_mul, sub_zero,
          show embedPhase (m := m) (nu10 E + (-κ * b⁻¹) * (q - b)) =
            embedPhase (m := m) ((nu10 E - (-κ * b⁻¹) * b) + (-κ * b⁻¹) * q) by congr 1; ring]
        ring
      have hbc_eq : b + c = ((k + 1 : ℕ) : ZMod p) * b := by push_cast; rw [← hk_eq]; ring
      have hphiB : phi1Coords B c =
          (nu10 E + (k : ZMod p) * (phi1Coords A b).1 -
            ((k * (k - 1) / 2 : ℕ) : ZMod p) * ((phi1Coords A b).2.1 * b),
           -κ * b⁻¹ + (k : ZMod p) * (phi1Coords A b).2.1, (k : ZMod p) * b) := by
        conv_lhs => rw [hB_eq, ← hk_eq]
        rw [phi1Coords_add_embedPhase hodd hm, phi1Coords_pow hodd hm A b htorM k]
        simp only [add_sub_assoc]
      have h2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
        mul_inv_cancel₀ ((ZMod.isUnit_iff_coprime 2 p).mpr hodd.coprime_two_left).ne_zero
      rw [hAB_eq, hbc_eq, phi1Coords_add_embedPhase hodd hm,
        phi1Coords_pow hodd hm A b htorM (k + 1), hphiB,
        tri_cast_zmod hodd (k + 1), tri_cast_zmod hodd k, phi1Coords_snd_snd]
      refine ⟨by push_cast; linear_combination -(b * (k : ZMod p) * (phi1Coords A b).2.1) * h2,
        funext fun _ ↦ by simp only [Pi.add_apply]; push_cast; ring,
        funext fun _ ↦ by simp only [Pi.add_apply]; push_cast; ring⟩

/-! ### Section 6: Unconditional `Grp_(p)`-morphism `ψ_n : E_n(p^m)_(p) → ZMod p` -/

/-- Coordinate-level global Wigner functional `ψ_n` on `(A, b)` for `E_n(p^m)_(p)`. -/
noncomputable def psiNCoords {p m n : ℕ} [Fact (Nat.Prime p)] (A : Fin n → ZMod p → ZMod (p ^ m))
    (b : Fin n → ZMod p) : ZMod p :=
  topDigit (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i = 0), A i 0) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i ≠ 0),
      let r := phi1Coords (A i) (b i)
      wignerE1 r.1 r.2.1 r.2.2

/-- Gauge invariance of `psiNCoords` on `E_n(p^m)`. -/
theorem psiNCoords_gauge_invariant {p m n : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (hm : 1 ≤ m)
    (A B : Fin n → ZMod p → ZMod (p ^ m))
    (hA : ∀ i, ∑ q : ZMod p, A i q = 0) (hB : ∀ i, ∑ q : ZMod p, B i q = 0)
    (b : Fin n → ZMod p) (δ : Fin n → ZMod (p ^ m)) (hδ : ∑ i : Fin n, δ i = 0)
    (hAB : ∀ i q, B i q = A i q + δ i) :
    psiNCoords B b = psiNCoords A b := by
  have hpδ : ∀ i : Fin n, p • δ i = 0 := fun i ↦ by
    have h1 := hB i
    simp_rw [hAB i, Finset.sum_add_distrib, hA i, zero_add, Finset.sum_const, Finset.card_univ,
      ZMod.card p] at h1
    exact h1
  have hsum_top : ∑ i : Fin n, topDigit (δ i) = 0 := embedPhase_injective (p := p) (m := m) hm <| by
    rw [embedPhase_sum hm, embedPhase_zero]
    exact (Finset.sum_congr rfl fun i _ ↦ topDigit_eq_of_p_nsmul hm (hpδ i)).trans hδ
  have hnz : ∀ i : Fin n, b i ≠ 0 →
      (let r := phi1Coords (B i) (b i); wignerE1 r.1 r.2.1 r.2.2) =
      (let r := phi1Coords (A i) (b i); wignerE1 r.1 r.2.1 r.2.2) + topDigit (δ i) := fun i _ ↦ by
    rw [show B i = fun q ↦ embedPhase (m := m) (topDigit (δ i) + 0 * q) + A i q by
        funext q; rw [hAB i q, zero_mul, add_zero, topDigit_eq_of_p_nsmul hm (hpδ i), add_comm],
      phi1Coords_add_embedPhase hodd hm]
    simp only [wignerE1, zero_add, phi1Coords_snd_snd]; ring
  have hsum_z : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i = 0), B i 0 =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i = 0), δ i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i = 0), A i 0) := by
    simp_rw [hAB, Finset.sum_add_distrib]; rw [add_comm]
  have hpδ_sum : p • (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i = 0), δ i) = 0 := by
    rw [Finset.smul_sum]; exact Finset.sum_eq_zero fun i _ ↦ hpδ i
  have htop_δsum : topDigit (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i = 0), δ i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i = 0), topDigit (δ i) := by
    rw [show ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i = 0), δ i = embedPhase (m := m)
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i = 0), topDigit (δ i)) by
        rw [embedPhase_sum hm]; exact Finset.sum_congr rfl fun i _ ↦
          (topDigit_eq_of_p_nsmul hm (hpδ i)).symm,
      topDigit_embedPhase hm]
  rw [psiNCoords, psiNCoords, hsum_z, topDigit_add_of_p_nsmul hm hpδ_sum, htop_δsum,
    Finset.sum_congr rfl fun i hi ↦ hnz i (Finset.mem_filter.mp hi).2, Finset.sum_add_distrib]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ b i = 0)
    (fun i ↦ topDigit (δ i))
  linear_combination hpart + hsum_top

/-- Unconditional global `Grp_(p)`-morphism `ψ_n : E_n(p^m) → ZMod p` (well-defined on all of
`E_n(p^m)` and additive on commuting `p`-torsion pairs, `cor:Markus-solution`). -/
noncomputable def psiN {p m n : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p)
    (M : WeylHeisenbergMod p m n hodd) : ZMod p :=
  let hM := exists_mkMod M
  let A := Classical.choose hM
  let b := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
  psiNCoords A b

theorem psiN_mkMod {p m n : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (hm : 1 ≤ m)
    (A : Fin n → ZMod p → ZMod (p ^ m)) (hA : ∀ i, ∑ q : ZMod p, A i q = 0)
    (b : Fin n → ZMod p) :
    psiN hodd (mkMod hodd A hA b) = psiNCoords A b := by
  let M := mkMod hodd A hA b
  have hA' := Classical.choose_spec (exists_mkMod M)
  have heq : M = mkMod hodd (Classical.choose (exists_mkMod M)) (Classical.choose hA')
      (Classical.choose (Classical.choose_spec hA')) :=
    Classical.choose_spec (Classical.choose_spec hA')
  rw [mkMod_eq_iff_gauge] at heq; obtain ⟨hb, δ, hδ, hAB⟩ := heq
  dsimp only [psiN]; rw [← hb]
  exact psiNCoords_gauge_invariant hodd hm A _ hA (Classical.choose hA') b δ hδ hAB

theorem psiN_one {p m n : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (hm : 1 ≤ m) :
    psiN hodd (1 : WeylHeisenbergMod p m n hodd) = 0 := by
  rw [← mkMod_one hodd, psiN_mkMod hodd hm]; simp [psiNCoords]

theorem psiN_centralJ {p m n : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    psiN hodd (centralJ (p := p) (m := m) (n := n) hodd hm hn) = 1 := by
  rw [centralJ_def]
  rw [psiN_mkMod hodd hm]
  simp only [psiNCoords, Pi.zero_apply, ne_eq, not_true_eq_false, Finset.filter_false,
    Finset.sum_empty, add_zero, Finset.filter_true]
  have hsum := sum_affineFactorPhase_eval (p := p) (m := m) (n := n) hm hn 1 0 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hsum
  rw [hsum, topDigit_embedPhase hm]

private theorem pow_mul_of_commutator_central {G : Type*} [Group G] {a b z : G}
    (hzA : Commute z a) (hzB : Commute z b) (hswap : a * b = z * (b * a)) (k : ℕ) :
    (a * b) ^ k = z ^ (k * (k + 1) / 2) * (b ^ k * a ^ k) := by
  have hmove : ∀ r : ℕ, a * b ^ r = z ^ r * (b ^ r * a) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ', ← mul_assoc, hswap, mul_assoc z, mul_assoc b, ihr]
      have hcz : b * z ^ r = z ^ r * b := (hzB.pow_left r).symm.eq
      calc z * (b * (z ^ r * (b ^ r * a)))
          = z * ((b * z ^ r) * (b ^ r * a)) := by simp only [mul_assoc]
        _ = z * ((z ^ r * b) * (b ^ r * a)) := by rw [hcz]
        _ = z ^ (r + 1) * (b * b ^ r * a) := by rw [pow_succ']; group
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih]
    have hcz : a * b * z ^ (k * (k + 1) / 2) = z ^ (k * (k + 1) / 2) * (a * b) :=
      ((hzA.mul_right hzB).pow_left _).symm.eq
    have htri : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    calc a * b * (z ^ (k * (k + 1) / 2) * (b ^ k * a ^ k))
        = z ^ (k * (k + 1) / 2) * (a * (b * b ^ k) * a ^ k) := by
          rw [← mul_assoc, hcz]; simp only [mul_assoc]
      _ = z ^ (k * (k + 1) / 2) * ((z ^ (k + 1) * (b ^ (k + 1) * a)) * a ^ k) := by
          rw [← pow_succ', hmove (k + 1)]
      _ = z ^ ((k + 1) * (k + 1 + 1) / 2) * (b ^ (k + 1) * a ^ (k + 1)) := by
          rw [htri, pow_add, pow_succ']; group

private theorem topDigit_sum_add_of_p_nsmul {p m : ℕ} [NeZero p] (hm : 1 ≤ m) {ι : Type*}
    (s : Finset ι) (f : ι → ZMod (p ^ m)) (hf : ∀ i ∈ s, p • f i = 0) :
    topDigit (∑ i ∈ s, f i) = ∑ i ∈ s, topDigit (f i) := by
  rw [show ∑ i ∈ s, f i = embedPhase (m := m) (∑ i ∈ s, topDigit (f i)) by
      rw [embedPhase_sum hm]
      exact Finset.sum_congr rfl fun i hi ↦ (topDigit_eq_of_p_nsmul hm (hf i hi)).symm,
    topDigit_embedPhase hm]

/-- **Main Global Homomorphism Theorem (`cor:Markus-solution`)**: For every odd prime `p`,
`m ≥ 1`, `n ≥ 1`, and any two commuting `p`-torsion elements `M, N ∈ E_n(p^m)`,
`psiN (M * N) = psiN M + psiN N`. -/
theorem psiN_mul_of_commute {p m n : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (hm : 1 ≤ m)
    (M N : WeylHeisenbergMod p m n hodd) (hM : M ^ p = 1) (hN : N ^ p = 1)
    (hcomm : Commute M N) :
    psiN hodd (M * N) = psiN hodd M + psiN hodd N := by
  obtain ⟨A, hA, b, rfl⟩ := exists_mkMod M
  obtain ⟨B, hB, c, rfl⟩ := exists_mkMod N
  rw [mkMod_mul, psiN_mkMod hodd hm, psiN_mkMod hodd hm, psiN_mkMod hodd hm]
  obtain ⟨hconst, hkp, hsumκ⟩ := commute_coord_const hodd A B hA hB b c hcomm
  let κ : Fin n → ZMod p := fun i ↦ topDigit ((A i 0 + B i (0 - b i)) - (B i 0 + A i (0 - c i)))
  have hκ_eq : ∀ i, embedPhase (m := m) (κ i) =
      (A i 0 + B i (0 - b i)) - (B i 0 + A i (0 - c i)) := fun i ↦ topDigit_eq_of_p_nsmul hm (hkp i)
  have hsumκ_p : ∑ i : Fin n, κ i = 0 := embedPhase_injective (p := p) (m := m) hm <| by
    rw [embedPhase_sum hm, embedPhase_zero]; simp_rw [hκ_eq]; exact hsumκ
  have hphi_snd : ∀ (F : ZMod p → ZMod (p ^ m)) (s : ZMod p), (phi1Coords F s).2.2 = s :=
    phi1Coords_snd_snd (p := p) (m := m)
  have hMNi_pow : ∀ i : Fin n, b i ≠ 0 ∨ c i ≠ 0 →
      (mkMod (n := 1) hodd (fun _ ↦ A i) (fun _ ↦ hA i) (fun _ ↦ b i) *
        mkMod (n := 1) hodd (fun _ ↦ B i) (fun _ ↦ hB i) (fun _ ↦ c i)) ^ p = 1 := by
    intro i hi
    obtain ⟨hMi, hNi⟩ := commute_factor_pow_prime_eq_one hodd A B hA hB b c hcomm i hi
    let Mi := mkMod (n := 1) hodd (fun _ ↦ A i) (fun _ ↦ hA i) (fun _ ↦ b i)
    let Ni := mkMod (n := 1) hodd (fun _ ↦ B i) (fun _ ↦ hB i) (fun _ ↦ c i)
    let Jk := (centralJ (p := p) (m := m) (n := 1) hodd hm (by omega)) ^ (κ i).val
    have hJk_comm : ∀ X, Commute Jk X := fun X ↦
      (Commute.symm <|
        Subgroup.mem_center_iff.mp (centralJ_mem_center hodd hm (by omega)) X).pow_left _
    have hJk_p : Jk ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, centralJ_pow_prime, one_pow]
    have hJk_eq : Jk = mkMod (n := 1) hodd (affineFactorPhase (m := m) (by omega) (κ i) 0)
        (fun j ↦ sum_affineFactorPhase hodd hm (by omega) (κ i) 0 j) 0 := by
      dsimp only [Jk]; rw [centralJ_def, mkMod_pow, mkMod_eq_iff]
      refine ⟨by funext; simp, fun q ↦ ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_const,
        Finset.card_range, affineFactorPhase_apply, Pi.zero_apply, zero_mul, add_zero,
        nsmul_embedPhase hm, ZMod.natCast_zmod_val]
      simp
    have hswap : Mi * Ni = Jk * (Ni * Mi) := by
      dsimp only [Mi, Ni]
      rw [hJk_eq, mkMod_mul, mkMod_mul, mkMod_mul, mkMod_eq_iff]
      refine ⟨by funext; simp [add_comm], fun q ↦ ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        affineFactorPhase_apply, Pi.zero_apply, zero_mul, add_zero, sub_zero]
      rw [show (if (0 : Fin 1) = ⟨0, by omega⟩ then κ i else 0) = κ i by simp, hκ_eq i]
      linear_combination hconst i (q 0)
    obtain ⟨s, hs⟩ := hodd
    have hdiv : p * (p + 1) / 2 = p * (s + 1) := by
      rw [show p + 1 = 2 * (s + 1) by omega, show p * (2 * (s + 1)) = 2 * (p * (s + 1)) by ring,
        Nat.mul_div_right _ (by omega : 0 < 2)]
    rw [pow_mul_of_commutator_central (hJk_comm Mi) (hJk_comm Ni) hswap p, hdiv, pow_mul, hJk_p,
      one_pow, hNi, hMi, one_mul, one_mul]
  have hfac : ∀ i : Fin n, b i ≠ 0 ∨ c i ≠ 0 →
      (let rM := phi1Coords (A i) (b i)
       let rN := phi1Coords (B i) (c i)
       let rMN := phi1Coords (fun q ↦ A i q + B i (q - b i)) (b i + c i)
       wignerE1 rMN.1 rMN.2.1 rMN.2.2 =
         wignerE1 rM.1 rM.2.1 rM.2.2 + wignerE1 rN.1 rN.2.1 rN.2.2 + (2 : ZMod p)⁻¹ * κ i) := by
    intro i hi
    obtain ⟨hMi, hNi⟩ := commute_factor_pow_prime_eq_one hodd A B hA hB b c hcomm i hi
    have hphi1 := phi1_mul_of_commutator_eq_centralJ_pow hodd hm (A i) (B i) (hA i) (hB i)
      (b i) (c i) hMi hNi (κ i) (fun q ↦ by rw [hκ_eq i]; exact hconst i q)
    have hphi2 := phi1_mul_of_commutator_eq_centralJ_pow hodd hm (B i) (A i) (hB i) (hA i)
      (c i) (b i) hNi hMi (-κ i) (fun q ↦ by
        rw [embedPhase_neg hm, hκ_eq i]; linear_combination -(hconst i q))
    have hABi : ∑ q : ZMod p, (A i q + B i (q - b i)) = 0 := by
      rw [Finset.sum_add_distrib, hA i, zero_add, sum_subRight_eq, hB i]
    have hBAi : ∑ q : ZMod p, (B i q + A i (q - c i)) = 0 := by
      rw [Finset.sum_add_distrib, hB i, zero_add, sum_subRight_eq, hA i]
    rw [show mkMod (n := 1) hodd (fun _ ↦ A i) (fun _ ↦ hA i) (fun _ ↦ b i) *
        mkMod (n := 1) hodd (fun _ ↦ B i) (fun _ ↦ hB i) (fun _ ↦ c i) =
        mkMod (n := 1) hodd (fun _ ↦ fun q ↦ A i q + B i (q - b i)) (fun _ ↦ hABi)
          (fun _ ↦ b i + c i) by rw [mkMod_mul, mkMod_eq_iff]; exact ⟨rfl, fun _ ↦ rfl⟩,
      phi1_mkMod, phi1_mkMod, phi1_mkMod, mkPlus_mul, mkPlus_eq_iff] at hphi1
    rw [show mkMod (n := 1) hodd (fun _ ↦ B i) (fun _ ↦ hB i) (fun _ ↦ c i) *
        mkMod (n := 1) hodd (fun _ ↦ A i) (fun _ ↦ hA i) (fun _ ↦ b i) =
        mkMod (n := 1) hodd (fun _ ↦ fun q ↦ B i q + A i (q - c i)) (fun _ ↦ hBAi)
          (fun _ ↦ c i + b i) by rw [mkMod_mul, mkMod_eq_iff]; exact ⟨rfl, fun _ ↦ rfl⟩,
      phi1_mkMod, phi1_mkMod, phi1_mkMod, mkPlus_mul, mkPlus_eq_iff] at hphi2
    have h1c : (phi1Coords (fun q ↦ A i q + B i (q - b i)) (b i + c i)).1 =
        (phi1Coords (A i) (b i)).1 + (phi1Coords (B i) (c i)).1 -
          (phi1Coords (B i) (c i)).2.1 * b i := by
      simpa [Finset.univ_unique, Fin.default_eq_zero, hphi_snd] using hphi1.1
    have h1d : (phi1Coords (fun q ↦ A i q + B i (q - b i)) (b i + c i)).2.1 =
        (phi1Coords (A i) (b i)).2.1 + (phi1Coords (B i) (c i)).2.1 := by
      simpa using congr_fun hphi1.2.1 0
    have h2c : (phi1Coords (fun q ↦ B i q + A i (q - c i)) (c i + b i)).1 =
        (phi1Coords (B i) (c i)).1 + (phi1Coords (A i) (b i)).1 -
          (phi1Coords (A i) (b i)).2.1 * c i := by
      simpa [Finset.univ_unique, Fin.default_eq_zero, hphi_snd] using hphi2.1
    have hrel := phi1Coords_add_embedPhase hodd hm
      (fun q ↦ B i q + A i (q - c i)) (κ i) 0 (b i + c i)
    rw [show (fun q ↦ embedPhase (m := m) (κ i + 0 * q) + (B i q + A i (q - c i))) =
        fun q ↦ A i q + B i (q - b i) by
        funext q; rw [zero_mul, add_zero, hκ_eq i]; linear_combination -(hconst i q)] at hrel
    have hrel1 : (phi1Coords (fun q ↦ A i q + B i (q - b i)) (b i + c i)).1 =
        κ i + (phi1Coords (fun q ↦ B i q + A i (q - c i)) (c i + b i)).1 := by
      rw [add_comm (c i) (b i)]; exact congr_arg Prod.fst hrel
    have hsymp : (phi1Coords (A i) (b i)).2.1 * c i - (phi1Coords (B i) (c i)).2.1 * b i = κ i := by
      linear_combination h1c.symm + hrel1 + h2c
    dsimp only; rw [wignerE1, wignerE1, wignerE1, h1c, h1d, hphi_snd, hphi_snd, hphi_snd]
    have h2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
      mul_inv_cancel₀ ((ZMod.isUnit_iff_coprime 2 p).mpr hodd.coprime_two_left).ne_zero
    rw [← hsymp]
    linear_combination ((phi1Coords (B i) (c i)).2.1 * b i) * h2
  have hp_zero : ∀ (F : Fin n → ZMod p → ZMod (p ^ m)) (hF : ∀ i, ∑ q, F i q = 0)
      (s : Fin n → ZMod p), (mkMod hodd F hF s) ^ p = 1 →
      p • (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s i = 0), F i 0) = 0 := by
    intro F hF s hs
    have h0 := (pow_prime_eq_one_iff hodd F hF s).mp hs 0
    simp only [Pi.zero_apply] at h0; rw [Finset.sum_comm] at h0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ s i = 0)] at h0
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s i = 0),
        ∑ t ∈ Finset.range p, F i (0 - (t : ZMod p) * s i) =
        p • ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s i = 0), F i 0 := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬s i = 0),
        ∑ t ∈ Finset.range p, F i (0 - (t : ZMod p) * s i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        factor_orbit_sum_eq_zero_of_shift_ne_zero (F i) (hF i) (Finset.mem_filter.mp hi).2 0
    rw [h1, h2, add_zero] at h0; exact h0
  have hp_Mzero := hp_zero A hA b hM; have hp_Nzero := hp_zero B hB c hN
  have hp_A01 : ∀ i : Fin n, b i = 0 → c i ≠ 0 → p • A i 0 = 0 := fun i hbi hci ↦ by
    have hMi := (commute_factor_pow_prime_eq_one hodd A B hA hB b c hcomm i (Or.inr hci)).1
    rw [show (fun _ : Fin 1 ↦ b i) = 0 by funext; exact hbi,
      pow_prime_eq_one_of_shift_zero_iff] at hMi
    simpa [Finset.univ_unique, Fin.default_eq_zero] using hMi 0
  have hp_B10 : ∀ i : Fin n, b i ≠ 0 → c i = 0 → p • B i 0 = 0 := fun i hbi hci ↦ by
    have hNi := (commute_factor_pow_prime_eq_one hodd A B hA hB b c hcomm i (Or.inl hbi)).2
    rw [show (fun _ : Fin 1 ↦ c i) = 0 by funext; exact hci,
      pow_prime_eq_one_of_shift_zero_iff] at hNi
    simpa [Finset.univ_unique, Fin.default_eq_zero] using hNi 0
  have hp_AB11z : ∀ i : Fin n, b i ≠ 0 → c i ≠ 0 → b i + c i = 0 →
      p • (A i 0 + B i (0 - b i)) = 0 := fun i hbi _ hbc ↦ by
    have hMNi := hMNi_pow i (Or.inl hbi)
    rw [mkMod_mul, show (fun _ : Fin 1 ↦ b i) + (fun _ : Fin 1 ↦ c i) = 0 by
      funext; exact hbc, pow_prime_eq_one_of_shift_zero_iff] at hMNi
    simpa [Finset.univ_unique, Fin.default_eq_zero] using hMNi 0
  let S00 := Finset.univ.filter (fun i : Fin n ↦ b i = 0 ∧ c i = 0)
  let S01 := Finset.univ.filter (fun i : Fin n ↦ b i = 0 ∧ c i ≠ 0)
  let S10 := Finset.univ.filter (fun i : Fin n ↦ b i ≠ 0 ∧ c i = 0)
  let S11z := Finset.univ.filter (fun i : Fin n ↦ b i ≠ 0 ∧ c i ≠ 0 ∧ b i + c i = 0)
  have hM_zp : Finset.univ.filter (fun i : Fin n ↦ b i = 0) = S00 ∪ S01 := by
    ext i
    simp only [S00, S01, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hM_zd : Disjoint S00 S01 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
  have hN_zp : Finset.univ.filter (fun i : Fin n ↦ c i = 0) = S00 ∪ S10 := by
    ext i
    simp only [S00, S10, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hN_zd : Disjoint S00 S10 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  have hMN_zp : Finset.univ.filter (fun i : Fin n ↦ (b + c) i = 0) = S00 ∪ S11z := by
    ext i; simp only [S00, S11z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Pi.add_apply]
    constructor
    · intro hbc; by_cases hb : b i = 0
      · exact Or.inl ⟨hb, by simpa [hb] using hbc⟩
      · exact Or.inr ⟨hb, fun hc ↦ hb (by simpa [hc] using hbc), hbc⟩
    · rintro (⟨hb, hc⟩ | ⟨_, _, hbc⟩)
      · simp [hb, hc]
      · exact hbc
  have hMN_zd : Disjoint S00 S11z := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  have hp_S01 : p • (∑ i ∈ S01, A i 0) = 0 := by
    rw [Finset.smul_sum]; exact Finset.sum_eq_zero fun i hi ↦
      hp_A01 i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
  have hp_S10 : p • (∑ i ∈ S10, B i 0) = 0 := by
    rw [Finset.smul_sum]; exact Finset.sum_eq_zero fun i hi ↦
      hp_B10 i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
  have hp_S11z : p • (∑ i ∈ S11z, (A i 0 + B i (0 - b i))) = 0 := by
    rw [Finset.smul_sum]; exact Finset.sum_eq_zero fun i hi ↦
      hp_AB11z i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2.1
        (Finset.mem_filter.mp hi).2.2.2
  have hp_S00A : p • (∑ i ∈ S00, A i 0) = 0 := by
    rw [hM_zp, Finset.sum_union hM_zd, smul_add, hp_S01, add_zero] at hp_Mzero; exact hp_Mzero
  have hp_S00B : p • (∑ i ∈ S00, B i 0) = 0 := by
    rw [hN_zp, Finset.sum_union hN_zd, smul_add, hp_S10, add_zero] at hp_Nzero; exact hp_Nzero
  have htop_M : topDigit (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i = 0), A i 0) =
      topDigit (∑ i ∈ S00, A i 0) + ∑ i ∈ S01, topDigit (A i 0) := by
    rw [hM_zp, Finset.sum_union hM_zd, topDigit_add_of_p_nsmul hm hp_S00A,
      topDigit_sum_add_of_p_nsmul hm S01 _ fun i hi ↦
        hp_A01 i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2]
  have htop_N : topDigit (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c i = 0), B i 0) =
      topDigit (∑ i ∈ S00, B i 0) + ∑ i ∈ S10, topDigit (B i 0) := by
    rw [hN_zp, Finset.sum_union hN_zd, topDigit_add_of_p_nsmul hm hp_S00B,
      topDigit_sum_add_of_p_nsmul hm S10 _ fun i hi ↦
        hp_B10 i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2]
  have htop_MN : topDigit (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (b + c) i = 0),
      (A i 0 + B i (0 - b i))) =
      topDigit (∑ i ∈ S00, A i 0) + topDigit (∑ i ∈ S00, B i 0) +
        ∑ i ∈ S11z, topDigit (A i 0 + B i (0 - b i)) := by
    have hS00_eq : ∑ i ∈ S00, (A i 0 + B i (0 - b i)) =
        (∑ i ∈ S00, A i 0) + ∑ i ∈ S00, B i 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.1, sub_zero]
    rw [hMN_zp, Finset.sum_union hMN_zd, hS00_eq, add_comm ((∑ i ∈ S00, A i 0) + _),
      topDigit_add_of_p_nsmul hm hp_S11z, topDigit_add_of_p_nsmul hm hp_S00A,
      topDigit_sum_add_of_p_nsmul hm S11z _ fun i hi ↦
        hp_AB11z i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2.1
          (Finset.mem_filter.mp hi).2.2.2]; ring
  have hwig0 : ∀ F : ZMod p → ZMod (p ^ m),
      (let r := phi1Coords F 0; wignerE1 r.1 r.2.1 r.2.2) = topDigit (F 0) := fun _ ↦ by
    simp [phi1Coords, wignerE1, nu10]
  let Sact := Finset.univ.filter (fun i : Fin n ↦ b i ≠ 0 ∨ c i ≠ 0)
  have hκ_act : ∑ i ∈ Sact, κ i = 0 := by
    have hsub := Finset.sum_subset (Finset.filter_subset (fun i : Fin n ↦ b i ≠ 0 ∨ c i ≠ 0)
      Finset.univ) (f := κ) fun i _ hi ↦ by
      have h : b i = 0 ∧ c i = 0 := by
        simpa [Finset.mem_filter] using hi
      simp [κ, h.1, h.2, add_comm]
    exact hsub.trans hsumκ_p
  have hsum_act : ∑ i ∈ Sact,
      (let rMN := phi1Coords (fun q ↦ A i q + B i (q - b i)) (b i + c i)
       wignerE1 rMN.1 rMN.2.1 rMN.2.2) =
      (∑ i ∈ Sact, let rM := phi1Coords (A i) (b i); wignerE1 rM.1 rM.2.1 rM.2.2) +
      (∑ i ∈ Sact, let rN := phi1Coords (B i) (c i); wignerE1 rN.1 rN.2.1 rN.2.2) := by
    rw [← add_zero (_ + _), ← mul_zero (2 : ZMod p)⁻¹, ← hκ_act, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ hfac i (Finset.mem_filter.mp hi).2
  have hM_act : ∑ i ∈ Sact, (let rM := phi1Coords (A i) (b i); wignerE1 rM.1 rM.2.1 rM.2.2) =
      (∑ i ∈ S01, topDigit (A i 0)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i ≠ 0),
        (let rM := phi1Coords (A i) (b i); wignerE1 rM.1 rM.2.1 rM.2.2) := by
    rw [show Sact = S01 ∪ Finset.univ.filter (fun i : Fin n ↦ b i ≠ 0) by
        ext i
        simp only [Sact, S01, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto,
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.1)]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.1, hwig0]
  have hN_act : ∑ i ∈ Sact, (let rN := phi1Coords (B i) (c i); wignerE1 rN.1 rN.2.1 rN.2.2) =
      (∑ i ∈ S10, topDigit (B i 0)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0),
        (let rN := phi1Coords (B i) (c i); wignerE1 rN.1 rN.2.1 rN.2.2) := by
    rw [show Sact = S10 ∪ Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0) by
        ext i
        simp only [Sact, S10, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto,
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.2)]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.2, hwig0]
  have hMN_act : ∑ i ∈ Sact,
      (let rMN := phi1Coords (fun q ↦ A i q + B i (q - b i)) (b i + c i)
       wignerE1 rMN.1 rMN.2.1 rMN.2.2) =
      (∑ i ∈ S11z, topDigit (A i 0 + B i (0 - b i))) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (b + c) i ≠ 0),
        (let rMN := phi1Coords (fun q ↦ A i q + B i (q - b i)) ((b + c) i)
         wignerE1 rMN.1 rMN.2.1 rMN.2.2) := by
    have hpart : Sact = S11z ∪ Finset.univ.filter (fun i : Fin n ↦ (b + c) i ≠ 0) := by
      ext i; simp only [Sact, S11z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Pi.add_apply]
      constructor
      · intro h; by_cases hbc : b i + c i = 0
        · rcases h with hb | hc
          · exact Or.inl ⟨hb, fun hc0 ↦ hb (by simpa [hc0] using hbc), hbc⟩
          · exact Or.inl ⟨fun hb0 ↦ hc (by simpa [hb0] using hbc), hc, hbc⟩
        · exact Or.inr hbc
      · rintro (⟨hb, _, _⟩ | hbc)
        · exact Or.inl hb
        · by_contra h; push Not at h; exact hbc (by simp [h.1, h.2])
    rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.2.2)]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.2.2, hwig0]
  rw [psiNCoords, psiNCoords, psiNCoords, htop_MN, htop_M, htop_N]
  linear_combination hMN_act.symm + hsum_act + hM_act + hN_act


end WeylHeisenberg
