module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Engel
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic
public import PaperLib.Algebra.Lie.BoundedEngel.Defs
public import PaperLib.Algebra.Lie.BoundedEngel.Higgins
public import PaperLib.Algebra.Lie.BoundedEngel.TwoEngel
public import PaperLib.Algebra.Lie.Sandwich.Basic
public import PaperLib.GroupTheory.Exponent.AssociatedLieRingKostrik.EngelLieRing

@[expose] public section

/-!
# Associated Lie Rings, Engel Identities, and Kostrikin's Prime-Exponent Theorem

This module develops the canonical link between prime-exponent groups, their associated graded
Lie rings, bounded Engel identities in characteristic `p`, and local nilpotency results of
Kostrikin type.

## Main Results
- `zmodModuleOfNsmulZero` and `zmodLieAlgebraOfNsmulZero`: canonical `ZMod p`-Lie algebra
  structure on any `p`-torsion Lie ring.
- `associatedLieRing_charP_and_engel` and `associatedLieRing_ad_pow_eq_zero`: the associated
  graded Lie ring `L(G)` of a group of prime exponent `p` has characteristic dividing `p` and
  satisfies the `(p - 1)`-Engel identity `ad(x)^(p - 1) = 0`.
- `ad_pow_prime_isDerivation`: in characteristic `p`, the `p`-th power of an inner derivation
  `ad(x)^p` is again a derivation.
- `isNilpotent_of_isBoundedEngel_two` and `associatedLieRing_isNilpotent_of_exp_three`: every
  `2`-Engel Lie ring is nilpotent of class at most `3`, hence `L(G)` is nilpotent for every
  group of exponent `3`.
- `kostrikin_solvable_charP`, `kostrikin_small_prime_charP`, and
  `kostrikin_finiteDimensional_charP`: unconditional nilpotency and local nilpotency theorems
  for `(p - 1)`-Engel Lie algebras of prime characteristic `p`.
- `adSquareZero_triple_eq_zero_of_odd_prime`: Kostrikin's thin-sandwich identity
  `[a, [x, [a, y]]] = 0` for `ad`-square-zero elements in odd prime characteristic.
-/

namespace PaperLib.GroupTheory.Finite.ZelmanovBurnsideFdn.KostrikinLieRing

/-! ### Section 1: `ZMod p`-Lie Algebra Structure on `p`-Torsion Lie Rings -/

/-- If every element of an additive group is `p`-torsion, then `n • x` depends only on `n % p`. -/
lemma nsmul_eq_mod_nsmul {L : Type*} [AddCommGroup L] {p : ℕ}
    (hp : ∀ x : L, p • x = 0) (n : ℕ) (x : L) :
    n • x = (n % p) • x := by
  conv_lhs => rw [← Nat.div_add_mod n p]
  simp [add_nsmul, mul_nsmul, hp]

/-- Addition in `ZMod p` is compatible with scalar multiplication by `ZMod.val` on a `p`-torsion
additive group. -/
lemma zmodVal_add_nsmul {L : Type*} [AddCommGroup L] {p : ℕ} [NeZero p]
    (hp : ∀ x : L, p • x = 0) (a b : ZMod p) (x : L) :
    (a + b).val • x = a.val • x + b.val • x := by
  rw [ZMod.val_add, ← nsmul_eq_mod_nsmul hp, add_nsmul]

/-- Multiplication in `ZMod p` is compatible with scalar multiplication by `ZMod.val` on a
`p`-torsion additive group. -/
lemma zmodVal_mul_nsmul {L : Type*} [AddCommGroup L] {p : ℕ}
    (hp : ∀ x : L, p • x = 0) (a b : ZMod p) (x : L) :
    (a * b).val • x = a.val • (b.val • x) := by
  rw [ZMod.val_mul, ← nsmul_eq_mod_nsmul hp, Nat.mul_comm, mul_nsmul]

/-- The unit `1 : ZMod p` acts as the identity via `ZMod.val` on a `p`-torsion additive group. -/
lemma zmodVal_one_nsmul {L : Type*} [AddCommGroup L] {p : ℕ}
    (hp : ∀ x : L, p • x = 0) (x : L) :
    (1 : ZMod p).val • x = x := by
  rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, ← nsmul_eq_mod_nsmul hp 1 x, one_nsmul]

/-- Canonical `ZMod p`-module structure on any `p`-torsion additive commutative group. -/
@[instance_reducible]
def zmodModuleOfNsmulZero {L : Type*} [AddCommGroup L] {p : ℕ} [NeZero p]
    (hp : ∀ x : L, p • x = 0) : Module (ZMod p) L where
  smul c x := c.val • x
  one_smul x := zmodVal_one_nsmul hp x
  mul_smul a b x := zmodVal_mul_nsmul hp a b x
  smul_zero a := nsmul_zero a.val
  smul_add a x y := nsmul_add x y a.val
  add_smul a b x := zmodVal_add_nsmul hp a b x
  zero_smul x := by
    change (0 : ZMod p).val • x = 0
    simp

/-- Canonical `ZMod p`-Lie algebra structure on any `p`-torsion Lie ring. -/
@[instance_reducible]
def zmodLieAlgebraOfNsmulZero {L : Type*} [LieRing L] {p : ℕ} [NeZero p]
    (hp : ∀ x : L, p • x = 0) :
    letI := zmodModuleOfNsmulZero hp
    LieAlgebra (ZMod p) L :=
  letI := zmodModuleOfNsmulZero hp
  { lie_smul := fun c x y => lie_nsmul x y c.val }

/-! ### Section 2: Associated Graded Lie Ring of Prime-Exponent Groups -/

/-- The associated graded Lie ring `L(G)` of a group of prime exponent `p` is `p`-torsion and
satisfies the `(p - 1)`-Engel identity. -/
theorem associatedLieRing_charP_and_engel (G : Type*) [Group G] (p : ℕ)
    (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) :
    (∀ x : Group.LowerCentralLieRing G, p • x = 0) ∧
      LieRing.IsBoundedEngel (p - 1) (Group.LowerCentralLieRing G) :=
  PaperLib.GroupTheory.Exponent.sanovMagnus_primeExponentP_pMinusOneEngel hp hexp

/-- The `ZMod p`-linear adjoint endomorphism `ad(x)` on the associated graded Lie ring `L(G)` of a
group of prime exponent `p`. -/
def associatedLieRingAd (G : Type*) [Group G] (p : ℕ) (hp : p.Prime)
    (hexp : ∀ g : G, g ^ p = 1) (x : Group.LowerCentralLieRing G) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI := zmodModuleOfNsmulZero (associatedLieRing_charP_and_engel G p hp hexp).1
    Module.End (ZMod p) (Group.LowerCentralLieRing G) :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI := zmodModuleOfNsmulZero (associatedLieRing_charP_and_engel G p hp hexp).1
  letI := zmodLieAlgebraOfNsmulZero (associatedLieRing_charP_and_engel G p hp hexp).1
  LieAlgebra.ad (ZMod p) (Group.LowerCentralLieRing G) x

/-- In the `ZMod p`-Lie algebra `L(G)` of a group of prime exponent `p`, every adjoint operator
satisfies `ad(x)^(p - 1) = 0`. -/
theorem associatedLieRing_ad_pow_eq_zero (G : Type*) [Group G] (p : ℕ)
    (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) (x : Group.LowerCentralLieRing G) :
    associatedLieRingAd G p hp hexp x ^ (p - 1) = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let := zmodModuleOfNsmulZero (associatedLieRing_charP_and_engel G p hp hexp).1
  let := zmodLieAlgebraOfNsmulZero (associatedLieRing_charP_and_engel G p hp hexp).1
  have := (associatedLieRing_charP_and_engel G p hp hexp).2
  exact LieRing.ad_pow_eq_zero_of_isBoundedEngel (ZMod p) (n := p - 1) x

/-- The associated graded Lie ring of a group of exponent `2` is abelian. -/
theorem associatedLieRing_isLieAbelian_of_exp_two (G : Type*) [Group G]
    (hexp : ∀ g : G, g ^ 2 = 1) :
    IsLieAbelian (Group.LowerCentralLieRing G) :=
  LieRing.isBoundedEngel_one_iff_isLieAbelian.mp
    (associatedLieRing_charP_and_engel G 2 Nat.prime_two hexp).2

/-! ### Section 3: Iterated Adjoint Leibniz Formula in Characteristic `p` -/

/-- Leibniz's rule for powers of the adjoint endomorphism `ad(x)`. -/
lemma ad_pow_lie_leibniz {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y z : L) (n : ℕ) :
    (LieAlgebra.ad R L x ^ n) ⁅y, z⁆ =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k) • ⁅(LieAlgebra.ad R L x ^ k) y, (LieAlgebra.ad R L x ^ (n - k)) z⁆ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        (LieAlgebra.ad R L x)
          (n.choose k • ⁅(LieAlgebra.ad R L x ^ k) y, (LieAlgebra.ad R L x ^ (n - k)) z⁆) =
        n.choose k • ⁅(LieAlgebra.ad R L x ^ (k + 1)) y, (LieAlgebra.ad R L x ^ (n - k)) z⁆ +
        n.choose k • ⁅(LieAlgebra.ad R L x ^ k) y, (LieAlgebra.ad R L x ^ (n - k + 1)) z⁆ := by
      intro k _
      rw [map_nsmul, LieAlgebra.ad_apply, leibniz_lie, nsmul_add]
      simp only [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun k =>
      (n + 1).choose k • ⁅(LieAlgebra.ad R L x ^ k) y, (LieAlgebra.ad R L x ^ (n + 1 - k)) z⁆)]
    simp only [Nat.choose_zero_right, pow_zero, one_apply_eq_self, Nat.sub_zero,
      Nat.add_sub_add_right, Nat.choose_succ_succ, add_nsmul, Finset.sum_add_distrib]
    rw [add_assoc]
    congr 1
    rw [Finset.sum_range_succ' (fun k =>
      n.choose k • ⁅(LieAlgebra.ad R L x ^ k) y, (LieAlgebra.ad R L x ^ (n - k + 1)) z⁆)]
    rw [Finset.sum_range_succ (fun k =>
      n.choose (k + 1) • ⁅(LieAlgebra.ad R L x ^ (k + 1)) y, (LieAlgebra.ad R L x ^ (n - k)) z⁆)]
    simp only [Nat.choose_zero_right, pow_zero, one_apply_eq_self, Nat.sub_zero,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_nsmul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hsub : n - (k + 1) + 1 = n - k := by omega
    rw [hsub]

/-- In a `p`-torsion Lie algebra for prime `p`, the `p`-th power `ad(x)^p` is a derivation. -/
theorem ad_pow_prime_isDerivation {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {p : ℕ} (hp : p.Prime) (hchar : ∀ u : L, p • u = 0) (x y z : L) :
    (LieAlgebra.ad R L x ^ p) ⁅y, z⁆ =
      ⁅(LieAlgebra.ad R L x ^ p) y, z⁆ + ⁅y, (LieAlgebra.ad R L x ^ p) z⁆ := by
  rw [ad_pow_lie_leibniz, Finset.sum_range_succ]
  have hnotdvd : ∀ n < p, ¬ p ∣ n.factorial := by
    intro n
    induction n with
    | zero =>
      intro _ h
      exact hp.not_dvd_one h
    | succ n ih =>
      intro hn h
      rw [Nat.factorial_succ] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos n) h1) (by omega)
      · exact ih (by omega) h2
  have hpfac : p ∣ p.factorial := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [hq, Nat.factorial_succ]
    exact dvd_mul_right _ _
  have hdvd : ∀ k ∈ Finset.range p, k ≠ 0 → p ∣ p.choose k := by
    intro k hk hk0
    have hkp : k < p := Finset.mem_range.mp hk
    have hfac : p ∣ p.choose k * k.factorial * (p - k).factorial := by
      rw [Nat.choose_mul_factorial_mul_factorial hkp.le]
      exact hpfac
    rcases hp.dvd_mul.mp hfac with h1 | h2
    · rcases hp.dvd_mul.mp h1 with h11 | h12
      · exact h11
      · exact absurd h12 (hnotdvd k hkp)
    · exact absurd h2 (hnotdvd (p - k) (by omega))
  have hsum :
      ∑ k ∈ Finset.range p,
        (p.choose k) • ⁅(LieAlgebra.ad R L x ^ k) y, (LieAlgebra.ad R L x ^ (p - k)) z⁆ =
      ⁅y, (LieAlgebra.ad R L x ^ p) z⁆ := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      obtain ⟨m, hm⟩ := hdvd k hk hk0
      simp [hm, mul_nsmul, hchar]
    · intro h0
      exact absurd (Finset.mem_range.mpr hp.pos) h0
  rw [hsum, add_comm]
  simp

/-! ### Section 4: Local Nilpotency and Kostrikin-Type Theorems -/

/-- A Lie algebra `L` over `R` is locally nilpotent if every finitely generated Lie subalgebra of
`L` is nilpotent. -/
def IsLocallyNilpotent (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : Prop :=
  ∀ s : Finset L, LieRing.IsNilpotent (LieSubalgebra.lieSpan R L (s : Set L))

/-- Every nilpotent Lie algebra is locally nilpotent. -/
theorem isLocallyNilpotent_of_isNilpotent (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing.IsNilpotent L] : IsLocallyNilpotent R L := by
  intro s
  let K := LieSubalgebra.lieSpan R L (s : Set L)
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent R L L
  have hle : ∀ n : ℕ, ∀ x : K,
      x ∈ LieModule.lowerCentralSeries R K K n →
      (x : L) ∈ LieModule.lowerCentralSeries R L L n := by
    intro n
    induction n with
    | zero =>
      intro x _
      simp [LieModule.lowerCentralSeries_zero]
    | succ n ih =>
      let M : LieSubmodule R K K :=
        { carrier := { x : K | (x : L) ∈ LieModule.lowerCentralSeries R L L (n + 1) }
          zero_mem' := by simp
          add_mem' := fun hx hy => (LieModule.lowerCentralSeries R L L (n + 1)).add_mem hx hy
          smul_mem' := fun r x hx => (LieModule.lowerCentralSeries R L L (n + 1)).smul_mem r hx
          lie_mem := fun {a b} hb => (LieModule.lowerCentralSeries R L L (n + 1)).lie_mem hb }
      have hsub : LieModule.lowerCentralSeries R K K (n + 1) ≤ M := by
        rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
        intro a _ b hb
        change ⁅(a : L), (b : L)⁆ ∈ LieModule.lowerCentralSeries R L L (n + 1)
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (ih b hb)
      exact fun x hx => hsub hx
  refine LieModule.IsNilpotent.mk (R := R) K (k := k) ?_
  rw [eq_bot_iff]
  intro x hx
  have hx' := hle k x hx
  rw [hk, LieSubmodule.mem_bot] at hx'
  rw [LieSubmodule.mem_bot]
  exact Subtype.ext hx'

/-- Every Noetherian bounded-Engel Lie algebra is nilpotent and hence locally nilpotent. -/
theorem isNilpotent_of_isBoundedEngel_of_isNoetherian (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsNoetherian R L] {n : ℕ} [LieRing.IsBoundedEngel n L] :
    LieRing.IsNilpotent L ∧ IsLocallyNilpotent R L := by
  have : LieRing.IsNilpotent L :=
    (LieAlgebra.isNilpotent_iff_forall (R := R) (L := L)).2 fun x =>
      ⟨n, LieRing.ad_pow_eq_zero_of_isBoundedEngel R x⟩
  exact ⟨inferInstance, isLocallyNilpotent_of_isNilpotent R L⟩

/-- Every `1`-Engel Lie ring is nilpotent. -/
lemma isNilpotent_of_isBoundedEngel_one (L : Type*) [LieRing L] [LieRing.IsBoundedEngel 1 L] :
    LieRing.IsNilpotent L := by
  have : IsLieAbelian L := (LieRing.isBoundedEngel_one_iff_isLieAbelian (L := L)).mp inferInstance
  infer_instance

/-- Every `2`-Engel Lie ring satisfies `[[[x, y], z], w] = 0` unconditionally in any
characteristic. -/
lemma lie_lie_lie_eq_zero_of_isBoundedEngel_two {L : Type*} [LieRing L]
    [LieRing.IsBoundedEngel 2 L] (x y z w : L) :
    ⁅⁅⁅x, y⁆, z⁆, w⁆ = 0 := by
  have h3 : 3 • ⁅⁅⁅x, y⁆, z⁆, w⁆ = 0 := LieRing.three_nsmul_lie_lie_eq_zero ⁅x, y⁆ z w
  have h4 : (3 + 1) • ⁅⁅⁅x, y⁆, z⁆, w⁆ = 0 := LieRing.four_nsmul_lie_lie_lie_eq_zero x y z w
  rw [add_nsmul, one_nsmul, h3, zero_add] at h4
  exact h4

/-- The third term of the lower central series vanishes in every `2`-Engel Lie ring. -/
lemma lowerCentralSeries_three_eq_bot_of_isBoundedEngel_two (L : Type*) [LieRing L]
    [LieRing.IsBoundedEngel 2 L] :
    LieModule.lowerCentralSeries ℤ L L 3 = ⊥ := by
  let K₁ : LieSubmodule ℤ L L :=
    { carrier := {u : L | ∀ a : L, ⁅a, u⁆ = 0}
      add_mem' := fun hx hy a => by rw [lie_add, hx, hy, add_zero]
      zero_mem' := fun a => lie_zero a
      smul_mem' := fun c _ hx a => by rw [lie_smul, hx, smul_zero]
      lie_mem := fun {x _} hy a => by rw [hy x, lie_zero] }
  let K₂ : LieSubmodule ℤ L L :=
    { carrier := {v : L | ∀ a b : L, ⁅a, ⁅b, v⁆⁆ = 0}
      add_mem' := fun hx hy a b => by rw [lie_add, lie_add, hx, hy, add_zero]
      zero_mem' := fun a b => by simp
      smul_mem' := fun c _ hx a b => by rw [lie_smul, lie_smul, hx, smul_zero]
      lie_mem := fun {x y} hy a b => by
        rw [leibniz_lie b x y, lie_add, leibniz_lie a x ⁅b, y⁆, hy a ⁅b, x⁆, hy ⁅a, x⁆ b,
          hy a b, lie_zero, add_zero, add_zero] }
  have h2 : LieModule.lowerCentralSeries ℤ L L 1 ≤ K₂ := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro c _ d _ a b
    rw [← lie_skew a ⁅b, ⁅c, d⁆⁆, ← lie_skew b ⁅c, d⁆, neg_lie, neg_neg]
    exact lie_lie_lie_eq_zero_of_isBoundedEngel_two c d b a
  have h1 : LieModule.lowerCentralSeries ℤ L L 2 ≤ K₁ := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro b _ v hv a
    exact h2 hv a b
  rw [eq_bot_iff, LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
  intro a _ u hu
  rw [LieSubmodule.mem_bot]
  exact h1 hu a

/-- Every `2`-Engel Lie ring is nilpotent (of class at most `3`). -/
theorem isNilpotent_of_isBoundedEngel_two (L : Type*) [LieRing L]
    [LieRing.IsBoundedEngel 2 L] :
    LieRing.IsNilpotent L := by
  exact ⟨⟨3, lowerCentralSeries_three_eq_bot_of_isBoundedEngel_two L⟩⟩

/-- The associated graded Lie ring of a group of exponent `3` is nilpotent. -/
theorem associatedLieRing_isNilpotent_of_exp_three (G : Type*) [Group G]
    (hexp : ∀ g : G, g ^ 3 = 1) :
    LieRing.IsNilpotent (Group.LowerCentralLieRing G) := by
  have : LieRing.IsBoundedEngel 2 (Group.LowerCentralLieRing G) :=
    (associatedLieRing_charP_and_engel G 3 Nat.prime_three hexp).2
  exact isNilpotent_of_isBoundedEngel_two (Group.LowerCentralLieRing G)

/-- In a field of prime characteristic `p`, `(p - 1)!` is a unit. -/
lemma isUnit_factorial_pred_of_prime (K : Type*) [Field K] (p : ℕ)
    (hp : p.Prime) [CharP K p] :
    IsUnit (((p - 1).factorial : ℕ) : K) := by
  rw [isUnit_iff_ne_zero]
  intro h
  rw [CharP.cast_eq_zero_iff K p] at h
  have hle : p ≤ p - 1 := hp.dvd_factorial.mp h
  have hpos : 0 < p := hp.pos
  omega

/-- Every solvable `(p - 1)`-Engel Lie algebra over a field of prime characteristic `p` is
nilpotent (and hence locally nilpotent). -/
theorem kostrikin_solvable_charP (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (p : ℕ) (hp : p.Prime) [CharP K p] [LieRing.IsBoundedEngel (p - 1) L]
    [LieAlgebra.IsSolvable L] :
    LieRing.IsNilpotent L ∧ IsLocallyNilpotent K L := by
  have : LieRing.IsNilpotent L :=
    LieAlgebra.isNilpotent_of_isSolvable_of_isBoundedEngel
      (isUnit_factorial_pred_of_prime K p hp)
  exact ⟨inferInstance, isLocallyNilpotent_of_isNilpotent K L⟩

/-- Kostrikin's theorem for small primes `p ≤ 3`: every `(p - 1)`-Engel Lie algebra over a field of
prime characteristic `p ≤ 3` is nilpotent and locally nilpotent. -/
theorem kostrikin_small_prime_charP (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (p : ℕ) (hp : p.Prime) (hp3 : p ≤ 3) [CharP K p] [LieRing.IsBoundedEngel (p - 1) L] :
    LieRing.IsNilpotent L ∧ IsLocallyNilpotent K L := by
  have : LieRing.IsNilpotent L := by
    have hp23 : p = 2 ∨ p = 3 := by
      have := hp.two_le
      omega
    rcases hp23 with rfl | rfl
    · exact isNilpotent_of_isBoundedEngel_one L
    · exact isNilpotent_of_isBoundedEngel_two L
  exact ⟨inferInstance, isLocallyNilpotent_of_isNilpotent K L⟩

/-- Every finite-dimensional `(p - 1)`-Engel Lie algebra over a field of prime characteristic `p` is
nilpotent and locally nilpotent. -/
@[nolint unusedArguments]
theorem kostrikin_finiteDimensional_charP (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (p : ℕ) (_hp : p.Prime) [CharP K p] [FiniteDimensional K L]
    [LieRing.IsBoundedEngel (p - 1) L] :
    LieRing.IsNilpotent L ∧ IsLocallyNilpotent K L := by
  exact isNilpotent_of_isBoundedEngel_of_isNoetherian K L (n := p - 1)

/-! ### Section 5: Kostrikin Sandwich (`ad`-Square-Zero) Identities -/

/-- In a `2`-Engel Lie algebra, every element is `ad`-square-zero. -/
lemma isAdSquareZero_of_isBoundedEngel_two {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieRing.IsBoundedEngel 2 L] (a : L) :
    LieAlgebra.IsAdSquareZero R L a := by
  rw [LieAlgebra.isAdSquareZero_iff_forall_lie_lie_left]
  intro x
  have h := congr_arg (fun f : Module.End R L => f x)
    (LieRing.ad_pow_eq_zero_of_isBoundedEngel R (n := 2) a)
  simpa [sq, mul_apply_eq_comp, LieAlgebra.ad_apply] using h

/-- For an `ad`-square-zero element `a`, the triple bracket `[a, [x, [a, y]]]` equals
`[[a, x], [a, y]]`. -/
lemma adSquareZero_triple_eq_bracket {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {a : L} (ha : LieAlgebra.IsAdSquareZero R L a) (x y : L) :
    ⁅a, ⁅x, ⁅a, y⁆⁆⁆ = ⁅⁅a, x⁆, ⁅a, y⁆⁆ := by
  have hay : ⁅a, ⁅a, y⁆⁆ = 0 :=
    (LieAlgebra.isAdSquareZero_iff_forall_lie_lie_left.mp ha) y
  rw [leibniz_lie, hay, lie_zero, add_zero]

/-- For an `ad`-square-zero element `a`, the bracket `[[a, x], [a, y]]` is `2`-torsion. -/
lemma adSquareZero_two_nsmul_bracket {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {a : L} (ha : LieAlgebra.IsAdSquareZero R L a) (x y : L) :
    2 • ⁅⁅a, x⁆, ⁅a, y⁆⁆ = 0 := by
  rw [LieAlgebra.isAdSquareZero_iff_forall_lie_lie_left] at ha
  have h1 : ⁅a, ⁅a, ⁅x, y⁆⁆⁆ = 0 := ha ⁅x, y⁆
  rw [leibniz_lie a x y, lie_add, leibniz_lie a ⁅a, x⁆ y, leibniz_lie a x ⁅a, y⁆,
    ha x, ha y, zero_lie, lie_zero, zero_add, add_zero, ← two_nsmul] at h1
  exact h1

/-- Kostrikin's thin-sandwich identity: in odd prime characteristic, every `ad`-square-zero
element `a` satisfies `[a, [x, [a, y]]] = 0` for all `x, y`. -/
theorem adSquareZero_triple_eq_zero_of_odd_prime {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [CharP K p]
    {a : L} (ha : LieAlgebra.IsAdSquareZero K L a) (x y : L) :
    ⁅a, ⁅x, ⁅a, y⁆⁆⁆ = 0 := by
  rw [adSquareZero_triple_eq_bracket ha x y]
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by simpa using h
    rw [CharP.cast_eq_zero_iff K p 2] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
  have hzero : (2 : K) • ⁅⁅a, x⁆, ⁅a, y⁆⁆ = 0 := by
    rw [show (2 : K) = ((2 : ℕ) : K) by norm_num, Nat.cast_smul_eq_nsmul]
    exact adSquareZero_two_nsmul_bracket ha x y
  exact (smul_eq_zero.mp hzero).resolve_left h2

end PaperLib.GroupTheory.Finite.ZelmanovBurnsideFdn.KostrikinLieRing
