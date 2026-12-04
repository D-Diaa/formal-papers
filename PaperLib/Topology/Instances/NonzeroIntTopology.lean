module

public import PaperLib.Topology.Connected.Superconnected
public import PaperLib.Topology.Instances.ArithmeticTopology

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Arithmetic Topologies on the Nonzero Integers: The Golomb and Kirch Spaces

This module develops the two-sided arithmetic topologies on the nonzero integers
$\mathbb{Z}^\bullet = \mathbb{Z} \setminus \{0\}$ extending the positive-integer **Golomb space**
and **Kirch space** (`GolombSpace` and `KirchSpace` on `ℕ+`):

1. **Carriers and involutive negation (`Int.GolombSpace`, `Int.KirchSpace`)**: canonical wrappers
   over nonzero integers equipped with equivalences to `{z : ℤ // z ≠ 0}`, decidable equality,
   countability, infinitude, nontriviality, involutive negation `x ↦ -x` without fixed points,
   embeddings `ofPNat`, `ofGolombSpace`, and `ofKirchSpace` from positive integers, and mutually
   inverse bijections `toKirchSpace` and `toGolombSpace`.
2. **Two-sided arithmetic progressions, bases, and subbases**: progressions
   `arithProg a b = {x | b ∣ x.val - a}` on $\mathbb{Z}^\bullet$, the coprime progression basis
   `Int.GolombSpace.golombBasis`, the coprime squarefree-step basis `Int.KirchSpace.kirchBasis`,
   equivalence with the prime-step subbase `Int.KirchSpace.kirchSubbase`, openness of coprime
   (and prime-step) progressions, and arbitrarily large squarefree step refinement
   `Int.KirchSpace.exists_gt_squarefree_coprime_arithProg_subset`.
3. **Separation, strictness, negation homeomorphism, subspace induction, primes, closure, and
   superconnectedness**: Hausdorff separation (`T2Space`), strictness of the topology inclusion
   via `1 + 4ℤ`, the involutive negation self-homeomorphism `Int.KirchSpace.negHomeomorph`,
   subspace induction `Int.KirchSpace.isInducing_ofKirchSpace` (and
   `Int.GolombSpace.isInducing_ofGolombSpace`) identifying the positive-integer topologies with
   the subspace topologies on $\mathbb{Z}_{>0} \subset \mathbb{Z}^\bullet$, density of positive
   primes, the exact closure formula `Int.KirchSpace.mem_closure_arithProg_iff` for arbitrary
   nonzero step `b`, and superconnectedness and connectedness of both spaces under standard Lean
   axioms.

## Main declarations

- `Int.GolombSpace`, `Int.GolombSpace.equivSubtype`, `Int.GolombSpace.ofInt`,
  `Int.GolombSpace.ofPNat`, `Int.GolombSpace.ofGolombSpace`, `Int.GolombSpace.natAbs`,
  `Int.GolombSpace.toKirchSpace`, `Int.GolombSpace.arithProg`, `Int.GolombSpace.golombBasis`,
  `Int.GolombSpace.isTopologicalBasis_golombBasis`, `Int.GolombSpace.isOpen_arithProg`,
  `Int.GolombSpace.continuous_toKirchSpace`, `Int.GolombSpace.isOpen_arithProg_one_four`,
  `Int.GolombSpace.negHomeomorph`, `Int.GolombSpace.isInducing_ofGolombSpace`,
  `Int.GolombSpace.dense_pos_primes`, `Int.GolombSpace.exists_prime_mem_of_isOpen`,
  `Int.GolombSpace.isSuperconnectedSpace`.
- `Int.KirchSpace`, `Int.KirchSpace.equivSubtype`, `Int.KirchSpace.ofInt`,
  `Int.KirchSpace.ofPNat`, `Int.KirchSpace.ofKirchSpace`, `Int.KirchSpace.natAbs`,
  `Int.KirchSpace.toGolombSpace`, `Int.KirchSpace.arithProg`, `Int.KirchSpace.kirchBasis`,
  `Int.KirchSpace.kirchSubbase`, `Int.KirchSpace.isTopologicalBasis_kirchBasis`,
  `Int.KirchSpace.eq_generateFrom_kirchSubbase`, `Int.KirchSpace.isOpen_arithProg`,
  `Int.KirchSpace.isOpen_arithProg_prime`,
  `Int.KirchSpace.exists_squarefree_coprime_arithProg_subset`,
  `Int.KirchSpace.exists_gt_squarefree_coprime_arithProg_subset`,
  `Int.KirchSpace.not_isOpen_arithProg_one_four`, `Int.KirchSpace.not_continuous_toGolombSpace`,
  `Int.KirchSpace.negHomeomorph`, `Int.KirchSpace.isInducing_ofKirchSpace`,
  `Int.KirchSpace.exists_prime_mem_of_isOpen`, `Int.KirchSpace.dense_pos_primes`,
  `Int.KirchSpace.mem_closure_arithProg_iff`, `Int.KirchSpace.closure_arithProg_eq`,
  `Int.KirchSpace.closure_arithProg_eq_biInter_primeFactors`,
  `Int.KirchSpace.isSuperconnectedSpace`.
-/

public section

open Set Topology

namespace Int

/-! ### Private Arithmetic Helpers -/

private lemma squarefree_lcm_nat {b₁ b₂ : ℕ} (h₁ : Squarefree b₁) (h₂ : Squarefree b₂) :
    Squarefree (Nat.lcm b₁ b₂) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  by_cases h1 : p ∣ b₁
  · by_cases h2 : p ∣ b₂
    · rcases h1 with ⟨c₁, rfl⟩
      rcases h2 with ⟨c₂, rfl⟩
      have hc1 : ¬ p ∣ c₁ := fun hc ↦
        Nat.squarefree_iff_prime_squarefree.mp h₁ p hp (mul_dvd_mul_left p hc)
      have hc2 : ¬ p ∣ c₂ := fun hc ↦
        Nat.squarefree_iff_prime_squarefree.mp h₂ p hp (mul_dvd_mul_left p hc)
      have hlcm : Nat.lcm (p * c₁) (p * c₂) ∣ p * (c₁ * c₂) :=
        Nat.lcm_dvd (mul_dvd_mul_left p (dvd_mul_right c₁ c₂))
          (mul_dvd_mul_left p (dvd_mul_left c₂ c₁))
      have hdvd : p ∣ c₁ * c₂ := (mul_dvd_mul_iff_left hp.ne_zero).mp (hpp.trans hlcm)
      exact (hp.dvd_mul.mp hdvd).elim hc1 hc2
    · have hcop : Nat.Coprime (p * p) b₂ :=
        (hp.coprime_iff_not_dvd.mpr h2).mul_left (hp.coprime_iff_not_dvd.mpr h2)
      exact Nat.squarefree_iff_prime_squarefree.mp h₁ p hp
        (hcop.dvd_of_dvd_mul_right (hpp.trans (Nat.lcm_dvd_mul b₁ b₂)))
  · have hcop : Nat.Coprime (p * p) b₁ :=
      (hp.coprime_iff_not_dvd.mpr h1).mul_left (hp.coprime_iff_not_dvd.mpr h1)
    exact Nat.squarefree_iff_prime_squarefree.mp h₂ p hp
      (hcop.dvd_of_dvd_mul_left (hpp.trans (Nat.lcm_dvd_mul b₁ b₂)))

private lemma isCoprime_int_nat_iff {z : ℤ} {n : ℕ} :
    IsCoprime z (n : ℤ) ↔ Nat.Coprime z.natAbs n := by
  constructor
  · rintro ⟨u, v, huv⟩
    rw [Nat.Coprime, ← Nat.dvd_one]
    have hgz : (Nat.gcd z.natAbs n : ℤ) ∣ z :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left z.natAbs n)
    have hgn : (Nat.gcd z.natAbs n : ℤ) ∣ (n : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_right z.natAbs n)
    have hdvd : (Nat.gcd z.natAbs n : ℤ) ∣ 1 :=
      huv ▸ dvd_add (hgz.mul_left u) (hgn.mul_left v)
    exact Int.ofNat_dvd.mp hdvd
  · intro hcop
    have hgcd : Int.gcd z (n : ℤ) = 1 := hcop
    have hbez := Int.gcd_eq_gcd_ab z (n : ℤ)
    rw [hgcd, Nat.cast_one] at hbez
    exact ⟨Int.gcdA z (n : ℤ), Int.gcdB z (n : ℤ), by linarith⟩

private lemma isCoprime_of_dvd_sub {a b x : ℤ} (hcop : IsCoprime a b) (hdvd : b ∣ x - a) :
    IsCoprime x b := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨k, hk⟩
  refine ⟨u, v - u * k, ?_⟩
  calc
    u * x + (v - u * k) * b = u * (x - b * k) + v * b := by ring
    _ = u * a + v * b := by rw [show x - b * k = a by linarith]
    _ = 1 := huv

private lemma isCoprime_lcm_nat {x : ℤ} {b₁ b₂ : ℕ}
    (h₁ : IsCoprime x (b₁ : ℤ)) (h₂ : IsCoprime x (b₂ : ℤ)) :
    IsCoprime x (Nat.lcm b₁ b₂ : ℤ) :=
  (h₁.mul_right h₂).of_isCoprime_of_dvd_right
    (by exact_mod_cast Nat.lcm_dvd_mul b₁ b₂)

private lemma int_dvd_of_squarefree_primeFactors {g : ℕ} {z : ℤ} (hg : Squarefree g)
    (h : ∀ p ∈ g.primeFactors, (p : ℤ) ∣ z) : (g : ℤ) ∣ z := by
  have hprod : (∏ p ∈ g.primeFactors, (p : ℤ)) = (g : ℤ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hg]
  rw [← hprod]
  refine Finset.prod_dvd_of_coprime ?_ h
  intro p hp q hq hpq
  exact Int.isCoprime_iff_nat_coprime.mpr
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)

private lemma not_dvd_of_one_lt_of_isCoprime {x : ℤ} {d : ℕ} (hd : 1 < d)
    (hcop : IsCoprime x (d : ℤ)) : ¬ (d : ℤ) ∣ x := by
  intro hdvd
  rcases hcop with ⟨u, v, huv⟩
  have h1 : (d : ℤ) ∣ 1 := huv ▸ dvd_add (hdvd.mul_left u) (dvd_mul_left (d : ℤ) v)
  have hd1 : d = 1 := Nat.dvd_one.mp (Int.ofNat_dvd.mp h1)
  omega

private lemma exists_ne_zero_dvd_sub_of_gcd_dvd {a b x : ℤ} {d : ℕ} (hd : 1 < d)
    (hcop : IsCoprime x (d : ℤ)) (hg : (Int.gcd b (d : ℤ) : ℤ) ∣ x - a) :
    ∃ z : ℤ, z ≠ 0 ∧ (d : ℤ) ∣ z - x ∧ b ∣ z - a := by
  rcases hg with ⟨q, hq⟩
  have hbez := Int.gcd_eq_gcd_ab b (d : ℤ)
  let z : ℤ := x - (d : ℤ) * (q * Int.gcdB b (d : ℤ))
  have hzx : (d : ℤ) ∣ z - x := ⟨-(q * Int.gcdB b (d : ℤ)), by dsimp [z]; ring⟩
  have hza : b ∣ z - a := by
    refine ⟨Int.gcdA b (d : ℤ) * q, ?_⟩
    calc
      z - a = (x - a) - (d : ℤ) * (q * Int.gcdB b (d : ℤ)) := by dsimp [z]; ring
      _ = (Int.gcd b (d : ℤ) : ℤ) * q - (d : ℤ) * (q * Int.gcdB b (d : ℤ)) := by rw [hq]
      _ = b * (Int.gcdA b (d : ℤ) * q) := by rw [hbez]; ring
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz, zero_sub, dvd_neg] at hzx
    exact not_dvd_of_one_lt_of_isCoprime hd hcop hzx
  exact ⟨z, hz0, hzx, hza⟩

private lemma exists_prime_separating_int {x y : ℤ} (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ x ∧ ¬ (p : ℤ) ∣ y ∧ ¬ (p : ℤ) ∣ x - y := by
  obtain ⟨p, hge, hp⟩ :=
    Nat.exists_infinite_primes (max (max x.natAbs y.natAbs) (x - y).natAbs + 1)
  have hlt_x : x.natAbs < p := by omega
  have hlt_y : y.natAbs < p := by omega
  have hlt_xy : (x - y).natAbs < p := by omega
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · intro hd
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.ofNat_dvd_left.mp hd)) (by omega)
  · intro hd
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hy) (Int.ofNat_dvd_left.mp hd)) (by omega)
  · intro hd
    exact absurd
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)) (Int.ofNat_dvd_left.mp hd))
      (by omega)

/-! ### The Nonzero-Integer Golomb and Kirch Carriers -/

/-- The **Golomb space on the nonzero integers**: $\mathbb{Z} \setminus \{0\}$ endowed with the
topology generated by two-sided coprime arithmetic progressions `a + bℤ`. -/
@[ext]
structure GolombSpace where
  /-- The underlying nonzero integer of a point in `Int.GolombSpace`. -/
  val : ℤ
  /-- Proof that the underlying integer is nonzero. -/
  ne_zero : val ≠ 0

/-- The **Kirch space on the nonzero integers**: $\mathbb{Z} \setminus \{0\}$ endowed with the
topology generated by two-sided coprime arithmetic progressions `a + bℤ` with squarefree step
`b`. -/
@[ext]
structure KirchSpace where
  /-- The underlying nonzero integer of a point in `Int.KirchSpace`. -/
  val : ℤ
  /-- Proof that the underlying integer is nonzero. -/
  ne_zero : val ≠ 0

namespace GolombSpace

/-- Canonical equivalence between `Int.GolombSpace` and `{z : ℤ // z ≠ 0}`. -/
def equivSubtype : GolombSpace ≃ {z : ℤ // z ≠ 0} where
  toFun x := ⟨x.val, x.ne_zero⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivSubtype_apply (x : GolombSpace) : equivSubtype x = ⟨x.val, x.ne_zero⟩ := by rfl

@[simp, grind =]
theorem equivSubtype_symm_apply (z : {z : ℤ // z ≠ 0}) :
    equivSubtype.symm z = ⟨z.1, z.2⟩ := by rfl

/-- Decidable equality on `Int.GolombSpace` inherited from `ℤ`. -/
instance : DecidableEq GolombSpace := fun x y ↦
  decidable_of_iff (x.val = y.val) GolombSpace.ext_iff.symm

/-- `Int.GolombSpace` is countable. -/
instance : Countable GolombSpace := Countable.of_equiv {z : ℤ // z ≠ 0} equivSubtype.symm

/-- Construct a point of `Int.GolombSpace` from a nonzero integer. -/
def ofInt (z : ℤ) (hz : z ≠ 0) : GolombSpace := ⟨z, hz⟩

/-- Definitional unfolding of `Int.GolombSpace.ofInt`. -/
theorem ofInt_def (z : ℤ) (hz : z ≠ 0) : ofInt z hz = ⟨z, hz⟩ := by rfl

@[simp, grind =]
theorem val_ofInt (z : ℤ) (hz : z ≠ 0) : (ofInt z hz).val = z := by rfl

/-- The point `1` in `Int.GolombSpace`. -/
def one : GolombSpace := ⟨1, one_ne_zero⟩

/-- Unit `1` instance on `Int.GolombSpace`. -/
instance : One GolombSpace := ⟨one⟩

/-- Definitional unfolding of `Int.GolombSpace.one`. -/
theorem one_def : one = (1 : GolombSpace) := by rfl

@[simp, grind =]
theorem val_one : (1 : GolombSpace).val = 1 := by rfl

/-- Negation on `Int.GolombSpace` acting by `x ↦ -x` on underlying nonzero integers. -/
instance : Neg GolombSpace := ⟨fun x ↦ ⟨-x.val, neg_ne_zero.mpr x.ne_zero⟩⟩

@[simp, grind =]
theorem val_neg (x : GolombSpace) : (-x).val = -x.val := by rfl

/-- The underlying integer of `-1 : Int.GolombSpace` is `-1`. -/
theorem val_neg_one : (-1 : GolombSpace).val = -1 := by rfl

/-- Negation on `Int.GolombSpace` is involutive. -/
instance : InvolutiveNeg GolombSpace where
  neg_neg x := GolombSpace.ext (neg_neg x.val)

/-- Negation on `Int.GolombSpace` has no fixed points. -/
theorem neg_ne_self (x : GolombSpace) : -x ≠ x := by
  intro h
  have hval := congrArg val h
  simp only [val_neg] at hval
  exact x.ne_zero (by omega)

/-- `Int.GolombSpace` is nontrivial (witnessed by `1 ≠ -1`). -/
instance : Nontrivial GolombSpace := ⟨⟨1, -1, (neg_ne_self 1).symm⟩⟩

/-- Embed a positive integer `n : ℕ+` into `Int.GolombSpace`. -/
def ofPNat (n : ℕ+) : GolombSpace := ⟨(n : ℤ), Int.natCast_ne_zero.mpr n.ne_zero⟩

/-- Definitional unfolding of `Int.GolombSpace.ofPNat`. -/
theorem ofPNat_def (n : ℕ+) :
    ofPNat n = ⟨(n : ℤ), Int.natCast_ne_zero.mpr n.ne_zero⟩ := by rfl

@[simp, grind =]
theorem val_ofPNat (n : ℕ+) : (ofPNat n).val = (n : ℤ) := by rfl

/-- `Int.GolombSpace.ofPNat` is injective. -/
theorem injective_ofPNat : Function.Injective ofPNat := by
  intro _ _ h
  exact PNat.eq (Int.ofNat.inj (congrArg val h))

/-- `Int.GolombSpace` is infinite. -/
instance : Infinite GolombSpace := Infinite.of_injective ofPNat injective_ofPNat

/-- Embed the positive-integer `_root_.GolombSpace` into `Int.GolombSpace`. -/
def ofGolombSpace (x : _root_.GolombSpace) : GolombSpace := ofPNat x.val

/-- Definitional unfolding of `Int.GolombSpace.ofGolombSpace`. -/
theorem ofGolombSpace_def (x : _root_.GolombSpace) : ofGolombSpace x = ofPNat x.val := by rfl

@[simp, grind =]
theorem val_ofGolombSpace (x : _root_.GolombSpace) :
    (ofGolombSpace x).val = (x.natVal : ℤ) := by
  simp [ofGolombSpace_def, _root_.GolombSpace.natVal_def]

/-- `Int.GolombSpace.ofGolombSpace` is injective. -/
theorem injective_ofGolombSpace : Function.Injective ofGolombSpace := by
  intro _ _ h
  exact _root_.GolombSpace.ext (injective_ofPNat h)

/-- Natural-number absolute value of a point in `Int.GolombSpace`. -/
def natAbs (x : GolombSpace) : ℕ := x.val.natAbs

/-- Definitional unfolding of `Int.GolombSpace.natAbs`. -/
theorem natAbs_def (x : GolombSpace) : x.natAbs = x.val.natAbs := by rfl

/-- Every point of `Int.GolombSpace` has positive `natAbs`. -/
theorem natAbs_pos (x : GolombSpace) : 0 < x.natAbs := by
  exact Int.natAbs_pos.mpr x.ne_zero

/-- Every point of `Int.GolombSpace` has nonzero `natAbs`. -/
theorem natAbs_ne_zero (x : GolombSpace) : x.natAbs ≠ 0 := x.natAbs_pos.ne'

@[simp, grind =]
theorem natAbs_neg (x : GolombSpace) : (-x).natAbs = x.natAbs := by
  exact Int.natAbs_neg x.val

@[simp, grind =]
theorem natAbs_ofInt (z : ℤ) (hz : z ≠ 0) : (ofInt z hz).natAbs = z.natAbs := by rfl

@[simp, grind =]
theorem natAbs_one : (1 : GolombSpace).natAbs = 1 := by rfl

/-- Identity bijection from `Int.GolombSpace` to `Int.KirchSpace` on underlying integers. -/
def toKirchSpace (x : GolombSpace) : KirchSpace := ⟨x.val, x.ne_zero⟩

/-- Definitional unfolding of `Int.GolombSpace.toKirchSpace`. -/
theorem toKirchSpace_def (x : GolombSpace) : x.toKirchSpace = ⟨x.val, x.ne_zero⟩ := by rfl

@[simp, grind =]
theorem val_toKirchSpace (x : GolombSpace) : x.toKirchSpace.val = x.val := by rfl

end GolombSpace

namespace KirchSpace

/-- Canonical equivalence between `Int.KirchSpace` and `{z : ℤ // z ≠ 0}`. -/
def equivSubtype : KirchSpace ≃ {z : ℤ // z ≠ 0} where
  toFun x := ⟨x.val, x.ne_zero⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivSubtype_apply (x : KirchSpace) : equivSubtype x = ⟨x.val, x.ne_zero⟩ := by rfl

@[simp, grind =]
theorem equivSubtype_symm_apply (z : {z : ℤ // z ≠ 0}) :
    equivSubtype.symm z = ⟨z.1, z.2⟩ := by rfl

/-- Decidable equality on `Int.KirchSpace` inherited from `ℤ`. -/
instance : DecidableEq KirchSpace := fun x y ↦
  decidable_of_iff (x.val = y.val) KirchSpace.ext_iff.symm

/-- `Int.KirchSpace` is countable. -/
instance : Countable KirchSpace := Countable.of_equiv {z : ℤ // z ≠ 0} equivSubtype.symm

/-- Construct a point of `Int.KirchSpace` from a nonzero integer. -/
def ofInt (z : ℤ) (hz : z ≠ 0) : KirchSpace := ⟨z, hz⟩

/-- Definitional unfolding of `Int.KirchSpace.ofInt`. -/
theorem ofInt_def (z : ℤ) (hz : z ≠ 0) : ofInt z hz = ⟨z, hz⟩ := by rfl

@[simp, grind =]
theorem val_ofInt (z : ℤ) (hz : z ≠ 0) : (ofInt z hz).val = z := by rfl

/-- The point `1` in `Int.KirchSpace`. -/
def one : KirchSpace := ⟨1, one_ne_zero⟩

/-- Unit `1` instance on `Int.KirchSpace`. -/
instance : One KirchSpace := ⟨one⟩

/-- Definitional unfolding of `Int.KirchSpace.one`. -/
theorem one_def : one = (1 : KirchSpace) := by rfl

@[simp, grind =]
theorem val_one : (1 : KirchSpace).val = 1 := by rfl

/-- Negation on `Int.KirchSpace` acting by `x ↦ -x` on underlying nonzero integers. -/
instance : Neg KirchSpace := ⟨fun x ↦ ⟨-x.val, neg_ne_zero.mpr x.ne_zero⟩⟩

@[simp, grind =]
theorem val_neg (x : KirchSpace) : (-x).val = -x.val := by rfl

/-- The underlying integer of `-1 : Int.KirchSpace` is `-1`. -/
theorem val_neg_one : (-1 : KirchSpace).val = -1 := by rfl

/-- Negation on `Int.KirchSpace` is involutive. -/
instance : InvolutiveNeg KirchSpace where
  neg_neg x := KirchSpace.ext (neg_neg x.val)

/-- Negation on `Int.KirchSpace` has no fixed points. -/
theorem neg_ne_self (x : KirchSpace) : -x ≠ x := by
  intro h
  have hval := congrArg val h
  simp only [val_neg] at hval
  exact x.ne_zero (by omega)

/-- `Int.KirchSpace` is nontrivial (witnessed by `1 ≠ -1`). -/
instance : Nontrivial KirchSpace := ⟨⟨1, -1, (neg_ne_self 1).symm⟩⟩

/-- Embed a positive integer `n : ℕ+` into `Int.KirchSpace`. -/
def ofPNat (n : ℕ+) : KirchSpace := ⟨(n : ℤ), Int.natCast_ne_zero.mpr n.ne_zero⟩

/-- Definitional unfolding of `Int.KirchSpace.ofPNat`. -/
theorem ofPNat_def (n : ℕ+) :
    ofPNat n = ⟨(n : ℤ), Int.natCast_ne_zero.mpr n.ne_zero⟩ := by rfl

@[simp, grind =]
theorem val_ofPNat (n : ℕ+) : (ofPNat n).val = (n : ℤ) := by rfl

/-- `Int.KirchSpace.ofPNat` is injective. -/
theorem injective_ofPNat : Function.Injective ofPNat := by
  intro _ _ h
  exact PNat.eq (Int.ofNat.inj (congrArg val h))

/-- `Int.KirchSpace` is infinite. -/
instance : Infinite KirchSpace := Infinite.of_injective ofPNat injective_ofPNat

/-- Embed the positive-integer `_root_.KirchSpace` into `Int.KirchSpace`. -/
def ofKirchSpace (x : _root_.KirchSpace) : KirchSpace := ofPNat x.val

/-- Definitional unfolding of `Int.KirchSpace.ofKirchSpace`. -/
theorem ofKirchSpace_def (x : _root_.KirchSpace) : ofKirchSpace x = ofPNat x.val := by rfl

@[simp, grind =]
theorem val_ofKirchSpace (x : _root_.KirchSpace) :
    (ofKirchSpace x).val = (x.natVal : ℤ) := by
  simp [ofKirchSpace_def, _root_.KirchSpace.natVal_def]

/-- `Int.KirchSpace.ofKirchSpace` is injective. -/
theorem injective_ofKirchSpace : Function.Injective ofKirchSpace := by
  intro _ _ h
  exact _root_.KirchSpace.ext (injective_ofPNat h)

/-- Natural-number absolute value of a point in `Int.KirchSpace`. -/
def natAbs (x : KirchSpace) : ℕ := x.val.natAbs

/-- Definitional unfolding of `Int.KirchSpace.natAbs`. -/
theorem natAbs_def (x : KirchSpace) : x.natAbs = x.val.natAbs := by rfl

/-- Every point of `Int.KirchSpace` has positive `natAbs`. -/
theorem natAbs_pos (x : KirchSpace) : 0 < x.natAbs := by
  exact Int.natAbs_pos.mpr x.ne_zero

/-- Every point of `Int.KirchSpace` has nonzero `natAbs`. -/
theorem natAbs_ne_zero (x : KirchSpace) : x.natAbs ≠ 0 := x.natAbs_pos.ne'

@[simp, grind =]
theorem natAbs_neg (x : KirchSpace) : (-x).natAbs = x.natAbs := by
  exact Int.natAbs_neg x.val

@[simp, grind =]
theorem natAbs_ofInt (z : ℤ) (hz : z ≠ 0) : (ofInt z hz).natAbs = z.natAbs := by rfl

@[simp, grind =]
theorem natAbs_one : (1 : KirchSpace).natAbs = 1 := by rfl

/-- Identity bijection from `Int.KirchSpace` to `Int.GolombSpace` on underlying integers. -/
def toGolombSpace (x : KirchSpace) : GolombSpace := ⟨x.val, x.ne_zero⟩

/-- Definitional unfolding of `Int.KirchSpace.toGolombSpace`. -/
theorem toGolombSpace_def (x : KirchSpace) : x.toGolombSpace = ⟨x.val, x.ne_zero⟩ := by rfl

@[simp, grind =]
theorem val_toGolombSpace (x : KirchSpace) : x.toGolombSpace.val = x.val := by rfl

@[simp, grind =]
theorem natAbs_toGolombSpace (x : KirchSpace) : x.toGolombSpace.natAbs = x.natAbs := by rfl

@[simp, grind =]
theorem toKirchSpace_toGolombSpace (x : KirchSpace) : x.toGolombSpace.toKirchSpace = x := by rfl

/-- `Int.KirchSpace.toGolombSpace` is bijective. -/
theorem bijective_toGolombSpace : Function.Bijective toGolombSpace := by
  exact Function.bijective_iff_has_inverse.mpr ⟨GolombSpace.toKirchSpace, fun _ ↦ rfl, fun _ ↦ rfl⟩

end KirchSpace

namespace GolombSpace

@[simp, grind =]
theorem natAbs_toKirchSpace (x : GolombSpace) : x.toKirchSpace.natAbs = x.natAbs := by rfl

@[simp, grind =]
theorem toGolombSpace_toKirchSpace (x : GolombSpace) : x.toKirchSpace.toGolombSpace = x := by rfl

/-- `Int.GolombSpace.toKirchSpace` is bijective. -/
theorem bijective_toKirchSpace : Function.Bijective toKirchSpace := by
  exact Function.bijective_iff_has_inverse.mpr ⟨KirchSpace.toGolombSpace, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### Arithmetic Progressions and Topology on `Int.GolombSpace` -/

/-- The two-sided arithmetic progression `{x : Int.GolombSpace | b ∣ x.val - a}`. -/
def arithProg (a b : ℤ) : Set GolombSpace := {x | b ∣ x.val - a}

/-- Definitional unfolding of `Int.GolombSpace.arithProg`. -/
theorem arithProg_def (a b : ℤ) : arithProg a b = {x | b ∣ x.val - a} := by rfl

@[simp, grind =]
theorem mem_arithProg_iff {a b : ℤ} {x : GolombSpace} :
    x ∈ arithProg a b ↔ b ∣ x.val - a := by rfl

/-- Membership in `Int.GolombSpace.arithProg a b` is equivalent to `x.val ≡ a [ZMOD b]`. -/
theorem mem_arithProg_iff_modEq {a b : ℤ} {x : GolombSpace} :
    x ∈ arithProg a b ↔ x.val ≡ a [ZMOD b] := by
  rw [mem_arithProg_iff, Int.modEq_iff_dvd, ← neg_sub, dvd_neg]

/-- Every point `x` belongs to the arithmetic progression `arithProg x.val b`. -/
theorem self_mem_arithProg (x : GolombSpace) (b : ℤ) : x ∈ arithProg x.val b := by
  simp

/-- Every step-`1` progression is all of `Int.GolombSpace`. -/
theorem arithProg_one (a : ℤ) : arithProg a 1 = Set.univ := by
  ext x; simp

/-- Negating the step leaves `Int.GolombSpace.arithProg` unchanged. -/
theorem arithProg_neg_right (a b : ℤ) : arithProg a (-b) = arithProg a b := by
  ext x; simp [neg_dvd]

/-- Preimage of `Int.GolombSpace.arithProg a b` under negation is `arithProg (-a) b`. -/
theorem preimage_neg_arithProg (a b : ℤ) :
    Neg.neg ⁻¹' arithProg a b = arithProg (-a) b := by
  ext x
  simp only [mem_preimage, mem_arithProg_iff, val_neg]
  rw [show -x.val - a = -(x.val - -a) by ring, dvd_neg]

/-- Image of `Int.GolombSpace.arithProg a b` under negation is `arithProg (-a) b`. -/
theorem neg_image_arithProg (a b : ℤ) :
    Neg.neg '' arithProg a b = arithProg (-a) b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : y ∈ Neg.neg ⁻¹' arithProg (-a) b := by
      rwa [preimage_neg_arithProg, neg_neg]
    exact this
  · intro hx
    refine ⟨-x, ?_, neg_neg x⟩
    change x ∈ Neg.neg ⁻¹' arithProg a b
    rwa [preimage_neg_arithProg]

private lemma arithProg_subset_of_mem_of_dvd {a b c : ℤ} {x : GolombSpace}
    (hx : x ∈ arithProg a b) (hbc : b ∣ c) : arithProg x.val c ⊆ arithProg a b := fun y hy ↦ by
  have h1 : b ∣ y.val - x.val := hbc.trans hy
  simpa [sub_add_sub_cancel] using dvd_add h1 hx

/-- The canonical basis of `Int.GolombSpace` consisting of coprime progressions `a.val + bℤ`
with `1 ≤ b`. -/
def golombBasis : Set (Set GolombSpace) :=
  {U | ∃ (a : GolombSpace) (b : ℕ), 1 ≤ b ∧ IsCoprime a.val (b : ℤ) ∧ U = arithProg a.val b}

/-- Definitional unfolding of `Int.GolombSpace.golombBasis`. -/
theorem golombBasis_def :
    golombBasis =
      {U | ∃ (a : GolombSpace) (b : ℕ),
        1 ≤ b ∧ IsCoprime a.val (b : ℤ) ∧ U = arithProg a.val b} := by rfl

/-- Membership characterization for `Int.GolombSpace.golombBasis`. -/
theorem mem_golombBasis_iff {U : Set GolombSpace} :
    U ∈ golombBasis ↔
      ∃ (a : GolombSpace) (b : ℕ), 1 ≤ b ∧ IsCoprime a.val (b : ℤ) ∧ U = arithProg a.val b := by
  rfl

/-- The Golomb topology on `Int.GolombSpace`, generated by `golombBasis`. -/
instance : TopologicalSpace GolombSpace := TopologicalSpace.generateFrom golombBasis

/-- `Int.GolombSpace.golombBasis` is a topological basis for `Int.GolombSpace`. -/
theorem isTopologicalBasis_golombBasis : TopologicalSpace.IsTopologicalBasis golombBasis := by
  refine TopologicalSpace.IsTopologicalBasis.mk ?_ ?_ rfl
  · rintro U₁ ⟨a₁, b₁, hb₁, hcop₁, rfl⟩ U₂ ⟨a₂, b₂, hb₂, hcop₂, rfl⟩ x ⟨hx₁, hx₂⟩
    have hc : 1 ≤ Nat.lcm b₁ b₂ := Nat.lcm_pos (by omega) (by omega)
    have hcopx : IsCoprime x.val (Nat.lcm b₁ b₂ : ℤ) :=
      isCoprime_lcm_nat (isCoprime_of_dvd_sub hcop₁ hx₁) (isCoprime_of_dvd_sub hcop₂ hx₂)
    exact ⟨arithProg x.val (Nat.lcm b₁ b₂), ⟨x, Nat.lcm b₁ b₂, hc, hcopx, rfl⟩,
      self_mem_arithProg x _, subset_inter
        (arithProg_subset_of_mem_of_dvd hx₁ (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left b₁ b₂)))
        (arithProg_subset_of_mem_of_dvd hx₂ (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right b₁ b₂)))⟩
  · refine eq_univ_of_forall fun x ↦ mem_sUnion.mpr ?_
    refine ⟨arithProg (1 : GolombSpace).val (1 : ℕ), ⟨1, 1, le_rfl, isCoprime_one_left, rfl⟩, ?_⟩
    simp [arithProg_one]

/-- Every coprime progression `arithProg a b` with `b ≠ 0` is open in `Int.GolombSpace`. -/
theorem isOpen_arithProg {a b : ℤ} (hb : b ≠ 0) (hcop : IsCoprime a b) :
    IsOpen (arithProg a b) := by
  by_cases ha : a = 0
  · subst ha
    have hu : IsUnit b := isCoprime_zero_left.mp hcop
    have huniv : arithProg 0 b = Set.univ := by
      ext x; simp [hu.dvd]
    rw [huniv]
    exact isOpen_univ
  · have hb' : 1 ≤ b.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb)
    rcases Int.natAbs_eq b with hb_eq | hb_eq
    · rw [hb_eq] at hcop ⊢
      exact isTopologicalBasis_golombBasis.isOpen ⟨⟨a, ha⟩, b.natAbs, hb', hcop, rfl⟩
    · rw [hb_eq] at hcop ⊢
      rw [arithProg_neg_right]
      rcases hcop with ⟨u, v, huv⟩
      have hcop' : IsCoprime a (b.natAbs : ℤ) :=
        ⟨u, -v, by rw [show u * a + -v * (b.natAbs : ℤ) = u * a + v * -(b.natAbs : ℤ) by ring, huv]⟩
      exact isTopologicalBasis_golombBasis.isOpen ⟨⟨a, ha⟩, b.natAbs, hb', hcop', rfl⟩

/-- Every open neighborhood of `x` in `Int.GolombSpace` contains a coprime progression centered
at `x`. -/
theorem exists_coprime_arithProg_subset {U : Set GolombSpace} {x : GolombSpace}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ b : ℕ, 1 ≤ b ∧ IsCoprime x.val (b : ℤ) ∧ arithProg x.val b ⊆ U := by
  obtain ⟨V, ⟨a, b, hb, hcop, rfl⟩, hxV, hVU⟩ :=
    isTopologicalBasis_golombBasis.exists_subset_of_mem_open hx hU
  exact ⟨b, hb, isCoprime_of_dvd_sub hcop hxV,
    (arithProg_subset_of_mem_of_dvd hxV dvd_rfl).trans hVU⟩

/-- Arbitrarily large step refinement for open neighborhoods in `Int.GolombSpace`. -/
theorem exists_gt_coprime_arithProg_subset {U : Set GolombSpace} {x : GolombSpace}
    (hU : IsOpen U) (hx : x ∈ U) (B : ℕ) :
    ∃ b : ℕ, B < b ∧ IsCoprime x.val (b : ℤ) ∧ arithProg x.val b ⊆ U := by
  obtain ⟨b₀, hb₀, hcop₀, hsub₀⟩ := exists_coprime_arithProg_subset hU hx
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (max B x.natAbs + b₀ + 1)
  have hBq : B < q := by omega
  have hqx : ¬ q ∣ x.natAbs := fun hd ↦
    absurd (Nat.le_of_dvd x.natAbs_pos hd) (by omega)
  have hcop_q : IsCoprime x.val (q : ℤ) :=
    isCoprime_int_nat_iff.mpr ((hq.coprime_iff_not_dvd.mpr hqx).symm)
  refine ⟨b₀ * q, lt_of_lt_of_le (by omega : B < 1 * q) (Nat.mul_le_mul_right q hb₀), ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact hcop₀.mul_right hcop_q
  · exact (arithProg_subset_of_mem_of_dvd (self_mem_arithProg x _)
      (Int.ofNat_dvd.mpr (dvd_mul_right b₀ q))).trans hsub₀

end GolombSpace

/-! ### Arithmetic Progressions, Basis, and Subbase on `Int.KirchSpace` -/

namespace KirchSpace

/-- The two-sided arithmetic progression `{x : Int.KirchSpace | b ∣ x.val - a}`. -/
def arithProg (a b : ℤ) : Set KirchSpace := {x | b ∣ x.val - a}

/-- Definitional unfolding of `Int.KirchSpace.arithProg`. -/
theorem arithProg_def (a b : ℤ) : arithProg a b = {x | b ∣ x.val - a} := by rfl

@[simp, grind =]
theorem mem_arithProg_iff {a b : ℤ} {x : KirchSpace} :
    x ∈ arithProg a b ↔ b ∣ x.val - a := by rfl

/-- Membership in `Int.KirchSpace.arithProg a b` is equivalent to `x.val ≡ a [ZMOD b]`. -/
theorem mem_arithProg_iff_modEq {a b : ℤ} {x : KirchSpace} :
    x ∈ arithProg a b ↔ x.val ≡ a [ZMOD b] := by
  rw [mem_arithProg_iff, Int.modEq_iff_dvd, ← neg_sub, dvd_neg]

/-- Every point `x` belongs to the arithmetic progression `arithProg x.val b`. -/
theorem self_mem_arithProg (x : KirchSpace) (b : ℤ) : x ∈ arithProg x.val b := by
  simp

/-- Every step-`1` progression is all of `Int.KirchSpace`. -/
theorem arithProg_one (a : ℤ) : arithProg a 1 = Set.univ := by
  ext x; simp

/-- Negating the step leaves `Int.KirchSpace.arithProg` unchanged. -/
theorem arithProg_neg_right (a b : ℤ) : arithProg a (-b) = arithProg a b := by
  ext x; simp [neg_dvd]

/-- Preimage of `Int.KirchSpace.arithProg a b` under negation is `arithProg (-a) b`. -/
theorem preimage_neg_arithProg (a b : ℤ) :
    Neg.neg ⁻¹' arithProg a b = arithProg (-a) b := by
  ext x
  simp only [mem_preimage, mem_arithProg_iff, val_neg]
  rw [show -x.val - a = -(x.val - -a) by ring, dvd_neg]

/-- Image of `Int.KirchSpace.arithProg a b` under negation is `arithProg (-a) b`. -/
theorem neg_image_arithProg (a b : ℤ) :
    Neg.neg '' arithProg a b = arithProg (-a) b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : y ∈ Neg.neg ⁻¹' arithProg (-a) b := by
      rwa [preimage_neg_arithProg, neg_neg]
    exact this
  · intro hx
    refine ⟨-x, ?_, neg_neg x⟩
    change x ∈ Neg.neg ⁻¹' arithProg a b
    rwa [preimage_neg_arithProg]

private lemma arithProg_subset_of_mem_of_dvd {a b c : ℤ} {x : KirchSpace}
    (hx : x ∈ arithProg a b) (hbc : b ∣ c) : arithProg x.val c ⊆ arithProg a b := fun y hy ↦ by
  have h1 : b ∣ y.val - x.val := hbc.trans hy
  simpa [sub_add_sub_cancel] using dvd_add h1 hx

/-- The canonical basis of `Int.KirchSpace` consisting of coprime squarefree-step progressions
`a.val + bℤ` with `1 ≤ b`. -/
def kirchBasis : Set (Set KirchSpace) :=
  {U | ∃ (a : KirchSpace) (b : ℕ),
    1 ≤ b ∧ IsCoprime a.val (b : ℤ) ∧ Squarefree b ∧ U = arithProg a.val b}

/-- Definitional unfolding of `Int.KirchSpace.kirchBasis`. -/
theorem kirchBasis_def :
    kirchBasis =
      {U | ∃ (a : KirchSpace) (b : ℕ),
        1 ≤ b ∧ IsCoprime a.val (b : ℤ) ∧ Squarefree b ∧ U = arithProg a.val b} := by rfl

/-- Membership characterization for `Int.KirchSpace.kirchBasis`. -/
theorem mem_kirchBasis_iff {U : Set KirchSpace} :
    U ∈ kirchBasis ↔
      ∃ (a : KirchSpace) (b : ℕ),
        1 ≤ b ∧ IsCoprime a.val (b : ℤ) ∧ Squarefree b ∧ U = arithProg a.val b := by
  rfl

/-- The canonical prime-step subbase of `Int.KirchSpace` consisting of progressions `a.val + pℤ`
with `p` prime and `¬ (p : ℤ) ∣ a.val`. -/
def kirchSubbase : Set (Set KirchSpace) :=
  {U | ∃ (a : KirchSpace) (p : ℕ), p.Prime ∧ ¬ (p : ℤ) ∣ a.val ∧ U = arithProg a.val p}

/-- Definitional unfolding of `Int.KirchSpace.kirchSubbase`. -/
theorem kirchSubbase_def :
    kirchSubbase =
      {U | ∃ (a : KirchSpace) (p : ℕ), p.Prime ∧ ¬ (p : ℤ) ∣ a.val ∧ U = arithProg a.val p} := by
  rfl

/-- Membership characterization for `Int.KirchSpace.kirchSubbase`. -/
theorem mem_kirchSubbase_iff {U : Set KirchSpace} :
    U ∈ kirchSubbase ↔
      ∃ (a : KirchSpace) (p : ℕ), p.Prime ∧ ¬ (p : ℤ) ∣ a.val ∧ U = arithProg a.val p := by
  rfl

/-- The Kirch topology on `Int.KirchSpace`, generated by `kirchBasis`. -/
instance : TopologicalSpace KirchSpace := TopologicalSpace.generateFrom kirchBasis

/-- `Int.KirchSpace.kirchBasis` is a topological basis for `Int.KirchSpace`. -/
theorem isTopologicalBasis_kirchBasis : TopologicalSpace.IsTopologicalBasis kirchBasis := by
  refine TopologicalSpace.IsTopologicalBasis.mk ?_ ?_ rfl
  · rintro U₁ ⟨a₁, b₁, hb₁, hcop₁, hsq₁, rfl⟩ U₂ ⟨a₂, b₂, hb₂, hcop₂, hsq₂, rfl⟩ x ⟨hx₁, hx₂⟩
    have hc : 1 ≤ Nat.lcm b₁ b₂ := Nat.lcm_pos (by omega) (by omega)
    have hcopx : IsCoprime x.val (Nat.lcm b₁ b₂ : ℤ) :=
      isCoprime_lcm_nat (isCoprime_of_dvd_sub hcop₁ hx₁) (isCoprime_of_dvd_sub hcop₂ hx₂)
    exact ⟨arithProg x.val (Nat.lcm b₁ b₂),
      ⟨x, Nat.lcm b₁ b₂, hc, hcopx, squarefree_lcm_nat hsq₁ hsq₂, rfl⟩,
      self_mem_arithProg x _, subset_inter
        (arithProg_subset_of_mem_of_dvd hx₁ (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left b₁ b₂)))
        (arithProg_subset_of_mem_of_dvd hx₂ (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right b₁ b₂)))⟩
  · refine eq_univ_of_forall fun x ↦ mem_sUnion.mpr ?_
    refine ⟨arithProg (1 : KirchSpace).val (1 : ℕ),
      ⟨1, 1, le_rfl, isCoprime_one_left, squarefree_one, rfl⟩, ?_⟩
    simp [arithProg_one]

/-- The Kirch topology on `Int.KirchSpace` is equivalently generated by `kirchSubbase`. -/
theorem eq_generateFrom_kirchSubbase :
    (inferInstance : TopologicalSpace KirchSpace) =
      TopologicalSpace.generateFrom kirchSubbase := by
  refine le_antisymm ?_ ?_
  · refine le_generateFrom ?_
    rintro U ⟨a, p, hp, hndvd, rfl⟩
    have hcop : IsCoprime a.val (p : ℤ) :=
      isCoprime_int_nat_iff.mpr
        ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hndvd (Int.ofNat_dvd_left.mpr hd)).symm)
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, p, hp.one_lt.le, hcop, hp.squarefree, rfl⟩
  · refine le_generateFrom ?_
    rintro U ⟨a, b, hb, hcop, hsq, rfl⟩
    let _ : TopologicalSpace KirchSpace := TopologicalSpace.generateFrom kirchSubbase
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hb1 : b = 1
    · subst hb1
      obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
      have hndvd : ¬ (p : ℤ) ∣ x.val := fun hd ↦
        absurd (Nat.le_of_dvd x.natAbs_pos (Int.ofNat_dvd_left.mp hd)) (by omega)
      exact ⟨arithProg x.val p,
        arithProg_subset_of_mem_of_dvd hx (one_dvd _),
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, p, hp, hndvd, rfl⟩,
        self_mem_arithProg x p⟩
    · have hxcop : IsCoprime x.val (b : ℤ) := isCoprime_of_dvd_sub hcop hx
      refine ⟨arithProg x.val b, arithProg_subset_of_mem_of_dvd hx dvd_rfl, ?_,
        self_mem_arithProg x b⟩
      have heq : arithProg x.val b = ⋂ p : b.primeFactors, arithProg x.val (p.1 : ℤ) := by
        ext y
        simp only [mem_arithProg_iff, mem_iInter, Subtype.forall]
        exact ⟨fun hy p hp ↦ (Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)).trans hy,
          int_dvd_of_squarefree_primeFactors hsq⟩
      rw [heq]
      refine isOpen_iInter_of_finite fun ⟨p, hp⟩ ↦ ?_
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hndvd : ¬ (p : ℤ) ∣ x.val := by
        intro hd
        have hpb : (p : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
        exact not_dvd_of_one_lt_of_isCoprime hp'.one_lt
          (hxcop.of_isCoprime_of_dvd_right hpb) hd
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, p, hp', hndvd, rfl⟩

/-- Every coprime progression `arithProg a b` with `b ≠ 0` and `Squarefree b.natAbs` is open in
`Int.KirchSpace`. -/
theorem isOpen_arithProg {a b : ℤ} (hb : b ≠ 0) (hcop : IsCoprime a b)
    (hsq : Squarefree b.natAbs) : IsOpen (arithProg a b) := by
  by_cases ha : a = 0
  · subst ha
    have hu : IsUnit b := isCoprime_zero_left.mp hcop
    have huniv : arithProg 0 b = Set.univ := by
      ext x; simp [hu.dvd]
    rw [huniv]
    exact isOpen_univ
  · have hb' : 1 ≤ b.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb)
    rcases Int.natAbs_eq b with hb_eq | hb_eq
    · rw [hb_eq] at hcop ⊢
      exact isTopologicalBasis_kirchBasis.isOpen ⟨⟨a, ha⟩, b.natAbs, hb', hcop, hsq, rfl⟩
    · rw [hb_eq] at hcop ⊢
      rw [arithProg_neg_right]
      rcases hcop with ⟨u, v, huv⟩
      have hcop' : IsCoprime a (b.natAbs : ℤ) :=
        ⟨u, -v, by rw [show u * a + -v * (b.natAbs : ℤ) = u * a + v * -(b.natAbs : ℤ) by ring, huv]⟩
      exact isTopologicalBasis_kirchBasis.isOpen ⟨⟨a, ha⟩, b.natAbs, hb', hcop', hsq, rfl⟩

/-- Every prime-step progression `arithProg a p` with `¬ (p : ℤ) ∣ a` is open in
`Int.KirchSpace`. -/
theorem isOpen_arithProg_prime {a : ℤ} {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p : ℤ) ∣ a) :
    IsOpen (arithProg a p) := by
  have hcop : IsCoprime a (p : ℤ) :=
    isCoprime_int_nat_iff.mpr
      ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hndvd (Int.ofNat_dvd_left.mpr hd)).symm)
  exact isOpen_arithProg (Int.natCast_ne_zero.mpr hp.ne_zero) hcop
    (by simpa using hp.squarefree)

/-- Every open neighborhood of `x` in `Int.KirchSpace` contains a coprime squarefree-step
progression centered at `x`. -/
theorem exists_squarefree_coprime_arithProg_subset {U : Set KirchSpace} {x : KirchSpace}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ b : ℕ, 1 ≤ b ∧ IsCoprime x.val (b : ℤ) ∧ Squarefree b ∧ arithProg x.val b ⊆ U := by
  obtain ⟨V, ⟨a, b, hb, hcop, hsq, rfl⟩, hxV, hVU⟩ :=
    isTopologicalBasis_kirchBasis.exists_subset_of_mem_open hx hU
  exact ⟨b, hb, isCoprime_of_dvd_sub hcop hxV, hsq,
    (arithProg_subset_of_mem_of_dvd hxV dvd_rfl).trans hVU⟩

/-- Arbitrarily large squarefree step refinement: every open neighborhood of `x` in
`Int.KirchSpace` contains a coprime squarefree-step progression centered at `x` with step
strictly exceeding any prescribed bound `B`. -/
theorem exists_gt_squarefree_coprime_arithProg_subset {U : Set KirchSpace} {x : KirchSpace}
    (hU : IsOpen U) (hx : x ∈ U) (B : ℕ) :
    ∃ b : ℕ, B < b ∧ IsCoprime x.val (b : ℤ) ∧ Squarefree b ∧ arithProg x.val b ⊆ U := by
  obtain ⟨b₀, hb₀, hcop₀, hsq₀, hsub₀⟩ := exists_squarefree_coprime_arithProg_subset hU hx
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (max B x.natAbs + b₀ + 1)
  have hBq : B < q := by omega
  have hqx : ¬ q ∣ x.natAbs := fun hd ↦
    absurd (Nat.le_of_dvd x.natAbs_pos hd) (by omega)
  have hqb₀ : ¬ q ∣ b₀ := fun hd ↦
    absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hcop_q : IsCoprime x.val (q : ℤ) :=
    isCoprime_int_nat_iff.mpr ((hq.coprime_iff_not_dvd.mpr hqx).symm)
  have hcop_b₀q : Nat.Coprime b₀ q := (hq.coprime_iff_not_dvd.mpr hqb₀).symm
  refine ⟨b₀ * q, lt_of_lt_of_le (by omega : B < 1 * q) (Nat.mul_le_mul_right q hb₀), ?_,
    hcop_b₀q.lcm_eq_mul ▸ squarefree_lcm_nat hsq₀ hq.squarefree, ?_⟩
  · rw [Nat.cast_mul]
    exact hcop₀.mul_right hcop_q
  · exact (arithProg_subset_of_mem_of_dvd (self_mem_arithProg x _)
      (Int.ofNat_dvd.mpr (dvd_mul_right b₀ q))).trans hsub₀

end KirchSpace

/-! ### Separation, Strictness, Negation Homeomorphism, Subspace Induction, Primes, Closure, and
Superconnectedness -/

namespace GolombSpace

/-- `Int.GolombSpace` is Hausdorff (`T2Space`). -/
instance : T2Space GolombSpace := by
  refine t2Space_iff_disjoint_nhds.mpr fun x y hxy ↦ ?_
  obtain ⟨p, hp, hpx, hpy, hpxy⟩ :=
    exists_prime_separating_int (fun h ↦ hxy (GolombSpace.ext h)) x.ne_zero y.ne_zero
  have hcopx : IsCoprime x.val (p : ℤ) :=
    isCoprime_int_nat_iff.mpr
      ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hpx (Int.ofNat_dvd_left.mpr hd)).symm)
  have hcopy : IsCoprime y.val (p : ℤ) :=
    isCoprime_int_nat_iff.mpr
      ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hpy (Int.ofNat_dvd_left.mpr hd)).symm)
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  refine Filter.disjoint_iff.mpr
    ⟨arithProg x.val p, (isOpen_arithProg hp0 hcopx).mem_nhds (self_mem_arithProg x p),
     arithProg y.val p, (isOpen_arithProg hp0 hcopy).mem_nhds (self_mem_arithProg y p),
     Set.disjoint_left.mpr fun z hzx hzy ↦ hpxy ?_⟩
  have h1 : (p : ℤ) ∣ z.val - y.val := hzy
  have h2 : (p : ℤ) ∣ x.val - z.val := by
    rw [← neg_sub]; exact dvd_neg.mpr hzx
  simpa [sub_add_sub_cancel] using dvd_add h2 h1

/-- The identity map `Int.GolombSpace.toKirchSpace` is continuous: the Kirch topology on
nonzero integers is coarser than the Golomb topology. -/
theorem continuous_toKirchSpace : Continuous toKirchSpace := by
  rw [continuous_generateFrom_iff]
  rintro U ⟨a, b, hb, hcop, _, rfl⟩
  exact isOpen_arithProg (Int.natCast_ne_zero.mpr (by omega)) hcop

/-- The arithmetic progression `1 + 4ℤ` is open in `Int.GolombSpace`. -/
theorem isOpen_arithProg_one_four : IsOpen (arithProg 1 4) := by
  exact isOpen_arithProg (by decide) isCoprime_one_left

/-- Negation on `Int.GolombSpace` is continuous. -/
instance : ContinuousNeg GolombSpace where
  continuous_neg := by
    rw [continuous_generateFrom_iff]
    rintro U ⟨a, b, hb, hcop, rfl⟩
    rw [preimage_neg_arithProg]
    rcases hcop with ⟨u, v, huv⟩
    have hcop' : IsCoprime (-a.val) (b : ℤ) :=
      ⟨-u, v, by rw [show -u * -a.val + v * (b : ℤ) = u * a.val + v * (b : ℤ) by ring, huv]⟩
    exact isOpen_arithProg (Int.natCast_ne_zero.mpr (by omega)) hcop'

/-- Involutive negation `x ↦ -x` as a self-homeomorphism of `Int.GolombSpace`. -/
def negHomeomorph : GolombSpace ≃ₜ GolombSpace where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

@[simp, grind =]
theorem negHomeomorph_apply (x : GolombSpace) : negHomeomorph x = -x := by rfl

@[simp, grind =]
theorem negHomeomorph_symm : negHomeomorph.symm = negHomeomorph := by rfl

/-- `Int.GolombSpace.negHomeomorph` is an involution in the homeomorphism group. -/
theorem negHomeomorph_trans_self :
    negHomeomorph.trans negHomeomorph = Homeomorph.refl GolombSpace := by
  exact Homeomorph.ext neg_neg

/-- `Int.GolombSpace.negHomeomorph` is distinct from the identity homeomorphism. -/
theorem negHomeomorph_ne_refl : negHomeomorph ≠ Homeomorph.refl GolombSpace := by
  intro h
  exact neg_ne_self 1 (DFunLike.congr_fun h 1)

/-- The canonical embedding `ofGolombSpace : _root_.GolombSpace → Int.GolombSpace` induces the
positive-integer Golomb topology as the exact subspace topology from `Int.GolombSpace`. -/
theorem isInducing_ofGolombSpace : Topology.IsInducing ofGolombSpace := by
  refine ⟨TopologicalSpace.ext_iff.mpr fun W ↦ ?_⟩
  rw [isOpen_induced_iff]
  constructor
  · intro hW
    have hsub : ∀ x : W, ∃ U : Set GolombSpace, IsOpen U ∧
        x.1 ∈ ofGolombSpace ⁻¹' U ∧ ofGolombSpace ⁻¹' U ⊆ W := by
      rintro ⟨x, hxW⟩
      obtain ⟨b, hcop, hbW⟩ := _root_.GolombSpace.exists_coprime_arithProg_subset hW hxW
      obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (x.natVal + 1)
      have hqx : ¬ q ∣ x.natVal := fun hd ↦
        absurd (Nat.le_of_dvd x.natVal_pos hd) (by omega)
      have hcop_q : Nat.Coprime x.natVal q := (hq.coprime_iff_not_dvd.mpr hqx).symm
      let b' : ℕ := (b : ℕ) * q
      have hb'gt : x.natVal < b' := by
        have hb1 : 1 ≤ (b : ℕ) := b.pos
        dsimp [b']; nlinarith
      have hcop' : IsCoprime (x.natVal : ℤ) (b' : ℤ) :=
        isCoprime_int_nat_iff.mpr (hcop.mul_right hcop_q)
      refine ⟨arithProg (x.natVal : ℤ) b',
        isOpen_arithProg (Int.natCast_ne_zero.mpr (by omega)) hcop', by simp, ?_⟩
      intro y hy
      apply hbW
      rw [_root_.GolombSpace.mem_arithProg_iff, PNat.mem_arithProg_iff_le_and_modEq]
      have hdvd' : (b' : ℤ) ∣ (y.natVal : ℤ) - (x.natVal : ℤ) := hy
      have hle : x.natVal ≤ y.natVal := by
        by_contra hlt
        push Not at hlt
        have hpos : 0 < ((y.natVal : ℤ) - (x.natVal : ℤ)).natAbs :=
          Int.natAbs_pos.mpr (by omega)
        have hle_abs : b' ≤ ((y.natVal : ℤ) - (x.natVal : ℤ)).natAbs :=
          Nat.le_of_dvd hpos (Int.ofNat_dvd_left.mp hdvd')
        have habs_lt : ((y.natVal : ℤ) - (x.natVal : ℤ)).natAbs < x.natVal := by
          have := y.natVal_pos; omega
        omega
      have hdvd_b : ((b : ℕ) : ℤ) ∣ (y.natVal : ℤ) - (x.natVal : ℤ) :=
        (Int.ofNat_dvd.mpr (dvd_mul_right (b : ℕ) q)).trans hdvd'
      exact ⟨hle, (Nat.modEq_iff_dvd.mpr hdvd_b).symm⟩
    choose U hUopen hxU hUW using hsub
    refine ⟨⋃ x : W, U x, isOpen_iUnion hUopen, ?_⟩
    ext y
    simp only [preimage_iUnion, mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨z, hzW, hyz⟩ ↦ hUW ⟨z, hzW⟩ hyz, fun hyW ↦ ⟨y, hyW, hxU ⟨y, hyW⟩⟩⟩
  · rintro ⟨U, hU, rfl⟩
    rw [isOpen_iff_forall_mem_open]
    intro x hxU
    obtain ⟨b, hb, hcop, hsub⟩ := exists_coprime_arithProg_subset hU hxU
    have hcop_nat : Nat.Coprime (x.val : ℕ) b := by
      have := isCoprime_int_nat_iff.mp hcop
      simpa [_root_.GolombSpace.natVal_def] using this
    refine ⟨_root_.GolombSpace.arithProg x.val ⟨b, by omega⟩, ?_,
      _root_.GolombSpace.isOpen_arithProg hcop_nat,
      _root_.GolombSpace.mk_mem_arithProg x.val ⟨b, by omega⟩⟩
    intro y hy
    apply hsub
    rcases hy with ⟨k, hk⟩
    change (b : ℤ) ∣ (ofGolombSpace y).val - (ofGolombSpace x).val
    rw [val_ofGolombSpace, val_ofGolombSpace]
    refine ⟨(k : ℤ), ?_⟩
    have hk' : (y.natVal : ℤ) = (x.natVal : ℤ) + (b : ℤ) * (k : ℤ) := by
      simpa [_root_.GolombSpace.natVal_def] using congrArg (Nat.cast (R := ℤ)) hk
    linarith

/-- Positive prime numbers are dense in `Int.GolombSpace`. -/
theorem dense_pos_primes : Dense {x : GolombSpace | 0 < x.val ∧ x.natAbs.Prime} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x₀, hx₀⟩
  obtain ⟨b, hb, hcop, hsub⟩ := exists_gt_coprime_arithProg_subset hU hx₀ 1
  have hb_pos : (0 : ℤ) < (b : ℤ) := by omega
  let r : ℕ := (x₀.val % (b : ℤ)).toNat
  have hr_eq : (r : ℤ) = x₀.val % (b : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg x₀.val hb_pos.ne')
  have hrx : (b : ℤ) ∣ (r : ℤ) - x₀.val := by
    rw [hr_eq, ← Int.modEq_iff_dvd]
    exact (Int.mod_modEq x₀.val b).symm
  have hcop_r : Nat.Coprime r b := by
    have := isCoprime_of_dvd_sub hcop hrx
    simpa [isCoprime_int_nat_iff] using this
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq r (by omega) hcop_r
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  refine ⟨ofInt (p : ℤ) hp_ne, hsub ?_, by simp [hp.pos], by simpa using hp⟩
  rw [mem_arithProg_iff, val_ofInt]
  have hpr : (b : ℤ) ∣ (p : ℤ) - (r : ℤ) := Nat.modEq_iff_dvd.mp hmod.symm
  simpa [sub_add_sub_cancel] using dvd_add hpr hrx

/-- Every nonempty open subset of `Int.GolombSpace` contains a positive prime integer. -/
theorem exists_prime_mem_of_isOpen {U : Set GolombSpace} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, 0 < x.val ∧ x.natAbs.Prime := by
  exact dense_iff_inter_open.mp dense_pos_primes U hU hne

/-- Every nonzero multiple `x` of `b` lies in the closure of `Int.GolombSpace.arithProg a b`. -/
theorem mem_closure_arithProg_of_dvd {a b : ℤ} {x : GolombSpace} (h : b ∣ x.val) :
    x ∈ closure (arithProg a b) := by
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨d, hd, hcop_xd, hsub⟩ := exists_gt_coprime_arithProg_subset hU hxU 1
  have hcop_bd : IsCoprime b (d : ℤ) := hcop_xd.of_isCoprime_of_dvd_left h
  have hg1 : Int.gcd b (d : ℤ) = 1 := by
    have := isCoprime_int_nat_iff.mp hcop_bd
    exact this
  obtain ⟨z, hz0, hzx, hza⟩ :=
    exists_ne_zero_dvd_sub_of_gcd_dvd hd hcop_xd (by rw [hg1, Nat.cast_one]; exact one_dvd _)
  exact ⟨ofInt z hz0, hsub hzx, hza⟩

/-- `Int.GolombSpace` is superconnected: every nonempty finite family of nonempty open subsets
has nonempty intersection of closures. -/
theorem isSuperconnectedSpace : TopologicalSpace.IsSuperconnectedSpace GolombSpace := by
  classical
  intro S hfin _ hS
  have hstep : ∀ U ∈ hfin.toFinset, ∃ a : ℤ, ∃ b : ℕ, 1 ≤ b ∧ arithProg a b ⊆ U := by
    intro U hU
    obtain ⟨hUo, ⟨x, hx⟩⟩ := hS U (hfin.mem_toFinset.mp hU)
    obtain ⟨b, hb, _, hsub⟩ := exists_coprime_arithProg_subset hUo hx
    exact ⟨x.val, b, hb, hsub⟩
  let bFun : Set GolombSpace → ℕ := fun U ↦
    if hU : U ∈ hfin.toFinset then (hstep U hU).choose_spec.choose else 1
  let M : ℕ := ∏ U ∈ hfin.toFinset, bFun U
  have hMpos : 0 < M := Finset.prod_pos fun U hU ↦ by
    simp only [bFun, hU, ↓reduceDIte]
    exact (hstep U hU).choose_spec.choose_spec.1
  refine ⟨ofInt (M : ℤ) (by omega), mem_iInter₂.mpr fun U hUS ↦ ?_⟩
  have hU : U ∈ hfin.toFinset := hfin.mem_toFinset.mpr hUS
  have hsub : arithProg (hstep U hU).choose (bFun U) ⊆ U := by
    simp only [bFun, hU, ↓reduceDIte]
    exact (hstep U hU).choose_spec.choose_spec.2
  have hdvd : (bFun U : ℤ) ∣ (ofInt (M : ℤ) (by omega)).val :=
    Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem bFun hU)
  exact closure_mono hsub (mem_closure_arithProg_of_dvd hdvd)

/-- `Int.GolombSpace` is connected (`ConnectedSpace`). -/
instance : ConnectedSpace GolombSpace := isSuperconnectedSpace.connectedSpace

end GolombSpace

namespace KirchSpace

/-- `Int.KirchSpace` is Hausdorff (`T2Space`). -/
instance : T2Space KirchSpace := by
  refine t2Space_iff_disjoint_nhds.mpr fun x y hxy ↦ ?_
  obtain ⟨p, hp, hpx, hpy, hpxy⟩ :=
    exists_prime_separating_int (fun h ↦ hxy (KirchSpace.ext h)) x.ne_zero y.ne_zero
  refine Filter.disjoint_iff.mpr
    ⟨arithProg x.val p, (isOpen_arithProg_prime hp hpx).mem_nhds (self_mem_arithProg x p),
     arithProg y.val p, (isOpen_arithProg_prime hp hpy).mem_nhds (self_mem_arithProg y p),
     Set.disjoint_left.mpr fun z hzx hzy ↦ hpxy ?_⟩
  have h1 : (p : ℤ) ∣ z.val - y.val := hzy
  have h2 : (p : ℤ) ∣ x.val - z.val := by
    rw [← neg_sub]; exact dvd_neg.mpr hzx
  simpa [sub_add_sub_cancel] using dvd_add h2 h1

/-- Strictness witness: the progression `1 + 4ℤ` is not open in `Int.KirchSpace`. -/
theorem not_isOpen_arithProg_one_four : ¬ IsOpen (arithProg 1 4) := by
  intro hopen
  have hmem1 : (1 : KirchSpace) ∈ arithProg 1 4 := by simp
  obtain ⟨b, hb, _, hsq, hsub⟩ :=
    exists_gt_squarefree_coprime_arithProg_subset hopen hmem1 1
  have hz : (1 + (b : ℤ)) ≠ 0 := by omega
  have hmem_b : ofInt (1 + (b : ℤ)) hz ∈ arithProg 1 b := ⟨1, by simp⟩
  have hmem_4 : (4 : ℤ) ∣ (ofInt (1 + (b : ℤ)) hz).val - 1 := hsub hmem_b
  have h22 : 2 * 2 ∣ b := Int.ofNat_dvd.mp (by simpa using hmem_4)
  exact absurd (hsq 2 h22) (by decide)

/-- The identity bijection `Int.KirchSpace.toGolombSpace` is not continuous: the Kirch topology
on nonzero integers is strictly coarser than the Golomb topology. -/
theorem not_continuous_toGolombSpace : ¬ Continuous toGolombSpace := by
  intro hcont
  exact not_isOpen_arithProg_one_four (GolombSpace.isOpen_arithProg_one_four.preimage hcont)

/-- Negation on `Int.KirchSpace` is continuous. -/
instance : ContinuousNeg KirchSpace where
  continuous_neg := by
    rw [continuous_generateFrom_iff]
    rintro U ⟨a, b, hb, hcop, hsq, rfl⟩
    rw [preimage_neg_arithProg]
    rcases hcop with ⟨u, v, huv⟩
    have hcop' : IsCoprime (-a.val) (b : ℤ) :=
      ⟨-u, v, by rw [show -u * -a.val + v * (b : ℤ) = u * a.val + v * (b : ℤ) by ring, huv]⟩
    exact isOpen_arithProg (Int.natCast_ne_zero.mpr (by omega)) hcop' (by simpa using hsq)

/-- Involutive negation `x ↦ -x` as a self-homeomorphism of `Int.KirchSpace`. -/
def negHomeomorph : KirchSpace ≃ₜ KirchSpace where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

@[simp, grind =]
theorem negHomeomorph_apply (x : KirchSpace) : negHomeomorph x = -x := by rfl

@[simp, grind =]
theorem negHomeomorph_symm : negHomeomorph.symm = negHomeomorph := by rfl

/-- `Int.KirchSpace.negHomeomorph` is an involution in the homeomorphism group. -/
theorem negHomeomorph_trans_self :
    negHomeomorph.trans negHomeomorph = Homeomorph.refl KirchSpace := by
  exact Homeomorph.ext neg_neg

/-- `Int.KirchSpace.negHomeomorph` is distinct from the identity homeomorphism. -/
theorem negHomeomorph_ne_refl : negHomeomorph ≠ Homeomorph.refl KirchSpace := by
  intro h
  exact neg_ne_self 1 (DFunLike.congr_fun h 1)

/-- The canonical embedding `ofKirchSpace : _root_.KirchSpace → Int.KirchSpace` induces the
positive-integer Kirch topology as the exact subspace topology from `Int.KirchSpace`. -/
theorem isInducing_ofKirchSpace : Topology.IsInducing ofKirchSpace := by
  refine ⟨TopologicalSpace.ext_iff.mpr fun W ↦ ?_⟩
  rw [isOpen_induced_iff]
  constructor
  · intro hW
    have hsub : ∀ x : W, ∃ U : Set KirchSpace, IsOpen U ∧
        x.1 ∈ ofKirchSpace ⁻¹' U ∧ ofKirchSpace ⁻¹' U ⊆ W := by
      rintro ⟨x, hxW⟩
      obtain ⟨b, hcop, hsq, hbW⟩ :=
        _root_.KirchSpace.exists_squarefree_coprime_arithProg_subset hW hxW
      obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (max x.natVal (b : ℕ) + 1)
      have hqx : ¬ q ∣ x.natVal := fun hd ↦
        absurd (Nat.le_of_dvd x.natVal_pos hd) (by omega)
      have hqb : ¬ q ∣ (b : ℕ) := fun hd ↦
        absurd (Nat.le_of_dvd b.pos hd) (by omega)
      have hcop_q : Nat.Coprime x.natVal q := (hq.coprime_iff_not_dvd.mpr hqx).symm
      have hcop_bq : Nat.Coprime (b : ℕ) q := (hq.coprime_iff_not_dvd.mpr hqb).symm
      let b' : ℕ := (b : ℕ) * q
      have hb'gt : x.natVal < b' := by
        have hb1 : 1 ≤ (b : ℕ) := b.pos
        have hxq : x.natVal < q := by omega
        dsimp [b']; nlinarith
      have hcop' : IsCoprime (x.natVal : ℤ) (b' : ℤ) :=
        isCoprime_int_nat_iff.mpr (hcop.mul_right hcop_q)
      have hsq' : Squarefree ((b : ℕ) * q) :=
        hcop_bq.lcm_eq_mul ▸ squarefree_lcm_nat hsq hq.squarefree
      refine ⟨arithProg (x.natVal : ℤ) b',
        isOpen_arithProg (Int.natCast_ne_zero.mpr (by omega)) hcop' (by simpa using hsq'),
        by simp, ?_⟩
      intro y hy
      apply hbW
      rw [_root_.KirchSpace.mem_arithProg_iff, PNat.mem_arithProg_iff_le_and_modEq]
      have hdvd' : (b' : ℤ) ∣ (y.natVal : ℤ) - (x.natVal : ℤ) := hy
      have hle : x.natVal ≤ y.natVal := by
        by_contra hlt
        push Not at hlt
        have hpos : 0 < ((y.natVal : ℤ) - (x.natVal : ℤ)).natAbs :=
          Int.natAbs_pos.mpr (by omega)
        have hle_abs : b' ≤ ((y.natVal : ℤ) - (x.natVal : ℤ)).natAbs :=
          Nat.le_of_dvd hpos (Int.ofNat_dvd_left.mp hdvd')
        have habs_lt : ((y.natVal : ℤ) - (x.natVal : ℤ)).natAbs < x.natVal := by
          have := y.natVal_pos; omega
        omega
      have hdvd_b : ((b : ℕ) : ℤ) ∣ (y.natVal : ℤ) - (x.natVal : ℤ) :=
        (Int.ofNat_dvd.mpr (dvd_mul_right (b : ℕ) q)).trans hdvd'
      exact ⟨hle, (Nat.modEq_iff_dvd.mpr hdvd_b).symm⟩
    choose U hUopen hxU hUW using hsub
    refine ⟨⋃ x : W, U x, isOpen_iUnion hUopen, ?_⟩
    ext y
    simp only [preimage_iUnion, mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨z, hzW, hyz⟩ ↦ hUW ⟨z, hzW⟩ hyz, fun hyW ↦ ⟨y, hyW, hxU ⟨y, hyW⟩⟩⟩
  · rintro ⟨U, hU, rfl⟩
    rw [isOpen_iff_forall_mem_open]
    intro x hxU
    obtain ⟨b, hb, hcop, hsq, hsub⟩ := exists_squarefree_coprime_arithProg_subset hU hxU
    have hcop_nat : Nat.Coprime (x.val : ℕ) b := by
      have := isCoprime_int_nat_iff.mp hcop
      simpa [_root_.KirchSpace.natVal_def] using this
    refine ⟨_root_.KirchSpace.arithProg x.val ⟨b, by omega⟩, ?_,
      _root_.KirchSpace.isOpen_arithProg hcop_nat hsq,
      _root_.KirchSpace.mk_mem_arithProg x.val ⟨b, by omega⟩⟩
    intro y hy
    apply hsub
    rcases hy with ⟨k, hk⟩
    change (b : ℤ) ∣ (ofKirchSpace y).val - (ofKirchSpace x).val
    rw [val_ofKirchSpace, val_ofKirchSpace]
    refine ⟨(k : ℤ), ?_⟩
    have hk' : (y.natVal : ℤ) = (x.natVal : ℤ) + (b : ℤ) * (k : ℤ) := by
      simpa [_root_.KirchSpace.natVal_def] using congrArg (Nat.cast (R := ℤ)) hk
    linarith

/-- Positive prime numbers are dense in `Int.KirchSpace`. -/
theorem dense_pos_primes : Dense {x : KirchSpace | 0 < x.val ∧ x.natAbs.Prime} := by
  have himg :
      GolombSpace.toKirchSpace '' {x : GolombSpace | 0 < x.val ∧ x.natAbs.Prime} =
        {x : KirchSpace | 0 < x.val ∧ x.natAbs.Prime} := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨by simpa using hy1, by simpa using hy2⟩
    · intro ⟨hx1, hx2⟩
      exact ⟨x.toGolombSpace, ⟨by simpa using hx1, by simpa using hx2⟩, by simp⟩
  rw [← himg]
  exact GolombSpace.bijective_toKirchSpace.2.denseRange.dense_image
    GolombSpace.continuous_toKirchSpace GolombSpace.dense_pos_primes

/-- Every nonempty open subset of `Int.KirchSpace` contains a positive prime integer. -/
theorem exists_prime_mem_of_isOpen {U : Set KirchSpace} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, 0 < x.val ∧ x.natAbs.Prime := by
  exact dense_iff_inter_open.mp dense_pos_primes U hU hne

/-- **Closure of an arithmetic progression in `Int.KirchSpace`**: for arbitrary `a b : ℤ`, a
point `x : Int.KirchSpace` lies in `closure (arithProg a b)` if and only if for every prime `p`
with `(p : ℤ) ∣ b`, either `(p : ℤ) ∣ x.val` or `(p : ℤ) ∣ x.val - a`. -/
theorem mem_closure_arithProg_iff {a b : ℤ} {x : KirchSpace} :
    x ∈ closure (arithProg a b) ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → (p : ℤ) ∣ x.val ∨ (p : ℤ) ∣ x.val - a := by
  constructor
  · intro hx p hp hpb
    by_cases hpx : (p : ℤ) ∣ x.val
    · exact Or.inl hpx
    · right
      obtain ⟨y, hyx, hyab⟩ := mem_closure_iff.mp hx (arithProg x.val p)
        (isOpen_arithProg_prime hp hpx) (self_mem_arithProg x p)
      have h1 : (p : ℤ) ∣ y.val - a := hpb.trans hyab
      have h2 : (p : ℤ) ∣ x.val - y.val := by
        rw [← neg_sub]; exact dvd_neg.mpr hyx
      simpa [sub_add_sub_cancel] using dvd_add h1 h2
  · intro h
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨d, hd, hcop_xd, hsq_d, hsub⟩ :=
      exists_gt_squarefree_coprime_arithProg_subset hU hxU 1
    set g : ℕ := Int.gcd b (d : ℤ)
    have hgd : g ∣ d := Nat.gcd_dvd_right b.natAbs d
    have hsq_g : Squarefree g := hsq_d.squarefree_of_dvd hgd
    have hg_dvd : (g : ℤ) ∣ x.val - a := by
      refine int_dvd_of_squarefree_primeFactors hsq_g fun p hp ↦ ?_
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpg : p ∣ g := Nat.dvd_of_mem_primeFactors hp
      have hpb : (p : ℤ) ∣ b :=
        Int.ofNat_dvd_left.mpr (hpg.trans (Nat.gcd_dvd_left b.natAbs d))
      have hpd : (p : ℤ) ∣ (d : ℤ) := Int.ofNat_dvd.mpr (hpg.trans hgd)
      have hnpx : ¬ (p : ℤ) ∣ x.val :=
        not_dvd_of_one_lt_of_isCoprime hp'.one_lt (hcop_xd.of_isCoprime_of_dvd_right hpd)
      exact (h p hp' hpb).resolve_left hnpx
    obtain ⟨z, hz0, hzx, hza⟩ := exists_ne_zero_dvd_sub_of_gcd_dvd hd hcop_xd hg_dvd
    exact ⟨ofInt z hz0, hsub hzx, hza⟩

/-- Explicit set formula for the closure of an arithmetic progression in `Int.KirchSpace` for
arbitrary `a b : ℤ`. -/
theorem closure_arithProg_eq (a b : ℤ) :
    closure (arithProg a b) =
      {x : KirchSpace |
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → (p : ℤ) ∣ x.val ∨ (p : ℤ) ∣ x.val - a} := by
  ext x; exact mem_closure_arithProg_iff

/-- Prime-factor intersection formula for the closure of an arithmetic progression in
`Int.KirchSpace` with nonzero step `b ≠ 0`. -/
theorem closure_arithProg_eq_biInter_primeFactors {a b : ℤ} (hb : b ≠ 0) :
    closure (arithProg a b) =
      ⋂ p ∈ b.natAbs.primeFactors,
        {x : KirchSpace | (p : ℤ) ∣ x.val ∨ (p : ℤ) ∣ x.val - a} := by
  ext x
  simp only [mem_closure_arithProg_iff, mem_iInter, mem_ofPred_eq, Nat.mem_primeFactors,
    Int.natAbs_ne_zero, Int.ofNat_dvd_left]
  exact ⟨fun h p ⟨hp, hpb, _⟩ ↦ h p hp hpb, fun h p hp hpb ↦ h p ⟨hp, hpb, hb⟩⟩

/-- Every nonzero multiple `x` of `b` lies in `closure (Int.KirchSpace.arithProg a b)`. -/
theorem mem_closure_arithProg_of_dvd {a b : ℤ} {x : KirchSpace} (h : b ∣ x.val) :
    x ∈ closure (arithProg a b) := by
  exact mem_closure_arithProg_iff.mpr fun _ _ hpb ↦ Or.inl (hpb.trans h)

/-- `Int.KirchSpace` is superconnected: every nonempty finite family of nonempty open subsets
has nonempty intersection of closures. -/
theorem isSuperconnectedSpace : TopologicalSpace.IsSuperconnectedSpace KirchSpace := by
  exact GolombSpace.isSuperconnectedSpace.of_continuous_surjective
    GolombSpace.continuous_toKirchSpace GolombSpace.bijective_toKirchSpace.2

/-- `Int.KirchSpace` is connected (`ConnectedSpace`). -/
instance : ConnectedSpace KirchSpace := isSuperconnectedSpace.connectedSpace

end KirchSpace

end Int
