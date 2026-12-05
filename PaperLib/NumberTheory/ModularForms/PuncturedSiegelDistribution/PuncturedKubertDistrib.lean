module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli

/-!
# Punctured Kubert Distributions on `(ZMod N)^2 \ {0}`

This module develops the algebraic theory of punctured distributions on the nonzero
`N`-torsion space `PuncturedTorsion N` corresponding to `(ℤ / Nℤ)² \ {0}` (equivalently
`((1 / N) ℤ² / ℤ²) \ {0}`), following Kubert and Lang (*Modular Units*, Chapters 1–2).

## Main definitions

* `PaperLib.PuncturedSiegelDistribution.PuncturedTorsion N`: nonzero pairs in `Fin 2 → ZMod N`,
  equipped with negation, unit-scalar action, and right `GL (Fin 2) (ZMod N)`-action.
* `PaperLib.PuncturedSiegelDistribution.mulFiber` and
  `PaperLib.PuncturedSiegelDistribution.levelFiber`:
  within-level multiplication-by-`d` fibers and cross-level projection fibers for `N ∣ M`.
* `PaperLib.PuncturedSiegelDistribution.PuncturedDistribution N w M`: `M`-valued punctured
  distributions of scaling exponent `w` satisfying `f a = d ^ w • ∑ b ∈ mulFiber N d a, f b`.
* `PaperLib.PuncturedSiegelDistribution.WeightPuncturedDistribution N k M`: weight-`k` punctured
  distributions with scaling exponent `k - 1`, matching `f a = d ^ (k - 1) • ∑_{d b = a} f b`.
* `PaperLib.PuncturedSiegelDistribution.PuncturedDistribution.evenSubmodule`,
  `PaperLib.PuncturedSiegelDistribution.PuncturedDistribution.oddSubmodule`,
  `PaperLib.PuncturedSiegelDistribution.PuncturedDistribution.evenPart`,
  `PaperLib.PuncturedSiegelDistribution.PuncturedDistribution.oddPart`: parity
  decomposition under `a ↦ -a`.
* `PaperLib.PuncturedSiegelDistribution.bernoulliDistrib` and
  `PaperLib.PuncturedSiegelDistribution.bernoulliTwoDistrib`: canonical two-dimensional Bernoulli
  distributions constructed from `Rat.periodicBernoulli`.

## Main results

* `PaperLib.PuncturedSiegelDistribution.card_mulFiber` and
  `PaperLib.PuncturedSiegelDistribution.card_levelFiber`:
  exact fiber cardinality `d²` and `(M / N)²`.
* `PaperLib.PuncturedSiegelDistribution.PuncturedDistribution.isCompl_evenSubmodule_oddSubmodule`:
  direct sum parity decomposition over any ring in which `2` is invertible.
* `PaperLib.PuncturedSiegelDistribution.PuncturedDistribution.instDistribMulActionGL`:
  `GL (Fin 2) (ZMod N)`-equivariant module structure on punctured distributions preserving the
  even and odd submodules.
* `PaperLib.PuncturedSiegelDistribution.bernoulliTwoDistrib_levelFiber` and
  `PaperLib.PuncturedSiegelDistribution.bernoulliTwoDistrib_isZeroSum`: cross-level distribution
  law and zero-sum property of the second Bernoulli distribution.
-/

public section

namespace PaperLib.PuncturedSiegelDistribution

open scoped BigOperators Matrix

/-! ### Punctured `N`-torsion space -/

/-- The punctured `N`-torsion space `(ℤ / Nℤ)² \ {0}`. -/
@[ext]
structure PuncturedTorsion (N : ℕ) where
  /-- The underlying vector in `Fin 2 → ZMod N`. -/
  val : Fin 2 → ZMod N
  /-- Nonvanishing witness. -/
  ne_zero : val ≠ 0

namespace PuncturedTorsion

variable {N : ℕ}

/-- Equivalence between `PuncturedTorsion N` and the subtype `{ a : Fin 2 → ZMod N // a ≠ 0 }`. -/
def equivSubtype (N : ℕ) : PuncturedTorsion N ≃ { a : Fin 2 → ZMod N // a ≠ 0 } where
  toFun a := ⟨a.val, a.ne_zero⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivSubtype_apply (a : PuncturedTorsion N) :
    (equivSubtype N a).1 = a.val := by rfl

@[simp, grind =]
theorem equivSubtype_symm_apply (a : { a : Fin 2 → ZMod N // a ≠ 0 }) :
    ((equivSubtype N).symm a).val = a.1 := by rfl

instance instDecidableEq : DecidableEq (PuncturedTorsion N) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨fun h => PuncturedTorsion.ext h, congrArg val⟩

instance instFintype [NeZero N] : Fintype (PuncturedTorsion N) :=
  Fintype.ofEquiv { a : Fin 2 → ZMod N // a ≠ 0 } (equivSubtype N).symm

/-- Cardinality of `(ℤ / Nℤ)² \ {0}` is `N² - 1`. -/
theorem card_eq [NeZero N] : Fintype.card (PuncturedTorsion N) = N ^ 2 - 1 := by
  rw [Fintype.card_congr (equivSubtype N), Fintype.card_subtype_compl]
  simp [Fintype.card_pi, ZMod.card]

instance instInvolutiveNeg : InvolutiveNeg (PuncturedTorsion N) where
  neg a := ⟨-a.val, neg_ne_zero.mpr a.ne_zero⟩
  neg_neg a := PuncturedTorsion.ext (neg_neg a.val)

@[simp, grind =]
theorem val_neg (a : PuncturedTorsion N) : (-a).val = -a.val := by rfl

/-- Negation is fixed-point free on `PuncturedTorsion N` whenever `N` is odd. -/
theorem neg_ne_self_of_odd (hN : Odd N) (a : PuncturedTorsion N) : -a ≠ a := by
  intro h
  have hval : -a.val = a.val := congrArg val h
  have h2 : (2 : ZMod N) • a.val = 0 := by
    ext i
    have hi : -a.val i = a.val i := congrFun hval i
    change (2 : ZMod N) * a.val i = 0
    rw [two_mul]
    calc a.val i + a.val i = -a.val i + a.val i := by rw [hi]
      _ = 0 := neg_add_cancel _
  have hcop : Nat.Coprime 2 N :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hN.not_two_dvd_nat
  have hunit : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).mpr hcop
  rcases hunit with ⟨u, hu⟩
  apply a.ne_zero
  ext i
  have hi : (2 : ZMod N) * a.val i = 0 := by simpa using congrFun h2 i
  rw [← hu] at hi
  have := congrArg (fun x => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * x) hi
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this
  exact this

/-- Scalar multiplication of `(ZMod N)ˣ` on `PuncturedTorsion N`. -/
instance instMulActionUnits : MulAction (ZMod N)ˣ (PuncturedTorsion N) where
  smul u a :=
    ⟨(u : ZMod N) • a.val, by
      intro h
      apply a.ne_zero
      ext i
      have hi : (u : ZMod N) * a.val i = 0 := congrFun h i
      have := congrArg (fun x => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * x) hi
      rw [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this
      exact this⟩
  one_smul a := PuncturedTorsion.ext (by
    change (1 : ZMod N) • a.val = a.val
    exact one_smul (ZMod N) a.val)
  mul_smul u v a := PuncturedTorsion.ext (by
    change ((u * v : (ZMod N)ˣ) : ZMod N) • a.val = (u : ZMod N) • ((v : ZMod N) • a.val)
    rw [Units.val_mul, mul_smul])

@[simp, grind =]
theorem val_smul_units (u : (ZMod N)ˣ) (a : PuncturedTorsion N) :
    (u • a).val = (u : ZMod N) • a.val := by rfl

@[simp, grind =]
theorem neg_smul_units (u : (ZMod N)ˣ) (a : PuncturedTorsion N) :
    u • (-a) = -(u • a) :=
  PuncturedTorsion.ext (by simp)

/-- Right action of `GL (Fin 2) (ZMod N)` on `PuncturedTorsion N` by row-vector multiplication
`a ↦ a ᵥ* g`. -/
def actMat (a : PuncturedTorsion N) (g : GL (Fin 2) (ZMod N)) : PuncturedTorsion N :=
  ⟨a.val ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N)), by
    intro h
    apply a.ne_zero
    have hmul : (a.val ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) ᵥ*
        ((g⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 0 := by
      rw [h, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul] at hmul
    have hgg : (g : Matrix (Fin 2) (Fin 2) (ZMod N)) *
        ((g⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 :=
      Units.mul_inv g
    rw [hgg, Matrix.vecMul_one] at hmul
    exact hmul⟩

@[simp, grind =]
theorem val_actMat (a : PuncturedTorsion N) (g : GL (Fin 2) (ZMod N)) :
    (a.actMat g).val = a.val ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N)) := by rfl

@[simp, grind =]
theorem actMat_one (a : PuncturedTorsion N) : a.actMat 1 = a :=
  PuncturedTorsion.ext (by simp [actMat])

@[simp, grind =]
theorem actMat_mul (a : PuncturedTorsion N) (g₁ g₂ : GL (Fin 2) (ZMod N)) :
    a.actMat (g₁ * g₂) = (a.actMat g₁).actMat g₂ :=
  PuncturedTorsion.ext (by simp [actMat, Matrix.vecMul_vecMul])

@[simp, grind =]
theorem actMat_neg (a : PuncturedTorsion N) (g : GL (Fin 2) (ZMod N)) :
    (-a).actMat g = -(a.actMat g) :=
  PuncturedTorsion.ext (by simp [actMat, Matrix.neg_vecMul])

@[simp, grind =]
theorem actMat_smul (u : (ZMod N)ˣ) (a : PuncturedTorsion N) (g : GL (Fin 2) (ZMod N)) :
    (u • a).actMat g = u • (a.actMat g) :=
  PuncturedTorsion.ext (by simp [actMat, Matrix.smul_vecMul])

/-- Bijection `a ↦ a.actMat g` on `PuncturedTorsion N`. -/
def actMatEquiv (g : GL (Fin 2) (ZMod N)) : PuncturedTorsion N ≃ PuncturedTorsion N where
  toFun a := a.actMat g
  invFun a := a.actMat g⁻¹
  left_inv a := by dsimp only; rw [← actMat_mul, mul_inv_cancel, actMat_one]
  right_inv a := by dsimp only; rw [← actMat_mul, inv_mul_cancel, actMat_one]

@[simp, grind =]
theorem actMatEquiv_apply (g : GL (Fin 2) (ZMod N)) (a : PuncturedTorsion N) :
    actMatEquiv g a = a.actMat g := by rfl

/-- An element of `PuncturedTorsion N` is primitive if it has exact additive order `N`. -/
def IsPrimitive (a : PuncturedTorsion N) : Prop :=
  addOrderOf a.val = N

theorem isPrimitive_def (a : PuncturedTorsion N) :
    a.IsPrimitive ↔ addOrderOf a.val = N := by rfl

/-- At prime-power level `p ^ n` (`n ≥ 1`), an element is primitive iff at least one
coordinate is not divisible by `p`. -/
theorem isPrimitive_primePow_iff {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (a : PuncturedTorsion (p ^ n)) :
    a.IsPrimitive ↔ ¬ ((p : ZMod (p ^ n)) ∣ a.val 0 ∧ (p : ZMod (p ^ n)) ∣ a.val 1) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hord_dvd : addOrderOf a.val ∣ p ^ n := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    ext i
    simp
  constructor
  · intro hprim ⟨⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩⟩
    have hmul : (p ^ (n - 1)) • a.val = 0 := by
      ext i
      fin_cases i
      · simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
        change ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) * a.val 0 = 0
        rw [hc₀]
        calc ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) * ((p : ZMod (p ^ n)) * c₀)
            = ((p ^ (n - 1) * p : ℕ) : ZMod (p ^ n)) * c₀ := by push_cast; ring
          _ = ((p ^ n : ℕ) : ZMod (p ^ n)) * c₀ := by rw [← pow_succ, Nat.sub_add_cancel hn]
          _ = 0 := by simp
      · simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
        change ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) * a.val 1 = 0
        rw [hc₁]
        calc ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) * ((p : ZMod (p ^ n)) * c₁)
            = ((p ^ (n - 1) * p : ℕ) : ZMod (p ^ n)) * c₁ := by push_cast; ring
          _ = ((p ^ n : ℕ) : ZMod (p ^ n)) * c₁ := by rw [← pow_succ, Nat.sub_add_cancel hn]
          _ = 0 := by simp
    have hdvd : addOrderOf a.val ∣ p ^ (n - 1) := addOrderOf_dvd_of_nsmul_eq_zero hmul
    rw [isPrimitive_def] at hprim
    rw [hprim] at hdvd
    have hle : p ^ n ≤ p ^ (n - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt : p ^ (n - 1) < p ^ n :=
      Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt (by omega) Nat.one_pos)
    omega
  · intro hnot
    rcases (Nat.dvd_prime_pow hp).mp hord_dvd with ⟨k, hkn, hk⟩
    by_contra hne
    have hklt : k < n := lt_of_le_of_ne hkn (by
      intro hkeq
      apply hne
      rw [isPrimitive_def, hk, hkeq])
    have hkle : k ≤ n - 1 := Nat.le_sub_one_of_lt hklt
    have hzero : (p ^ (n - 1)) • a.val = 0 := by
      have hdvd : addOrderOf a.val ∣ p ^ (n - 1) := by
        rw [hk]
        exact pow_dvd_pow p hkle
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd
    apply hnot
    have hcoord : ∀ i : Fin 2, (p : ZMod (p ^ n)) ∣ a.val i := by
      intro i
      have hi : (p ^ (n - 1) : ZMod (p ^ n)) * a.val i = 0 := by
        simpa [nsmul_eq_mul] using congrFun hzero i
      have hdvd_nat : p ^ n ∣ p ^ (n - 1) * (a.val i).val := by
        have : ((p ^ (n - 1) * (a.val i).val : ℕ) : ZMod (p ^ n)) = 0 := by
          simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hi
        exact (ZMod.natCast_eq_zero_iff _ _).mp this
      have hpn : p ^ n = p ^ (n - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      have hdvd_nat' : p ^ (n - 1) * p ∣ p ^ (n - 1) * (a.val i).val := hpn ▸ hdvd_nat
      have hp_dvd : p ∣ (a.val i).val :=
        (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)).mp hdvd_nat'
      rcases hp_dvd with ⟨q, hq⟩
      refine ⟨(q : ZMod (p ^ n)), ?_⟩
      have : ((a.val i).val : ZMod (p ^ n)) = (p : ZMod (p ^ n)) * (q : ZMod (p ^ n)) := by
        rw [hq, Nat.cast_mul]
      simpa [ZMod.natCast_zmod_val] using this
    exact ⟨hcoord 0, hcoord 1⟩

end PuncturedTorsion

/-! ### Within-level and cross-level fibers -/

/-- The within-level multiplication-by-`d` fiber `{ b ∈ PuncturedTorsion N | d • b = a }`. -/
def mulFiber (N d : ℕ) [NeZero N] (a : PuncturedTorsion N) : Finset (PuncturedTorsion N) :=
  Finset.univ.filter fun b => (d : ZMod N) • b.val = a.val

@[simp, grind =]
theorem mem_mulFiber {N d : ℕ} [NeZero N] {a b : PuncturedTorsion N} :
    b ∈ mulFiber N d a ↔ (d : ZMod N) • b.val = a.val := by
  simp [mulFiber]

@[simp]
theorem mulFiber_one {N : ℕ} [NeZero N] (a : PuncturedTorsion N) :
    mulFiber N 1 a = {a} := by
  ext b
  simp [mulFiber, PuncturedTorsion.ext_iff]

/-- Equivariance of `mulFiber` under negation. -/
theorem mulFiber_neg {N d : ℕ} [NeZero N] (a : PuncturedTorsion N) :
    mulFiber N d (-a) = (mulFiber N d a).map ⟨Neg.neg, neg_injective⟩ := by
  ext b
  simp only [mem_mulFiber, PuncturedTorsion.val_neg, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hb
    refine ⟨-b, ?_, neg_neg b⟩
    simp [smul_neg, hb]
  · rintro ⟨c, hc, rfl⟩
    simp [smul_neg, hc]

/-- Equivariance of `mulFiber` under the `GL (Fin 2) (ZMod N)` action. -/
theorem mulFiber_actMat {N d : ℕ} [NeZero N] (a : PuncturedTorsion N)
    (g : GL (Fin 2) (ZMod N)) :
    mulFiber N d (a.actMat g) =
      (mulFiber N d a).map (PuncturedTorsion.actMatEquiv g).toEmbedding := by
  ext b
  simp only [mem_mulFiber, PuncturedTorsion.val_actMat, Finset.mem_map,
    Equiv.toEmbedding_apply, PuncturedTorsion.actMatEquiv_apply]
  constructor
  · intro hb
    refine ⟨b.actMat g⁻¹, ?_, by rw [← PuncturedTorsion.actMat_mul, inv_mul_cancel,
      PuncturedTorsion.actMat_one]⟩
    change (d : ZMod N) • (b.val ᵥ* ((g⁻¹ : GL (Fin 2) (ZMod N)) :
      Matrix (Fin 2) (Fin 2) (ZMod N))) = a.val
    rw [← Matrix.smul_vecMul, hb, Matrix.vecMul_vecMul]
    have hgg : (g : Matrix (Fin 2) (Fin 2) (ZMod N)) *
        ((g⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 := Units.mul_inv g
    rw [hgg, Matrix.vecMul_one]
  · rintro ⟨c, hc, rfl⟩
    change (d : ZMod N) • (c.val ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) =
      a.val ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))
    rw [← Matrix.smul_vecMul, hc]

/-- Equivariance of `mulFiber` under unit-scalar multiplication. -/
theorem mulFiber_smul {N d : ℕ} [NeZero N] (u : (ZMod N)ˣ) (a : PuncturedTorsion N) :
    mulFiber N d (u • a) =
      (mulFiber N d a).map ⟨fun b => u • b, MulAction.injective u⟩ := by
  ext b
  simp only [mem_mulFiber, PuncturedTorsion.val_smul_units, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hb
    refine ⟨u⁻¹ • b, ?_, by simp⟩
    change (d : ZMod N) • (((u⁻¹ : (ZMod N)ˣ) : ZMod N) • b.val) = a.val
    rw [smul_comm, hb, ← mul_smul]
    simp
  · rintro ⟨c, hc, rfl⟩
    change (d : ZMod N) • ((u : ZMod N) • c.val) = (u : ZMod N) • a.val
    rw [smul_comm, hc]

/-- Multiplicative composition of within-level fibers. -/
theorem mulFiber_mul {N d₁ d₂ : ℕ} [NeZero N] (a : PuncturedTorsion N) :
    mulFiber N (d₁ * d₂) a = (mulFiber N d₁ a).biUnion (mulFiber N d₂) := by
  ext b
  simp only [mem_mulFiber, Finset.mem_biUnion, Nat.cast_mul, mul_smul]
  constructor
  · intro hb
    have hne : (d₂ : ZMod N) • b.val ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at hb
      exact a.ne_zero hb.symm
    exact ⟨⟨(d₂ : ZMod N) • b.val, hne⟩, hb, rfl⟩
  · rintro ⟨c, hc₁, hc₂⟩
    rw [hc₂, hc₁]

/-- Disjointness of fibers `mulFiber N d₂ c` as `c` varies over `mulFiber N d₁ a`. -/
theorem pairwiseDisjoint_mulFiber {N d₁ d₂ : ℕ} [NeZero N] (a : PuncturedTorsion N) :
    ((mulFiber N d₁ a : Set (PuncturedTorsion N))).PairwiseDisjoint (mulFiber N d₂) := by
  intro c₁ _ c₂ _ hne
  change Disjoint (mulFiber N d₂ c₁) (mulFiber N d₂ c₂)
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  apply hne
  apply PuncturedTorsion.ext
  rw [← (mem_mulFiber.mp hb₁), mem_mulFiber.mp hb₂]

/-- Exact cardinality `d` of a single-coordinate fiber `{ y : ZMod N | d * y = x }`
when `d ∣ N` and `x` is in the image of multiplication by `d`. -/
private theorem card_zmod_mul_fiber {N d : ℕ} [NeZero N] (hd : d ∣ N) (hd0 : 0 < d)
    {x : ZMod N} (hx : ∃ y : ZMod N, (d : ZMod N) * y = x) :
    (Finset.univ.filter fun y : ZMod N => (d : ZMod N) * y = x).card = d := by
  rcases hd with ⟨m, rfl⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by
    have : d * m ≠ 0 := NeZero.ne (d * m)
    simp [h] at this)
  rcases hx with ⟨y₀, rfl⟩
  let f : Fin d → ZMod (d * m) := fun j => y₀ + ((j.val * m : ℕ) : ZMod (d * m))
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have hdiff : ((j₁.val * m : ℕ) : ZMod (d * m)) = ((j₂.val * m : ℕ) : ZMod (d * m)) :=
      add_left_cancel h
    have hlt₁ : j₁.val * m < d * m := Nat.mul_lt_mul_of_pos_right j₁.isLt hm0
    have hlt₂ : j₂.val * m < d * m := Nat.mul_lt_mul_of_pos_right j₂.isLt hm0
    have hval := congrArg ZMod.val hdiff
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm0 hval)
  have hset : Finset.univ.filter (fun y : ZMod (d * m) => (d : ZMod (d * m)) * y =
      (d : ZMod (d * m)) * y₀) = Finset.univ.map ⟨f, hf_inj⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hy
      have hsub : (d : ZMod (d * m)) * (y - y₀) = 0 := by rw [mul_sub, hy, sub_self]
      have hdvd : d * m ∣ d * (y - y₀).val := by
        have : ((d * (y - y₀).val : ℕ) : ZMod (d * m)) = 0 := by
          simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hsub
        exact (ZMod.natCast_eq_zero_iff _ _).mp this
      have hm_dvd : m ∣ (y - y₀).val := (Nat.mul_dvd_mul_iff_left hd0).mp hdvd
      rcases hm_dvd with ⟨j, hj⟩
      have hjlt : j < d := by
        have hy_lt : (y - y₀).val < d * m := ZMod.val_lt (y - y₀)
        rw [hj, mul_comm] at hy_lt
        exact Nat.lt_of_mul_lt_mul_right hy_lt
      refine ⟨⟨j, hjlt⟩, ?_⟩
      change y₀ + ((j * m : ℕ) : ZMod (d * m)) = y
      have hnat : j * m = (y - y₀).val := by rw [hj, mul_comm]
      rw [hnat, ZMod.natCast_zmod_val, add_sub_cancel]
    · rintro ⟨j, rfl⟩
      change (d : ZMod (d * m)) * (y₀ + ((j.val * m : ℕ) : ZMod (d * m))) =
        (d : ZMod (d * m)) * y₀
      rw [mul_add]
      have h0 : (d : ZMod (d * m)) * ((j.val * m : ℕ) : ZMod (d * m)) = 0 := by
        calc (d : ZMod (d * m)) * ((j.val * m : ℕ) : ZMod (d * m))
            = (((d * m) * j.val : ℕ) : ZMod (d * m)) := by push_cast; ring
          _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [h0, add_zero]
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality `d²` of `mulFiber N d a` when `d ∣ N`, `0 < d`, and `a` is divisible
by `d` in `(ZMod N)²`. -/
theorem card_mulFiber {N d : ℕ} [NeZero N] (hd : d ∣ N) (hd0 : 0 < d)
    (a : PuncturedTorsion N) (ha : ∃ c : Fin 2 → ZMod N, (d : ZMod N) • c = a.val) :
    (mulFiber N d a).card = d ^ 2 := by
  let S₀ := Finset.univ.filter fun y : ZMod N => (d : ZMod N) * y = a.val 0
  let S₁ := Finset.univ.filter fun y : ZMod N => (d : ZMod N) * y = a.val 1
  rcases ha with ⟨c, hc⟩
  have hS₀ : S₀.card = d := card_zmod_mul_fiber hd hd0 ⟨c 0, congrFun hc 0⟩
  have hS₁ : S₁.card = d := card_zmod_mul_fiber hd hd0 ⟨c 1, congrFun hc 1⟩
  have hbij : (mulFiber N d a).card = (S₀ ×ˢ S₁).card := by
    refine Finset.card_bij (fun b _ => (b.val 0, b.val 1)) ?_ ?_ ?_
    · intro b hb
      rw [mem_mulFiber] at hb
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hb 0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hb 1⟩⟩
    · intro b₁ _ b₂ _ h
      apply PuncturedTorsion.ext
      ext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp0, hp1⟩
      have h0 : (d : ZMod N) * p.1 = a.val 0 := (Finset.mem_filter.mp hp0).2
      have h1 : (d : ZMod N) * p.2 = a.val 1 := (Finset.mem_filter.mp hp1).2
      have hvec : (d : ZMod N) • ![p.1, p.2] = a.val := by
        ext i; fin_cases i <;> simpa using ‹_›
      have hne : ![p.1, p.2] ≠ 0 := by
        intro hzero
        rw [hzero, smul_zero] at hvec
        exact a.ne_zero hvec.symm
      exact ⟨⟨![p.1, p.2], hne⟩, mem_mulFiber.mpr hvec, rfl⟩
  rw [hbij, Finset.card_product, hS₀, hS₁, sq]

/-- Cross-level reduction homomorphism `(ZMod M)² →+ (ZMod N)²` for `N ∣ M`. -/
def levelProj {N M : ℕ} (h : N ∣ M) : (Fin 2 → ZMod M) →+ (Fin 2 → ZMod N) where
  toFun b i := ZMod.castHom h (ZMod N) (b i)
  map_zero' := by ext _; exact map_zero (ZMod.castHom h (ZMod N))
  map_add' x y := by ext i; exact map_add (ZMod.castHom h (ZMod N)) (x i) (y i)

@[simp, grind =]
theorem levelProj_apply {N M : ℕ} (h : N ∣ M) (b : Fin 2 → ZMod M) (i : Fin 2) :
    levelProj h b i = ZMod.castHom h (ZMod N) (b i) := by rfl

/-- Cross-level fiber `{ b ∈ PuncturedTorsion M | levelProj h b = a }` for `N ∣ M`. -/
def levelFiber {N M : ℕ} [NeZero M] (h : N ∣ M) (a : PuncturedTorsion N) :
    Finset (PuncturedTorsion M) :=
  Finset.univ.filter fun b => levelProj h b.val = a.val

@[simp, grind =]
theorem mem_levelFiber {N M : ℕ} [NeZero M] {h : N ∣ M} {a : PuncturedTorsion N}
    {b : PuncturedTorsion M} :
    b ∈ levelFiber h a ↔ levelProj h b.val = a.val := by
  simp [levelFiber]

/-- Equivariance of `levelFiber` under negation. -/
theorem levelFiber_neg {N M : ℕ} [NeZero M] (h : N ∣ M) (a : PuncturedTorsion N) :
    levelFiber h (-a) = (levelFiber h a).map ⟨Neg.neg, neg_injective⟩ := by
  ext b
  simp only [mem_levelFiber, PuncturedTorsion.val_neg, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hb
    refine ⟨-b, ?_, neg_neg b⟩
    simp [map_neg, hb]
  · rintro ⟨c, hc, rfl⟩
    simp [map_neg, hc]

/-- Transitivity of `levelFiber` across a tower `N ∣ M ∣ L`. -/
theorem levelFiber_trans {N M L : ℕ} [NeZero M] [NeZero L]
    (hNM : N ∣ M) (hML : M ∣ L) (a : PuncturedTorsion N) :
    levelFiber (dvd_trans hNM hML) a = (levelFiber hNM a).biUnion (levelFiber hML) := by
  ext c
  simp only [mem_levelFiber, Finset.mem_biUnion]
  have hcomp : ∀ x : Fin 2 → ZMod L,
      levelProj (dvd_trans hNM hML) x = levelProj hNM (levelProj hML x) := by
    intro x; ext i
    exact (RingHom.congr_fun (ZMod.castHom_comp hNM hML) (x i)).symm
  constructor
  · intro hc
    have hne : levelProj hML c.val ≠ 0 := by
      intro h0
      rw [hcomp, h0, map_zero] at hc
      exact a.ne_zero hc.symm
    exact ⟨⟨levelProj hML c.val, hne⟩, by rwa [← hcomp], rfl⟩
  · rintro ⟨b, hb, hcb⟩
    rw [hcomp, hcb, hb]

/-- Disjointness of `levelFiber hML b` as `b` varies over `levelFiber hNM a`. -/
theorem pairwiseDisjoint_levelFiber {N M L : ℕ} [NeZero M] [NeZero L]
    (hNM : N ∣ M) (hML : M ∣ L) (a : PuncturedTorsion N) :
    ((levelFiber hNM a : Set (PuncturedTorsion M))).PairwiseDisjoint (levelFiber hML) := by
  intro b₁ _ b₂ _ hne
  change Disjoint (levelFiber hML b₁) (levelFiber hML b₂)
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  apply hne
  apply PuncturedTorsion.ext
  rw [← (mem_levelFiber.mp hc₁), mem_levelFiber.mp hc₂]

/-- Exact cardinality `(M / N)` of a single-coordinate reduction fiber in `ZMod M → ZMod N`. -/
private theorem card_zmod_castHom_fiber {N M : ℕ} [NeZero M] (h : N ∣ M) (x : ZMod N) :
    (Finset.univ.filter fun y : ZMod M => ZMod.castHom h (ZMod N) y = x).card = M / N := by
  have hN0 : N ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at h
    exact NeZero.ne M h
  have : NeZero N := ⟨hN0⟩
  have hM : M = N * (M / N) := (Nat.mul_div_cancel' h).symm
  let f : Fin (M / N) → ZMod M := fun j => ((x.val + j.val * N : ℕ) : ZMod M)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have hlt₁ : x.val + j₁.val * N < M := by
      have h1 : x.val < N := ZMod.val_lt x
      have h2 : (j₁.val + 1) * N ≤ (M / N) * N := Nat.mul_le_mul_right N j₁.isLt
      rw [Nat.div_mul_cancel h] at h2
      linarith
    have hlt₂ : x.val + j₂.val * N < M := by
      have h1 : x.val < N := ZMod.val_lt x
      have h2 : (j₂.val + 1) * N ≤ (M / N) * N := Nat.mul_le_mul_right N j₂.isLt
      rw [Nat.div_mul_cancel h] at h2
      linarith
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    have hmul : j₁.val * N = j₂.val * N := Nat.add_left_cancel hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hN0) hmul)
  have hset : Finset.univ.filter (fun y : ZMod M => ZMod.castHom h (ZMod N) y = x) =
      Finset.univ.map ⟨f, hf_inj⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hy
      have hmod : y.val % N = x.val := by
        have hcast : ((y.val : ℕ) : ZMod N) = x := by
          simpa [map_natCast, ZMod.natCast_zmod_val] using hy
        rw [← hcast, ZMod.val_natCast]
      have hdiv_lt : y.val / N < M / N := by
        have hlt : y.val < N * (M / N) := by
          rw [← hM]
          exact ZMod.val_lt y
        exact Nat.div_lt_of_lt_mul hlt
      refine ⟨⟨y.val / N, hdiv_lt⟩, ?_⟩
      change ((x.val + (y.val / N) * N : ℕ) : ZMod M) = y
      have heq : x.val + (y.val / N) * N = y.val := by
        rw [← hmod, mul_comm, add_comm]
        exact Nat.div_add_mod y.val N
      rw [heq, ZMod.natCast_zmod_val]
    · rintro ⟨j, rfl⟩
      change ZMod.castHom h (ZMod N) ((x.val + j.val * N : ℕ) : ZMod M) = x
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
        ZMod.natCast_zmod_val]
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality `(M / N)²` of `levelFiber h a` for any `N ∣ M`. -/
theorem card_levelFiber {N M : ℕ} [NeZero M] (h : N ∣ M) (a : PuncturedTorsion N) :
    (levelFiber h a).card = (M / N) ^ 2 := by
  let S₀ := Finset.univ.filter fun y : ZMod M => ZMod.castHom h (ZMod N) y = a.val 0
  let S₁ := Finset.univ.filter fun y : ZMod M => ZMod.castHom h (ZMod N) y = a.val 1
  have hS₀ : S₀.card = M / N := card_zmod_castHom_fiber h (a.val 0)
  have hS₁ : S₁.card = M / N := card_zmod_castHom_fiber h (a.val 1)
  have hbij : (levelFiber h a).card = (S₀ ×ˢ S₁).card := by
    refine Finset.card_bij (fun b _ => (b.val 0, b.val 1)) ?_ ?_ ?_
    · intro b hb
      rw [mem_levelFiber] at hb
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hb 0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hb 1⟩⟩
    · intro b₁ _ b₂ _ heq
      apply PuncturedTorsion.ext
      ext i
      fin_cases i
      · exact congrArg Prod.fst heq
      · exact congrArg Prod.snd heq
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp0, hp1⟩
      have h0 : ZMod.castHom h (ZMod N) p.1 = a.val 0 := (Finset.mem_filter.mp hp0).2
      have h1 : ZMod.castHom h (ZMod N) p.2 = a.val 1 := (Finset.mem_filter.mp hp1).2
      have hvec : levelProj h ![p.1, p.2] = a.val := by
        ext i; fin_cases i <;> simpa using ‹_›
      have hne : ![p.1, p.2] ≠ 0 := by
        intro hzero
        rw [hzero, map_zero] at hvec
        exact a.ne_zero hvec.symm
      exact ⟨⟨![p.1, p.2], hne⟩, mem_levelFiber.mpr hvec, rfl⟩
  rw [hbij, Finset.card_product, hS₀, hS₁, sq]

/-! ### Punctured distributions, module structure, parity, and `GL₂`-action -/

/-- A punctured distribution of scaling exponent `w` on `(ℤ / Nℤ)² \ {0}` valued in an
additive commutative group `M`: for every positive divisor `d ∣ N` and every `a` in the
image of multiplication by `d`, `f a = d ^ w • ∑ b ∈ mulFiber N d a, f b`.

When `w = k - 1` (`k ≥ 1`), this is a weight-`k` Kubert distribution
`f a = d ^ (k - 1) • ∑_{d b = a} f b`; when `w = k - 2` (`k ≥ 2`), it matches the
two-dimensional `k`-th Bernoulli scaling `d ^ (k - 2)` (so `w = 0` is the ordinary
two-dimensional weight-2 distribution satisfied by `B₂({a₀ / N})` and Siegel cusp orders). -/
structure PuncturedDistribution (N : ℕ) [NeZero N] (w : ℕ) (M : Type*) [AddCommGroup M] where
  /-- The underlying function on punctured `N`-torsion. -/
  toFun : PuncturedTorsion N → M
  /-- Exact within-level distribution relation for multiplication by `d ∣ N`. -/
  map_mulFiber' : ∀ {d : ℕ}, d ∣ N → 0 < d → ∀ a : PuncturedTorsion N,
    (∃ c : Fin 2 → ZMod N, (d : ZMod N) • c = a.val) →
    toFun a = (d ^ w : ℕ) • ∑ b ∈ mulFiber N d a, toFun b

/-- Weight-`k` punctured distributions with exact scaling relation
`f a = d ^ (k - 1) • ∑_{d b = a} f b`. -/
abbrev WeightPuncturedDistribution (N k : ℕ) [NeZero N] (M : Type*) [AddCommGroup M] :=
  PuncturedDistribution N (k - 1) M

namespace PuncturedDistribution

variable {N w : ℕ} [NeZero N] {R : Type*} {M : Type*} [AddCommGroup M]

instance instFunLike : FunLike (PuncturedDistribution N w M) (PuncturedTorsion N) M where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : PuncturedDistribution N w M} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

theorem map_mulFiber (f : PuncturedDistribution N w M) {d : ℕ} (hd : d ∣ N) (hd0 : 0 < d)
    (a : PuncturedTorsion N) (ha : ∃ c : Fin 2 → ZMod N, (d : ZMod N) • c = a.val) :
    f a = (d ^ w : ℕ) • ∑ b ∈ mulFiber N d a, f b :=
  f.map_mulFiber' hd hd0 a ha

instance instZero : Zero (PuncturedDistribution N w M) where
  zero := ⟨0, fun _ _ _ _ => by simp⟩

instance instAdd : Add (PuncturedDistribution N w M) where
  add f g :=
    ⟨f + g, fun hd hd0 a ha => by
      simp only [Pi.add_apply, Finset.sum_add_distrib, smul_add]
      rw [← f.map_mulFiber hd hd0 a ha, ← g.map_mulFiber hd hd0 a ha]⟩

instance instNeg : Neg (PuncturedDistribution N w M) where
  neg f :=
    ⟨-f, fun hd hd0 a ha => by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]
      rw [← f.map_mulFiber hd hd0 a ha]⟩

instance instSub : Sub (PuncturedDistribution N w M) where
  sub f g :=
    ⟨f - g, fun hd hd0 a ha => by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]
      rw [← f.map_mulFiber hd hd0 a ha, ← g.map_mulFiber hd hd0 a ha]⟩

instance instAddCommGroup : AddCommGroup (PuncturedDistribution N w M) where
  add_assoc f g h := ext fun a => add_assoc (f a) (g a) (h a)
  zero_add f := ext fun a => zero_add (f a)
  add_zero f := ext fun a => add_zero (f a)
  nsmul n f :=
    ⟨fun a => n • f a, fun {d} hd hd0 a ha => by
      simp only [← Finset.smul_sum, smul_comm (d ^ w : ℕ) n]
      rw [← f.map_mulFiber hd hd0 a ha]⟩
  nsmul_zero f := ext fun a => zero_nsmul (f a)
  nsmul_succ n f := ext fun a => succ_nsmul (f a) n
  zsmul z f :=
    ⟨fun a => z • f a, fun {d} hd hd0 a ha => by
      simp only [← Finset.smul_sum, smul_comm (d ^ w : ℕ) z]
      rw [← f.map_mulFiber hd hd0 a ha]⟩
  zsmul_zero' f := ext fun a => zero_zsmul (f a)
  zsmul_succ' n f := ext fun a => by
    change ((n.succ : ℤ) • f a) = (n : ℤ) • f a + f a
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n f := ext fun a => by
    change (Int.negSucc n • f a) = -((n.succ : ℤ) • f a)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  neg_add_cancel f := ext fun a => neg_add_cancel (f a)
  add_comm f g := ext fun a => add_comm (f a) (g a)
  sub_eq_add_neg f g := ext fun a => sub_eq_add_neg (f a) (g a)

instance instModule [Ring R] [Module R M] : Module R (PuncturedDistribution N w M) where
  smul r f :=
    ⟨fun a => r • f a, fun {d} hd hd0 a ha => by
      simp only [← Finset.smul_sum, smul_comm (d ^ w : ℕ) r]
      rw [← f.map_mulFiber hd hd0 a ha]⟩
  one_smul f := ext fun a => one_smul R (f a)
  mul_smul r s f := ext fun a => mul_smul r s (f a)
  smul_zero r := ext fun _ => smul_zero r
  smul_add r f g := ext fun a => smul_add r (f a) (g a)
  add_smul r s f := ext fun a => add_smul r s (f a)
  zero_smul f := ext fun a => zero_smul R (f a)

@[simp, grind =] theorem zero_apply (a : PuncturedTorsion N) :
    (0 : PuncturedDistribution N w M) a = 0 := by rfl

@[simp, grind =] theorem add_apply (f g : PuncturedDistribution N w M) (a : PuncturedTorsion N) :
    (f + g) a = f a + g a := by rfl

@[simp, grind =] theorem neg_apply (f : PuncturedDistribution N w M) (a : PuncturedTorsion N) :
    (-f) a = -f a := by rfl

@[simp, grind =] theorem sub_apply (f g : PuncturedDistribution N w M) (a : PuncturedTorsion N) :
    (f - g) a = f a - g a := by rfl

@[simp, grind =] theorem smul_apply [Ring R] [Module R M] (r : R)
    (f : PuncturedDistribution N w M) (a : PuncturedTorsion N) :
    (r • f) a = r • f a := by rfl

/-- A punctured distribution is *even* if `f (-a) = f a` for all `a`. -/
def IsEven (f : PuncturedDistribution N w M) : Prop :=
  ∀ a : PuncturedTorsion N, f (-a) = f a

/-- A punctured distribution is *odd* if `f (-a) = -f a` for all `a`. -/
def IsOdd (f : PuncturedDistribution N w M) : Prop :=
  ∀ a : PuncturedTorsion N, f (-a) = -f a

theorem isEven_def (f : PuncturedDistribution N w M) :
    f.IsEven ↔ ∀ a : PuncturedTorsion N, f (-a) = f a := by rfl

theorem isOdd_def (f : PuncturedDistribution N w M) :
    f.IsOdd ↔ ∀ a : PuncturedTorsion N, f (-a) = -f a := by rfl

/-- An ordinary (`w = 0`) punctured distribution satisfies the *zero-sum* (degree-zero)
relation if its sum over every nontrivial `d`-torsion subgroup vanishes. -/
def IsZeroSum (f : PuncturedDistribution N 0 M) : Prop :=
  ∀ {d : ℕ}, d ∣ N → 1 < d →
    ∑ b ∈ Finset.univ.filter (fun b : PuncturedTorsion N => (d : ZMod N) • b.val = 0), f b = 0

theorem isZeroSum_def (f : PuncturedDistribution N 0 M) :
    f.IsZeroSum ↔ ∀ {d : ℕ}, d ∣ N → 1 < d →
      ∑ b ∈ Finset.univ.filter (fun b : PuncturedTorsion N => (d : ZMod N) • b.val = 0),
        f b = 0 := by rfl

/-- Negation involution on punctured distributions: `(negFlip f) a = f (-a)`. -/
def negFlip (f : PuncturedDistribution N w M) : PuncturedDistribution N w M where
  toFun a := f (-a)
  map_mulFiber' {d} hd hd0 a ha := by
    have hneg : ∃ c : Fin 2 → ZMod N, (d : ZMod N) • c = (-a).val := by
      rcases ha with ⟨c, hc⟩
      exact ⟨-c, by simp [smul_neg, hc]⟩
    have hsum : ∑ b ∈ mulFiber N d a, f (-b) = ∑ b ∈ mulFiber N d (-a), f b := by
      rw [mulFiber_neg, Finset.sum_map]
      rfl
    rw [hsum]
    exact f.map_mulFiber hd hd0 (-a) hneg

@[simp, grind =]
theorem negFlip_apply (f : PuncturedDistribution N w M) (a : PuncturedTorsion N) :
    negFlip f a = f (-a) := by rfl

@[simp, grind =]
theorem negFlip_negFlip (f : PuncturedDistribution N w M) :
    negFlip (negFlip f) = f :=
  ext fun a => by simp

/-- The `R`-submodule of even punctured distributions. -/
def evenSubmodule (R : Type*) [Ring R] [Module R M] :
    Submodule R (PuncturedDistribution N w M) where
  carrier := { f | f.IsEven }
  add_mem' {f g} hf hg a := by simp [hf a, hg a]
  zero_mem' a := by simp
  smul_mem' r {f} hf a := by simp [hf a]

/-- The `R`-submodule of odd punctured distributions. -/
def oddSubmodule (R : Type*) [Ring R] [Module R M] :
    Submodule R (PuncturedDistribution N w M) where
  carrier := { f | f.IsOdd }
  add_mem' {f g} hf hg a := by simp [hf a, hg a, add_comm]
  zero_mem' a := by simp
  smul_mem' r {f} hf a := by simp [hf a, smul_neg]

@[simp, grind =]
theorem mem_evenSubmodule [Ring R] [Module R M] {f : PuncturedDistribution N w M} :
    f ∈ evenSubmodule (N := N) (w := w) (M := M) R ↔ f.IsEven := by rfl

@[simp, grind =]
theorem mem_oddSubmodule [Ring R] [Module R M] {f : PuncturedDistribution N w M} :
    f ∈ oddSubmodule (N := N) (w := w) (M := M) R ↔ f.IsOdd := by rfl

/-- Even projection `⅟2 • (f + negFlip f)` over a ring in which `2` is invertible. -/
def evenPart [Ring R] [Module R M] [Invertible (2 : R)]
    (f : PuncturedDistribution N w M) : PuncturedDistribution N w M :=
  (⅟2 : R) • (f + negFlip f)

/-- Odd projection `⅟2 • (f - negFlip f)` over a ring in which `2` is invertible. -/
def oddPart [Ring R] [Module R M] [Invertible (2 : R)]
    (f : PuncturedDistribution N w M) : PuncturedDistribution N w M :=
  (⅟2 : R) • (f - negFlip f)

@[simp, grind =]
theorem evenPart_apply [Ring R] [Module R M] [Invertible (2 : R)]
    (f : PuncturedDistribution N w M) (a : PuncturedTorsion N) :
    evenPart (R := R) f a = (⅟2 : R) • (f a + f (-a)) := by rfl

@[simp, grind =]
theorem oddPart_apply [Ring R] [Module R M] [Invertible (2 : R)]
    (f : PuncturedDistribution N w M) (a : PuncturedTorsion N) :
    oddPart (R := R) f a = (⅟2 : R) • (f a - f (-a)) := by rfl

theorem evenPart_isEven [Ring R] [Module R M] [Invertible (2 : R)]
    (f : PuncturedDistribution N w M) : (evenPart (R := R) f).IsEven := fun a => by
  simp [add_comm]

theorem oddPart_isOdd [Ring R] [Module R M] [Invertible (2 : R)]
    (f : PuncturedDistribution N w M) : (oddPart (R := R) f).IsOdd := fun a => by
  simp [← smul_neg, neg_sub]

/-- Every punctured distribution decomposes as the sum of its even and odd parts whenever `2`
is invertible. -/
theorem evenPart_add_oddPart [Ring R] [Module R M] [Invertible (2 : R)]
    (f : PuncturedDistribution N w M) :
    evenPart (R := R) f + oddPart (R := R) f = f := by
  ext a
  simp only [add_apply, evenPart_apply, oddPart_apply, ← smul_add]
  have h : (f a + f (-a)) + (f a - f (-a)) = (2 : R) • f a := by
    rw [two_smul]
    abel
  rw [h, ← mul_smul, invOf_mul_self, one_smul]

/-- Direct-sum parity decomposition `D = D⁺ ⊕ D⁻` whenever `2` is invertible in `R`. -/
theorem isCompl_evenSubmodule_oddSubmodule [Ring R] [Module R M] [Invertible (2 : R)] :
    IsCompl (evenSubmodule (N := N) (w := w) (M := M) R)
      (oddSubmodule (N := N) (w := w) (M := M) R) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext f
    simp only [Submodule.mem_inf, mem_evenSubmodule, mem_oddSubmodule, Submodule.mem_bot]
    constructor
    · rintro ⟨he, ho⟩
      ext a
      have h2 : (2 : R) • f a = 0 := by
        rw [two_smul]
        have h1 := (he a).symm.trans (ho a)
        exact add_eq_zero_iff_eq_neg.mpr h1
      have := congrArg ((⅟2 : R) • ·) h2
      simpa [← mul_smul] using this
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ => by simp⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro f _
    rw [← evenPart_add_oddPart (R := R) f]
    exact Submodule.add_mem_sup (evenPart_isEven (R := R) f) (oddPart_isOdd (R := R) f)

/-! ### `GL (Fin 2) (ZMod N)`-equivariant module structure -/

/-- Left `GL (Fin 2) (ZMod N)`-action on punctured distributions: `(g • f) a = f (a.actMat g)`. -/
instance instDistribMulActionGL :
    DistribMulAction (GL (Fin 2) (ZMod N)) (PuncturedDistribution N w M) where
  smul g f :=
    { toFun := fun a => f (a.actMat g)
      map_mulFiber' := fun {d} hd hd0 a ha => by
        have hag : ∃ c : Fin 2 → ZMod N, (d : ZMod N) • c = (a.actMat g).val := by
          rcases ha with ⟨c, hc⟩
          refine ⟨c ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N)), ?_⟩
          rw [← Matrix.smul_vecMul, hc]
          rfl
        have hsum : ∑ b ∈ mulFiber N d a, f (b.actMat g) =
            ∑ b ∈ mulFiber N d (a.actMat g), f b := by
          rw [mulFiber_actMat, Finset.sum_map]
          rfl
        rw [hsum]
        exact f.map_mulFiber hd hd0 (a.actMat g) hag }
  one_smul f := ext fun a => by
    change f (a.actMat 1) = f a
    rw [PuncturedTorsion.actMat_one]
  mul_smul g₁ g₂ f := ext fun a => by
    change f (a.actMat (g₁ * g₂)) = f ((a.actMat g₁).actMat g₂)
    rw [PuncturedTorsion.actMat_mul]
  smul_zero g := ext fun a => by rfl
  smul_add g f₁ f₂ := ext fun a => by rfl

@[simp, grind =]
theorem gl_smul_apply (g : GL (Fin 2) (ZMod N)) (f : PuncturedDistribution N w M)
    (a : PuncturedTorsion N) :
    (g • f) a = f (a.actMat g) := by rfl

instance instSMulCommClassGL [Ring R] [Module R M] :
    SMulCommClass (GL (Fin 2) (ZMod N)) R (PuncturedDistribution N w M) where
  smul_comm g r f := ext fun a => by rfl

/-- The `GL (Fin 2) (ZMod N)`-action as an `R`-linear automorphism of punctured distributions. -/
def glActionLinearEquiv [Ring R] [Module R M] (g : GL (Fin 2) (ZMod N)) :
    PuncturedDistribution N w M ≃ₗ[R] PuncturedDistribution N w M where
  toFun f := g • f
  invFun f := g⁻¹ • f
  map_add' f₁ f₂ := smul_add g f₁ f₂
  map_smul' r f := smul_comm g r f
  left_inv f := by
    change g⁻¹ • (g • f) = f
    rw [← mul_smul, inv_mul_cancel, one_smul]
  right_inv f := by
    change g • (g⁻¹ • f) = f
    rw [← mul_smul, mul_inv_cancel, one_smul]

@[simp, grind =]
theorem glActionLinearEquiv_apply [Ring R] [Module R M] (g : GL (Fin 2) (ZMod N))
    (f : PuncturedDistribution N w M) :
    glActionLinearEquiv (R := R) g f = g • f := by rfl

/-- The `GL (Fin 2) (ZMod N)`-action preserves even punctured distributions. -/
theorem isEven_gl_smul (g : GL (Fin 2) (ZMod N)) {f : PuncturedDistribution N w M}
    (hf : f.IsEven) : (g • f).IsEven := fun a => by
  rw [gl_smul_apply, gl_smul_apply, PuncturedTorsion.actMat_neg, hf]

/-- The `GL (Fin 2) (ZMod N)`-action preserves odd punctured distributions. -/
theorem isOdd_gl_smul (g : GL (Fin 2) (ZMod N)) {f : PuncturedDistribution N w M}
    (hf : f.IsOdd) : (g • f).IsOdd := fun a => by
  rw [gl_smul_apply, gl_smul_apply, PuncturedTorsion.actMat_neg, hf]

/-- Pushforward of a punctured distribution along an additive group homomorphism. -/
def map {M' : Type*} [AddCommGroup M'] (φ : M →+ M')
    (f : PuncturedDistribution N w M) : PuncturedDistribution N w M' where
  toFun a := φ (f a)
  map_mulFiber' hd hd0 a ha := by
    rw [f.map_mulFiber hd hd0 a ha, map_nsmul, map_sum]

@[simp, grind =]
theorem map_apply {M' : Type*} [AddCommGroup M'] (φ : M →+ M')
    (f : PuncturedDistribution N w M) (a : PuncturedTorsion N) :
    f.map φ a = φ (f a) := by rfl

end PuncturedDistribution

/-! ### Canonical two-dimensional Bernoulli distributions -/

/-- Auxiliary Raabe summation identity over a single-coordinate multiplication fiber in `ZMod N`. -/
private theorem sum_periodicBernoulli_zmod_mul_fiber {N d k : ℕ} [NeZero N]
    (hd : d ∣ N) (hd0 : 0 < d) {x : ZMod N} (hx : ∃ y : ZMod N, (d : ZMod N) * y = x) :
    ∑ y ∈ Finset.univ.filter (fun y : ZMod N => (d : ZMod N) * y = x),
      Rat.periodicBernoulli k ((y.val : ℚ) / N) =
    (d : ℚ) ^ (1 - (k : ℤ)) * Rat.periodicBernoulli k ((x.val : ℚ) / N) := by
  rcases hd with ⟨m, rfl⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by
    have : d * m ≠ 0 := NeZero.ne (d * m)
    simp [h] at this)
  rcases hx with ⟨y₀, rfl⟩
  let f : Fin d → ZMod (d * m) := fun j => y₀ + ((j.val * m : ℕ) : ZMod (d * m))
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have hdiff : ((j₁.val * m : ℕ) : ZMod (d * m)) = ((j₂.val * m : ℕ) : ZMod (d * m)) :=
      add_left_cancel h
    have hlt₁ : j₁.val * m < d * m := Nat.mul_lt_mul_of_pos_right j₁.isLt hm0
    have hlt₂ : j₂.val * m < d * m := Nat.mul_lt_mul_of_pos_right j₂.isLt hm0
    have hval := congrArg ZMod.val hdiff
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm0 hval)
  have hset : Finset.univ.filter (fun y : ZMod (d * m) => (d : ZMod (d * m)) * y =
      (d : ZMod (d * m)) * y₀) = Finset.univ.map ⟨f, hf_inj⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hy
      have hsub : (d : ZMod (d * m)) * (y - y₀) = 0 := by rw [mul_sub, hy, sub_self]
      have hdvd : d * m ∣ d * (y - y₀).val := by
        have : ((d * (y - y₀).val : ℕ) : ZMod (d * m)) = 0 := by
          simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hsub
        exact (ZMod.natCast_eq_zero_iff _ _).mp this
      rcases (Nat.mul_dvd_mul_iff_left hd0).mp hdvd with ⟨j, hj⟩
      have hjlt : j < d := by
        have hy_lt : (y - y₀).val < d * m := ZMod.val_lt (y - y₀)
        rw [hj, mul_comm] at hy_lt
        exact Nat.lt_of_mul_lt_mul_right hy_lt
      refine ⟨⟨j, hjlt⟩, ?_⟩
      change y₀ + ((j * m : ℕ) : ZMod (d * m)) = y
      have hnat : j * m = (y - y₀).val := by rw [hj, mul_comm]
      rw [hnat, ZMod.natCast_zmod_val, add_sub_cancel]
    · rintro ⟨j, rfl⟩
      change (d : ZMod (d * m)) * (y₀ + ((j.val * m : ℕ) : ZMod (d * m))) =
        (d : ZMod (d * m)) * y₀
      rw [mul_add]
      have h0 : (d : ZMod (d * m)) * ((j.val * m : ℕ) : ZMod (d * m)) = 0 := by
        calc (d : ZMod (d * m)) * ((j.val * m : ℕ) : ZMod (d * m))
            = (((d * m) * j.val : ℕ) : ZMod (d * m)) := by push_cast; ring
          _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [h0, add_zero]
  rw [hset, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk, f]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    Rat.periodicBernoulli k ((((y₀ + ((j * m : ℕ) : ZMod (d * m))).val : ℕ) : ℚ) / (d * m : ℕ)))]
  have hterm : ∀ j : ℕ, Rat.periodicBernoulli k
      ((((y₀ + ((j * m : ℕ) : ZMod (d * m))).val : ℕ) : ℚ) / (d * m : ℕ)) =
      Rat.periodicBernoulli k ((y₀.val : ℚ) / (d * m : ℕ) + (j : ℚ) / d) := by
    intro j
    have hval : (y₀ + ((j * m : ℕ) : ZMod (d * m))).val = (y₀.val + j * m) % (d * m) := by
      have h1 : y₀ + ((j * m : ℕ) : ZMod (d * m)) = ((y₀.val + j * m : ℕ) : ZMod (d * m)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast]
    rw [hval]
    let q : ℕ := (y₀.val + j * m) / (d * m)
    let r : ℕ := (y₀.val + j * m) % (d * m)
    have hdiv : (r : ℚ) / (d * m : ℕ) =
        ((y₀.val : ℚ) / (d * m : ℕ) + (j : ℚ) / d) + ((- (q : ℤ) : ℤ) : ℚ) := by
      have hdm : ((d * m : ℕ) : ℚ) ≠ 0 := by positivity
      have hdq : (d : ℚ) ≠ 0 := by positivity
      have hmq : (m : ℚ) ≠ 0 := by positivity
      have heuc : (r : ℚ) + ((d : ℚ) * (m : ℚ)) * (q : ℚ) = (y₀.val : ℚ) + (j : ℚ) * (m : ℚ) := by
        have hnat : r + (d * m) * q = y₀.val + j * m := Nat.mod_add_div (y₀.val + j * m) (d * m)
        exact_mod_cast hnat
      rw [Nat.cast_mul, Int.cast_neg, Int.cast_natCast]
      field_simp [hdm, hdq, hmq]
      linarith
    change Rat.periodicBernoulli k ((r : ℚ) / (d * m : ℕ)) = _
    rw [hdiv, Rat.periodicBernoulli_add_intCast]
  simp_rw [hterm]
  rw [Rat.periodicBernoulli_raabe k d hd0 ((y₀.val : ℚ) / (d * m : ℕ))]
  congr 1
  have hvalx : ((d : ZMod (d * m)) * y₀).val = (d * y₀.val) % (d * m) := by
    have h1 : (d : ZMod (d * m)) * y₀ = ((d * y₀.val : ℕ) : ZMod (d * m)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast]
  rw [hvalx]
  let qx : ℕ := (d * y₀.val) / (d * m)
  let rx : ℕ := (d * y₀.val) % (d * m)
  have heq : (d : ℚ) * ((y₀.val : ℚ) / (d * m : ℕ)) = (rx : ℚ) / (d * m : ℕ) + ((qx : ℤ) : ℚ) := by
    have hdm : ((d * m : ℕ) : ℚ) ≠ 0 := by positivity
    have hdq : (d : ℚ) ≠ 0 := by positivity
    have hmq : (m : ℚ) ≠ 0 := by positivity
    have heuc : (rx : ℚ) + ((d : ℚ) * (m : ℚ)) * (qx : ℚ) = (d : ℚ) * (y₀.val : ℚ) := by
      have hnat : rx + (d * m) * qx = d * y₀.val := Nat.mod_add_div (d * y₀.val) (d * m)
      exact_mod_cast hnat
    rw [Nat.cast_mul, Int.cast_natCast]
    field_simp [hdm, hdq, hmq]
    linarith
  change Rat.periodicBernoulli k ((d : ℚ) * ((y₀.val : ℚ) / (d * m : ℕ))) =
    Rat.periodicBernoulli k ((rx : ℚ) / (d * m : ℕ))
  rw [heq, Rat.periodicBernoulli_add_intCast]

/-- The two-dimensional `k`-th Bernoulli punctured distribution `a ↦ B_k({a₀ / N})` of
scaling exponent `k - 2` for `k ≥ 2`. -/
noncomputable def bernoulliDistrib (N k : ℕ) [NeZero N] (hk : 2 ≤ k) :
    PuncturedDistribution N (k - 2) ℚ where
  toFun a := Rat.periodicBernoulli k (((a.val 0).val : ℚ) / N)
  map_mulFiber' {d} hd hd0 a ha := by
    let S₀ := Finset.univ.filter fun y : ZMod N => (d : ZMod N) * y = a.val 0
    let S₁ := Finset.univ.filter fun y : ZMod N => (d : ZMod N) * y = a.val 1
    rcases ha with ⟨c, hc⟩
    have hS₁ : S₁.card = d := card_zmod_mul_fiber hd hd0 ⟨c 1, congrFun hc 1⟩
    have hsum : ∑ b ∈ mulFiber N d a, Rat.periodicBernoulli k (((b.val 0).val : ℚ) / N) =
        ∑ p ∈ S₀ ×ˢ S₁, Rat.periodicBernoulli k ((p.1.val : ℚ) / N) := by
      refine Finset.sum_bij (fun b _ => (b.val 0, b.val 1)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro b hb
        rw [mem_mulFiber] at hb
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hb 0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hb 1⟩⟩
      · intro b₁ _ b₂ _ heq
        apply PuncturedTorsion.ext
        ext i; fin_cases i
        · exact congrArg Prod.fst heq
        · exact congrArg Prod.snd heq
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp0, hp1⟩
        have h0 : (d : ZMod N) * p.1 = a.val 0 := (Finset.mem_filter.mp hp0).2
        have h1 : (d : ZMod N) * p.2 = a.val 1 := (Finset.mem_filter.mp hp1).2
        have hvec : (d : ZMod N) • ![p.1, p.2] = a.val := by
          ext i; fin_cases i <;> simpa using ‹_›
        have hne : ![p.1, p.2] ≠ 0 := by
          intro hzero
          rw [hzero, smul_zero] at hvec
          exact a.ne_zero hvec.symm
        exact ⟨⟨![p.1, p.2], hne⟩, mem_mulFiber.mpr hvec, rfl⟩
    rw [hsum, Finset.sum_product]
    simp_rw [Finset.sum_const, nsmul_eq_mul, hS₁, ← Finset.mul_sum]
    rw [sum_periodicBernoulli_zmod_mul_fiber hd hd0 ⟨c 0, congrFun hc 0⟩]
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd0)
    have hpow : ((d ^ (k - 2) : ℕ) : ℚ) * ((d : ℚ) * (d : ℚ) ^ (1 - (k : ℤ))) = 1 := by
      have hexp : (((k - 2 : ℕ) : ℤ) + 1) + (1 - (k : ℤ)) = 0 := by omega
      calc ((d ^ (k - 2) : ℕ) : ℚ) * ((d : ℚ) * (d : ℚ) ^ (1 - (k : ℤ)))
          = (d : ℚ) ^ ((k - 2 : ℕ) : ℤ) * ((d : ℚ) ^ (1 : ℤ) * (d : ℚ) ^ (1 - (k : ℤ))) := by
            simp [zpow_natCast]
        _ = (d : ℚ) ^ ((((k - 2 : ℕ) : ℤ) + 1) + (1 - (k : ℤ))) := by
            rw [← mul_assoc, ← zpow_add₀ hdq, ← zpow_add₀ hdq]
        _ = (d : ℚ) ^ (0 : ℤ) := by rw [hexp]
        _ = 1 := zpow_zero _
    rw [← mul_assoc, ← mul_assoc]
    have hpow' : ((d ^ (k - 2) : ℕ) : ℚ) * (d : ℚ) * (d : ℚ) ^ (1 - (k : ℤ)) = 1 := by
      linarith [hpow]
    rw [hpow', one_mul]

@[simp, grind =]
theorem bernoulliDistrib_apply (N k : ℕ) [NeZero N] (hk : 2 ≤ k) (a : PuncturedTorsion N) :
    bernoulliDistrib N k hk a = Rat.periodicBernoulli k (((a.val 0).val : ℚ) / N) := by rfl

/-- The second Bernoulli distribution `a ↦ B₂({a₀ / N})` on `(ℤ / Nℤ)² \ {0}`
(ordinary / two-dimensional weight-2, scaling exponent `0`). -/
noncomputable def bernoulliTwoDistrib (N : ℕ) [NeZero N] : PuncturedDistribution N 0 ℚ :=
  bernoulliDistrib N 2 le_rfl

@[simp, grind =]
theorem bernoulliTwoDistrib_apply (N : ℕ) [NeZero N] (a : PuncturedTorsion N) :
    bernoulliTwoDistrib N a = Rat.periodicBernoulli 2 (((a.val 0).val : ℚ) / N) := by rfl

/-- Explicit quadratic formula `x² - x + 1 / 6` for `bernoulliTwoDistrib`. -/
theorem bernoulliTwoDistrib_eq_quad (N : ℕ) [NeZero N] (a : PuncturedTorsion N) :
    bernoulliTwoDistrib N a =
      (((a.val 0).val : ℚ) / N) ^ 2 - (((a.val 0).val : ℚ) / N) + 1 / 6 := by
  have hlt : ((a.val 0).val : ℚ) / N < 1 := by
    have hN : (0 : ℚ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    rw [div_lt_one hN]
    exact_mod_cast ZMod.val_lt (a.val 0)
  have hnonneg : 0 ≤ ((a.val 0).val : ℚ) / N := by positivity
  have hfract : Int.fract (((a.val 0).val : ℚ) / N) = ((a.val 0).val : ℚ) / N :=
    Int.fract_eq_self.mpr ⟨hnonneg, hlt⟩
  rw [bernoulliTwoDistrib_apply, Rat.periodicBernoulli_def]
  simp only [OfNat.ofNat_ne_one, and_false, ↓reduceIte, hfract]
  rw [Polynomial.bernoulli_def]
  norm_num [Finset.sum_range_succ, bernoulli]
  ring

/-- Parity of `bernoulliDistrib N k hk`: even when `k` is even, odd when `k` is odd. -/
theorem bernoulliDistrib_neg (N k : ℕ) [NeZero N] (hk : 2 ≤ k) (a : PuncturedTorsion N) :
    bernoulliDistrib N k hk (-a) = (-1 : ℚ) ^ k * bernoulliDistrib N k hk a := by
  simp only [bernoulliDistrib_apply, PuncturedTorsion.val_neg, Pi.neg_apply]
  have hneg : (((-a.val 0).val : ℚ) / N) = -(((a.val 0).val : ℚ) / N) +
      if a.val 0 = 0 then (0 : ℤ) else (1 : ℤ) := by
    by_cases h0 : a.val 0 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Int.cast_one]
      have hpos : 0 < (a.val 0).val := Nat.pos_of_ne_zero (fun h => h0 (by
        rw [← ZMod.natCast_zmod_val (a.val 0), h]; simp))
      have hlt : (a.val 0).val < N := ZMod.val_lt (a.val 0)
      have hval : (-a.val 0).val = N - (a.val 0).val := by
        rw [ZMod.neg_val' (a.val 0)]
        exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) hpos)
      have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [hval, Nat.cast_sub (le_of_lt hlt)]
      field_simp [hNq]
      ring
  rw [hneg, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_neg]

/-- `bernoulliTwoDistrib N` is an even punctured distribution. -/
theorem bernoulliTwoDistrib_isEven (N : ℕ) [NeZero N] : (bernoulliTwoDistrib N).IsEven := by
  intro a
  simpa [bernoulliTwoDistrib] using bernoulliDistrib_neg N 2 le_rfl a

/-- `bernoulliTwoDistrib N` satisfies the zero-sum (degree-zero) property on every
nontrivial `d`-torsion subgroup. -/
theorem bernoulliTwoDistrib_isZeroSum (N : ℕ) [NeZero N] :
    (bernoulliTwoDistrib N).IsZeroSum := by
  intro d hd hd1
  have hd0 : 0 < d := lt_trans Nat.zero_lt_one hd1
  let S₀ := Finset.univ.filter fun y : ZMod N => (d : ZMod N) * y = 0
  have hS₀_card : S₀.card = d := card_zmod_mul_fiber hd hd0 ⟨0, mul_zero _⟩
  have hS₀_sum : ∑ y ∈ S₀, Rat.periodicBernoulli 2 ((y.val : ℚ) / N) =
      (d : ℚ) ^ (-1 : ℤ) * Rat.periodicBernoulli 2 0 := by
    have h := sum_periodicBernoulli_zmod_mul_fiber (k := 2) hd hd0 ⟨(0 : ZMod N), mul_zero _⟩
    simpa [S₀] using h
  have htotal : ∑ p ∈ S₀ ×ˢ S₀, Rat.periodicBernoulli 2 ((p.1.val : ℚ) / N) =
      Rat.periodicBernoulli 2 0 := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_const, nsmul_eq_mul, hS₀_card, ← Finset.mul_sum, hS₀_sum]
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd0)
    rw [zpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hdq, one_mul]
  have hmem0 : ((0 : ZMod N), (0 : ZMod N)) ∈ S₀ ×ˢ S₀ := by
    simp [S₀]
  have hsplit := Finset.add_sum_erase (S₀ ×ˢ S₀)
    (fun p : ZMod N × ZMod N => Rat.periodicBernoulli 2 ((p.1.val : ℚ) / N)) hmem0
  have hzero_term : Rat.periodicBernoulli 2 (((0 : ZMod N).val : ℚ) / N) =
      Rat.periodicBernoulli 2 0 := by simp
  have herase : ∑ p ∈ (S₀ ×ˢ S₀).erase (0, 0), Rat.periodicBernoulli 2 ((p.1.val : ℚ) / N) = 0 := by
    linarith [hsplit, htotal, hzero_term]
  have hbij : ∑ b ∈ Finset.univ.filter (fun b : PuncturedTorsion N => (d : ZMod N) • b.val = 0),
      bernoulliTwoDistrib N b =
      ∑ p ∈ (S₀ ×ˢ S₀).erase (0, 0), Rat.periodicBernoulli 2 ((p.1.val : ℚ) / N) := by
    refine Finset.sum_bij (fun b _ => (b.val 0, b.val 1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro b hb
      have hb0 : (d : ZMod N) • b.val = 0 := (Finset.mem_filter.mp hb).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hb0 0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hb0 1⟩⟩⟩
      intro h00
      apply b.ne_zero
      ext i; fin_cases i
      · exact congrArg Prod.fst h00
      · exact congrArg Prod.snd h00
    · intro b₁ _ b₂ _ heq
      apply PuncturedTorsion.ext
      ext i; fin_cases i
      · exact congrArg Prod.fst heq
      · exact congrArg Prod.snd heq
    · intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hpne, hpprod⟩
      rcases Finset.mem_product.mp hpprod with ⟨hp0, hp1⟩
      have hne : ![p.1, p.2] ≠ 0 := by
        intro h0
        apply hpne
        exact Prod.ext (congrFun h0 0) (congrFun h0 1)
      refine ⟨⟨![p.1, p.2], hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      ext i; fin_cases i
      · exact (Finset.mem_filter.mp hp0).2
      · exact (Finset.mem_filter.mp hp1).2
  rw [hbij, herase]

/-- Cross-level Raabe summation identity over a single-coordinate reduction fiber
`ZMod M → ZMod N` for `N ∣ M`. -/
private theorem sum_periodicBernoulli_zmod_castHom_fiber {N M k : ℕ} [NeZero N] [NeZero M]
    (h : N ∣ M) (x : ZMod N) :
    ∑ y ∈ Finset.univ.filter (fun y : ZMod M => ZMod.castHom h (ZMod N) y = x),
      Rat.periodicBernoulli k ((y.val : ℚ) / M) =
    ((M / N : ℕ) : ℚ) ^ (1 - (k : ℤ)) * Rat.periodicBernoulli k ((x.val : ℚ) / N) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hM : M = N * (M / N) := (Nat.mul_div_cancel' h).symm
  have hd0 : 0 < M / N := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) h)
    (Nat.pos_of_ne_zero hN0)
  let f : Fin (M / N) → ZMod M := fun j => ((x.val + j.val * N : ℕ) : ZMod M)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have hlt₁ : x.val + j₁.val * N < M := by
      have h1 : x.val < N := ZMod.val_lt x
      have h2 : (j₁.val + 1) * N ≤ (M / N) * N := Nat.mul_le_mul_right N j₁.isLt
      rw [Nat.div_mul_cancel h] at h2
      linarith
    have hlt₂ : x.val + j₂.val * N < M := by
      have h1 : x.val < N := ZMod.val_lt x
      have h2 : (j₂.val + 1) * N ≤ (M / N) * N := Nat.mul_le_mul_right N j₂.isLt
      rw [Nat.div_mul_cancel h] at h2
      linarith
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hN0) (Nat.add_left_cancel hval))
  have hset : Finset.univ.filter (fun y : ZMod M => ZMod.castHom h (ZMod N) y = x) =
      Finset.univ.map ⟨f, hf_inj⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hy
      have hmod : y.val % N = x.val := by
        have hcast : ((y.val : ℕ) : ZMod N) = x := by
          simpa [map_natCast, ZMod.natCast_zmod_val] using hy
        rw [← hcast, ZMod.val_natCast]
      have hdiv_lt : y.val / N < M / N := by
        have hlt : y.val < N * (M / N) := by
          rw [← hM]
          exact ZMod.val_lt y
        exact Nat.div_lt_of_lt_mul hlt
      refine ⟨⟨y.val / N, hdiv_lt⟩, ?_⟩
      change ((x.val + (y.val / N) * N : ℕ) : ZMod M) = y
      have heq : x.val + (y.val / N) * N = y.val := by
        rw [← hmod, mul_comm, add_comm]
        exact Nat.div_add_mod y.val N
      rw [heq, ZMod.natCast_zmod_val]
    · rintro ⟨j, rfl⟩
      change ZMod.castHom h (ZMod N) ((x.val + j.val * N : ℕ) : ZMod M) = x
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
        ZMod.natCast_zmod_val]
  rw [hset, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk, f]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    Rat.periodicBernoulli k ((((x.val + j * N : ℕ) : ZMod M).val : ℚ) / M))]
  have hterm : ∀ j ∈ Finset.range (M / N),
      Rat.periodicBernoulli k ((((x.val + j * N : ℕ) : ZMod M).val : ℚ) / M) =
      Rat.periodicBernoulli k ((x.val : ℚ) / M + (j : ℚ) / (M / N : ℕ)) := by
    intro j hj
    have hjlt : j < M / N := Finset.mem_range.mp hj
    have hlt : x.val + j * N < M := by
      have h1 : x.val < N := ZMod.val_lt x
      have h2 : (j + 1) * N ≤ (M / N) * N := Nat.mul_le_mul_right N hjlt
      rw [Nat.div_mul_cancel h] at h2
      linarith
    rw [ZMod.val_natCast_of_lt hlt]
    congr 1
    have hMq : (M : ℚ) = (N : ℚ) * ((M / N : ℕ) : ℚ) := by exact_mod_cast hM
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    have hdq : ((M / N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd0)
    push_cast
    rw [hMq]
    field_simp [hNq, hdq]
  rw [Finset.sum_congr rfl hterm, Rat.periodicBernoulli_raabe k (M / N) hd0 ((x.val : ℚ) / M)]
  congr 1
  have hMq : (M : ℚ) = (N : ℚ) * ((M / N : ℕ) : ℚ) := by exact_mod_cast hM
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hdq : ((M / N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd0)
  rw [hMq]
  field_simp [hNq, hdq]

/-- Cross-level distribution law for `bernoulliTwoDistrib`: summing `B₂({b₀ / M})` over
the cross-level fiber `levelFiber h a` reproduces `B₂({a₀ / N})` exactly. -/
theorem bernoulliTwoDistrib_levelFiber {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M)
    (a : PuncturedTorsion N) :
    ∑ b ∈ levelFiber h a, bernoulliTwoDistrib M b = bernoulliTwoDistrib N a := by
  let S₀ := Finset.univ.filter fun y : ZMod M => ZMod.castHom h (ZMod N) y = a.val 0
  let S₁ := Finset.univ.filter fun y : ZMod M => ZMod.castHom h (ZMod N) y = a.val 1
  have hS₁ : S₁.card = M / N := card_zmod_castHom_fiber h (a.val 1)
  have hbij : ∑ b ∈ levelFiber h a, bernoulliTwoDistrib M b =
      ∑ p ∈ S₀ ×ˢ S₁, Rat.periodicBernoulli 2 ((p.1.val : ℚ) / M) := by
    refine Finset.sum_bij (fun b _ => (b.val 0, b.val 1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro b hb
      rw [mem_levelFiber] at hb
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hb 0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hb 1⟩⟩
    · intro b₁ _ b₂ _ heq
      apply PuncturedTorsion.ext
      ext i; fin_cases i
      · exact congrArg Prod.fst heq
      · exact congrArg Prod.snd heq
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp0, hp1⟩
      have hvec : levelProj h ![p.1, p.2] = a.val := by
        ext i; fin_cases i
        · exact (Finset.mem_filter.mp hp0).2
        · exact (Finset.mem_filter.mp hp1).2
      have hne : ![p.1, p.2] ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hvec
        exact a.ne_zero hvec.symm
      exact ⟨⟨![p.1, p.2], hne⟩, mem_levelFiber.mpr hvec, rfl⟩
  rw [hbij, Finset.sum_product]
  simp_rw [Finset.sum_const, nsmul_eq_mul, hS₁, ← Finset.mul_sum]
  rw [sum_periodicBernoulli_zmod_castHom_fiber (k := 2) h (a.val 0)]
  have hd0 : 0 < M / N := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) h)
    (Nat.pos_of_ne_zero (NeZero.ne N))
  have hdq : ((M / N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd0)
  have hexp : (1 - ((2 : ℕ) : ℤ)) = -1 := by norm_num
  rw [hexp, zpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hdq, one_mul]
  rfl

/-- Cross-level weight-2 Kubert law (`d ^ (2 - 1) = d`) for the `N⁻¹`-normalized second
Bernoulli distribution `a ↦ N⁻¹ * B₂({a₀ / N})`. -/
theorem bernoulliTwoNormalized_levelFiber {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M)
    (a : PuncturedTorsion N) :
    (N : ℚ)⁻¹ * bernoulliTwoDistrib N a =
      ((M / N : ℕ) : ℚ) ^ (2 - 1) *
        ∑ b ∈ levelFiber h a, (M : ℚ)⁻¹ * bernoulliTwoDistrib M b := by
  rw [← Finset.mul_sum, bernoulliTwoDistrib_levelFiber h a]
  have hM : (M : ℚ) = (N : ℚ) * ((M / N : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' h).symm
  have hd0 : 0 < M / N := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) h)
    (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdq : ((M / N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd0)
  rw [hM, pow_one]
  field_simp [hNq, hdq]

/-! ### Non-vacuity and instantiated sanity witnesses -/

/-- Explicit non-vacuity evaluation of `bernoulliTwoDistrib 5` at `(1, 0) ∈ (ℤ / 5ℤ)² \ {0}`:
`(1 / 5)² - 1 / 5 + 1 / 6 = 1 / 150`. -/
private theorem bernoulliTwoDistrib_five_witness :
    bernoulliTwoDistrib 5 ⟨![1, 0], by decide⟩ = 1 / 150 := by
  rw [bernoulliTwoDistrib_eq_quad]
  have h1 : (1 : ZMod 5).val = 1 := by decide
  simp only [Matrix.cons_val_zero, h1]
  norm_num

/-- Non-vacuity: `bernoulliTwoDistrib 5` is nonzero. -/
theorem bernoulliTwoDistrib_five_ne_zero : bernoulliTwoDistrib 5 ≠ 0 := by
  intro h
  have hval := congrArg (fun f => f ⟨![1, 0], by decide⟩) h
  rw [bernoulliTwoDistrib_five_witness] at hval
  norm_num at hval

private theorem bernoulliTwoDistrib_seven_witness :
    bernoulliTwoDistrib 7 ⟨![1, 0], by decide⟩ = 13 / 294 := by
  rw [bernoulliTwoDistrib_eq_quad]
  have h1 : (1 : ZMod 7).val = 1 := by decide
  simp only [Matrix.cons_val_zero, h1]
  norm_num

end PaperLib.PuncturedSiegelDistribution
