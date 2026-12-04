module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Basic

import Mathlib.Data.Nat.Prime.Int

/-!
# Ultrametric Multiplicative Seminorms and the Berkovich Spectrum

For a ring `R` and a seminormed ring `A`, this module develops ultrametric multiplicative ring
seminorms and Berkovich's analytic spectrum `AlgebraicGeometry.BerkovichSpectrum A` (`𝓜(A)`):

1. **Ultrametric multiplicative ring seminorms (`MulRingSeminorm.IsUltrametric`)**: strong triangle
   inequality `p (x + y) ≤ max (p x) (p y)`, finite-sum bounds, natural and integer cast bounds by
   `1`, pullback along ring homomorphisms (`MulRingSeminorm.comp`), power-multiplicative sharpening
   of `p a ≤ C * ‖a‖` (`C > 0`) to `p a ≤ ‖a‖` (`MulRingSeminorm.le_norm_of_le_mul_norm`), and the
   commutative binomial criterion `p.IsUltrametric ↔ ∀ n : ℕ, p n ≤ 1`
   (`MulRingSeminorm.isUltrametric_iff_natCast_le_one`).
2. **Berkovich spectrum and Gel'fand topology (`AlgebraicGeometry.BerkovichSpectrum`)**: bounded
   multiplicative ring seminorms with the pointwise-evaluation topology, closed embedding into
   `A → ℝ`, Hausdorff separation (`T2Space`), Tychonoff compactness (`CompactSpace`), emptiness
   when `(1 : A) = 0`, and the closed compact ultrametric locus
   `BerkovichSpectrum.ultrametricLocus A`, which equals `Set.univ` when `A` is commutative with a
   nonarchimedean seminorm satisfying `‖(1 : A)‖ ≤ 1`.
3. **Contravariant functoriality (`BerkovichSpectrum.comap`)**: continuous pullback
   `C(BerkovichSpectrum B, BerkovichSpectrum A)` along linearly norm-bounded ring homomorphisms,
   preserving identity, composition, and `ultrametricLocus`.
4. **Zariski support and Huber valuation spectrum comparison**: prime kernel ideals
   `BerkovichSpectrum.suppIdeal`, the continuous support map `BerkovichSpectrum.toPrimeSpectrum`,
   and for ultrametric points the associated `ℝ≥0`-valued valuation `BerkovichSpectrum.toValuation`
   and point `BerkovichSpectrum.toSpv` in `TauCeti.ValuationSpectrum A` with matching support.
5. **Unit tropicalization and integer witnesses**: positivity `0 < v u` on `u : Aˣ`, the additive
   coordinate `BerkovichSpectrum.tropUnit : Additive Aˣ →+ ℝ`, the continuous map
   `BerkovichSpectrum.tropMap : C(BerkovichSpectrum A, I → ℝ)` with compact image, and explicit
   Archimedean, trivial ultrametric, and prime-quotient ultrametric points in `BerkovichSpectrum ℤ`.

## Main declarations

- `MulRingSeminorm.IsUltrametric`, `MulRingSeminorm.comp`,
  `MulRingSeminorm.le_norm_of_le_mul_norm`, `MulRingSeminorm.isUltrametric_iff_natCast_le_one`.
- `AlgebraicGeometry.BerkovichSpectrum`, `AlgebraicGeometry.BerkovichSpectrum.instTopologicalSpace`,
  `AlgebraicGeometry.BerkovichSpectrum.ultrametricLocus`,
  `AlgebraicGeometry.BerkovichSpectrum.instT2Space`,
  `AlgebraicGeometry.BerkovichSpectrum.instCompactSpace`.
- `AlgebraicGeometry.BerkovichSpectrum.comap`, `AlgebraicGeometry.BerkovichSpectrum.suppIdeal`,
  `AlgebraicGeometry.BerkovichSpectrum.toPrimeSpectrum`,
  `AlgebraicGeometry.BerkovichSpectrum.toValuation`, `AlgebraicGeometry.BerkovichSpectrum.toSpv`.
- `AlgebraicGeometry.BerkovichSpectrum.tropUnit`, `AlgebraicGeometry.BerkovichSpectrum.tropMap`,
  `AlgebraicGeometry.BerkovichSpectrum.archimedeanIntPoint`,
  `AlgebraicGeometry.BerkovichSpectrum.trivialIntPoint`,
  `AlgebraicGeometry.BerkovichSpectrum.modPrimeIntPoint`.
-/

@[expose] public section

open scoped Topology NNReal

namespace MulRingSeminorm

section NonAssocRing

variable {R S T : Type*} [NonAssocRing R] [NonAssocRing S] [NonAssocRing T]

/-- A multiplicative ring seminorm `p : MulRingSeminorm R` is ultrametric (or nonarchimedean) if it
satisfies the strong triangle inequality `p (x + y) ≤ max (p x) (p y)` for all `x, y : R`. -/
def IsUltrametric (p : MulRingSeminorm R) : Prop :=
  ∀ x y : R, p (x + y) ≤ max (p x) (p y)

/-- Definitional expansion of `MulRingSeminorm.IsUltrametric`. -/
theorem isUltrametric_def (p : MulRingSeminorm R) :
    p.IsUltrametric = ∀ x y : R, p (x + y) ≤ max (p x) (p y) := rfl

/-- A multiplicative ring seminorm `p` is ultrametric if and only if
`p (x + y) ≤ max (p x) (p y)` for all `x, y : R`. -/
@[simp, grind =]
theorem isUltrametric_iff {p : MulRingSeminorm R} :
    p.IsUltrametric ↔ ∀ x y : R, p (x + y) ≤ max (p x) (p y) := Iff.rfl

/-- `MulRingSeminorm.IsUltrametric` coincides with `IsNonarchimedean` on the underlying function. -/
theorem isUltrametric_iff_isNonarchimedean {p : MulRingSeminorm R} :
    p.IsUltrametric ↔ IsNonarchimedean p := Iff.rfl

/-- An ultrametric multiplicative ring seminorm satisfies `p (x - y) ≤ max (p x) (p y)`. -/
theorem IsUltrametric.map_sub_le_max {p : MulRingSeminorm R} (hp : p.IsUltrametric) (x y : R) :
    p (x - y) ≤ max (p x) (p y) := by
  simpa only [sub_eq_add_neg, map_neg_eq_map] using hp x (-y)

/-- Under an ultrametric multiplicative ring seminorm `p`, any finite sum whose terms are bounded
above by `B ≥ 0` is itself bounded above by `B`. -/
theorem IsUltrametric.finset_sum_le {p : MulRingSeminorm R} (hp : p.IsUltrametric)
    {ι : Type*} (s : Finset ι) (f : ι → R) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, p (f i) ≤ B) :
    p (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero] using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hp (f a) (∑ i ∈ s, f i)).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Under an ultrametric multiplicative ring seminorm `p`, the value of a nonempty finite sum is
bounded by the supremum of the values of its summands. -/
theorem IsUltrametric.finset_sum_le_sup' {p : MulRingSeminorm R} (hp : p.IsUltrametric)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → R) :
    p (∑ i ∈ s, f i) ≤ s.sup' hs (fun i ↦ p (f i)) :=
  (isUltrametric_iff_isNonarchimedean.mp hp).apply_sum_le_sup hs

/-- Every ultrametric multiplicative ring seminorm sends natural-number multiples of `1` to
`[0, 1]`. -/
theorem IsUltrametric.natCast_le_one {p : MulRingSeminorm R} (hp : p.IsUltrametric) (n : ℕ) :
    p n ≤ 1 :=
  (isUltrametric_iff_isNonarchimedean.mp hp).apply_natCast_le_one (by simp) (map_one p)

/-- Every ultrametric multiplicative ring seminorm sends integer multiples of `1` to `[0, 1]`. -/
theorem IsUltrametric.intCast_le_one {p : MulRingSeminorm R} (hp : p.IsUltrametric) (z : ℤ) :
    p z ≤ 1 :=
  (isUltrametric_iff_isNonarchimedean.mp hp).apply_intCast_le_one (by simp) (map_one p)
    (map_neg_eq_map p)

/-- Pullback of a multiplicative ring seminorm along a ring homomorphism `φ : R →+* S`. -/
def comp (q : MulRingSeminorm S) (φ : R →+* S) : MulRingSeminorm R where
  toFun r := q (φ r)
  map_zero' := by simp
  add_le' x y := by simpa only [map_add] using map_add_le_add q (φ x) (φ y)
  neg' x := by simp
  map_one' := by simp
  map_mul' x y := by simp

/-- Definitional expansion of `MulRingSeminorm.comp` on functions. -/
theorem comp_def (q : MulRingSeminorm S) (φ : R →+* S) :
    (q.comp φ : R → ℝ) = fun r ↦ q (φ r) := rfl

/-- Evaluation of the pullback `q.comp φ` at `r : R` is `q (φ r)`. -/
@[simp, grind =]
theorem comp_apply (q : MulRingSeminorm S) (φ : R →+* S) (r : R) : q.comp φ r = q (φ r) := rfl

/-- Pulling back a multiplicative ring seminorm along the identity ring homomorphism leaves it
unchanged. -/
@[simp, grind =]
theorem comp_id (p : MulRingSeminorm R) : p.comp (RingHom.id R) = p := by ext; rfl

/-- Associativity of `MulRingSeminorm.comp` along composable ring homomorphisms. -/
theorem comp_assoc (r : MulRingSeminorm T) (ψ : S →+* T) (φ : R →+* S) :
    r.comp (ψ.comp φ) = (r.comp ψ).comp φ := by ext; rfl

/-- Ultrametricity is preserved under pullback along any ring homomorphism. -/
theorem IsUltrametric.comp {q : MulRingSeminorm S} (hq : q.IsUltrametric) (φ : R →+* S) :
    (q.comp φ).IsUltrametric := fun x y ↦ by
  simpa only [comp_apply, map_add] using hq (φ x) (φ y)

end NonAssocRing

section SeminormedRing

variable {A : Type*} [SeminormedRing A]

/-- Power-multiplicative contraction: if a multiplicative ring seminorm `p` on a seminormed ring
`A` satisfies `p a ≤ C * ‖a‖` for some constant `C > 0` and all `a : A`, then `p a ≤ ‖a‖` for all
`a : A`. -/
theorem le_norm_of_le_mul_norm (p : MulRingSeminorm A)
    (h : ∃ C > (0 : ℝ), ∀ a : A, p a ≤ C * ‖a‖) (a : A) :
    p a ≤ ‖a‖ := by
  obtain ⟨C, hC_pos, hC⟩ := h
  rcases (norm_nonneg a).eq_or_lt with ha0 | ha_pos
  · exact (hC a).trans_eq (by rw [← ha0, mul_zero])
  · by_contra! hlt
    have hr_gt : 1 < p a / ‖a‖ := (one_lt_div ha_pos).mpr hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hr_gt
    have hbd : (p a / ‖a‖) ^ (n + 1) ≤ C := by
      rw [div_pow, div_le_iff₀ (pow_pos ha_pos (n + 1)), ← map_pow]
      exact (hC (a ^ (n + 1))).trans
        (mul_le_mul_of_nonneg_left (norm_pow_le' a (Nat.succ_pos n)) hC_pos.le)
    exact hn.not_ge ((pow_le_pow_right₀ hr_gt.le (Nat.le_succ n)).trans hbd)

end SeminormedRing

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, a multiplicative ring seminorm bounded by `1` on natural numbers
is ultrametric. -/
theorem isUltrametric_of_natCast_le_one {p : MulRingSeminorm R} (h : ∀ n : ℕ, p n ≤ 1) :
    p.IsUltrametric := by
  intro x y
  set M : ℝ := max (p x) (p y)
  have hpx : p x ≤ M := le_max_left (p x) (p y)
  have hpy : p y ≤ M := le_max_right (p x) (p y)
  have hM : 0 ≤ M := (apply_nonneg p x).trans hpx
  have hpow : ∀ m : ℕ, p (x + y) ^ m ≤ ((m + 1 : ℕ) : ℝ) * M ^ m := fun m ↦ by
    rw [← map_pow, add_pow]
    refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p)
      (Finset.range (m + 1)) _).trans ?_
    refine (Finset.sum_le_card_nsmul (Finset.range (m + 1)) _ (M ^ m) fun k hk ↦ ?_).trans_eq ?_
    · rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      rw [map_mul, map_mul, map_pow, map_pow]
      have hxy : p x ^ k * p y ^ (m - k) ≤ M ^ m := by
        calc
          p x ^ k * p y ^ (m - k) ≤ M ^ k * M ^ (m - k) :=
            mul_le_mul (pow_le_pow_left₀ (apply_nonneg p x) hpx k)
              (pow_le_pow_left₀ (apply_nonneg p y) hpy (m - k))
              (pow_nonneg (apply_nonneg p y) (m - k)) (pow_nonneg hM k)
          _ = M ^ m := by rw [← pow_add, Nat.add_sub_of_le hk]
      have hnn : 0 ≤ p x ^ k * p y ^ (m - k) :=
        mul_nonneg (pow_nonneg (apply_nonneg p x) k) (pow_nonneg (apply_nonneg p y) (m - k))
      exact (mul_le_mul_of_nonneg_left (h (m.choose k)) hnn).trans ((mul_one _).trans_le hxy)
    · simp [Finset.card_range, nsmul_eq_mul]
  rcases hM.eq_or_lt with hM0 | hM_pos
  · simpa only [← hM0, pow_one, mul_zero] using hpow 1
  · by_contra! hlt
    obtain ⟨m, hm⟩ := Real.exists_natCast_add_one_lt_pow_of_one_lt ((one_lt_div hM_pos).mpr hlt)
    have hm_le : (p (x + y) / M) ^ m ≤ (m : ℝ) + 1 := by
      rw [div_pow, div_le_iff₀ (pow_pos hM_pos m)]
      simpa only [Nat.cast_add, Nat.cast_one] using hpow m
    linarith

/-- Binomial ultrametricity criterion: a multiplicative ring seminorm `p` on a commutative ring `R`
is ultrametric if and only if `p n ≤ 1` for every `n : ℕ`. -/
theorem isUltrametric_iff_natCast_le_one {p : MulRingSeminorm R} :
    p.IsUltrametric ↔ ∀ n : ℕ, p n ≤ 1 :=
  ⟨fun hp n ↦ hp.natCast_le_one n, isUltrametric_of_natCast_le_one⟩

end CommRing

end MulRingSeminorm

namespace AlgebraicGeometry

/-- The Berkovich spectrum `𝓜(A)` of a seminormed ring `A`: the type of multiplicative ring
seminorms `v : MulRingSeminorm A` satisfying the contraction bound `v a ≤ ‖a‖` for all `a : A`. -/
def BerkovichSpectrum (A : Type*) [SeminormedRing A] : Type _ :=
  {v : MulRingSeminorm A // ∀ a : A, v a ≤ ‖a‖}

namespace BerkovichSpectrum

section SeminormedRing

variable {A B C : Type*} [SeminormedRing A] [SeminormedRing B] [SeminormedRing C]

/-- Function-like coercion evaluating a point `v : BerkovichSpectrum A` on elements of `A`. -/
instance instFunLike : FunLike (BerkovichSpectrum A) A ℝ where
  coe v := v.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- `BerkovichSpectrum A` is a class of multiplicative ring seminorms on `A`. -/
instance instMulRingSeminormClass : MulRingSeminormClass (BerkovichSpectrum A) A ℝ where
  map_zero v := map_zero v.1
  map_one v := map_one v.1
  map_add_le_add v := map_add_le_add v.1
  map_mul v := map_mul v.1
  map_neg_eq_map v := map_neg_eq_map v.1

/-- Constructs a point of `BerkovichSpectrum A` from a multiplicative ring seminorm `p` satisfying
the contraction bound `∀ a, p a ≤ ‖a‖`. -/
def mk (p : MulRingSeminorm A) (hp : ∀ a : A, p a ≤ ‖a‖) : BerkovichSpectrum A := ⟨p, hp⟩

/-- Definitional expansion of `BerkovichSpectrum.mk`. -/
theorem mk_def (p : MulRingSeminorm A) (hp : ∀ a : A, p a ≤ ‖a‖) : mk p hp = ⟨p, hp⟩ := rfl

/-- Evaluating `BerkovichSpectrum.mk p hp` at `a : A` yields `p a`. -/
@[simp, grind =]
theorem mk_apply (p : MulRingSeminorm A) (hp : ∀ a : A, p a ≤ ‖a‖) (a : A) : mk p hp a = p a := rfl

/-- The underlying `MulRingSeminorm A` of a point `v : BerkovichSpectrum A`. -/
def toMulRingSeminorm (v : BerkovichSpectrum A) : MulRingSeminorm A := v.1

/-- Definitional expansion of `BerkovichSpectrum.toMulRingSeminorm`. -/
theorem toMulRingSeminorm_def (v : BerkovichSpectrum A) : v.toMulRingSeminorm = v.1 := rfl

/-- Evaluating the underlying subtype value `v.1` at `a : A` agrees with `v a`. -/
@[simp, grind =]
theorem val_apply (v : BerkovichSpectrum A) (a : A) : v.1 a = v a := rfl

/-- Evaluating `v.toMulRingSeminorm` at `a : A` agrees with `v a`. -/
@[simp, grind =]
theorem toMulRingSeminorm_apply (v : BerkovichSpectrum A) (a : A) :
    v.toMulRingSeminorm a = v a := rfl

/-- The underlying multiplicative ring seminorm of `mk p hp` is `p`. -/
@[simp, grind =]
theorem mk_toMulRingSeminorm (p : MulRingSeminorm A) (hp : ∀ a : A, p a ≤ ‖a‖) :
    (mk p hp).toMulRingSeminorm = p := rfl

/-- Two points of `BerkovichSpectrum A` are equal if they take the same value at every `a : A`. -/
@[ext]
theorem ext {v w : BerkovichSpectrum A} (h : ∀ a : A, v a = w a) : v = w :=
  DFunLike.ext v w h

/-- Every point `v : BerkovichSpectrum A` takes nonnegative values. -/
protected theorem apply_nonneg (v : BerkovichSpectrum A) (a : A) : 0 ≤ v a := apply_nonneg v.1 a

/-- Evaluation of `v : BerkovichSpectrum A` at `0` vanishes. -/
protected theorem map_zero (v : BerkovichSpectrum A) : v 0 = 0 := map_zero v.1

/-- Evaluation of `v : BerkovichSpectrum A` at `1` equals `1`. -/
protected theorem map_one (v : BerkovichSpectrum A) : v 1 = 1 := map_one v.1

/-- Evaluation of `v : BerkovichSpectrum A` is invariant under negation. -/
protected theorem map_neg (v : BerkovichSpectrum A) (a : A) : v (-a) = v a := map_neg_eq_map v.1 a

/-- Evaluation of `v : BerkovichSpectrum A` is subadditive. -/
protected theorem map_add_le_add (v : BerkovichSpectrum A) (a b : A) : v (a + b) ≤ v a + v b :=
  map_add_le_add v.1 a b

/-- Evaluation of `v : BerkovichSpectrum A` is multiplicative. -/
protected theorem map_mul (v : BerkovichSpectrum A) (a b : A) : v (a * b) = v a * v b :=
  map_mul v.1 a b

/-- Evaluation of `v : BerkovichSpectrum A` commutes with natural-number powers. -/
protected theorem map_pow (v : BerkovichSpectrum A) (a : A) (n : ℕ) : v (a ^ n) = v a ^ n :=
  map_pow v.1 a n

/-- Contraction bound `v a ≤ ‖a‖` for every `v : BerkovichSpectrum A` and `a : A`. -/
theorem apply_le_norm (v : BerkovichSpectrum A) (a : A) : v a ≤ ‖a‖ := v.2 a

/-- As a real-valued function on `A`, no point `v : BerkovichSpectrum A` is identically zero. -/
@[simp]
theorem ne_zero (v : BerkovichSpectrum A) : (v : A → ℝ) ≠ 0 := fun h ↦
  one_ne_zero (α := ℝ) (by simpa only [Pi.zero_apply, v.map_one] using congr_fun h 1)

/-- In any seminormed ring `A` with `BerkovichSpectrum A` nonempty, `1 ≤ ‖(1 : A)‖`. -/
theorem one_le_norm_one (v : BerkovichSpectrum A) : 1 ≤ ‖(1 : A)‖ :=
  v.map_one ▸ v.apply_le_norm 1

/-- If `(1 : A) = 0`, the Berkovich spectrum `BerkovichSpectrum A` is empty. -/
theorem isEmpty_of_one_eq_zero (h : (1 : A) = 0) : IsEmpty (BerkovichSpectrum A) :=
  ⟨fun v ↦ one_ne_zero (α := ℝ) (by rw [← v.map_one, h, v.map_zero])⟩

/-- Over a subsingleton seminormed ring, `BerkovichSpectrum A` is empty. -/
instance isEmpty_of_subsingleton [Subsingleton A] : IsEmpty (BerkovichSpectrum A) :=
  isEmpty_of_one_eq_zero (Subsingleton.elim 1 0)

/-- Constructs a point of `BerkovichSpectrum A` from a multiplicative ring seminorm `p` satisfying
a linear upper bound `∃ C > 0, ∀ a, p a ≤ C * ‖a‖`, sharpening the constant to `1` via power
multiplicativity. -/
def ofLinearBound (p : MulRingSeminorm A) (hp : ∃ C > (0 : ℝ), ∀ a : A, p a ≤ C * ‖a‖) :
    BerkovichSpectrum A :=
  mk p (p.le_norm_of_le_mul_norm hp)

/-- Definitional expansion of `BerkovichSpectrum.ofLinearBound`. -/
theorem ofLinearBound_def (p : MulRingSeminorm A)
    (hp : ∃ C > (0 : ℝ), ∀ a : A, p a ≤ C * ‖a‖) :
    ofLinearBound p hp = mk p (p.le_norm_of_le_mul_norm hp) := rfl

/-- Evaluating `BerkovichSpectrum.ofLinearBound p hp` at `a : A` yields `p a`. -/
@[simp, grind =]
theorem ofLinearBound_apply (p : MulRingSeminorm A)
    (hp : ∃ C > (0 : ℝ), ∀ a : A, p a ≤ C * ‖a‖) (a : A) :
    ofLinearBound p hp a = p a := rfl

/-! ### Gel'fand Topology, Compactness, Hausdorffness, and Ultrametric Locus -/

/-- The Gel'fand topology on `BerkovichSpectrum A`, induced from the product topology on `A → ℝ`
along pointwise evaluation. -/
instance instTopologicalSpace : TopologicalSpace (BerkovichSpectrum A) :=
  TopologicalSpace.induced (fun (v : BerkovichSpectrum A) (a : A) ↦ v a) Pi.topologicalSpace

/-- Coercion to functions `A → ℝ` induces the Gel'fand topology on `BerkovichSpectrum A`. -/
theorem isInducing_coeFn : Topology.IsInducing (DFunLike.coe : BerkovichSpectrum A → A → ℝ) :=
  ⟨rfl⟩

/-- Coercion to functions `A → ℝ` is a topological embedding of `BerkovichSpectrum A`. -/
theorem isEmbedding_coeFn : Topology.IsEmbedding (DFunLike.coe : BerkovichSpectrum A → A → ℝ) :=
  ⟨isInducing_coeFn, DFunLike.coe_injective⟩

/-- Coercion `BerkovichSpectrum A → (A → ℝ)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_coeFn : Continuous (DFunLike.coe : BerkovichSpectrum A → A → ℝ) :=
  isInducing_coeFn.continuous

/-- Pointwise evaluation `v ↦ v a` on `BerkovichSpectrum A` is continuous for every `a : A`. -/
@[continuity, fun_prop]
theorem continuous_eval (a : A) : Continuous (fun v : BerkovichSpectrum A ↦ v a) :=
  (continuous_apply a).comp continuous_coeFn

/-- A map into `BerkovichSpectrum A` is continuous if and only if all of its coordinate evaluations
are continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → BerkovichSpectrum A} :
    Continuous f ↔ ∀ a : A, Continuous (fun x ↦ f x a) := by
  rw [isInducing_coeFn.continuous_iff, continuous_pi_iff]; rfl

/-- Explicit description of the image of `BerkovichSpectrum A` inside `A → ℝ` by closed coordinate
equations and inequalities. -/
theorem range_coeFn_eq :
    Set.range (DFunLike.coe : BerkovichSpectrum A → A → ℝ) =
      {x : A → ℝ | x 0 = 0} ∩
      {x : A → ℝ | x 1 = 1} ∩
      (⋂ (a : A) (b : A), {x : A → ℝ | x (a + b) ≤ x a + x b}) ∩
      (⋂ a : A, {x : A → ℝ | x (-a) = x a}) ∩
      (⋂ (a : A) (b : A), {x : A → ℝ | x (a * b) = x a * x b}) ∩
      (⋂ a : A, {x : A → ℝ | x a ≤ ‖a‖}) := by
  ext x
  simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨⟨⟨⟨⟨v.map_zero, v.map_one⟩, fun a b ↦ v.map_add_le_add a b⟩, fun a ↦ v.map_neg a⟩,
      fun a b ↦ v.map_mul a b⟩, fun a ↦ v.apply_le_norm a⟩
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, hadd⟩, hneg⟩, hmul⟩, hnorm⟩
    exact ⟨⟨{ toFun := x, map_zero' := h0, add_le' := hadd, neg' := hneg,
              map_one' := h1, map_mul' := hmul }, hnorm⟩, rfl⟩

/-- The image of `BerkovichSpectrum A` inside `A → ℝ` is closed in the product topology. -/
theorem isClosed_range_coeFn :
    IsClosed (Set.range (DFunLike.coe : BerkovichSpectrum A → A → ℝ)) := by
  rw [range_coeFn_eq]
  exact (((((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const)).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_le (continuous_apply (a + b)) ((continuous_apply a).add (continuous_apply b)))).inter
    (isClosed_iInter fun a ↦ isClosed_eq (continuous_apply (-a)) (continuous_apply a))).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (continuous_apply (a * b)) ((continuous_apply a).mul (continuous_apply b)))).inter
    (isClosed_iInter fun a ↦ isClosed_le (continuous_apply a) continuous_const)

/-- Coercion `BerkovichSpectrum A → (A → ℝ)` is a closed topological embedding. -/
theorem isClosedEmbedding_coeFn :
    Topology.IsClosedEmbedding (DFunLike.coe : BerkovichSpectrum A → A → ℝ) :=
  ⟨isEmbedding_coeFn, isClosed_range_coeFn⟩

/-- The Berkovich spectrum `BerkovichSpectrum A` is Hausdorff (`T₂`). -/
instance instT2Space : T2Space (BerkovichSpectrum A) :=
  isEmbedding_coeFn.t2Space

/-- The Berkovich spectrum `BerkovichSpectrum A` is compact, via its closed embedding into the
Tychonoff product `∏ a : A, [0, ‖a‖]`. -/
instance instCompactSpace : CompactSpace (BerkovichSpectrum A) := by
  rw [← isCompact_univ_iff, isInducing_coeFn.isCompact_iff, Set.image_univ]
  refine (isCompact_univ_pi fun a : A ↦ isCompact_Icc (a := (0 : ℝ)) (b := ‖a‖)).of_isClosed_subset
    isClosed_range_coeFn ?_
  rintro x ⟨v, rfl⟩ a -
  exact ⟨v.apply_nonneg a, v.apply_le_norm a⟩

variable (A) in
/-- The ultrametric Berkovich locus `𝓜^na(A) ⊆ 𝓜(A)` consisting of points whose underlying
multiplicative ring seminorm is ultrametric. -/
def ultrametricLocus : Set (BerkovichSpectrum A) := {v | v.1.IsUltrametric}

variable (A) in
/-- Definitional expansion of `BerkovichSpectrum.ultrametricLocus`. -/
theorem ultrametricLocus_def :
    ultrametricLocus A = {v : BerkovichSpectrum A | v.1.IsUltrametric} := rfl

/-- A point `v : BerkovichSpectrum A` lies in `ultrametricLocus A` if and only if
`v (a + b) ≤ max (v a) (v b)` for all `a, b : A`. -/
@[simp, grind =]
theorem mem_ultrametricLocus_iff {v : BerkovichSpectrum A} :
    v ∈ ultrametricLocus A ↔ ∀ a b : A, v (a + b) ≤ max (v a) (v b) := Iff.rfl

/-- The ultrametric Berkovich locus `ultrametricLocus A` is closed in `BerkovichSpectrum A`. -/
theorem isClosed_ultrametricLocus : IsClosed (ultrametricLocus A) := by
  have heq : ultrametricLocus A =
      ⋂ (a : A) (b : A), {v : BerkovichSpectrum A | v (a + b) ≤ max (v a) (v b)} := by
    ext v; simp
  rw [heq]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_le (continuous_eval (a + b)) ((continuous_eval a).max (continuous_eval b))

/-- The ultrametric Berkovich locus `ultrametricLocus A` is a compact subset of
`BerkovichSpectrum A`. -/
theorem isCompact_ultrametricLocus : IsCompact (ultrametricLocus A) :=
  isClosed_ultrametricLocus.isCompact

/-- Compactness of the subspace `ultrametricLocus A`. -/
instance instCompactSpaceUltrametricLocus : CompactSpace (ultrametricLocus A) :=
  isCompact_iff_compactSpace.mp isCompact_ultrametricLocus

/-! ### Contravariant Functoriality Along Bounded Ring Homomorphisms -/

/-- The identity ring homomorphism on `A` satisfies a linear norm bound with constant `1`. -/
theorem isBounded_id : ∃ C > (0 : ℝ), ∀ a : A, ‖(RingHom.id A) a‖ ≤ C * ‖a‖ :=
  ⟨1, zero_lt_one, fun a ↦ by simp⟩

/-- Composition of linearly norm-bounded ring homomorphisms is linearly norm-bounded. -/
theorem isBounded_comp {φ : A →+* B} {ψ : B →+* C}
    (hφ : ∃ C₁ > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C₁ * ‖a‖)
    (hψ : ∃ C₂ > (0 : ℝ), ∀ b : B, ‖ψ b‖ ≤ C₂ * ‖b‖) :
    ∃ C₀ > (0 : ℝ), ∀ a : A, ‖(ψ.comp φ) a‖ ≤ C₀ * ‖a‖ := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hφ
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hψ
  exact ⟨C₂ * C₁, mul_pos hC₂_pos hC₁_pos, fun a ↦
    ((hC₂ (φ a)).trans (mul_le_mul_of_nonneg_left (hC₁ a) hC₂_pos.le)).trans_eq
      (mul_assoc C₂ C₁ ‖a‖).symm⟩

/-- Contravariant functorial pullback `φ^an : C(BerkovichSpectrum B, BerkovichSpectrum A)` induced
by a ring homomorphism `φ : A →+* B` satisfying `∃ C > 0, ∀ a, ‖φ a‖ ≤ C * ‖a‖`. -/
def comap (φ : A →+* B) (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖) :
    C(BerkovichSpectrum B, BerkovichSpectrum A) where
  toFun w := ofLinearBound (w.1.comp φ) <| by
    obtain ⟨C, hC_pos, hC⟩ := hφ
    exact ⟨C, hC_pos, fun a ↦ (w.apply_le_norm (φ a)).trans (hC a)⟩
  continuous_toFun := continuous_iff.mpr fun a ↦ continuous_eval (φ a)

/-- Definitional expansion of `BerkovichSpectrum.comap` on points. -/
@[simp, grind =]
theorem comap_apply (φ : A →+* B) (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖)
    (w : BerkovichSpectrum B) (a : A) : comap φ hφ w a = w (φ a) := rfl

/-- Pullback along the identity ring homomorphism on `A` is the identity continuous map on
`BerkovichSpectrum A`. -/
@[simp, grind =]
theorem comap_id (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖(RingHom.id A) a‖ ≤ C * ‖a‖) :
    comap (RingHom.id A) hφ = ContinuousMap.id (BerkovichSpectrum A) := by ext; rfl

/-- Contravariant composition law `(ψ ∘ φ)^an = φ^an ∘ ψ^an` for bounded ring homomorphisms. -/
theorem comap_comp (φ : A →+* B) (ψ : B →+* C)
    (hφ : ∃ C₁ > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C₁ * ‖a‖)
    (hψ : ∃ C₂ > (0 : ℝ), ∀ b : B, ‖ψ b‖ ≤ C₂ * ‖b‖)
    (hψφ : ∃ C₀ > (0 : ℝ), ∀ a : A, ‖(ψ.comp φ) a‖ ≤ C₀ * ‖a‖) :
    comap (ψ.comp φ) hψφ = (comap φ hφ).comp (comap ψ hψ) := by ext; rfl

/-- Pullback along a bounded ring homomorphism maps `ultrametricLocus B` into
`ultrametricLocus A`. -/
theorem mapsTo_ultrametricLocus_comap (φ : A →+* B)
    (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖) :
    Set.MapsTo (comap φ hφ) (ultrametricLocus B) (ultrametricLocus A) := fun w hw a₁ a₂ ↦ by
  simpa only [val_apply, comap_apply, map_add] using hw (φ a₁) (φ a₂)

/-! ### Unit Positivity and Unit Tropicalization -/

/-- Multiplicative identity `v u * v ↑u⁻¹ = 1` for any unit `u : Aˣ` and
`v : BerkovichSpectrum A`. -/
theorem map_units_mul_inv (v : BerkovichSpectrum A) (u : Aˣ) : v u * v (↑u⁻¹ : A) = 1 := by
  rw [← v.map_mul, Units.mul_inv, v.map_one]

/-- No unit `u : Aˣ` vanishes at any point `v : BerkovichSpectrum A`. -/
theorem units_ne_zero (v : BerkovichSpectrum A) (u : Aˣ) : v u ≠ 0 :=
  left_ne_zero_of_mul_eq_one (v.map_units_mul_inv u)

/-- Every unit `u : Aˣ` has strictly positive value `0 < v u` at every `v : BerkovichSpectrum A`. -/
theorem units_pos (v : BerkovichSpectrum A) (u : Aˣ) : 0 < v u :=
  lt_of_le_of_ne (v.apply_nonneg u) (v.units_ne_zero u).symm

/-- The logarithmic tropical coordinate homomorphism `Additive Aˣ →+ ℝ` at `v : BerkovichSpectrum A`
sending `u` to `-Real.log (v ((Additive.toMul u : Aˣ) : A))`. -/
noncomputable def tropUnit (v : BerkovichSpectrum A) : Additive Aˣ →+ ℝ where
  toFun u := -Real.log (v ((Additive.toMul u : Aˣ) : A))
  map_zero' := by simp
  map_add' u₁ u₂ := by
    simp only [toMul_add, Units.val_mul, _root_.map_mul]
    rw [Real.log_mul (v.units_ne_zero _) (v.units_ne_zero _), neg_add]

/-- Definitional expansion of `BerkovichSpectrum.tropUnit` as a function. -/
theorem tropUnit_def (v : BerkovichSpectrum A) :
    (v.tropUnit : Additive Aˣ → ℝ) = fun u ↦ -Real.log (v ((Additive.toMul u : Aˣ) : A)) := rfl

/-- Evaluation of `v.tropUnit` at `u : Additive Aˣ` is
`-Real.log (v ((Additive.toMul u : Aˣ) : A))`. -/
@[simp, grind =]
theorem tropUnit_apply (v : BerkovichSpectrum A) (u : Additive Aˣ) :
    v.tropUnit u = -Real.log (v ((Additive.toMul u : Aˣ) : A)) := rfl

/-- Evaluation of `v.tropUnit` on `Additive.ofMul u` for `u : Aˣ`. -/
theorem tropUnit_ofMul (v : BerkovichSpectrum A) (u : Aˣ) :
    v.tropUnit (Additive.ofMul u) = -Real.log (v u) := rfl

/-- For an indexed family of units `u : I → Aˣ`, the continuous unit tropicalization map
`C(BerkovichSpectrum A, I → ℝ)` sending `v` and `i` to `-Real.log (v (u i))`. -/
noncomputable def tropMap {I : Type*} (u : I → Aˣ) : C(BerkovichSpectrum A, I → ℝ) where
  toFun v i := -Real.log (v (u i))
  continuous_toFun := continuous_pi fun i ↦
    (Real.continuousOn_log.comp_continuous (continuous_eval (u i : A))
      fun v ↦ v.units_ne_zero (u i)).neg

/-- Definitional expansion of `BerkovichSpectrum.tropMap` on underlying functions. -/
theorem tropMap_def {I : Type*} (u : I → Aˣ) :
    (tropMap u : BerkovichSpectrum A → I → ℝ) = fun v i ↦ -Real.log (v (u i)) := rfl

/-- Coordinatewise evaluation of `tropMap u` at `v : BerkovichSpectrum A` and `i : I` is
`-Real.log (v (u i))`. -/
@[simp, grind =]
theorem tropMap_apply {I : Type*} (u : I → Aˣ) (v : BerkovichSpectrum A) (i : I) :
    tropMap u v i = -Real.log (v (u i)) := rfl

/-- Unit tropicalization of the constant family `1 : I → Aˣ` is the zero continuous map. -/
@[simp, grind =]
theorem tropMap_one {I : Type*} :
    (tropMap (1 : I → Aˣ) : C(BerkovichSpectrum A, I → ℝ)) =
      ContinuousMap.const (BerkovichSpectrum A) 0 := by ext; simp

/-- Unit tropicalization converts pointwise products of unit families into pointwise sums. -/
@[simp, grind =]
theorem tropMap_mul {I : Type*} (u₁ u₂ : I → Aˣ) (v : BerkovichSpectrum A) :
    tropMap (u₁ * u₂) v = tropMap u₁ v + tropMap u₂ v := by
  ext i
  simp only [tropMap_apply, Pi.mul_apply, Units.val_mul, _root_.map_mul, Pi.add_apply]
  rw [Real.log_mul (v.units_ne_zero (u₁ i)) (v.units_ne_zero (u₂ i)), neg_add]

/-- Unit tropicalization converts pointwise inverses of unit families into pointwise negations. -/
@[simp, grind =]
theorem tropMap_inv {I : Type*} (u : I → Aˣ) (v : BerkovichSpectrum A) :
    tropMap u⁻¹ v = -tropMap u v := by ext i; simp [Real.log_inv]

/-- Compatibility of unit tropicalization with `BerkovichSpectrum.comap`. -/
theorem tropMap_comap {I : Type*} (φ : A →+* B)
    (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖) (u : I → Aˣ)
    (w : BerkovichSpectrum B) :
    tropMap u (comap φ hφ w) = tropMap (fun i ↦ Units.map φ.toMonoidHom (u i)) w := by ext; rfl

/-- The tropicalization image `Set.range (tropMap u) ⊆ (I → ℝ)` of `BerkovichSpectrum A` is
compact. -/
theorem isCompact_range_tropMap {I : Type*} (u : I → Aˣ) :
    IsCompact (Set.range (tropMap (A := A) u)) :=
  isCompact_range (tropMap u).continuous

end SeminormedRing

section SeminormedCommRing

variable {A B : Type*} [SeminormedCommRing A] [SeminormedCommRing B]

/-- If `A` is a commutative seminormed ring whose norm is nonarchimedean and satisfies
`‖(1 : A)‖ ≤ 1`, then every point `v : BerkovichSpectrum A` is ultrametric. -/
theorem isUltrametric_of_isNonarchimedean (hna : IsNonarchimedean (norm : A → ℝ))
    (h1 : ‖(1 : A)‖ ≤ 1) (v : BerkovichSpectrum A) :
    v.1.IsUltrametric := by
  refine MulRingSeminorm.isUltrametric_of_natCast_le_one fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · calc
      v n ≤ ‖(n : A)‖ := v.apply_le_norm n
      _ = ‖n • (1 : A)‖ := by rw [nsmul_one]
      _ ≤ ‖(1 : A)‖ := hna.nsmul_le_of_pos (Nat.pos_of_ne_zero hn)
      _ ≤ 1 := h1

/-- Over a commutative seminormed ring with nonarchimedean seminorm satisfying `‖(1 : A)‖ ≤ 1`, the
ultrametric Berkovich locus is the entire Berkovich spectrum. -/
theorem ultrametricLocus_eq_univ (hna : IsNonarchimedean (norm : A → ℝ))
    (h1 : ‖(1 : A)‖ ≤ 1) :
    ultrametricLocus A = Set.univ :=
  Set.eq_univ_of_forall fun v ↦ isUltrametric_of_isNonarchimedean hna h1 v

/-! ### Support Ideal, Zariski Support Map, and Huber Valuation Spectrum Comparison -/

/-- The support ideal `ker(v) = {a : A | v a = 0}` of a point `v : BerkovichSpectrum A` over a
commutative seminormed ring `A`. -/
def suppIdeal (v : BerkovichSpectrum A) : Ideal A where
  carrier := {a : A | v a = 0}
  zero_mem' := v.map_zero
  add_mem' {a b} ha hb :=
    le_antisymm ((v.map_add_le_add a b).trans_eq (by rw [ha, hb, add_zero]))
      (v.apply_nonneg (a + b))
  smul_mem' c {a} ha := by
    change v (c • a) = 0
    rw [smul_eq_mul, v.map_mul, ha, mul_zero]

/-- Definitional expansion of the carrier of `BerkovichSpectrum.suppIdeal`. -/
theorem suppIdeal_def (v : BerkovichSpectrum A) :
    (v.suppIdeal : Set A) = {a : A | v a = 0} := rfl

/-- Membership in `v.suppIdeal` is characterized by vanishing of `v`. -/
@[simp, grind =]
theorem mem_suppIdeal_iff (v : BerkovichSpectrum A) (a : A) :
    a ∈ v.suppIdeal ↔ v a = 0 := Iff.rfl

/-- An element lies outside `v.suppIdeal` if and only if `v` is strictly positive on it. -/
theorem notMem_suppIdeal_iff_pos (v : BerkovichSpectrum A) (a : A) :
    a ∉ v.suppIdeal ↔ 0 < v a := by
  rw [mem_suppIdeal_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (v.apply_nonneg a) (Ne.symm h), ne_of_gt⟩

/-- The support ideal `v.suppIdeal` of every `v : BerkovichSpectrum A` is prime. -/
instance instIsPrimeSuppIdeal (v : BerkovichSpectrum A) : v.suppIdeal.IsPrime where
  ne_top' htop := by
    have h1 : (1 : A) ∈ v.suppIdeal := htop ▸ Submodule.mem_top
    rw [mem_suppIdeal_iff, v.map_one] at h1
    exact one_ne_zero h1
  mem_or_mem' {a b} hab := by
    rw [mem_suppIdeal_iff, v.map_mul] at hab
    simpa only [mem_suppIdeal_iff] using mul_eq_zero.mp hab

/-- The continuous Zariski support map `π_A : C(BerkovichSpectrum A, PrimeSpectrum A)` sending
`v` to `⟨v.suppIdeal, inferInstance⟩`. -/
def toPrimeSpectrum : C(BerkovichSpectrum A, PrimeSpectrum A) where
  toFun v := ⟨v.suppIdeal, inferInstance⟩
  continuous_toFun :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr fun U ⟨f, hf⟩ ↦ by
      subst hf
      have hpre : (fun v : BerkovichSpectrum A ↦ (⟨v.suppIdeal, inferInstance⟩ : PrimeSpectrum A))
          ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) =
          {v : BerkovichSpectrum A | v f ≠ 0} := by ext v; simp
      rw [hpre]
      exact isOpen_ne_fun (continuous_eval f) continuous_const

/-- Definitional expansion of `BerkovichSpectrum.toPrimeSpectrum`. -/
theorem toPrimeSpectrum_def (v : BerkovichSpectrum A) :
    toPrimeSpectrum v = ⟨v.suppIdeal, inferInstance⟩ := rfl

/-- The underlying prime ideal of `toPrimeSpectrum v` is `v.suppIdeal`. -/
@[simp, grind =]
theorem toPrimeSpectrum_asIdeal (v : BerkovichSpectrum A) :
    (toPrimeSpectrum v).asIdeal = v.suppIdeal := rfl

/-- Preimage of a principal Zariski basic open `D(f)` under `BerkovichSpectrum.toPrimeSpectrum`. -/
theorem preimage_basicOpen_toPrimeSpectrum (f : A) :
    toPrimeSpectrum ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) =
      {v : BerkovichSpectrum A | 0 < v f} := by
  ext v
  simpa only [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
    toPrimeSpectrum_asIdeal, Set.mem_ofPred_eq] using v.notMem_suppIdeal_iff_pos f

/-- The support ideal of a pullback `comap φ hφ w` is the ideal pullback `w.suppIdeal.comap φ`. -/
@[simp, grind =]
theorem suppIdeal_comap (φ : A →+* B) (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖)
    (w : BerkovichSpectrum B) :
    (comap φ hφ w).suppIdeal = w.suppIdeal.comap φ := by ext; rfl

/-- Naturality `π_A ∘ φ^an = Spec(φ) ∘ π_B` of the Zariski support map. -/
theorem toPrimeSpectrum_comap (φ : A →+* B) (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖)
    (w : BerkovichSpectrum B) :
    toPrimeSpectrum (comap φ hφ w) = PrimeSpectrum.comap φ (toPrimeSpectrum w) := by ext; rfl

/-- The `ℝ≥0`-valued ring valuation associated to an ultrametric point `v ∈ ultrametricLocus A`. -/
def toValuation (v : BerkovichSpectrum A) (hv : v ∈ ultrametricLocus A) :
    Valuation A ℝ≥0 where
  toFun a := ⟨v a, v.apply_nonneg a⟩
  map_zero' := Subtype.ext v.map_zero
  map_one' := Subtype.ext v.map_one
  map_mul' a b := Subtype.ext (v.map_mul a b)
  map_add_le_max' a b := hv a b

/-- Definitional expansion of `BerkovichSpectrum.toValuation` on elements. -/
theorem toValuation_def (v : BerkovichSpectrum A) (hv : v ∈ ultrametricLocus A) (a : A) :
    v.toValuation hv a = ⟨v a, v.apply_nonneg a⟩ := rfl

/-- Coercing `v.toValuation hv a : ℝ≥0` back to `ℝ` recovers `v a`. -/
@[simp, grind =]
theorem coe_toValuation_apply (v : BerkovichSpectrum A) (hv : v ∈ ultrametricLocus A) (a : A) :
    ((v.toValuation hv a : ℝ≥0) : ℝ) = v a := rfl

/-- The associated valuation `v.toValuation hv` vanishes at `a` if and only if `v a = 0`. -/
@[simp, grind =]
theorem toValuation_eq_zero_iff (v : BerkovichSpectrum A) (hv : v ∈ ultrametricLocus A) (a : A) :
    v.toValuation hv a = 0 ↔ v a = 0 := by
  rw [← NNReal.coe_eq_zero, coe_toValuation_apply]

/-- The valuation support of `v.toValuation hv` equals `v.suppIdeal`. -/
@[simp, grind =]
theorem supp_toValuation (v : BerkovichSpectrum A) (hv : v ∈ ultrametricLocus A) :
    (v.toValuation hv).supp = v.suppIdeal := by
  ext a
  rw [Valuation.mem_supp_iff, toValuation_eq_zero_iff, mem_suppIdeal_iff]

/-- Point of Huber's valuation spectrum `TauCeti.ValuationSpectrum A` (`Spv A`) associated to an
ultrametric Berkovich point `v ∈ ultrametricLocus A`. -/
noncomputable def toSpv (v : BerkovichSpectrum A) (hv : v ∈ ultrametricLocus A) :
    TauCeti.ValuationSpectrum A :=
  TauCeti.ValuationSpectrum.ofValuation (v.toValuation hv)

/-- Definitional expansion of `BerkovichSpectrum.toSpv`. -/
theorem toSpv_def (v : BerkovichSpectrum A) (hv : v ∈ ultrametricLocus A) :
    v.toSpv hv = TauCeti.ValuationSpectrum.ofValuation (v.toValuation hv) := rfl

/-- The valuation preorder of `v.toSpv hv` compares `a` and `b` according to `v a ≤ v b`. -/
@[simp]
theorem vle_toSpv_iff (v : BerkovichSpectrum A) (hv : v ∈ ultrametricLocus A) (a b : A) :
    (v.toSpv hv).toValuativeRel.vle a b ↔ v a ≤ v b := by
  rw [toSpv_def, TauCeti.ValuationSpectrum.vle_ofValuation, ← NNReal.coe_le_coe,
    coe_toValuation_apply, coe_toValuation_apply]

/-- The support ideal of `v.toSpv hv` in Huber's valuation spectrum coincides with `v.suppIdeal`. -/
@[simp, grind =]
theorem supp_toSpv (v : BerkovichSpectrum A) (hv : v ∈ ultrametricLocus A) :
    (v.toSpv hv).supp = v.suppIdeal := by
  rw [toSpv_def, TauCeti.ValuationSpectrum.supp_ofValuation, supp_toValuation]

/-- Compatibility of `toSpv` with the Zariski support maps on `Spv A` and `BerkovichSpectrum A`. -/
@[simp, grind =]
theorem suppFun_toSpv (v : BerkovichSpectrum A) (hv : v ∈ ultrametricLocus A) :
    TauCeti.ValuationSpectrum.suppFun (v.toSpv hv) = toPrimeSpectrum v :=
  PrimeSpectrum.ext (by
    rw [TauCeti.ValuationSpectrum.suppFun_asIdeal, supp_toSpv, toPrimeSpectrum_asIdeal])

end SeminormedCommRing

/-! ### Explicit Archimedean and Ultrametric Points on `ℤ` -/

section IntWitnesses

/-- The standard Archimedean multiplicative ring seminorm `n ↦ |(n : ℝ)|` on `ℤ`. -/
def archimedeanIntSeminorm : MulRingSeminorm ℤ where
  toFun n := |(n : ℝ)|
  map_zero' := by simp
  add_le' m n := by simpa only [Int.cast_add] using abs_add_le (m : ℝ) (n : ℝ)
  neg' n := by simp
  map_one' := by simp
  map_mul' m n := by simp [abs_mul]

/-- The Archimedean point `n ↦ |(n : ℝ)|` in `BerkovichSpectrum ℤ`. -/
def archimedeanIntPoint : BerkovichSpectrum ℤ :=
  mk archimedeanIntSeminorm fun n ↦ (Int.norm_eq_abs n).symm.le

/-- Definitional expansion of `BerkovichSpectrum.archimedeanIntPoint`. -/
@[simp, grind =]
theorem archimedeanIntPoint_apply (n : ℤ) : archimedeanIntPoint n = |(n : ℝ)| := rfl

/-- The Archimedean point on `ℤ` is not ultrametric, since `|1 + 1| = 2 > 1 = max |1| |1|`. -/
theorem not_isUltrametric_archimedeanIntPoint : ¬ archimedeanIntPoint.1.IsUltrametric := by
  intro h
  have h11 := h 1 1
  norm_num [archimedeanIntSeminorm] at h11

/-- The Archimedean point on `ℤ` lies outside `ultrametricLocus ℤ`. -/
theorem archimedeanIntPoint_notMem_ultrametricLocus :
    archimedeanIntPoint ∉ ultrametricLocus ℤ :=
  not_isUltrametric_archimedeanIntPoint

/-- The support ideal of `archimedeanIntPoint` in `ℤ` is the zero ideal `⊥`. -/
@[simp, grind =]
theorem suppIdeal_archimedeanIntPoint : archimedeanIntPoint.suppIdeal = ⊥ := by ext; simp

/-- The trivial ultrametric point on `ℤ` sending `0` to `0` and every nonzero integer to `1`. -/
def trivialIntPoint : BerkovichSpectrum ℤ :=
  mk (1 : MulRingSeminorm ℤ) fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [MulRingSeminorm.apply_one, hn, ↓reduceIte, Int.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hn

/-- Definitional expansion of `BerkovichSpectrum.trivialIntPoint`. -/
@[simp, grind =]
theorem trivialIntPoint_apply (n : ℤ) : trivialIntPoint n = if n = 0 then 0 else 1 := rfl

/-- The trivial point on `ℤ` is ultrametric. -/
theorem isUltrametric_trivialIntPoint : trivialIntPoint.1.IsUltrametric := by
  refine MulRingSeminorm.isUltrametric_of_natCast_le_one fun n ↦ ?_
  change trivialIntPoint n ≤ 1
  rw [trivialIntPoint_apply]
  split_ifs <;> norm_num

/-- The trivial point on `ℤ` belongs to `ultrametricLocus ℤ`. -/
theorem trivialIntPoint_mem_ultrametricLocus : trivialIntPoint ∈ ultrametricLocus ℤ :=
  isUltrametric_trivialIntPoint

/-- The support ideal of `trivialIntPoint` in `ℤ` is the zero ideal `⊥`. -/
@[simp, grind =]
theorem suppIdeal_trivialIntPoint : trivialIntPoint.suppIdeal = ⊥ := by ext; simp

/-- `trivialIntPoint` and `archimedeanIntPoint` are distinct points of `BerkovichSpectrum ℤ`
sharing the same support ideal `⊥`. -/
theorem trivialIntPoint_ne_archimedeanIntPoint : trivialIntPoint ≠ archimedeanIntPoint := by
  intro h
  have h2 := DFunLike.congr_fun h 2
  norm_num at h2

/-- For a prime `p : ℕ`, the multiplicative ring seminorm on `ℤ` sending multiples of `p` to `0`
and integers coprime to `p` to `1`. -/
def modPrimeIntSeminorm (p : ℕ) [Fact p.Prime] : MulRingSeminorm ℤ where
  toFun n := if (p : ℤ) ∣ n then 0 else 1
  map_zero' := by simp
  add_le' m n := by
    by_cases hm : (p : ℤ) ∣ m
    · by_cases hn : (p : ℤ) ∣ n
      · simp [hm, hn, dvd_add hm hn]
      · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  neg' n := by simp [dvd_neg]
  map_one' := by
    have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    simp [hp.not_dvd_one]
  map_mul' m n := by
    have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    by_cases hm : (p : ℤ) ∣ m
    · simp [hm, dvd_mul_of_dvd_left hm n]
    · by_cases hn : (p : ℤ) ∣ n
      · simp [hm, hn, dvd_mul_of_dvd_right hn m]
      · have hmn : ¬ ((p : ℤ) ∣ m * n) := fun h ↦ (hp.dvd_or_dvd h).elim hm hn
        simp [hm, hn, hmn]

/-- For a prime `p : ℕ`, the residue-field ultrametric point in `BerkovichSpectrum ℤ` sending
multiples of `p` to `0` and non-multiples of `p` to `1`. -/
def modPrimeIntPoint (p : ℕ) [Fact p.Prime] : BerkovichSpectrum ℤ :=
  mk (modPrimeIntSeminorm p) fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [modPrimeIntSeminorm]
    · change (if (p : ℤ) ∣ n then (0 : ℝ) else 1) ≤ ‖n‖
      rw [Int.norm_eq_abs]
      split_ifs
      · positivity
      · exact_mod_cast Int.one_le_abs hn

/-- Definitional evaluation of `BerkovichSpectrum.modPrimeIntPoint`. -/
theorem modPrimeIntPoint_def (p : ℕ) [Fact p.Prime] (n : ℤ) :
    modPrimeIntPoint p n = if (p : ℤ) ∣ n then 0 else 1 := rfl

/-- `modPrimeIntPoint p` vanishes at `n : ℤ` if and only if `(p : ℤ) ∣ n`. -/
@[simp, grind =]
theorem modPrimeIntPoint_apply_eq_zero_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    modPrimeIntPoint p n = 0 ↔ (p : ℤ) ∣ n := by
  rw [modPrimeIntPoint_def]
  split_ifs with h <;> simp [h]

/-- `modPrimeIntPoint p` equals `1` at `n : ℤ` if and only if `¬ ((p : ℤ) ∣ n)`. -/
@[simp, grind =]
theorem modPrimeIntPoint_apply_eq_one_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    modPrimeIntPoint p n = 1 ↔ ¬ ((p : ℤ) ∣ n) := by
  rw [modPrimeIntPoint_def]
  split_ifs with h <;> simp [h]

/-- For every prime `p`, `modPrimeIntPoint p` is ultrametric. -/
theorem isUltrametric_modPrimeIntPoint (p : ℕ) [Fact p.Prime] :
    (modPrimeIntPoint p).1.IsUltrametric := by
  refine MulRingSeminorm.isUltrametric_of_natCast_le_one fun n ↦ ?_
  change modPrimeIntPoint p n ≤ 1
  rw [modPrimeIntPoint_def]
  split_ifs <;> norm_num

/-- For every prime `p`, `modPrimeIntPoint p` belongs to `ultrametricLocus ℤ`. -/
theorem modPrimeIntPoint_mem_ultrametricLocus (p : ℕ) [Fact p.Prime] :
    modPrimeIntPoint p ∈ ultrametricLocus ℤ :=
  isUltrametric_modPrimeIntPoint p

/-- The support ideal of `modPrimeIntPoint p` in `ℤ` is the principal ideal generated by `p`. -/
@[simp, grind =]
theorem suppIdeal_modPrimeIntPoint (p : ℕ) [Fact p.Prime] :
    (modPrimeIntPoint p).suppIdeal = Ideal.span {(p : ℤ)} := by
  ext n
  rw [mem_suppIdeal_iff, modPrimeIntPoint_apply_eq_zero_iff, Ideal.mem_span_singleton]

/-- `modPrimeIntPoint p` and `trivialIntPoint` have distinct support ideals in `ℤ`. -/
theorem suppIdeal_modPrimeIntPoint_ne_trivialIntPoint (p : ℕ) [Fact p.Prime] :
    (modPrimeIntPoint p).suppIdeal ≠ trivialIntPoint.suppIdeal := by
  intro h
  have hp_mem : (p : ℤ) ∈ (modPrimeIntPoint p).suppIdeal := by
    rw [suppIdeal_modPrimeIntPoint, Ideal.mem_span_singleton]
  rw [h, suppIdeal_trivialIntPoint, Ideal.mem_bot] at hp_mem
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hp_mem

/-- Distinct primes yield ultrametric points in `BerkovichSpectrum ℤ` with distinct support
ideals. -/
theorem suppIdeal_modPrimeIntPoint_ne_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    (modPrimeIntPoint p).suppIdeal ≠ (modPrimeIntPoint q).suppIdeal := by
  intro h
  have hq_mem : (q : ℤ) ∈ (modPrimeIntPoint q).suppIdeal := by
    rw [suppIdeal_modPrimeIntPoint, Ideal.mem_span_singleton]
  rw [← h, suppIdeal_modPrimeIntPoint, Ideal.mem_span_singleton] at hq_mem
  have hdvd : p ∣ q := Int.ofNat_dvd.mp hq_mem
  exact hpq (((Fact.out : q.Prime).dvd_iff_eq (Fact.out : p.Prime).ne_one).mp hdvd).symm

end IntWitnesses

end BerkovichSpectrum

end AlgebraicGeometry
