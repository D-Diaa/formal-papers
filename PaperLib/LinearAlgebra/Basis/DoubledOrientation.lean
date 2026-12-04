module

public import TauCeti.Data.Finset.Inversions
public import TauCeti.LinearAlgebra.Complex.Orientation
public import TauCeti.LinearAlgebra.TotallyReal.Complex

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Doubled Real Orientation and the Universal Shuffle Sign

Let `E` be a complex vector space equipped with a compatible real scalar structure
(`IsScalarTower ℝ ℂ E`), and let `L ≤ E` be a maximal totally real subspace
(`TauCeti.IsMaximalTotallyReal`). Every ordered real basis `b = (b₀, …, b_{n - 1})` of `L` is a
complex basis `hL.complexBasis b` of `E`, and hence induces two natural ordered real bases of
`E = L ⊕ i L`:

1. the **split** (concatenated) real basis
   `IsMaximalTotallyReal.splitRealBasis hL b = (b₀, …, b_{n - 1}, I • b₀, …, I • b_{n - 1})`,
   indexed via `Equiv.splitRealIndexEquiv n`;
2. the **interleaved** real basis
   `IsMaximalTotallyReal.interleavedRealBasis hL b = (b₀, I • b₀, …, b_{n - 1}, I • b_{n - 1})`,
   indexed via `TauCeti.complexRealIndexEquiv n`, which defines the canonical complex orientation
   `TauCeti.complexOrientation E`.

These two real bases differ by the universal shuffle permutation `Equiv.Perm.doubledShufflePerm n`
on `Fin (2 * n)` sending `k ↦ 2 * k` and `n + k ↦ 2 * k + 1` (`0 ≤ k < n`). Its inversion count
is exactly `n * (n - 1) / 2`, so its sign is `(-1) ^ (n * (n - 1) / 2)`. Consequently,
`(IsMaximalTotallyReal.interleavedRealBasis hL b).det (IsMaximalTotallyReal.splitRealBasis hL b)`
equals `(-1) ^ (n * (n - 1) / 2)`, and when `E` is finite-dimensional of complex dimension
`n = Module.finrank ℂ E`, the split real basis carries the orientation
`(-1) ^ (n * (n - 1) / 2) • TauCeti.complexOrientation E`. In particular, the split orientation
agrees with `TauCeti.complexOrientation E` if and only if `n % 4 = 0 ∨ n % 4 = 1`.

## Main declarations

- `Equiv.splitRealIndexEquiv`: index equivalence `Fin n × Fin 2 ≃ Fin (2 * n)` sending `(i, 0) ↦ i`
  and `(i, 1) ↦ n + i`.
- `Equiv.Perm.doubledShufflePerm`: universal shuffle permutation on `Fin (2 * n)` sending
  `i ↦ 2 * i` and `n + i ↦ 2 * i + 1`.
- `Equiv.Perm.card_inversions_doubledShufflePerm`, `Equiv.Perm.sign_doubledShufflePerm`: exact
  inversion count `n * (n - 1) / 2` and permutation sign `(-1) ^ (n * (n - 1) / 2)` of
  `Equiv.Perm.doubledShufflePerm n`.
- `IsMaximalTotallyReal.splitRealBasis`, `IsMaximalTotallyReal.interleavedRealBasis`: the split
  and interleaved real bases of `E` induced by a real basis `b` of a maximal totally real subspace
  `L`.
- `IsMaximalTotallyReal.splitRealBasis_eq_interleavedRealBasis_reindex`,
  `IsMaximalTotallyReal.splitRealBasis_apply_eq_interleavedRealBasis`: comparison between the split
  and interleaved real bases via `Equiv.Perm.doubledShufflePerm n`.
- `IsMaximalTotallyReal.det_interleavedRealBasis_splitRealBasis`,
  `IsMaximalTotallyReal.det_splitRealBasis_interleavedRealBasis`: change-of-basis real determinant
  `(-1) ^ (n * (n - 1) / 2)`.
- `IsMaximalTotallyReal.orientation_interleavedRealBasis`,
  `IsMaximalTotallyReal.orientation_splitRealBasis`,
  `IsMaximalTotallyReal.orientation_splitRealBasis_eq_complexOrientation_iff`,
  `IsMaximalTotallyReal.orientation_splitRealBasis_eq_neg_complexOrientation_iff`,
  `IsMaximalTotallyReal.orientation_splitRealBasis_of_finrank_eq_zero`: exact orientation formulas
  and modulo-4 parity characterization.
-/

public section

/-! ### 1. Split Index Equivalence and the Universal Shuffle Permutation -/

namespace Equiv

/-- The split index equivalence `Fin n × Fin 2 ≃ Fin (2 * n)` sending `(i, 0)` to `i` and
`(i, 1)` to `n + i`. It orders the real basis `b.complexToReal` as
`(b₀, …, b_{n - 1}, I • b₀, …, I • b_{n - 1})`. -/
def splitRealIndexEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  (prodComm (Fin n) (Fin 2)).trans finProdFinEquiv

/-- Definitional unfolding of `Equiv.splitRealIndexEquiv`. -/
theorem splitRealIndexEquiv_def (n : ℕ) :
    splitRealIndexEquiv n = (prodComm (Fin n) (Fin 2)).trans finProdFinEquiv := by
  rfl

/-- The position of `(i, k)` under `Equiv.splitRealIndexEquiv` is `n * k + i`. -/
@[simp]
theorem splitRealIndexEquiv_apply_val (n : ℕ) (i : Fin n) (k : Fin 2) :
    (splitRealIndexEquiv n (i, k) : ℕ) = n * k + i := by
  simp [splitRealIndexEquiv, Nat.add_comm]

/-- On the first block (`k = 0`), `Equiv.splitRealIndexEquiv n` embeds `i : Fin n` as `i`. -/
@[simp]
theorem splitRealIndexEquiv_apply_zero (n : ℕ) (i : Fin n) :
    splitRealIndexEquiv n (i, 0) = Fin.cast (two_mul n).symm (Fin.castAdd n i) :=
  Fin.ext (by simp)

/-- On the second block (`k = 1`), `Equiv.splitRealIndexEquiv n` embeds `i : Fin n` as `i + n`. -/
@[simp]
theorem splitRealIndexEquiv_apply_one (n : ℕ) (i : Fin n) :
    splitRealIndexEquiv n (i, 1) = Fin.cast (two_mul n).symm (i.addNat n) :=
  Fin.ext (by simp [Nat.add_comm])

/-- Casting along an equality of real dimensions commutes with `Equiv.splitRealIndexEquiv`. -/
@[simp]
theorem cast_splitRealIndexEquiv {m n : ℕ} (h : 2 * m = 2 * n) (i : Fin m) (k : Fin 2) :
    Fin.cast h (splitRealIndexEquiv m (i, k)) =
      splitRealIndexEquiv n (Fin.cast (by omega) i, k) :=
  Fin.ext (by simp; omega)

/-- The inverse of `Equiv.splitRealIndexEquiv n` on the first block `0 ≤ r < n`. -/
theorem splitRealIndexEquiv_symm_apply_of_lt {n : ℕ} {r : Fin (2 * n)} (hr : (r : ℕ) < n) :
    (splitRealIndexEquiv n).symm r = (⟨r, hr⟩, 0) := by
  rw [symm_apply_eq]
  exact Fin.ext (by simp)

/-- The inverse of `Equiv.splitRealIndexEquiv n` on the second block `n ≤ r < 2 * n`. -/
theorem splitRealIndexEquiv_symm_apply_of_ge {n : ℕ} {r : Fin (2 * n)} (hr : n ≤ (r : ℕ)) :
    (splitRealIndexEquiv n).symm r = (⟨r - n, by omega⟩, 1) := by
  rw [symm_apply_eq]
  exact Fin.ext (by simp; omega)

namespace Perm

/-- The universal shuffle permutation on `Fin (2 * n)` comparing the split ordering
`(b₀, …, b_{n - 1}, I • b₀, …, I • b_{n - 1})` with the interleaved ordering
`(b₀, I • b₀, …, b_{n - 1}, I • b_{n - 1})`. It sends `k ↦ 2 * k` and `n + k ↦ 2 * k + 1` for
`0 ≤ k < n`. -/
def doubledShufflePerm (n : ℕ) : Perm (Fin (2 * n)) :=
  (splitRealIndexEquiv n).symm.trans (TauCeti.complexRealIndexEquiv n)

/-- Definitional unfolding of `Equiv.Perm.doubledShufflePerm`. -/
theorem doubledShufflePerm_def (n : ℕ) :
    doubledShufflePerm n =
      (splitRealIndexEquiv n).symm.trans (TauCeti.complexRealIndexEquiv n) := by
  rfl

/-- Applying `Equiv.Perm.doubledShufflePerm n` turns a split index into the matching interleaved
index. -/
@[simp]
theorem doubledShufflePerm_splitRealIndexEquiv (n : ℕ) (i : Fin n) (k : Fin 2) :
    doubledShufflePerm n (splitRealIndexEquiv n (i, k)) =
      TauCeti.complexRealIndexEquiv n (i, k) := by
  simp [doubledShufflePerm]

/-- Applying `(Equiv.Perm.doubledShufflePerm n).symm` turns an interleaved index into the matching
split index. -/
@[simp]
theorem doubledShufflePerm_symm_complexRealIndexEquiv (n : ℕ) (i : Fin n) (k : Fin 2) :
    (doubledShufflePerm n).symm (TauCeti.complexRealIndexEquiv n (i, k)) =
      splitRealIndexEquiv n (i, k) := by
  simp [doubledShufflePerm]

/-- On the first block `0 ≤ r < n`, `Equiv.Perm.doubledShufflePerm n` sends `r` to `2 * r`. -/
theorem doubledShufflePerm_apply_val_of_lt {n : ℕ} {r : Fin (2 * n)} (hr : (r : ℕ) < n) :
    (doubledShufflePerm n r : ℕ) = 2 * r := by
  have h : r = splitRealIndexEquiv n (⟨r, hr⟩, 0) := Fin.ext (by simp)
  rw [h, doubledShufflePerm_splitRealIndexEquiv, TauCeti.complexRealIndexEquiv_apply_val]
  simp

/-- On the second block `n ≤ r < 2 * n`, `Equiv.Perm.doubledShufflePerm n` sends `r` to
`2 * (r - n) + 1`. -/
theorem doubledShufflePerm_apply_val_of_ge {n : ℕ} {r : Fin (2 * n)} (hr : n ≤ (r : ℕ)) :
    (doubledShufflePerm n r : ℕ) = 2 * (r - n) + 1 := by
  have h : r = splitRealIndexEquiv n (⟨r - n, by omega⟩, 1) := Fin.ext (by simp; omega)
  rw [h, doubledShufflePerm_splitRealIndexEquiv, TauCeti.complexRealIndexEquiv_apply_val]
  simp

/-- The inversion count of `Equiv.Perm.doubledShufflePerm n` is `n * (n - 1) / 2`. Within each
block the permutation is strictly increasing, and between the two blocks a pair `(i, n + j)` is
inverted exactly when `2 * i > 2 * j + 1`, i.e., `0 ≤ j < i < n`. -/
theorem card_inversions_doubledShufflePerm (n : ℕ) :
    (Finset.univ.inversions (doubledShufflePerm n)).card = n * (n - 1) / 2 := by
  classical
  rw [Finset.inversions_univ]
  let e : (Fin n × Fin 2) × (Fin n × Fin 2) ≃ Fin (2 * n) × Fin (2 * n) :=
    prodCongr (splitRealIndexEquiv n) (splitRealIndexEquiv n)
  let f : Fin n × Fin n ↪ (Fin n × Fin 2) × (Fin n × Fin 2) :=
    ⟨fun p ↦ ((p.2, 0), (p.1, 1)), fun p q h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 h.1.1⟩
  have hmap :
      (Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) ↦
        p.1 < p.2 ∧ doubledShufflePerm n p.2 < doubledShufflePerm n p.1) =
        (Finset.univ.filter fun p : (Fin n × Fin 2) × (Fin n × Fin 2) ↦
          (e p).1 < (e p).2 ∧
            doubledShufflePerm n (e p).2 < doubledShufflePerm n (e p).1).map e.toEmbedding := by
    ext p
    simp [e]
  have hfilter :
      (Finset.univ.filter fun p : (Fin n × Fin 2) × (Fin n × Fin 2) ↦
        (e p).1 < (e p).2 ∧
          doubledShufflePerm n (e p).2 < doubledShufflePerm n (e p).1) =
        (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2).map f := by
    ext ⟨⟨i, a⟩, ⟨j, b⟩⟩
    have hi : (i : ℕ) < n := i.isLt
    have hj : (j : ℕ) < n := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e, prodCongr_apply,
      Prod.map_apply, doubledShufflePerm_splitRealIndexEquiv, Fin.lt_def,
      splitRealIndexEquiv_apply_val, TauCeti.complexRealIndexEquiv_apply_val]
    constructor
    · rintro ⟨h1, h2⟩
      have ha : a = 0 := by fin_cases a <;> fin_cases b <;> simp_all <;> omega
      subst ha
      have hb : b = 1 := by
        fin_cases b
        · simp only [Fin.val_zero, mul_zero, zero_add, add_zero] at h1 h2
          omega
        · rfl
      subst hb
      refine ⟨(j, i), ?_, rfl⟩
      simp only [Fin.val_zero, Fin.val_one, add_zero] at h2
      dsimp only
      omega
    · rintro ⟨⟨q₁, q₂⟩, hq, hfeq⟩
      have hfeq' : ((q₂, (0 : Fin 2)), (q₁, (1 : Fin 2))) = ((i, a), (j, b)) := hfeq
      rcases Prod.mk.inj hfeq' with ⟨hL, hR⟩
      rcases Prod.mk.inj hL with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hR with ⟨rfl, rfl⟩
      simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one, zero_add, add_zero]
      dsimp only at hq
      omega
  rw [hmap, Finset.card_map, hfilter, Finset.card_map, Fintype.card_product_filter_lt,
    Fintype.card_fin, Nat.choose_two_right]

/-- The universal shuffle permutation on `Fin (2 * n)` has sign `(-1) ^ (n * (n - 1) / 2)`. -/
@[simp]
theorem sign_doubledShufflePerm (n : ℕ) :
    sign (doubledShufflePerm n) = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, card_inversions_doubledShufflePerm]

end Perm

end Equiv

private lemma even_mul_pred_div_two_iff (n : ℕ) :
    Even (n * (n - 1) / 2) ↔ n % 4 = 0 ∨ n % 4 = 1 := by
  have hmod : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  set q := n / 4
  have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases hrem : n % 4
  · rw [hmod]
    refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
    cases q with
    | zero => exact ⟨0, by norm_num⟩
    | succ q =>
      have hsub : 4 * (q + 1) + 0 - 1 = 4 * q + 3 := by omega
      have hval : (4 * (q + 1) + 0) * (4 * (q + 1) + 0 - 1) / 2 =
          2 * ((q + 1) * (4 * q + 3)) := by
        rw [hsub]
        have hmul : (4 * (q + 1) + 0) * (4 * q + 3) = 2 * (2 * ((q + 1) * (4 * q + 3))) := by ring
        rw [hmul, Nat.mul_div_right _ (by decide)]
      rw [hval]
      exact even_two_mul _
  · rw [hmod]
    refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ?_⟩
    have hsub : 4 * q + 1 - 1 = 4 * q := by omega
    have hval : (4 * q + 1) * (4 * q + 1 - 1) / 2 = 2 * (q * (4 * q + 1)) := by
      rw [hsub]
      have hmul : (4 * q + 1) * (4 * q) = 2 * (2 * (q * (4 * q + 1))) := by ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    rw [hval]
    exact even_two_mul _
  · rw [hmod]
    have hsub : 4 * q + 2 - 1 = 4 * q + 1 := by omega
    have hval : (4 * q + 2) * (4 * q + 2 - 1) / 2 = 2 * (4 * q * q + 3 * q) + 1 := by
      rw [hsub]
      have hmul : (4 * q + 2) * (4 * q + 1) = 2 * (2 * (4 * q * q + 3 * q) + 1) := by ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    rw [hval]
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, iff_false]
    rintro ⟨k, hk⟩
    omega
  · rw [hmod]
    have hsub : 4 * q + 3 - 1 = 4 * q + 2 := by omega
    have hval : (4 * q + 3) * (4 * q + 3 - 1) / 2 = 2 * (4 * q * q + 5 * q + 1) + 1 := by
      rw [hsub]
      have hmul : (4 * q + 3) * (4 * q + 2) = 2 * (2 * (4 * q * q + 5 * q + 1) + 1) := by ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    rw [hval]
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, iff_false]
    rintro ⟨k, hk⟩
    omega

private lemma units_map_intCast_smul_eq {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ℤˣ) (o : Orientation ℝ E ι) :
    (Units.map (Int.castRingHom ℝ).toMonoidHom u) • o = u • o := by
  induction o using Module.Ray.ind with | h v hv =>
    simp only [smul_rayOfNeZero, Units.smul_def, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, eq_intCast, Int.cast_smul_eq_zsmul]

/-! ### 2. Split and Interleaved Real Bases of a Maximal Totally Real Subspace -/

namespace IsMaximalTotallyReal

section Bases

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  {L : Submodule ℝ E}
  (hL : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)

/-- The split (concatenated) real basis `(b₀, …, b_{n - 1}, I • b₀, …, I • b_{n - 1})` of `E`
induced by an ordered real basis `b` of a maximal totally real subspace `L ≤ E`. -/
noncomputable def splitRealBasis {n : ℕ} (b : Module.Basis (Fin n) ℝ L) :
    Module.Basis (Fin (2 * n)) ℝ E :=
  (hL.complexBasis b).complexToReal.reindex (Equiv.splitRealIndexEquiv n)

/-- Definitional unfolding of `IsMaximalTotallyReal.splitRealBasis`. -/
theorem splitRealBasis_def {n : ℕ} (b : Module.Basis (Fin n) ℝ L) :
    splitRealBasis hL b =
      (hL.complexBasis b).complexToReal.reindex (Equiv.splitRealIndexEquiv n) := by
  rfl

/-- Evaluation of `splitRealBasis hL b` at a split index `(i, k)`. -/
@[simp]
theorem splitRealBasis_apply_splitRealIndexEquiv {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    (i : Fin n) (k : Fin 2) :
    splitRealBasis hL b (Equiv.splitRealIndexEquiv n (i, k)) = Complex.basisOneI k • (b i : E) := by
  simp [splitRealBasis]

/-- On the first block `0 ≤ i < n`, `splitRealBasis hL b` equals `b i`. -/
@[simp]
theorem splitRealBasis_apply_castAdd {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (i : Fin n) :
    splitRealBasis hL b (Fin.cast (two_mul n).symm (Fin.castAdd n i)) = (b i : E) := by
  rw [← Equiv.splitRealIndexEquiv_apply_zero, splitRealBasis_apply_splitRealIndexEquiv]
  simp

/-- On the second block `n ≤ n + i < 2 * n`, `splitRealBasis hL b` equals `I • b i`. -/
@[simp]
theorem splitRealBasis_apply_addNat {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (i : Fin n) :
    splitRealBasis hL b (Fin.cast (two_mul n).symm (i.addNat n)) = Complex.I • (b i : E) := by
  rw [← Equiv.splitRealIndexEquiv_apply_one, splitRealBasis_apply_splitRealIndexEquiv]
  simp

/-- Real coordinates of a vector in `splitRealBasis hL b` at a split index `(i, k)`. -/
@[simp]
theorem splitRealBasis_repr_apply_splitRealIndexEquiv {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    (x : E) (i : Fin n) (k : Fin 2) :
    (splitRealBasis hL b).repr x (Equiv.splitRealIndexEquiv n (i, k)) =
      Complex.basisOneI.repr ((hL.complexBasis b).repr x i) k := by
  simp [splitRealBasis]

/-- Pointwise formula for `splitRealBasis hL b` at an index `r < n`. -/
theorem splitRealBasis_apply_of_lt {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    {r : Fin (2 * n)} (hr : (r : ℕ) < n) :
    splitRealBasis hL b r = (b ⟨r, hr⟩ : E) := by
  have h : r = Equiv.splitRealIndexEquiv n (⟨r, hr⟩, 0) := Fin.ext (by simp)
  conv_lhs => rw [h]
  rw [splitRealBasis_apply_splitRealIndexEquiv]
  simp

/-- Pointwise formula for `splitRealBasis hL b` at an index `n ≤ r < 2 * n`. -/
theorem splitRealBasis_apply_of_ge {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    {r : Fin (2 * n)} (hr : n ≤ (r : ℕ)) :
    splitRealBasis hL b r = Complex.I • (b ⟨r - n, by omega⟩ : E) := by
  have h : r = Equiv.splitRealIndexEquiv n (⟨r - n, by omega⟩, 1) := Fin.ext (by simp; omega)
  conv_lhs => rw [h]
  rw [splitRealBasis_apply_splitRealIndexEquiv]
  simp

/-- The interleaved real basis `(b₀, I • b₀, …, b_{n - 1}, I • b_{n - 1})` of `E` induced by an
ordered real basis `b` of a maximal totally real subspace `L ≤ E`. -/
noncomputable def interleavedRealBasis {n : ℕ} (b : Module.Basis (Fin n) ℝ L) :
    Module.Basis (Fin (2 * n)) ℝ E :=
  (hL.complexBasis b).complexToReal.reindex (TauCeti.complexRealIndexEquiv n)

/-- Definitional unfolding of `IsMaximalTotallyReal.interleavedRealBasis`. -/
theorem interleavedRealBasis_def {n : ℕ} (b : Module.Basis (Fin n) ℝ L) :
    interleavedRealBasis hL b =
      (hL.complexBasis b).complexToReal.reindex (TauCeti.complexRealIndexEquiv n) := by
  rfl

/-- Evaluation of `interleavedRealBasis hL b` at an interleaved index `(i, k)`. -/
@[simp]
theorem interleavedRealBasis_apply_complexRealIndexEquiv {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    (i : Fin n) (k : Fin 2) :
    interleavedRealBasis hL b (TauCeti.complexRealIndexEquiv n (i, k)) =
      Complex.basisOneI k • (b i : E) := by
  simp [interleavedRealBasis]

/-- Real coordinates of a vector in `interleavedRealBasis hL b` at an interleaved index
`(i, k)`. -/
@[simp]
theorem interleavedRealBasis_repr_apply_complexRealIndexEquiv {n : ℕ}
    (b : Module.Basis (Fin n) ℝ L) (x : E) (i : Fin n) (k : Fin 2) :
    (interleavedRealBasis hL b).repr x (TauCeti.complexRealIndexEquiv n (i, k)) =
      Complex.basisOneI.repr ((hL.complexBasis b).repr x i) k := by
  simp [interleavedRealBasis]

/-- At even position `2 * i`, `interleavedRealBasis hL b` equals `b i`. -/
theorem interleavedRealBasis_apply_two_mul {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (i : Fin n) :
    interleavedRealBasis hL b ⟨2 * i, by omega⟩ = (b i : E) := by
  have h : (⟨2 * i, by omega⟩ : Fin (2 * n)) = TauCeti.complexRealIndexEquiv n (i, 0) :=
    Fin.ext (by simp)
  rw [h, interleavedRealBasis_apply_complexRealIndexEquiv]
  simp

/-- At odd position `2 * i + 1`, `interleavedRealBasis hL b` equals `I • b i`. -/
theorem interleavedRealBasis_apply_two_mul_add_one {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    (i : Fin n) :
    interleavedRealBasis hL b ⟨2 * i + 1, by omega⟩ = Complex.I • (b i : E) := by
  have h : (⟨2 * i + 1, by omega⟩ : Fin (2 * n)) = TauCeti.complexRealIndexEquiv n (i, 1) :=
    Fin.ext (by simp)
  rw [h, interleavedRealBasis_apply_complexRealIndexEquiv]
  simp

/-- The split real basis is obtained by reindexing the interleaved real basis along the inverse of
`Equiv.Perm.doubledShufflePerm n`. -/
theorem splitRealBasis_eq_interleavedRealBasis_reindex {n : ℕ} (b : Module.Basis (Fin n) ℝ L) :
    splitRealBasis hL b =
      (interleavedRealBasis hL b).reindex (Equiv.Perm.doubledShufflePerm n).symm := by
  refine Module.Basis.eq_of_apply_eq fun r ↦ ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := (Equiv.splitRealIndexEquiv n).surjective r
  simp [Module.Basis.reindex_apply]

/-- Pointwise comparison: the `r`-th vector of `splitRealBasis hL b` is the
`(Equiv.Perm.doubledShufflePerm n r)`-th vector of `interleavedRealBasis hL b`. -/
theorem splitRealBasis_apply_eq_interleavedRealBasis {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    (r : Fin (2 * n)) :
    splitRealBasis hL b r = interleavedRealBasis hL b (Equiv.Perm.doubledShufflePerm n r) := by
  rw [splitRealBasis_eq_interleavedRealBasis_reindex hL b, Module.Basis.reindex_apply,
    Equiv.symm_symm]

/-- The real change-of-basis determinant from the interleaved real basis to the split real basis is
`(-1) ^ (n * (n - 1) / 2)`. -/
theorem det_interleavedRealBasis_splitRealBasis {n : ℕ} (b : Module.Basis (Fin n) ℝ L) :
    (interleavedRealBasis hL b).det (splitRealBasis hL b) = (-1 : ℝ) ^ (n * (n - 1) / 2) := by
  have hcomp : ⇑(splitRealBasis hL b) =
      ⇑(interleavedRealBasis hL b) ∘ (Equiv.Perm.doubledShufflePerm n) := by
    funext r
    exact splitRealBasis_apply_eq_interleavedRealBasis hL b r
  rw [hcomp, AlternatingMap.map_perm, Module.Basis.det_self, Equiv.Perm.sign_doubledShufflePerm]
  simp [Units.smul_def]

/-- The real change-of-basis determinant from the split real basis to the interleaved real basis is
also `(-1) ^ (n * (n - 1) / 2)`. -/
theorem det_splitRealBasis_interleavedRealBasis {n : ℕ} (b : Module.Basis (Fin n) ℝ L) :
    (splitRealBasis hL b).det (interleavedRealBasis hL b) = (-1 : ℝ) ^ (n * (n - 1) / 2) := by
  have hmul := Module.Basis.det_mul_det (interleavedRealBasis hL b) (splitRealBasis hL b)
    (interleavedRealBasis hL b)
  rw [det_interleavedRealBasis_splitRealBasis hL b, Module.Basis.det_self] at hmul
  have hsq : (-1 : ℝ) ^ (n * (n - 1) / 2) * (-1 : ℝ) ^ (n * (n - 1) / 2) = 1 := by
    rw [← mul_pow]
    norm_num
  have hne : (-1 : ℝ) ^ (n * (n - 1) / 2) ≠ 0 := by positivity
  exact mul_left_cancel₀ hne (hmul.trans hsq.symm)

/-! ### 3. Doubled Real Orientation and the Modulo-4 Parity Criterion -/

/-- The orientation of the split real basis is `(-1) ^ (n * (n - 1) / 2)` times the orientation of
the interleaved real basis. -/
theorem orientation_splitRealBasis_eq_smul_interleavedRealBasis {n : ℕ}
    (b : Module.Basis (Fin n) ℝ L) :
    (splitRealBasis hL b).orientation =
      ((-1 : ℤˣ) ^ (n * (n - 1) / 2)) • (interleavedRealBasis hL b).orientation := by
  rw [splitRealBasis_eq_interleavedRealBasis_reindex hL b, Module.Basis.orientation_reindex,
    Orientation.reindex_perm, Equiv.Perm.sign_symm, Equiv.Perm.sign_doubledShufflePerm,
    units_map_intCast_smul_eq]

variable [FiniteDimensional ℂ E]

/-- The interleaved real basis induced by any ordered real basis of a maximal totally real subspace
defines the canonical complex orientation `TauCeti.complexOrientation E`. -/
theorem orientation_interleavedRealBasis
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℝ L) :
    (interleavedRealBasis hL b).orientation = TauCeti.complexOrientation E := by
  rw [interleavedRealBasis, Module.Basis.orientation_reindex,
    ← (hL.complexBasis b).complexOrientation_eq]

/-- **Doubled real orientation formula.** The split real basis
`(b₀, …, b_{n - 1}, I • b₀, …, I • b_{n - 1})` induced by any ordered real basis `b` of a maximal
totally real subspace `L ≤ E` carries the orientation
`(-1) ^ (n * (n - 1) / 2) • TauCeti.complexOrientation E`, where `n = Module.finrank ℂ E`. -/
theorem orientation_splitRealBasis
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℝ L) :
    (splitRealBasis hL b).orientation =
      ((-1 : ℤˣ) ^ (Module.finrank ℂ E * (Module.finrank ℂ E - 1) / 2)) •
        TauCeti.complexOrientation E := by
  rw [orientation_splitRealBasis_eq_smul_interleavedRealBasis hL b,
    orientation_interleavedRealBasis hL b]

/-- The split real orientation agrees with the canonical complex orientation if and only if
`Module.finrank ℂ E % 4 = 0` or `Module.finrank ℂ E % 4 = 1` (covering `Module.finrank ℂ E = 0` as
well, since `0 % 4 = 0` and both orientations coincide). -/
theorem orientation_splitRealBasis_eq_complexOrientation_iff
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℝ L) :
    (splitRealBasis hL b).orientation = TauCeti.complexOrientation E ↔
      Module.finrank ℂ E % 4 = 0 ∨ Module.finrank ℂ E % 4 = 1 := by
  rw [← orientation_interleavedRealBasis hL b, eq_comm,
    Module.Basis.orientation_eq_iff_det_pos, det_interleavedRealBasis_splitRealBasis hL b,
    ← even_mul_pred_div_two_iff]
  rcases Nat.even_or_odd (Module.finrank ℂ E * (Module.finrank ℂ E - 1) / 2) with he | ho
  · simp [he, he.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr ho, ho.neg_one_pow]

/-- The split real orientation is opposite to the canonical complex orientation if and only if
`Module.finrank ℂ E % 4 = 2` or `Module.finrank ℂ E % 4 = 3`. -/
theorem orientation_splitRealBasis_eq_neg_complexOrientation_iff
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℝ L) :
    (splitRealBasis hL b).orientation = -TauCeti.complexOrientation E ↔
      Module.finrank ℂ E % 4 = 2 ∨ Module.finrank ℂ E % 4 = 3 := by
  rw [← orientation_interleavedRealBasis hL b,
    ← (interleavedRealBasis hL b).orientation_ne_iff_eq_neg,
    orientation_interleavedRealBasis hL b, ne_eq,
    orientation_splitRealBasis_eq_complexOrientation_iff hL b]
  omega

/-- In complex dimension zero, both the split orientation and the canonical complex orientation
coincide with sign `(-1) ^ 0 = 1`. -/
theorem orientation_splitRealBasis_of_finrank_eq_zero
    (h0 : Module.finrank ℂ E = 0)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℝ L) :
    (splitRealBasis hL b).orientation = TauCeti.complexOrientation E :=
  (orientation_splitRealBasis_eq_complexOrientation_iff hL b).mpr (Or.inl (by simp [h0]))

end Bases

end IsMaximalTotallyReal
