module

public import PaperLib.Analysis.BooleanFunction.Junta

/-!
# Prefix-Bucket Walsh–Fourier Weight Decompositions on the Boolean Hypercube

Prefix/suffix concatenation and projection equivalences on `Fin n → Bool` and `Finset (Fin n)`,
Walsh character factorization across prefix-suffix splits, prefix-bucket Fourier weights
$W_k(f, U) = \sum_{S : S_{\le k} = U} \widehat{f}(S)^2$, binary bucket splitting, Parseval
heavy-bucket counting bounds, and the two-copy expectation identity underlying the Goldreich–Levin
algorithm.

## Main declarations

- `BooleanFunction.prefixJoin`, `BooleanFunction.prefixSplitEquiv`,
  `BooleanFunction.cubeExpect_prefixSplitEquiv`: prefix/suffix concatenation and hypercube
  expectation factorization on $\mathrm{Fin}\,n \to \mathrm{Bool}$.
- `BooleanFunction.prefixProj`, `BooleanFunction.suffixProj`, `BooleanFunction.extendPrefix0`,
  `BooleanFunction.extendPrefix1`, `BooleanFunction.extendPrefix0_injective`,
  `BooleanFunction.extendPrefix1_injective`, `BooleanFunction.extendPrefix0_ne_extendPrefix1`,
  `BooleanFunction.prefixProj_succ_eq_ite`, `BooleanFunction.walshChar_prefixJoin`: prefix/suffix
  subset projections, one-bit prefix extensions, and Walsh character factorization.
- `BooleanFunction.prefixBucketWeight`, `BooleanFunction.prefixBucketWeight_nonneg`,
  `BooleanFunction.prefixBucketWeight_zero`, `BooleanFunction.prefixBucketWeight_self`,
  `BooleanFunction.prefixBucketWeight_split`,
  `BooleanFunction.fourierCoeff_sq_le_prefixBucketWeight`,
  `BooleanFunction.sum_prefixBucketWeight`,
  `BooleanFunction.card_filter_prefixBucketWeight_ge_le`,
  `BooleanFunction.prefixBucketWeight_eq_cubeExpect_twoCopy`: prefix-bucket Fourier weights,
  binary splitting, Parseval counting bounds, and the two-copy product expectation identity.
-/

public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators

/-! ### Prefix-Bucket Decomposition and Two-Copy Expectation Identity -/

section PrefixBucket

/-- Concatenate a $k$-bit prefix $\omega \in \mathrm{Fin}\,k \to \mathrm{Bool}$ and an
$(n - k)$-bit suffix $z \in \mathrm{Fin}\,(n - k) \to \mathrm{Bool}$ into an $n$-bit vector
$\omega \Vert z \in \mathrm{Fin}\,n \to \mathrm{Bool}$ for $k \le n$. -/
def prefixJoin (n k : ℕ) (_hk : k ≤ n) (ω : Fin k → Bool) (z : Fin (n - k) → Bool) :
    Fin n → Bool := fun i : Fin n ↦
  if h : (i : ℕ) < k then ω ⟨i, h⟩
  else z ⟨(i : ℕ) - k, Nat.sub_lt_sub_right (not_lt.mp h) i.isLt⟩

lemma prefixJoin_def (n k : ℕ) (hk : k ≤ n) (ω : Fin k → Bool) (z : Fin (n - k) → Bool) :
    prefixJoin n k hk ω z = fun i : Fin n ↦ if h : (i : ℕ) < k then ω ⟨i, h⟩
      else z ⟨(i : ℕ) - k, Nat.sub_lt_sub_right (not_lt.mp h) i.isLt⟩ := by rfl

@[simp, grind =]
lemma prefixJoin_of_lt (n k : ℕ) (hk : k ≤ n) (ω : Fin k → Bool) (z : Fin (n - k) → Bool)
    (i : Fin n) (hi : (i : ℕ) < k) : prefixJoin n k hk ω z i = ω ⟨i, hi⟩ := by
  rw [prefixJoin_def]; exact dite_eq_left hi

@[simp, grind =]
lemma prefixJoin_of_ge (n k : ℕ) (hk : k ≤ n) (ω : Fin k → Bool) (z : Fin (n - k) → Bool)
    (i : Fin n) (hi : k ≤ (i : ℕ)) :
    prefixJoin n k hk ω z i = z ⟨(i : ℕ) - k, Nat.sub_lt_sub_right hi i.isLt⟩ := by
  rw [prefixJoin_def]; exact dite_eq_right (not_lt.mpr hi)

@[grind =]
lemma prefixJoin_castLE (n k : ℕ) (hk : k ≤ n) (ω : Fin k → Bool) (z : Fin (n - k) → Bool)
    (j : Fin k) : prefixJoin n k hk ω z (Fin.castLE hk j) = ω j :=
  prefixJoin_of_lt n k hk ω z (Fin.castLE hk j) j.isLt

@[grind =]
lemma prefixJoin_add (n k : ℕ) (hk : k ≤ n) (ω : Fin k → Bool) (z : Fin (n - k) → Bool)
    (j : Fin (n - k)) : prefixJoin n k hk ω z ⟨k + j, Nat.add_lt_of_lt_sub' j.isLt⟩ = z j := by
  rw [prefixJoin_of_ge n k hk ω z _ (Nat.le_add_right k j)]
  exact congrArg z (Fin.ext (Nat.add_sub_cancel_left k j))

/-- Equivalence splitting $\mathrm{Fin}\,n \to \mathrm{Bool}$ into a $k$-bit prefix and an
$(n - k)$-bit suffix for $k \le n$. -/
def prefixSplitEquiv (n k : ℕ) (hk : k ≤ n) :
    ((Fin k → Bool) × (Fin (n - k) → Bool)) ≃ (Fin n → Bool) where
  toFun p := prefixJoin n k hk p.1 p.2
  invFun x := (fun j : Fin k ↦ x (Fin.castLE hk j),
    fun j : Fin (n - k) ↦ x ⟨k + j, Nat.add_lt_of_lt_sub' j.isLt⟩)
  left_inv p := by ext j <;> simp
  right_inv x := by
    ext i; by_cases hi : (i : ℕ) < k
    · simp [hi]
    · have hik : k ≤ (i : ℕ) := not_lt.mp hi
      change prefixJoin n k hk (fun j : Fin k ↦ x (Fin.castLE hk j))
        (fun j : Fin (n - k) ↦ x ⟨k + j, Nat.add_lt_of_lt_sub' j.isLt⟩) i = x i
      rw [prefixJoin_of_ge n k hk _ _ i hik]; exact congrArg x (Fin.ext (Nat.add_sub_cancel' hik))

@[simp, grind =]
lemma prefixSplitEquiv_apply (n k : ℕ) (hk : k ≤ n) (p : (Fin k → Bool) × (Fin (n - k) → Bool)) :
    prefixSplitEquiv n k hk p = prefixJoin n k hk p.1 p.2 := by rfl

@[simp, grind =]
lemma prefixSplitEquiv_symm_apply (n k : ℕ) (hk : k ≤ n) (x : Fin n → Bool) :
    (prefixSplitEquiv n k hk).symm x = (fun j : Fin k ↦ x (Fin.castLE hk j),
      fun j : Fin (n - k) ↦ x ⟨k + j, Nat.add_lt_of_lt_sub' j.isLt⟩) := by rfl

private lemma sum_fintype_eq {α M : Type*} {inst₁ inst₂ : Fintype α} [AddCommMonoid M]
    (f : α → M) : (@Finset.univ α inst₁).sum f = (@Finset.univ α inst₂).sum f := by
  cases Subsingleton.elim inst₁ inst₂; rfl

private lemma cubeExpect_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) :
    cubeExpect g = (∑ x : ι → Bool, g x) / (2 : ℝ) ^ Fintype.card ι := by
  rw [cubeExpect_def]
  congr 1
  exact sum_fintype_eq g

/-- Splitting uniform hypercube expectation across prefix $\mathrm{Fin}\,k$ and suffix
$\mathrm{Fin}\,(n - k)$. -/
theorem cubeExpect_prefixSplitEquiv (n k : ℕ) (hk : k ≤ n) (g : (Fin n → Bool) → ℝ) :
    cubeExpect g =
      cubeExpect (fun ω : Fin k → Bool ↦
        cubeExpect (fun z : Fin (n - k) → Bool ↦ g (prefixJoin n k hk ω z))) := by
  simp_rw [cubeExpect_eq_sum, Fintype.card_fin]
  have hsum : (∑ x : Fin n → Bool, g x) =
      ∑ ω : Fin k → Bool, ∑ z : Fin (n - k) → Bool, g (prefixJoin n k hk ω z) := by
    rw [← Fintype.sum_prod_type
      (fun p : (Fin k → Bool) × (Fin (n - k) → Bool) ↦ g (prefixJoin n k hk p.1 p.2))]
    exact (Fintype.sum_equiv (prefixSplitEquiv n k hk)
      (fun p ↦ g (prefixJoin n k hk p.1 p.2)) g (fun _ ↦ rfl)).symm
  rw [hsum]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, mul_assoc]
  congr 1
  rw [← mul_inv, ← pow_add, Nat.sub_add_cancel hk]

/-- Restrict a subset $S \subseteq \mathrm{Fin}\,n$ to its prefix indices in $\mathrm{Fin}\,k$
for $k \le n$. -/
def prefixProj (n k : ℕ) (hk : k ≤ n) (S : Finset (Fin n)) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k ↦ Fin.castLE hk j ∈ S)

lemma prefixProj_def (n k : ℕ) (hk : k ≤ n) (S : Finset (Fin n)) :
    prefixProj n k hk S = Finset.univ.filter (fun j : Fin k ↦ Fin.castLE hk j ∈ S) := by rfl

@[simp, grind =]
lemma mem_prefixProj (n k : ℕ) (hk : k ≤ n) (S : Finset (Fin n)) (j : Fin k) :
    j ∈ prefixProj n k hk S ↔ Fin.castLE hk j ∈ S := by simp [prefixProj_def]

@[simp, grind =]
lemma prefixProj_self (n : ℕ) (hk : n ≤ n) (S : Finset (Fin n)) :
    prefixProj n n hk S = S := by ext j; simp [Fin.castLE]

@[simp, grind =]
lemma prefixProj_zero (n : ℕ) (hk : 0 ≤ n) (S : Finset (Fin n)) :
    prefixProj n 0 hk S = ∅ := Subsingleton.elim _ _

/-- Restrict a subset $S \subseteq \mathrm{Fin}\,n$ to its shifted suffix indices in
$\mathrm{Fin}\,(n - k)$ for $k \le n$. -/
def suffixProj (n k : ℕ) (_hk : k ≤ n) (S : Finset (Fin n)) : Finset (Fin (n - k)) :=
  Finset.univ.filter (fun j : Fin (n - k) ↦ ⟨k + j, Nat.add_lt_of_lt_sub' j.isLt⟩ ∈ S)

lemma suffixProj_def (n k : ℕ) (hk : k ≤ n) (S : Finset (Fin n)) :
    suffixProj n k hk S =
      Finset.univ.filter (fun j : Fin (n - k) ↦ ⟨k + j, Nat.add_lt_of_lt_sub' j.isLt⟩ ∈ S) := by
  rfl

@[simp, grind =]
lemma mem_suffixProj (n k : ℕ) (hk : k ≤ n) (S : Finset (Fin n)) (j : Fin (n - k)) :
    j ∈ suffixProj n k hk S ↔ ⟨k + j, Nat.add_lt_of_lt_sub' j.isLt⟩ ∈ S := by
  simp [suffixProj_def]

/-- Extend a prefix subset $U \subseteq \mathrm{Fin}\,k$ to $\mathrm{Fin}\,(k + 1)$ by excluding
coordinate $k$. -/
def extendPrefix0 (k : ℕ) (U : Finset (Fin k)) : Finset (Fin (k + 1)) := U.map Fin.castSuccEmb

lemma extendPrefix0_def (k : ℕ) (U : Finset (Fin k)) :
    extendPrefix0 k U = U.map Fin.castSuccEmb := by rfl

@[simp, grind =]
lemma castSucc_mem_extendPrefix0 (k : ℕ) (U : Finset (Fin k)) (i : Fin k) :
    i.castSucc ∈ extendPrefix0 k U ↔ i ∈ U := by simp [extendPrefix0_def]

@[simp]
lemma last_notMem_extendPrefix0 (k : ℕ) (U : Finset (Fin k)) :
    Fin.last k ∉ extendPrefix0 k U := by simp [extendPrefix0_def, Fin.castSucc_ne_last]

/-- Extend a prefix subset $U \subseteq \mathrm{Fin}\,k$ to $\mathrm{Fin}\,(k + 1)$ by inserting
coordinate $k$. -/
def extendPrefix1 (k : ℕ) (U : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  insert (Fin.last k) (U.map Fin.castSuccEmb)

lemma extendPrefix1_def (k : ℕ) (U : Finset (Fin k)) :
    extendPrefix1 k U = insert (Fin.last k) (U.map Fin.castSuccEmb) := by rfl

@[simp]
lemma last_mem_extendPrefix1 (k : ℕ) (U : Finset (Fin k)) :
    Fin.last k ∈ extendPrefix1 k U := by rw [extendPrefix1_def]; exact Finset.mem_insert_self _ _

@[simp, grind =]
lemma castSucc_mem_extendPrefix1 (k : ℕ) (U : Finset (Fin k)) (i : Fin k) :
    i.castSucc ∈ extendPrefix1 k U ↔ i ∈ U := by simp [extendPrefix1_def]

/-- Injectivity of `extendPrefix0 k`. -/
theorem extendPrefix0_injective (k : ℕ) : Function.Injective (extendPrefix0 k) :=
  fun _ _ hUV ↦ Finset.ext fun i ↦ by simpa using Finset.ext_iff.mp hUV i.castSucc

/-- Injectivity of `extendPrefix1 k`. -/
theorem extendPrefix1_injective (k : ℕ) : Function.Injective (extendPrefix1 k) :=
  fun _ _ hUV ↦ Finset.ext fun i ↦ by simpa using Finset.ext_iff.mp hUV i.castSucc

/-- Disjointness of ranges of `extendPrefix0 k` and `extendPrefix1 k`. -/
theorem extendPrefix0_ne_extendPrefix1 (k : ℕ) (U V : Finset (Fin k)) :
    extendPrefix0 k U ≠ extendPrefix1 k V :=
  fun h ↦ last_notMem_extendPrefix0 k U (h ▸ last_mem_extendPrefix1 k V)

/-- Step recurrence for `prefixProj` from level $k$ to level $k + 1$. -/
theorem prefixProj_succ_eq_ite (n k : ℕ) (hk : k + 1 ≤ n) (S : Finset (Fin n)) :
    prefixProj n (k + 1) hk S =
      if (⟨k, hk⟩ : Fin n) ∈ S then
        extendPrefix1 k (prefixProj n k (Nat.le_of_succ_le hk) S)
      else
        extendPrefix0 k (prefixProj n k (Nat.le_of_succ_le hk) S) := by
  ext j; induction j using Fin.lastCases with
  | last =>
    split_ifs with hmem
    · simp only [mem_prefixProj, last_mem_extendPrefix1, iff_true]; exact hmem
    · simp only [mem_prefixProj, last_notMem_extendPrefix0, iff_false]; exact hmem
  | cast i => split_ifs <;> simp [Fin.castLE]

private def suffixIndexEmb (n k : ℕ) : Fin (n - k) ↪ Fin n where
  toFun j := ⟨k + j, Nat.add_lt_of_lt_sub' j.isLt⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))

@[simp]
private lemma suffixIndexEmb_apply (n k : ℕ) (j : Fin (n - k)) :
    suffixIndexEmb n k j = ⟨k + j, Nat.add_lt_of_lt_sub' j.isLt⟩ := rfl

private def subsetSplitEquiv (n k : ℕ) (hk : k ≤ n) :
    Finset (Fin n) ≃ Finset (Fin k) × Finset (Fin (n - k)) where
  toFun S := (prefixProj n k hk S, suffixProj n k hk S)
  invFun p := p.1.map (Fin.castLEEmb hk) ∪ p.2.map (suffixIndexEmb n k)
  left_inv S := by
    ext i; simp only [Finset.mem_union, Finset.mem_map, Fin.castLEEmb_apply, suffixIndexEmb_apply,
      mem_prefixProj, mem_suffixProj]
    by_cases hi : (i : ℕ) < k
    · refine ⟨?_, fun h ↦ Or.inl ⟨⟨i, hi⟩, h, rfl⟩⟩
      rintro (⟨j, hj, rfl⟩ | ⟨j, _, hj⟩)
      · exact hj
      · exfalso; have := Fin.mk.inj hj; omega
    · have hik : k ≤ (i : ℕ) := not_lt.mp hi
      refine ⟨?_, fun h ↦ Or.inr ⟨⟨(i : ℕ) - k, Nat.sub_lt_sub_right hik i.isLt⟩, ?_,
        Fin.ext (Nat.add_sub_cancel' hik)⟩⟩
      · rintro (⟨j, _, hj⟩ | ⟨j, hj, rfl⟩)
        · exfalso; have := j.isLt; rw [Fin.ext_iff, Fin.val_castLE] at hj; omega
        · exact hj
      · have hi_eq : (⟨k + ((i : ℕ) - k), Nat.add_lt_of_lt_sub'
            (Nat.sub_lt_sub_right hik i.isLt)⟩ : Fin n) = i :=
          Fin.ext (Nat.add_sub_cancel' hik)
        rwa [hi_eq]
  right_inv p := by
    ext i
    · simp only [mem_prefixProj, Finset.mem_union, Finset.mem_map, Fin.castLEEmb_apply,
        suffixIndexEmb_apply]
      refine ⟨?_, fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
      rintro (⟨j, hj, hji⟩ | ⟨j, _, hji⟩)
      · exact Fin.castLE_injective hk hji ▸ hj
      · exfalso; have := i.isLt; have := Fin.mk.inj hji; omega
    · simp only [mem_suffixProj, Finset.mem_union, Finset.mem_map, Fin.castLEEmb_apply,
        suffixIndexEmb_apply]
      refine ⟨?_, fun hi ↦ Or.inr ⟨i, hi, rfl⟩⟩
      rintro (⟨j, _, hji⟩ | ⟨j, hj, hji⟩)
      · exfalso; have := j.isLt; have := Fin.mk.inj hji; omega
      · exact (suffixIndexEmb n k).injective hji ▸ hj

private lemma prefixProj_subsetSplitEquiv_symm (n k : ℕ) (hk : k ≤ n)
    (p : Finset (Fin k) × Finset (Fin (n - k))) :
    prefixProj n k hk ((subsetSplitEquiv n k hk).symm p) = p.1 :=
  congrArg Prod.fst ((subsetSplitEquiv n k hk).right_inv p)

private lemma suffixProj_subsetSplitEquiv_symm (n k : ℕ) (hk : k ≤ n)
    (p : Finset (Fin k) × Finset (Fin (n - k))) :
    suffixProj n k hk ((subsetSplitEquiv n k hk).symm p) = p.2 :=
  congrArg Prod.snd ((subsetSplitEquiv n k hk).right_inv p)

/-- Factorization of Walsh characters over prefix-suffix concatenation:
$\chi_S(\omega \Vert z) = \chi_{S_{\le k}}(\omega)\,\chi_{S_{>k}}(z)$. -/
theorem walshChar_prefixJoin (n k : ℕ) (hk : k ≤ n) (S : Finset (Fin n))
    (ω : Fin k → Bool) (z : Fin (n - k) → Bool) :
    walshChar S (prefixJoin n k hk ω z) =
      walshChar (prefixProj n k hk S) ω * walshChar (suffixProj n k hk S) z := by
  have hS : S = (prefixProj n k hk S).map (Fin.castLEEmb hk) ∪
      (suffixProj n k hk S).map (suffixIndexEmb n k) := ((subsetSplitEquiv n k hk).left_inv S).symm
  have hdisj : Disjoint ((prefixProj n k hk S).map (Fin.castLEEmb hk))
      ((suffixProj n k hk S).map (suffixIndexEmb n k)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases Finset.mem_map.mp hi1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hi2 with ⟨b, _, hab⟩
    have := a.isLt; have := Fin.mk.inj hab; omega
  conv_lhs => rw [walshChar_def, hS, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  simp only [Fin.castLEEmb_apply, prefixJoin_castLE, suffixIndexEmb_apply, prefixJoin_add]
  rw [← walshChar_def, ← walshChar_def]

/-- Prefix-bucket Fourier weight $W_k(f, U) := \sum_{S : S_{\le k} = U} \widehat{f}(S)^2$ for
$k \le n$ and $U \subseteq \mathrm{Fin}\,k$. -/
def prefixBucketWeight (n : ℕ) (f : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n)
    (U : Finset (Fin k)) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ prefixProj n k hk S = U),
    fourierCoeff f S ^ 2

lemma prefixBucketWeight_def (n : ℕ) (f : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n)
    (U : Finset (Fin k)) : prefixBucketWeight n f k hk U =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ prefixProj n k hk S = U),
        fourierCoeff f S ^ 2 := by rfl

/-- Nonnegativity of prefix-bucket Fourier weights. -/
lemma prefixBucketWeight_nonneg (n : ℕ) (f : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n)
    (U : Finset (Fin k)) : 0 ≤ prefixBucketWeight n f k hk U := by
  rw [prefixBucketWeight_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem prefixBucketWeight_zero (n : ℕ) (f : (Fin n → Bool) → ℝ) (hk : 0 ≤ n)
    (U : Finset (Fin 0)) : prefixBucketWeight n f 0 hk U = cubeExpect (fun x ↦ f x ^ 2) := by
  rw [prefixBucketWeight_def, parseval]
  congr 1; ext S; rw [Finset.mem_filter, Subsingleton.elim (prefixProj n 0 hk S) U]; simp

@[simp, grind =]
theorem prefixBucketWeight_self (n : ℕ) (f : (Fin n → Bool) → ℝ) (hk : n ≤ n)
    (S : Finset (Fin n)) : prefixBucketWeight n f n hk S = fourierCoeff f S ^ 2 := by
  rw [prefixBucketWeight_def]
  have hflt : Finset.univ.filter (fun T : Finset (Fin n) ↦ prefixProj n n hk T = S) = {S} := by
    ext T; simp
  rw [hflt, Finset.sum_singleton]

/-- Binary splitting identity for prefix-bucket weights:
$W_k(f, U) = W_{k+1}(f, U_0) + W_{k+1}(f, U_1)$. -/
theorem prefixBucketWeight_split (n k : ℕ) (hk : k + 1 ≤ n) (f : (Fin n → Bool) → ℝ)
    (U : Finset (Fin k)) :
    prefixBucketWeight n f k (Nat.le_of_succ_le hk) U =
      prefixBucketWeight n f (k + 1) hk (extendPrefix0 k U) +
        prefixBucketWeight n f (k + 1) hk (extendPrefix1 k U) := by
  let hk' := Nat.le_of_succ_le hk
  have hdisj : Disjoint
      (Finset.univ.filter
        (fun S : Finset (Fin n) ↦ prefixProj n (k + 1) hk S = extendPrefix0 k U))
      (Finset.univ.filter
        (fun S : Finset (Fin n) ↦ prefixProj n (k + 1) hk S = extendPrefix1 k U)) :=
    Finset.disjoint_left.mpr fun S h0 h1 ↦ extendPrefix0_ne_extendPrefix1 k U U
      ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)
  have hunion :
      Finset.univ.filter (fun S : Finset (Fin n) ↦ prefixProj n k hk' S = U) =
        Finset.univ.filter
          (fun S : Finset (Fin n) ↦ prefixProj n (k + 1) hk S = extendPrefix0 k U) ∪
        Finset.univ.filter
          (fun S : Finset (Fin n) ↦ prefixProj n (k + 1) hk S = extendPrefix1 k U) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [prefixProj_succ_eq_ite n k hk S]; split_ifs
    · refine ⟨by rintro rfl; exact Or.inr rfl, ?_⟩
      rintro (h | h)
      · exact False.elim (extendPrefix0_ne_extendPrefix1 k U (prefixProj n k hk' S) h.symm)
      · exact extendPrefix1_injective k h
    · refine ⟨by rintro rfl; exact Or.inl rfl, ?_⟩
      rintro (h | h)
      · exact extendPrefix0_injective k h
      · exact False.elim (extendPrefix0_ne_extendPrefix1 k (prefixProj n k hk' S) U h)
  rw [prefixBucketWeight_def, hunion, Finset.sum_union hdisj, ← prefixBucketWeight_def,
    ← prefixBucketWeight_def]

/-- Each squared Fourier coefficient $\widehat{f}(S)^2$ is bounded above by the bucket weight of
its prefix $S_{\le k}$. -/
theorem fourierCoeff_sq_le_prefixBucketWeight (n k : ℕ) (hk : k ≤ n) (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff f S ^ 2 ≤ prefixBucketWeight n f k hk (prefixProj n k hk S) := by
  rw [prefixBucketWeight_def]
  exact Finset.single_le_sum (fun T _ ↦ sq_nonneg (fourierCoeff f T))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, rfl⟩)

/-- Partition of total $L^2$ energy across level-$k$ prefix buckets:
$\sum_{U \subseteq \mathrm{Fin}\,k} W_k(f, U) = \mathbb{E}[f^2]$. -/
theorem sum_prefixBucketWeight (n k : ℕ) (hk : k ≤ n) (f : (Fin n → Bool) → ℝ) :
    ∑ U : Finset (Fin k), prefixBucketWeight n f k hk U = cubeExpect (fun x ↦ f x ^ 2) := by
  simp_rw [prefixBucketWeight_def]
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun S : Finset (Fin n) ↦ prefixProj n k hk S)
    (fun _ _ ↦ Finset.mem_univ _) (fun S ↦ fourierCoeff f S ^ 2)]
  exact (parseval f).symm

/-- Parseval bound on the number of level-$k$ prefix buckets with weight at least $\tau > 0$:
$|\{U \subseteq \mathrm{Fin}\,k : W_k(f, U) \ge \tau\}| \le 1 / \tau$ whenever
$\mathbb{E}[f^2] \le 1$. -/
theorem card_filter_prefixBucketWeight_ge_le (n k : ℕ) (hk : k ≤ n)
    {f : (Fin n → Bool) → ℝ} (hf : cubeExpect (fun x ↦ f x ^ 2) ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    ((Finset.univ.filter (fun U : Finset (Fin k) ↦ τ ≤ prefixBucketWeight n f k hk U)).card : ℝ) ≤
      1 / τ := by
  let H := Finset.univ.filter (fun U : Finset (Fin k) ↦ τ ≤ prefixBucketWeight n f k hk U)
  have hmul : τ * (H.card : ℝ) ≤ 1 := by
    calc τ * (H.card : ℝ) = ∑ _U ∈ H, τ := by simp [mul_comm]
      _ ≤ ∑ U ∈ H, prefixBucketWeight n f k hk U :=
          Finset.sum_le_sum fun U hU ↦ (Finset.mem_filter.mp hU).2
      _ ≤ ∑ U : Finset (Fin k), prefixBucketWeight n f k hk U :=
          Finset.sum_le_univ_sum_of_nonneg fun U ↦ prefixBucketWeight_nonneg n f k hk U
      _ = cubeExpect (fun x ↦ f x ^ 2) := sum_prefixBucketWeight n k hk f
      _ ≤ 1 := hf
  rwa [le_div_iff₀' hτ]

/-- Two-copy product expectation identity for prefix-bucket weights:
$W_k(f, U) = \mathbb{E}_{\omega, \omega', z}[f(\omega \Vert z)\,\chi_U(\omega)\,
f(\omega' \Vert z)\,\chi_U(\omega')]$. -/
theorem prefixBucketWeight_eq_cubeExpect_twoCopy (n k : ℕ) (hk : k ≤ n)
    (f : (Fin n → Bool) → ℝ) (U : Finset (Fin k)) :
    prefixBucketWeight n f k hk U =
      cubeExpect (fun ω : Fin k → Bool ↦
        cubeExpect (fun ω' : Fin k → Bool ↦
          cubeExpect (fun z : Fin (n - k) → Bool ↦
            f (prefixJoin n k hk ω z) * walshChar U ω *
              f (prefixJoin n k hk ω' z) * walshChar U ω'))) := by
  let g : (Fin (n - k) → Bool) → ℝ := fun z ↦
    ∑ V : Finset (Fin (n - k)),
      fourierCoeff f ((subsetSplitEquiv n k hk).symm (U, V)) * walshChar V z
  have hcond : ∀ z : Fin (n - k) → Bool,
      cubeExpect (fun ω : Fin k → Bool ↦ f (prefixJoin n k hk ω z) * walshChar U ω) = g z := by
    intro z
    simp_rw [fourier_inversion f (prefixJoin n k hk _ z), walshChar_prefixJoin, Finset.sum_mul,
      cubeExpect_sum]
    have hterm : ∀ S : Finset (Fin n),
        cubeExpect (fun ω : Fin k → Bool ↦
          fourierCoeff f S *
            (walshChar (prefixProj n k hk S) ω * walshChar (suffixProj n k hk S) z) *
            walshChar U ω) =
        if prefixProj n k hk S = U then
          fourierCoeff f S * walshChar (suffixProj n k hk S) z
        else 0 := fun S ↦ by
      have hfn : (fun ω : Fin k → Bool ↦
          fourierCoeff f S *
            (walshChar (prefixProj n k hk S) ω * walshChar (suffixProj n k hk S) z) *
            walshChar U ω) =
          fun ω ↦ (fourierCoeff f S * walshChar (suffixProj n k hk S) z) *
            (walshChar (prefixProj n k hk S) ω * walshChar U ω) := by ext ω; ring
      rw [hfn, cubeExpect_smul, ← cubeInner_def, cubeInner_walshChar]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (s := Finset.univ.filter fun S : Finset (Fin n) ↦ prefixProj n k hk S = U)
      (t := Finset.univ) (fun S _ ↦ suffixProj n k hk S) (fun _ _ ↦ Finset.mem_univ _)
      (fun S₁ hS₁ S₂ hS₂ hEq ↦ (subsetSplitEquiv n k hk).injective
        (Prod.ext ((Finset.mem_filter.mp hS₁).2.trans (Finset.mem_filter.mp hS₂).2.symm) hEq))
      (fun V _ ↦ ⟨(subsetSplitEquiv n k hk).symm (U, V),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, prefixProj_subsetSplitEquiv_symm n k hk (U, V)⟩,
        suffixProj_subsetSplitEquiv_symm n k hk (U, V)⟩)
      (fun S hS ↦ by
        have hU := (Finset.mem_filter.mp hS).2
        have hinv : (subsetSplitEquiv n k hk).symm (U, suffixProj n k hk S) = S := by
          rw [← hU]; exact (subsetSplitEquiv n k hk).left_inv S
        rw [hinv])
  have hcomm :
      cubeExpect (fun ω : Fin k → Bool ↦
        cubeExpect (fun ω' : Fin k → Bool ↦
          cubeExpect (fun z : Fin (n - k) → Bool ↦
            f (prefixJoin n k hk ω z) * walshChar U ω *
              f (prefixJoin n k hk ω' z) * walshChar U ω'))) =
      cubeExpect (fun z : Fin (n - k) → Bool ↦ g z ^ 2) := by
    simp_rw [cubeExpect_eq_sum, div_eq_mul_inv]
    have hpull :
        (∑ ω : Fin k → Bool,
          (∑ ω' : Fin k → Bool,
            (∑ z : Fin (n - k) → Bool,
              f (prefixJoin n k hk ω z) * walshChar U ω *
                f (prefixJoin n k hk ω' z) * walshChar U ω') *
            ((2 : ℝ) ^ Fintype.card (Fin (n - k)))⁻¹) *
          ((2 : ℝ) ^ Fintype.card (Fin k))⁻¹) * ((2 : ℝ) ^ Fintype.card (Fin k))⁻¹ =
        (∑ ω : Fin k → Bool, ∑ ω' : Fin k → Bool, ∑ z : Fin (n - k) → Bool,
          f (prefixJoin n k hk ω z) * walshChar U ω *
            f (prefixJoin n k hk ω' z) * walshChar U ω') *
          ((2 : ℝ) ^ Fintype.card (Fin (n - k)))⁻¹ *
          ((2 : ℝ) ^ Fintype.card (Fin k))⁻¹ *
          ((2 : ℝ) ^ Fintype.card (Fin k))⁻¹ := by
      simp only [Finset.sum_mul]
    rw [hpull]
    have hcomm_inner :
        (∑ ω : Fin k → Bool, ∑ ω' : Fin k → Bool, ∑ z : Fin (n - k) → Bool,
          f (prefixJoin n k hk ω z) * walshChar U ω *
            f (prefixJoin n k hk ω' z) * walshChar U ω') =
        ∑ z : Fin (n - k) → Bool, ∑ ω : Fin k → Bool, ∑ ω' : Fin k → Bool,
          f (prefixJoin n k hk ω z) * walshChar U ω *
            f (prefixJoin n k hk ω' z) * walshChar U ω' := by
      calc (∑ ω : Fin k → Bool, ∑ ω' : Fin k → Bool, ∑ z : Fin (n - k) → Bool,
              f (prefixJoin n k hk ω z) * walshChar U ω *
                f (prefixJoin n k hk ω' z) * walshChar U ω')
          = ∑ ω : Fin k → Bool, ∑ z : Fin (n - k) → Bool, ∑ ω' : Fin k → Bool,
              f (prefixJoin n k hk ω z) * walshChar U ω *
                f (prefixJoin n k hk ω' z) * walshChar U ω' :=
            Finset.sum_congr rfl fun ω _ ↦ Finset.sum_comm
        _ = ∑ z : Fin (n - k) → Bool, ∑ ω : Fin k → Bool, ∑ ω' : Fin k → Bool,
              f (prefixJoin n k hk ω z) * walshChar U ω *
                f (prefixJoin n k hk ω' z) * walshChar U ω' := Finset.sum_comm
    rw [hcomm_inner]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hz : g z = (∑ ω : Fin k → Bool, f (prefixJoin n k hk ω z) * walshChar U ω) *
        ((2 : ℝ) ^ Fintype.card (Fin k))⁻¹ := by rw [← hcond z, cubeExpect_eq_sum, div_eq_mul_inv]
    rw [hz, sq, mul_mul_mul_comm, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun ω' _ ↦ by ring
  rw [hcomm, parseval g]
  have hgcoeff : ∀ V : Finset (Fin (n - k)),
      fourierCoeff g V = fourierCoeff f ((subsetSplitEquiv n k hk).symm (U, V)) := fun V ↦ by
    simp_rw [g, fourierCoeff_sum, fourierCoeff_smul, fourierCoeff_walshChar]
    rw [Finset.sum_eq_single V (fun W _ hWV ↦ by simp [hWV])
      (fun hV ↦ absurd (Finset.mem_univ V) hV)]
    simp
  simp_rw [hgcoeff, prefixBucketWeight_def]
  refine (Finset.sum_bij (s := Finset.univ)
    (t := Finset.univ.filter fun S : Finset (Fin n) ↦ prefixProj n k hk S = U)
    (fun V _ ↦ (subsetSplitEquiv n k hk).symm (U, V))
    (fun V _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, prefixProj_subsetSplitEquiv_symm n k hk (U, V)⟩)
    (fun _ _ _ _ hEq ↦ congrArg Prod.snd ((subsetSplitEquiv n k hk).symm.injective hEq))
    (fun S hS ↦ ⟨suffixProj n k hk S, Finset.mem_univ _, by
      rw [← (Finset.mem_filter.mp hS).2]; exact (subsetSplitEquiv n k hk).left_inv S⟩)
    (fun _ _ ↦ rfl)).symm

end PrefixBucket

end BooleanFunction
