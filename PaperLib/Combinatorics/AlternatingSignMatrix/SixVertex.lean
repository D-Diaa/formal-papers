module

public import PaperLib.Combinatorics.AlternatingSignMatrix.Basic

/-!
# Inhomogeneous Six-Vertex Model and Boundary Pinching for Alternating Sign Matrices

This module develops the **inhomogeneous six-vertex lattice model** representation of alternating
sign matrices (Kuperberg 1996) with row and column spectral parameters `u v : Fin n → R` over an
arbitrary commutative ring `R` equipped with a parameter `ω : R`:

1. **Strict incoming partial sums and Boltzmann weights**: `AlternatingSignMatrix.strictRowSum` and
   `AlternatingSignMatrix.strictColSum` (`{0, 1}`-valued strict partial sums left of / above cell
   `(i, j)`), local cell weight `AlternatingSignMatrix.sixVertexCellWeight`, matrix weight
   `AlternatingSignMatrix.sixVertexWeight`, and inhomogeneous partition function
   `AlternatingSignMatrix.sixVertexPartitionFn` (`sixVertexPartitionFn_def`,
   `map_sixVertexPartitionFn`).
2. **Domain-wall spin state-sum equivalence**: `AlternatingSignMatrix.vertexWeight` and
   `AlternatingSignMatrix.sixVertexPartitionFn_eq_sum_vertexWeight`, identifying
   `sixVertexPartitionFn n ω u v` with the sum over horizontal and vertical `{0, 1}` edge-spin
   configurations clamped to `0` on the left/top boundaries and `1` on the right/bottom boundaries.
3. **Top-left univariate degree bound and pinching recursion**:
   `AlternatingSignMatrix.exists_poly_sixVertexPartitionFn_succ` (showing that
   `x ↦ sixVertexPartitionFn (n + 1) ω (Fin.cons x u_tail) v` has polynomial degree at most `n`),
   top-left corner-`1` deletion bijection `AlternatingSignMatrix.cornerOneEquiv`, and the boundary
   pinching recursion `AlternatingSignMatrix.sixVertexPartitionFn_pinch` at `u₀ = ω ^ 2 * v₀`
   whenever `ω ^ 2 + ω + 1 = 0`.

## Main declarations

* `AlternatingSignMatrix.strictRowSum`, `AlternatingSignMatrix.strictColSum`: strict incoming
  partial row and column sums (`{0, 1}`-valued), with boundary and entry-forced specializations.
* `AlternatingSignMatrix.sixVertexCellWeight`, `AlternatingSignMatrix.sixVertexWeight`,
  `AlternatingSignMatrix.sixVertexPartitionFn`, `AlternatingSignMatrix.sixVertexPartitionFn_def`,
  `AlternatingSignMatrix.map_sixVertexPartitionFn`: local Boltzmann weights, matrix weights, and
  partition function over any commutative ring `R`.
* `AlternatingSignMatrix.vertexWeight`,
  `AlternatingSignMatrix.sixVertexPartitionFn_eq_sum_vertexWeight`: spin-conserving vertex weight
  and domain-wall boundary-condition state-sum identity.
* `AlternatingSignMatrix.exists_poly_sixVertexPartitionFn_succ`: univariate polynomial bound of
  degree at most `n` in the top-row spectral parameter.
* `AlternatingSignMatrix.cornerOneEquiv`, `AlternatingSignMatrix.sixVertexPartitionFn_pinch`:
  top-left corner-`1` deletion equivalence and boundary pinching recursion under
  `ω ^ 2 + ω + 1 = 0`.
-/

@[expose] public section

namespace AlternatingSignMatrix

/-! ### 1. Incoming Partial Sums and Six-Vertex Boltzmann Weights -/

section StrictPartialSums

variable {n : ℕ}

/-- Strict incoming partial row sum strictly left of column `j` in row `i`. -/
def strictRowSum (A : AlternatingSignMatrix n) (i j : Fin n) : ℤ :=
  ∑ l ∈ Finset.univ.filter (· < j), A i l

theorem strictRowSum_def (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.strictRowSum i j = ∑ l ∈ Finset.univ.filter (· < j), A i l := rfl

/-- Strict incoming partial column sum strictly above row `i` in column `j`. -/
def strictColSum (A : AlternatingSignMatrix n) (i j : Fin n) : ℤ :=
  ∑ k ∈ Finset.univ.filter (· < i), A k j

theorem strictColSum_def (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.strictColSum i j = ∑ k ∈ Finset.univ.filter (· < i), A k j := rfl

/-- `strictColSum` equals `strictRowSum` on the transposed alternating sign matrix. -/
theorem strictColSum_eq_transpose (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.strictColSum i j = A.transpose.strictRowSum j i := rfl

@[simp, grind =]
theorem strictRowSum_zero [NeZero n] (A : AlternatingSignMatrix n) (i : Fin n) :
    A.strictRowSum i 0 = 0 := by
  simp [strictRowSum]

@[simp, grind =]
theorem strictColSum_zero [NeZero n] (A : AlternatingSignMatrix n) (j : Fin n) :
    A.strictColSum 0 j = 0 :=
  A.transpose.strictRowSum_zero j

/-- Adding `A i j` to the strict incoming row sum yields the weak partial row sum up to `j`. -/
theorem strictRowSum_add_apply (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.strictRowSum i j + A i j = ∑ j' : Fin n with j' ≤ j, A i j' := by
  rw [strictRowSum]
  have hdisj : Disjoint (Finset.univ.filter (· < j)) {j} := by
    simp [Finset.disjoint_singleton_right]
  have hunion : Finset.univ.filter (· < j) ∪ {j} = Finset.univ.filter (· ≤ j) := by
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact le_iff_lt_or_eq.symm
  rw [← Finset.sum_singleton (f := fun l ↦ A i l) j, ← Finset.sum_union hdisj, hunion]

/-- Adding `A i j` to the strict incoming column sum yields the weak partial column sum up to `i`.
-/
theorem strictColSum_add_apply (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.strictColSum i j + A i j = ∑ i' : Fin n with i' ≤ i, A i' j := by
  simpa [strictColSum_eq_transpose, transpose_apply] using
    A.transpose.strictRowSum_add_apply j i

/-- Strict incoming partial row sums of an alternating sign matrix belong to `{0, 1}`. -/
theorem strictRowSum_eq_zero_or_one (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.strictRowSum i j = 0 ∨ A.strictRowSum i j = 1 := by
  rcases n with _ | m
  · exact j.elim0
  · refine Fin.cases (Or.inl (A.strictRowSum_zero i)) (fun j' ↦ ?_) j
    have hfilt : Finset.univ.filter (· < j'.succ) = Finset.univ.filter (· ≤ j'.castSucc) := by
      ext l; simp [Fin.lt_def, Fin.le_def]
    rw [strictRowSum, hfilt]
    exact A.partialRowSum_eq_zero_or_one i j'.castSucc

/-- Strict incoming partial column sums of an alternating sign matrix belong to `{0, 1}`. -/
theorem strictColSum_eq_zero_or_one (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.strictColSum i j = 0 ∨ A.strictColSum i j = 1 :=
  A.transpose.strictRowSum_eq_zero_or_one j i

/-- Whenever `A i j = 1`, the strict incoming partial row sum at `(i, j)` is `0`. -/
theorem strictRowSum_of_apply_eq_one (A : AlternatingSignMatrix n) {i j : Fin n}
    (h : A i j = 1) : A.strictRowSum i j = 0 := by
  have hrs := A.strictRowSum_eq_zero_or_one i j
  have hadd := A.strictRowSum_add_apply i j
  have hp := A.partialRowSum_eq_zero_or_one i j
  omega

/-- Whenever `A i j = 1`, the strict incoming partial column sum at `(i, j)` is `0`. -/
theorem strictColSum_of_apply_eq_one (A : AlternatingSignMatrix n) {i j : Fin n}
    (h : A i j = 1) : A.strictColSum i j = 0 :=
  A.transpose.strictRowSum_of_apply_eq_one (i := j) (j := i) h

/-- Whenever `A i j = -1`, the strict incoming partial row sum at `(i, j)` is `1`. -/
theorem strictRowSum_of_apply_eq_neg_one (A : AlternatingSignMatrix n) {i j : Fin n}
    (h : A i j = -1) : A.strictRowSum i j = 1 := by
  have hrs := A.strictRowSum_eq_zero_or_one i j
  have hadd := A.strictRowSum_add_apply i j
  have hp := A.partialRowSum_eq_zero_or_one i j
  omega

/-- Whenever `A i j = -1`, the strict incoming partial column sum at `(i, j)` is `1`. -/
theorem strictColSum_of_apply_eq_neg_one (A : AlternatingSignMatrix n) {i j : Fin n}
    (h : A i j = -1) : A.strictColSum i j = 1 :=
  A.transpose.strictRowSum_of_apply_eq_neg_one (i := j) (j := i) h

end StrictPartialSums

section CellAndMatrixWeights

variable {R : Type*} [CommRing R]

/-- Local six-vertex Boltzmann weight at a cell with row parameter `u`, column parameter `v`,
strict incoming row sum `rs`, strict incoming column sum `cs`, and ASM entry `a`. -/
def sixVertexCellWeight (ω u v : R) (rs cs a : ℤ) : R :=
  if a = 1 then (ω - ω ^ 2) * v
  else if a = -1 then (ω - ω ^ 2) * ω ^ 2 * u
  else if rs = cs then u - ω ^ 2 * v
  else ω ^ 2 * u - v

theorem sixVertexCellWeight_def (ω u v : R) (rs cs a : ℤ) :
    sixVertexCellWeight ω u v rs cs a =
      if a = 1 then (ω - ω ^ 2) * v
      else if a = -1 then (ω - ω ^ 2) * ω ^ 2 * u
      else if rs = cs then u - ω ^ 2 * v
      else ω ^ 2 * u - v := rfl

@[simp, grind =]
theorem sixVertexCellWeight_one (ω u v : R) (rs cs : ℤ) :
    sixVertexCellWeight ω u v rs cs 1 = (ω - ω ^ 2) * v := by
  simp [sixVertexCellWeight]

@[simp, grind =]
theorem sixVertexCellWeight_neg_one (ω u v : R) (rs cs : ℤ) :
    sixVertexCellWeight ω u v rs cs (-1) = (ω - ω ^ 2) * ω ^ 2 * u := by
  simp [sixVertexCellWeight]

@[simp, grind =]
theorem sixVertexCellWeight_zero_self (ω u v : R) (s : ℤ) :
    sixVertexCellWeight ω u v s s 0 = u - ω ^ 2 * v := by
  simp [sixVertexCellWeight]

/-- Cell weight of an asymmetric zero (`rs ≠ cs`). -/
theorem sixVertexCellWeight_zero_of_ne (ω u v : R) {rs cs : ℤ} (h : rs ≠ cs) :
    sixVertexCellWeight ω u v rs cs 0 = ω ^ 2 * u - v := by
  simp [sixVertexCellWeight, h]

/-- Ring homomorphisms commute with `sixVertexCellWeight`. -/
theorem map_sixVertexCellWeight {S : Type*} [CommRing S] (f : R →+* S)
    (ω u v : R) (rs cs a : ℤ) :
    f (sixVertexCellWeight ω u v rs cs a) =
      sixVertexCellWeight (f ω) (f u) (f v) rs cs a := by
  simp only [sixVertexCellWeight]
  split_ifs <;> simp

/-- Six-vertex weight of an `n × n` alternating sign matrix `A` with spectral parameters `u, v`. -/
def sixVertexWeight {n : ℕ} (ω : R) (u v : Fin n → R) (A : AlternatingSignMatrix n) : R :=
  ∏ i : Fin n, ∏ j : Fin n,
    sixVertexCellWeight ω (u i) (v j) (A.strictRowSum i j) (A.strictColSum i j) (A i j)

theorem sixVertexWeight_def {n : ℕ} (ω : R) (u v : Fin n → R) (A : AlternatingSignMatrix n) :
    sixVertexWeight ω u v A = ∏ i : Fin n, ∏ j : Fin n,
      sixVertexCellWeight ω (u i) (v j) (A.strictRowSum i j) (A.strictColSum i j) (A i j) :=
  rfl

@[simp]
theorem sixVertexWeight_zero (ω : R) (u v : Fin 0 → R) (A : AlternatingSignMatrix 0) :
    sixVertexWeight ω u v A = 1 := by
  simp [sixVertexWeight]

/-- Ring homomorphisms commute with `sixVertexWeight`. -/
theorem map_sixVertexWeight {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (ω : R) (u v : Fin n → R) (A : AlternatingSignMatrix n) :
    f (sixVertexWeight ω u v A) = sixVertexWeight (f ω) (f ∘ u) (f ∘ v) A := by
  simp [sixVertexWeight, map_prod, map_sixVertexCellWeight]

/-- Six-vertex partition function of order `n` with parameter `ω` and row/column spectral
parameters `u, v : Fin n → R`. -/
def sixVertexPartitionFn (n : ℕ) (ω : R) (u v : Fin n → R) : R :=
  ∑ A : AlternatingSignMatrix n, sixVertexWeight ω u v A

theorem sixVertexPartitionFn_def (n : ℕ) (ω : R) (u v : Fin n → R) :
    sixVertexPartitionFn n ω u v = ∑ A : AlternatingSignMatrix n, sixVertexWeight ω u v A :=
  rfl

@[simp]
theorem sixVertexPartitionFn_zero (ω : R) (u v : Fin 0 → R) :
    sixVertexPartitionFn 0 ω u v = 1 := by
  simp [sixVertexPartitionFn]

/-- Ring homomorphisms commute with `sixVertexPartitionFn`. -/
theorem map_sixVertexPartitionFn {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ)
    (ω : R) (u v : Fin n → R) :
    f (sixVertexPartitionFn n ω u v) = sixVertexPartitionFn n (f ω) (f ∘ u) (f ∘ v) := by
  simp [sixVertexPartitionFn, map_sum, map_sixVertexWeight]

end CellAndMatrixWeights

/-! ### 2. Domain-Wall Spin State-Sum Representation -/

section SpinStateSum

/-- Six-vertex local vertex weight indexed by edge spins `l, t, r, b : Fin 2` (enforcing spin
conservation `(r : ℤ) - l = (b : ℤ) - t`). -/
def vertexWeight {R : Type*} [CommRing R] (ω u v : R) (l t r b : Fin 2) : R :=
  if (r : ℤ) - (l : ℤ) = (b : ℤ) - (t : ℤ) then
    sixVertexCellWeight ω u v (l : ℤ) (t : ℤ) ((r : ℤ) - (l : ℤ))
  else 0

theorem vertexWeight_def {R : Type*} [CommRing R] (ω u v : R) (l t r b : Fin 2) :
    vertexWeight ω u v l t r b =
      if (r : ℤ) - (l : ℤ) = (b : ℤ) - (t : ℤ) then
        sixVertexCellWeight ω u v (l : ℤ) (t : ℤ) ((r : ℤ) - (l : ℤ))
      else 0 := rfl

@[simp]
theorem vertexWeight_eq_sixVertexCellWeight {R : Type*} [CommRing R] (ω u v : R)
    {l t r b : Fin 2} (h : (r : ℤ) - (l : ℤ) = (b : ℤ) - (t : ℤ)) :
    vertexWeight ω u v l t r b =
      sixVertexCellWeight ω u v (l : ℤ) (t : ℤ) ((r : ℤ) - (l : ℤ)) := by
  simp [vertexWeight, h]

/-- `vertexWeight` vanishes whenever spin conservation `(r : ℤ) - l = (b : ℤ) - t` fails. -/
theorem vertexWeight_of_ne {R : Type*} [CommRing R] (ω u v : R)
    {l t r b : Fin 2} (h : (r : ℤ) - (l : ℤ) ≠ (b : ℤ) - (t : ℤ)) :
    vertexWeight ω u v l t r b = 0 := by
  simp [vertexWeight, h]

private abbrev HClamped (n : ℕ) :=
  {H : Fin n → Fin (n + 1) → Fin 2 // ∀ i, H i 0 = 0 ∧ H i (Fin.last n) = 1}

private abbrev VClamped (n : ℕ) :=
  {V : Fin (n + 1) → Fin n → Fin 2 // ∀ j, V 0 j = 0 ∧ V (Fin.last n) j = 1}

private lemma sum_fin_lt_sub {n : ℕ} (w : Fin (n + 1) → ℤ) (h0 : w 0 = 0) (k : Fin (n + 1)) :
    (∑ l : Fin n with l.1 < k.1, (w l.succ - w l.castSucc)) = w k := by
  suffices ∀ m (hm : m ≤ n),
      (∑ l : Fin n with l.1 < m, (w l.succ - w l.castSucc)) = w ⟨m, Nat.lt_succ_of_le hm⟩ from
    this k.1 (Nat.lt_succ_iff.mp k.2)
  intro m
  induction m with
  | zero =>
    intro _
    have hf : Finset.univ.filter (fun l : Fin n ↦ l.1 < 0) = ∅ := by ext l; simp
    simpa [hf] using h0.symm
  | succ m ih =>
    intro hm
    let j : Fin n := ⟨m, hm⟩
    have hf : Finset.univ.filter (fun l : Fin n ↦ l.1 < m + 1) =
        insert j (Finset.univ.filter (fun l : Fin n ↦ l.1 < m)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j]; omega
    rw [hf, Finset.sum_insert (by simp [j]), ih (Nat.le_of_lt hm)]
    have hjc : j.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩ := rfl
    have hjs : j.succ = ⟨m + 1, Nat.succ_lt_succ hm⟩ := rfl
    rw [← hjc, ← hjs]; ring

private def partialLt {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n) (k : Fin (n + 1)) : ℤ :=
  ∑ l : Fin n with l.1 < k.1, A i l

private lemma partialLt_eq_zero_or_one {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n)
    (k : Fin (n + 1)) : partialLt A i k = 0 ∨ partialLt A i k = 1 := by
  rcases k with ⟨_ | m, hm⟩
  · left; simp [partialLt]
  · have hm_lt : m < n := Nat.succ_lt_succ_iff.mp hm
    have hf : Finset.univ.filter (fun l : Fin n ↦ l.1 < m + 1) =
        Finset.univ.filter (· ≤ (⟨m, hm_lt⟩ : Fin n)) := by
      ext l; simp [Fin.le_def]
    rw [partialLt, hf]
    exact A.partialRowSum_eq_zero_or_one i ⟨m, hm_lt⟩

private lemma partialLt_succ_sub {n : ℕ} (A : AlternatingSignMatrix n) (i j : Fin n) :
    partialLt A i j.succ - partialLt A i j.castSucc = A i j := by
  have hf : Finset.univ.filter (fun l : Fin n ↦ l.1 < j.succ.1) =
      insert j (Finset.univ.filter (fun l : Fin n ↦ l.1 < j.castSucc.1)) := by
    ext l; simp [Fin.ext_iff]; omega
  have hnot : j ∉ Finset.univ.filter (fun l : Fin n ↦ l.1 < j.castSucc.1) := by
    simp [Fin.val_castSucc]
  rw [partialLt, partialLt, hf, Finset.sum_insert hnot]
  ring

private lemma fin2_coe_eq_zero_or_one (x : Fin 2) : (x : ℤ) = 0 ∨ (x : ℤ) = 1 := by
  fin_cases x <;> decide

private lemma fin2_coe_sub_coe (a b : Fin 2) :
    (a : ℤ) - (b : ℤ) = -1 ∨ (a : ℤ) - (b : ℤ) = 0 ∨ (a : ℤ) - (b : ℤ) = 1 := by
  fin_cases a <;> fin_cases b <;> decide

private def IsSpinConserving {n : ℕ} (p : HClamped n × VClamped n) : Prop :=
  ∀ i j : Fin n,
    (p.1.1 i j.succ : ℤ) - (p.1.1 i j.castSucc : ℤ) =
      (p.2.1 i.succ j : ℤ) - (p.2.1 i.castSucc j : ℤ)

private instance instDecidableIsSpinConserving {n : ℕ} :
    DecidablePred (@IsSpinConserving n) :=
  fun _ ↦ Fintype.decidableForallFintype

private def spinEquivASM (n : ℕ) :
    AlternatingSignMatrix n ≃ {p : HClamped n × VClamped n // IsSpinConserving p} where
  toFun A := by
    let Hfun : Fin n → Fin (n + 1) → Fin 2 := fun i k ↦ if partialLt A i k = 0 then 0 else 1
    let Vfun : Fin (n + 1) → Fin n → Fin 2 :=
      fun k j ↦ if partialLt A.transpose j k = 0 then 0 else 1
    have hHval : ∀ i k, (Hfun i k : ℤ) = partialLt A i k := fun i k ↦ by
      dsimp only [Hfun]; rcases partialLt_eq_zero_or_one A i k with h | h <;> simp [h]
    have hVval : ∀ k j, (Vfun k j : ℤ) = partialLt A.transpose j k := fun k j ↦ by
      dsimp only [Vfun]; rcases partialLt_eq_zero_or_one A.transpose j k with h | h <;> simp [h]
    have hH0 : ∀ i, Hfun i 0 = 0 := fun i ↦ by simp [Hfun, partialLt]
    have hHn : ∀ i, Hfun i (Fin.last n) = 1 := fun i ↦ by simp [Hfun, partialLt]
    have hV0 : ∀ j, Vfun 0 j = 0 := fun j ↦ by simp [Vfun, partialLt]
    have hVn : ∀ j, Vfun (Fin.last n) j = 1 := fun j ↦ by simp [Vfun, partialLt]
    exact ⟨(⟨Hfun, fun i ↦ ⟨hH0 i, hHn i⟩⟩, ⟨Vfun, fun j ↦ ⟨hV0 j, hVn j⟩⟩), fun i j ↦ by
      rw [hHval, hHval, partialLt_succ_sub, hVval, hVval, partialLt_succ_sub, transpose_apply]⟩
  invFun q :=
    ⟨Matrix.of fun i j ↦ (q.1.1.1 i j.succ : ℤ) - (q.1.1.1 i j.castSucc : ℤ), by
      refine ⟨fun i j ↦ fin2_coe_sub_coe _ _, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · have hf : Finset.univ.filter (· ≤ j) =
            Finset.univ.filter (fun l : Fin n ↦ l.1 < j.succ.1) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_succ]
          omega
        simp_rw [Matrix.of_apply]
        rw [hf, sum_fin_lt_sub (fun k ↦ (q.1.1.1 i k : ℤ)) (by simp [(q.1.1.2 i).1]) j.succ]
        exact fin2_coe_eq_zero_or_one _
      · have hf : Finset.univ.filter (· ≤ i) =
            Finset.univ.filter (fun r : Fin n ↦ r.1 < i.succ.1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_succ]
          omega
        simp_rw [Matrix.of_apply, q.2 _ j]
        rw [hf, sum_fin_lt_sub (fun k ↦ (q.1.2.1 k j : ℤ)) (by simp [(q.1.2.2 j).1]) i.succ]
        exact fin2_coe_eq_zero_or_one _
      · have hf : (Finset.univ : Finset (Fin n)) =
            Finset.univ.filter (fun l : Fin n ↦ l.1 < (Fin.last n).1) := by ext l; simp
        simp_rw [Matrix.of_apply]
        rw [hf, sum_fin_lt_sub (fun k ↦ (q.1.1.1 i k : ℤ))
          (by simp [(q.1.1.2 i).1]) (Fin.last n), (q.1.1.2 i).2]
        rfl
      · have hf : (Finset.univ : Finset (Fin n)) =
            Finset.univ.filter (fun r : Fin n ↦ r.1 < (Fin.last n).1) := by ext r; simp
        simp_rw [Matrix.of_apply, q.2 _ j]
        rw [hf, sum_fin_lt_sub (fun k ↦ (q.1.2.1 k j : ℤ))
          (by simp [(q.1.2.2 j).1]) (Fin.last n), (q.1.2.2 j).2]
        rfl⟩
  left_inv A := by
    ext i j
    have h1 : ((if partialLt A i j.succ = 0 then (0 : Fin 2) else 1 : Fin 2) : ℤ) =
        partialLt A i j.succ := by
      rcases partialLt_eq_zero_or_one A i j.succ with h | h <;> simp [h]
    have h2 : ((if partialLt A i j.castSucc = 0 then (0 : Fin 2) else 1 : Fin 2) : ℤ) =
        partialLt A i j.castSucc := by
      rcases partialLt_eq_zero_or_one A i j.castSucc with h | h <;> simp [h]
    change (((if partialLt A i j.succ = 0 then (0 : Fin 2) else 1 : Fin 2) : ℤ) -
      ((if partialLt A i j.castSucc = 0 then (0 : Fin 2) else 1 : Fin 2) : ℤ)) = A i j
    rw [h1, h2, partialLt_succ_sub]
  right_inv q := by
    have hcast : ∀ a : Fin 2, ((if (a : ℤ) = 0 then (0 : Fin 2) else 1) : Fin 2) = a := fun a ↦ by
      fin_cases a <;> rfl
    ext
    · rename_i i k
      have hs := sum_fin_lt_sub (fun x ↦ (q.1.1.1 i x : ℤ)) (by simp [(q.1.1.2 i).1]) k
      simpa [partialLt, hs] using congrArg Fin.val (hcast (q.1.1.1 i k))
    · rename_i k j
      have hs := sum_fin_lt_sub (fun x ↦ (q.1.2.1 x j : ℤ)) (by simp [(q.1.2.2 j).1]) k
      have hs' : (∑ r : Fin n with r.1 < k.1,
          ((q.1.1.1 r j.succ : ℤ) - (q.1.1.1 r j.castSucc : ℤ))) = (q.1.2.1 k j : ℤ) := by
        simp_rw [q.2 _ j]; exact hs
      simpa [partialLt, transpose_apply, hs'] using congrArg Fin.val (hcast (q.1.2.1 k j))

/-- Expresses `sixVertexPartitionFn n ω u v` as a state sum over boundary-clamped horizontal and
vertical `Fin 2` edge spins, weighted by `vertexWeight`. -/
theorem sixVertexPartitionFn_eq_sum_vertexWeight {R : Type*} [CommRing R] (n : ℕ) (ω : R)
    (u v : Fin n → R) :
    sixVertexPartitionFn n ω u v =
      ∑ H : {H : Fin n → Fin (n + 1) → Fin 2 // ∀ i, H i 0 = 0 ∧ H i (Fin.last n) = 1},
        ∑ V : {V : Fin (n + 1) → Fin n → Fin 2 // ∀ j, V 0 j = 0 ∧ V (Fin.last n) j = 1},
          ∏ i : Fin n, ∏ j : Fin n,
            vertexWeight ω (u i) (v j) (H.1 i j.castSucc) (V.1 i.castSucc j)
              (H.1 i j.succ) (V.1 i.succ j) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_subtype_add_sum_subtype (@IsSpinConserving n)]
  have hnon : (∑ p : {p : HClamped n × VClamped n // ¬ IsSpinConserving p},
      ∏ i : Fin n, ∏ j : Fin n, vertexWeight ω (u i) (v j)
        (p.1.1.1 i j.castSucc) (p.1.2.1 i.castSucc j) (p.1.1.1 i j.succ)
        (p.1.2.1 i.succ j)) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hnot := p.2
    simp only [IsSpinConserving, not_forall] at hnot
    obtain ⟨i₁, j₁, hne₁⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i₁)
      (Finset.prod_eq_zero (Finset.mem_univ j₁) (vertexWeight_of_ne ω (u i₁) (v j₁) hne₁))
  have hsum : (∑ A : AlternatingSignMatrix n, sixVertexWeight ω u v A) =
      ∑ p : {p : HClamped n × VClamped n // IsSpinConserving p},
        ∏ i : Fin n, ∏ j : Fin n,
          vertexWeight ω (u i) (v j) (p.1.1.1 i j.castSucc) (p.1.2.1 i.castSucc j)
            (p.1.1.1 i j.succ) (p.1.2.1 i.succ j) := by
    refine Fintype.sum_equiv (spinEquivASM n) _ _ fun A ↦ ?_
    rw [sixVertexWeight]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [vertexWeight_eq_sixVertexCellWeight ω (u i) (v j) ((spinEquivASM n A).2 i j)]
    have hH_val : ∀ k : Fin (n + 1),
        (((spinEquivASM n A).1.1.1 i k : ℕ) : ℤ) = partialLt A i k := fun k ↦ by
      change ((if partialLt A i k = 0 then (0 : Fin 2) else 1 : Fin 2) : ℤ) = _
      rcases partialLt_eq_zero_or_one A i k with h | h <;> simp [h]
    have hV_val : ∀ k : Fin (n + 1),
        (((spinEquivASM n A).1.2.1 k j : ℕ) : ℤ) = partialLt A.transpose j k := fun k ↦ by
      change ((if partialLt A.transpose j k = 0 then (0 : Fin 2) else 1 : Fin 2) : ℤ) = _
      rcases partialLt_eq_zero_or_one A.transpose j k with h | h <;> simp [h]
    have hrs : (((spinEquivASM n A).1.1.1 i j.castSucc : ℕ) : ℤ) = A.strictRowSum i j := by
      rw [hH_val, partialLt, strictRowSum]; rfl
    have hcs : (((spinEquivASM n A).1.2.1 i.castSucc j : ℕ) : ℤ) = A.strictColSum i j := by
      rw [hV_val, partialLt, strictColSum_eq_transpose, strictRowSum]; rfl
    have ha : (((spinEquivASM n A).1.1.1 i j.succ : ℕ) : ℤ) -
        (((spinEquivASM n A).1.1.1 i j.castSucc : ℕ) : ℤ) = A i j := by
      rw [hH_val, hH_val, partialLt_succ_sub]
    rw [ha, hrs, hcs]
  rw [hnon, add_zero, sixVertexPartitionFn]
  convert hsum using 1

end SpinStateSum

/-! ### 3. Top-Left Degree Bound and Pinching Recursion -/

section DegreeAndPinch

/-- For fixed `u_tail : Fin n → R` and `v : Fin (n + 1) → R`, the map
`x ↦ sixVertexPartitionFn (n + 1) ω (Fin.cons x u_tail) v` is represented by a univariate
polynomial of `natDegree` at most `n`. -/
theorem exists_poly_sixVertexPartitionFn_succ {R : Type*} [CommRing R] (n : ℕ) (ω : R)
    (u_tail : Fin n → R) (v : Fin (n + 1) → R) :
    ∃ P : Polynomial R, P.natDegree ≤ n ∧
      ∀ x : R, P.eval x = sixVertexPartitionFn (n + 1) ω (Fin.cons x u_tail) v := by
  let cellPoly (A : AlternatingSignMatrix (n + 1)) (j : Fin (n + 1)) : Polynomial R :=
    if A 0 j = 1 then Polynomial.C ((ω - ω ^ 2) * v j)
    else if A.strictRowSum 0 j = A.strictColSum 0 j then
      Polynomial.X - Polynomial.C (ω ^ 2 * v j)
    else Polynomial.C (ω ^ 2) * Polynomial.X - Polynomial.C (v j)
  let tailWeight (A : AlternatingSignMatrix (n + 1)) : R :=
    ∏ i : Fin n, ∏ j : Fin (n + 1),
      sixVertexCellWeight ω (u_tail i) (v j)
        (A.strictRowSum i.succ j) (A.strictColSum i.succ j) (A i.succ j)
  refine ⟨∑ A : AlternatingSignMatrix (n + 1),
    Polynomial.C (tailWeight A) * ∏ j : Fin (n + 1), cellPoly A j, ?_, fun x ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun A _ ↦ ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), A 0 j₀ = 1 := by
      by_contra! hno
      have h0 : ∀ j : Fin (n + 1), A 0 j = 0 :=
        fun j ↦ (A.first_row_eq_zero_or_one j).resolve_right (hno j)
      have hs := A.rowSum_eq_one 0
      simp [h0] at hs
    have hj₀_deg : (cellPoly A j₀).natDegree = 0 := by
      dsimp only [cellPoly]
      split_ifs
      exact Polynomial.natDegree_C _
    have hdeg_le_one : ∀ j : Fin (n + 1), (cellPoly A j).natDegree ≤ 1 := fun j ↦ by
      dsimp only [cellPoly]
      split_ifs
      · exact (Polynomial.natDegree_C _).le.trans (Nat.zero_le 1)
      · exact Polynomial.natDegree_sub_le_of_le Polynomial.natDegree_X_le
          ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1))
      · exact Polynomial.natDegree_sub_le_of_le
          (Polynomial.natDegree_le_of_degree_le (Polynomial.degree_C_mul_X_le _))
          ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1))
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hj₀_deg, zero_add]
    refine (Finset.sum_le_sum fun j _ ↦ hdeg_le_one j).trans ?_
    simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
  · have heval : ∀ P : Polynomial R, P.eval x = Polynomial.evalRingHom x P := fun _ ↦ rfl
    simp only [sixVertexPartitionFn]
    simp_rw [heval, map_sum, map_mul, map_prod, ← heval, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [mul_comm (tailWeight A)]
    conv_rhs => rw [sixVertexWeight, Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.cons_zero]
    rcases A.first_row_eq_zero_or_one j with hj | hj
    · dsimp only [cellPoly]
      split_ifs with h1 hrs
      · exact absurd hj (by omega)
      · simp [hj, hrs]
      · have hrs' : A.strictRowSum 0 j ≠ 0 := by simpa using hrs
        rw [hj, strictColSum_zero, sixVertexCellWeight_zero_of_ne _ _ _ hrs']
        simp
    · dsimp only [cellPoly]
      split_ifs
      simp [hj]

private lemma row_zero_succ_eq_zero_of_zero_zero {n : ℕ} (A : AlternatingSignMatrix (n + 1))
    (h00 : A 0 0 = 1) (j : Fin n) : A 0 j.succ = 0 := by
  have hsum : A 0 0 + ∑ k : Fin n, A 0 k.succ = 1 := by
    simpa only [Fin.sum_univ_succ] using A.rowSum_eq_one 0
  have htail : ∑ k : Fin n, A 0 k.succ = 0 := by linarith
  have hnonneg : ∀ k : Fin n, 0 ≤ A 0 k.succ := fun k ↦ by
    rcases A.first_row_eq_zero_or_one k.succ with hk | hk <;> omega
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k).mp htail j (Finset.mem_univ j)

private lemma col_zero_succ_eq_zero_of_zero_zero {n : ℕ} (A : AlternatingSignMatrix (n + 1))
    (h00 : A 0 0 = 1) (i : Fin n) : A i.succ 0 = 0 :=
  A.transpose.row_zero_succ_eq_zero_of_zero_zero h00 i

private lemma sum_le_succ {n : ℕ} (f : Fin (n + 1) → ℤ) (j : Fin n) :
    (∑ k : Fin (n + 1) with k ≤ j.succ, f k) = f 0 + ∑ k' : Fin n with k' ≤ j, f k'.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.zero_le, ite_true, Fin.succ_le_succ_iff, ← Finset.sum_filter]

private lemma dropCornerOne_isAlternatingSign {n : ℕ}
    (A : {A : AlternatingSignMatrix (n + 1) // A 0 0 = 1}) :
    (A.1.toMatrix.submatrix Fin.succ Fin.succ).IsAlternatingSign := by
  have hrow : ∀ i : Fin n, ∑ j : Fin n, A.1 i.succ j.succ = 1 := fun i ↦ by
    have h := A.1.rowSum_eq_one i.succ
    rw [Fin.sum_univ_succ] at h
    have h0 := col_zero_succ_eq_zero_of_zero_zero A.1 A.2 i
    change A.1 i.succ 0 + ∑ j : Fin n, A.1 i.succ j.succ = 1 at h
    omega
  have hcol : ∀ j : Fin n, ∑ i : Fin n, A.1 i.succ j.succ = 1 := fun j ↦ by
    have h := A.1.colSum_eq_one j.succ
    rw [Fin.sum_univ_succ] at h
    have h0 := row_zero_succ_eq_zero_of_zero_zero A.1 A.2 j
    change A.1 0 j.succ + ∑ i : Fin n, A.1 i.succ j.succ = 1 at h
    omega
  refine ⟨fun i j ↦ A.1.entry_mem i.succ j.succ, fun i j ↦ ?_, fun i j ↦ ?_,
    fun i ↦ by simpa [Matrix.submatrix_apply] using hrow i,
    fun j ↦ by simpa [Matrix.submatrix_apply] using hcol j⟩
  · have hp : (∑ k : Fin (n + 1) with k ≤ j.succ, A.1 i.succ k) =
        ∑ j' : Fin n with j' ≤ j, A.1 i.succ j'.succ := by
      rw [sum_le_succ (fun k ↦ A.1 i.succ k) j, col_zero_succ_eq_zero_of_zero_zero A.1 A.2 i,
        zero_add]
    simp_rw [Matrix.submatrix_apply, ← hp]
    exact A.1.partialRowSum_eq_zero_or_one i.succ j.succ
  · have hp : (∑ k : Fin (n + 1) with k ≤ i.succ, A.1 k j.succ) =
        ∑ i' : Fin n with i' ≤ i, A.1 i'.succ j.succ := by
      rw [sum_le_succ (fun k ↦ A.1 k j.succ) i, row_zero_succ_eq_zero_of_zero_zero A.1 A.2 j,
        zero_add]
    simp_rw [Matrix.submatrix_apply, ← hp]
    exact A.1.partialColSum_eq_zero_or_one i.succ j.succ

private lemma padCornerOneMatrix_row_props {n : ℕ} (B : AlternatingSignMatrix n) :
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i
    (∀ i j : Fin (n + 1),
      (∑ j' : Fin (n + 1) with j' ≤ j, M i j') = 0 ∨
      (∑ j' : Fin (n + 1) with j' ≤ j, M i j') = 1) ∧
    (∀ i : Fin (n + 1), ∑ j : Fin (n + 1), M i j = 1) := by
  intro M
  have hs0 : Finset.univ.filter (fun k : Fin (n + 1) ↦ k ≤ 0) = {0} := by ext; simp
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.cases (fun j ↦ ?_) (fun i' j ↦ ?_) i j
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [hs0, Finset.sum_singleton]; simp [M]
      · rw [sum_le_succ (fun k ↦ M 0 k) j']; simp [M]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [hs0, Finset.sum_singleton]; simp [M]
      · rw [sum_le_succ (fun k ↦ M i'.succ k) j']
        simp only [M, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_add]
        exact B.partialRowSum_eq_zero_or_one i' j'
  · refine Fin.cases ?_ (fun i' ↦ ?_) i
    · rw [Fin.sum_univ_succ]; simp [M]
    · rw [Fin.sum_univ_succ]; simp [M, B.rowSum_eq_one i']

private lemma padCornerOne_isAlternatingSign {n : ℕ} (B : AlternatingSignMatrix n) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i).IsAlternatingSign := by
  let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i
  let M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ B.transpose i' j') j) i
  change M₁.IsAlternatingSign
  have hr := padCornerOneMatrix_row_props B
  have hc := padCornerOneMatrix_row_props B.transpose
  have hT : ∀ i j : Fin (n + 1), M₁ i j = M₂ j i := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> rfl
  refine ⟨fun i j ↦ ?_, hr.1, fun i j ↦ ?_, hr.2, fun j ↦ ?_⟩
  · refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · right; right; simp [M₁]
    · right; left; simp [M₁]
    · right; left; simp [M₁]
    · exact B.entry_mem i' j'
  · have hsum : (∑ i' : Fin (n + 1) with i' ≤ i, M₁ i' j) =
        ∑ i' : Fin (n + 1) with i' ≤ i, M₂ j i' :=
      Finset.sum_congr rfl fun i' _ ↦ hT i' j
    change (∑ i' : Fin (n + 1) with i' ≤ i, M₁ i' j) = 0 ∨
      (∑ i' : Fin (n + 1) with i' ≤ i, M₁ i' j) = 1
    rw [hsum]
    exact hc.1 j i
  · have hsum : ∑ i : Fin (n + 1), M₁ i j = ∑ i : Fin (n + 1), M₂ j i :=
      Finset.sum_congr rfl fun i _ ↦ hT i j
    change ∑ i : Fin (n + 1), M₁ i j = 1
    rw [hsum]
    exact hc.2 j

/-- Canonical bijection between `(n + 1) × (n + 1)` alternating sign matrices with top-left
entry `1` and `n × n` alternating sign matrices (obtained by deleting row `0` and column `0`). -/
def cornerOneEquiv (n : ℕ) :
    {A : AlternatingSignMatrix (n + 1) // A 0 0 = 1} ≃ AlternatingSignMatrix n where
  toFun A := ⟨A.1.toMatrix.submatrix Fin.succ Fin.succ, by exact dropCornerOne_isAlternatingSign A⟩
  invFun B := ⟨⟨Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i,
    by exact padCornerOne_isAlternatingSign B⟩, rfl⟩
  left_inv A := by
    ext i j
    refine Fin.cases (Fin.cases A.2.symm (fun j' ↦ ?_) j)
      (fun i' ↦ Fin.cases ?_ (fun j' ↦ rfl) j) i
    · exact (row_zero_succ_eq_zero_of_zero_zero A.1 A.2 j').symm
    · exact (col_zero_succ_eq_zero_of_zero_zero A.1 A.2 i').symm
  right_inv B := by ext i j; rfl

theorem cornerOneEquiv_def (n : ℕ) (A : {A : AlternatingSignMatrix (n + 1) // A 0 0 = 1})
    (i j : Fin n) : cornerOneEquiv n A i j = A.1 i.succ j.succ := rfl

@[simp, grind =]
theorem cornerOneEquiv_apply {n : ℕ} (A : {A : AlternatingSignMatrix (n + 1) // A 0 0 = 1})
    (i j : Fin n) : cornerOneEquiv n A i j = A.1 i.succ j.succ := rfl

@[simp, grind =]
theorem cornerOneEquiv_symm_zero_zero {n : ℕ} (B : AlternatingSignMatrix n) :
    ((cornerOneEquiv n).symm B).1 0 0 = 1 := rfl

@[simp, grind =]
theorem cornerOneEquiv_symm_zero_succ {n : ℕ} (B : AlternatingSignMatrix n) (j : Fin n) :
    ((cornerOneEquiv n).symm B).1 0 j.succ = 0 := rfl

@[simp, grind =]
theorem cornerOneEquiv_symm_succ_zero {n : ℕ} (B : AlternatingSignMatrix n) (i : Fin n) :
    ((cornerOneEquiv n).symm B).1 i.succ 0 = 0 := rfl

@[simp, grind =]
theorem cornerOneEquiv_symm_succ_succ {n : ℕ} (B : AlternatingSignMatrix n) (i j : Fin n) :
    ((cornerOneEquiv n).symm B).1 i.succ j.succ = B i j := rfl

private lemma filter_lt_succ {n : ℕ} (k : Fin n) :
    Finset.univ.filter (· < k.succ) =
      insert 0 ((Finset.univ.filter (· < k)).map (Fin.succEmb n)) := by
  ext m; refine Fin.cases (by simp) (fun m' ↦ by simp [Fin.succEmb, Fin.succ_lt_succ_iff]) m

/-- **Top-left pinching recursion.** When `ω ^ 2 + ω + 1 = 0` and `u 0 = ω ^ 2 * v₀`, only
alternating sign matrices with `A 0 0 = 1` contribute to `sixVertexPartitionFn (n + 1)`, factoring
out the boundary weights times `sixVertexPartitionFn n ω u v`. -/
theorem sixVertexPartitionFn_pinch {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) (u : Fin n → R) (v₀ : R) (v : Fin n → R) :
    sixVertexPartitionFn (n + 1) ω (Fin.cons (ω ^ 2 * v₀) u) (Fin.cons v₀ v) =
      ((ω - ω ^ 2) * v₀) * (∏ j : Fin n, (ω * v₀ - v j)) *
        (∏ i : Fin n, (ω ^ 2 * u i - v₀)) * sixVertexPartitionFn n ω u v := by
  have hω4 : ω ^ 4 = ω := by linear_combination ω * (ω - 1) * hω
  have hweight_zero : ∀ A : AlternatingSignMatrix (n + 1), A 0 0 ≠ 1 →
      sixVertexWeight ω (Fin.cons (ω ^ 2 * v₀) u) (Fin.cons v₀ v) A = 0 := by
    intro A hne
    have h00 : A 0 0 = 0 := (A.first_row_eq_zero_or_one 0).resolve_right hne
    rw [sixVertexWeight, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [h00]
  have hsum_sub : sixVertexPartitionFn (n + 1) ω (Fin.cons (ω ^ 2 * v₀) u) (Fin.cons v₀ v) =
      ∑ A : {A : AlternatingSignMatrix (n + 1) // A 0 0 = 1},
        sixVertexWeight ω (Fin.cons (ω ^ 2 * v₀) u) (Fin.cons v₀ v) A.1 := by
    rw [sixVertexPartitionFn, ← Fintype.sum_subtype_add_sum_subtype
      (fun A : AlternatingSignMatrix (n + 1) ↦ A 0 0 = 1)]
    have hzero : (∑ A : {A : AlternatingSignMatrix (n + 1) // ¬ A 0 0 = 1},
        sixVertexWeight ω (Fin.cons (ω ^ 2 * v₀) u) (Fin.cons v₀ v) A.1) = 0 :=
      Finset.sum_eq_zero fun A _ ↦ hweight_zero A.1 A.2
    rw [hzero, add_zero]
  have hterm : ∀ A : {A : AlternatingSignMatrix (n + 1) // A 0 0 = 1},
      sixVertexWeight ω (Fin.cons (ω ^ 2 * v₀) u) (Fin.cons v₀ v) A.1 =
        ((ω - ω ^ 2) * v₀) * (∏ j : Fin n, (ω * v₀ - v j)) *
          (∏ i : Fin n, (ω ^ 2 * u i - v₀)) *
          sixVertexWeight ω u v (cornerOneEquiv n A) := by
    intro A
    have hrow0 : ∀ j : Fin n, A.1 0 j.succ = 0 := row_zero_succ_eq_zero_of_zero_zero A.1 A.2
    have hcol0 : ∀ i : Fin n, A.1 i.succ 0 = 0 := col_zero_succ_eq_zero_of_zero_zero A.1 A.2
    have hrs0 : ∀ j : Fin n, A.1.strictRowSum 0 j.succ = 1 := fun j ↦ by
      rw [strictRowSum, filter_lt_succ, Finset.sum_insert (by simp), Finset.sum_map]
      simp [A.2, hrow0]
    have hcs0 : ∀ i : Fin n, A.1.strictColSum i.succ 0 = 1 := fun i ↦ by
      rw [strictColSum, filter_lt_succ, Finset.sum_insert (by simp), Finset.sum_map]
      simp [A.2, hcol0]
    have hrs_in : ∀ i j : Fin n,
        A.1.strictRowSum i.succ j.succ = (cornerOneEquiv n A).strictRowSum i j := fun i j ↦ by
      rw [strictRowSum, filter_lt_succ, Finset.sum_insert (by simp), Finset.sum_map]
      simp only [Fin.succEmb, Function.Embedding.coeFn_mk, hcol0 i, zero_add]
      rfl
    have hcs_in : ∀ i j : Fin n,
        A.1.strictColSum i.succ j.succ = (cornerOneEquiv n A).strictColSum i j := fun i j ↦ by
      rw [strictColSum, filter_lt_succ, Finset.sum_insert (by simp), Finset.sum_map]
      simp only [Fin.succEmb, Function.Embedding.coeFn_mk, hrow0 j, zero_add]
      rfl
    rw [sixVertexWeight, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.prod_mul_distrib]
    have h00_w : sixVertexCellWeight ω (ω ^ 2 * v₀) v₀
        (A.1.strictRowSum 0 0) (A.1.strictColSum 0 0) (A.1 0 0) = (ω - ω ^ 2) * v₀ := by
      simp only [A.2, sixVertexCellWeight_one]
    have htop : (∏ j : Fin n, sixVertexCellWeight ω (ω ^ 2 * v₀) (v j)
        (A.1.strictRowSum 0 j.succ) (A.1.strictColSum 0 j.succ) (A.1 0 j.succ)) =
        ∏ j : Fin n, (ω * v₀ - v j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hrow0 j, hrs0 j, strictColSum_zero, sixVertexCellWeight_zero_of_ne _ _ _ (by decide)]
      calc ω ^ 2 * (ω ^ 2 * v₀) - v j = ω ^ 4 * v₀ - v j := by ring
        _ = ω * v₀ - v j := by rw [hω4]
    have hleft : (∏ i : Fin n, sixVertexCellWeight ω (u i) v₀
        (A.1.strictRowSum i.succ 0) (A.1.strictColSum i.succ 0) (A.1 i.succ 0)) =
        ∏ i : Fin n, (ω ^ 2 * u i - v₀) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hcol0 i, strictRowSum_zero, hcs0 i, sixVertexCellWeight_zero_of_ne _ _ _ (by decide)]
    have hbulk : (∏ i : Fin n, ∏ j : Fin n, sixVertexCellWeight ω (u i) (v j)
        (A.1.strictRowSum i.succ j.succ) (A.1.strictColSum i.succ j.succ)
        (A.1 i.succ j.succ)) = sixVertexWeight ω u v (cornerOneEquiv n A) := by
      rw [sixVertexWeight]
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hrs_in i j, hcs_in i j, cornerOneEquiv_apply]
    rw [h00_w, htop, hleft, hbulk]; ring
  rw [hsum_sub]
  simp_rw [hterm, ← Finset.mul_sum]
  exact congrArg (((ω - ω ^ 2) * v₀) * (∏ j : Fin n, (ω * v₀ - v j)) *
    (∏ i : Fin n, (ω ^ 2 * u i - v₀)) * ·)
    (Fintype.sum_equiv (cornerOneEquiv n) _ (fun B ↦ sixVertexWeight ω u v B) fun _ ↦ rfl)

end DegreeAndPinch

end AlternatingSignMatrix
