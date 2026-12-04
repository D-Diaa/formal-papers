module

public import PaperLib.Combinatorics.AlternatingSignMatrix.SixVertex

/-!
# Column Yang–Baxter Symmetry and Homogeneous Six-Vertex Evaluation

This module establishes the column spectral-parameter symmetry and homogeneous all-ones evaluation
for the six-vertex partition function `AlternatingSignMatrix.sixVertexPartitionFn`:

1. **Local Yang–Baxter star–triangle equation and column permutation symmetry**:
   `AlternatingSignMatrix.colRMatrix` defines the $4 \times 4$ column-intertwining $R$-matrix,
   `AlternatingSignMatrix.col_yang_baxter` proves the local star–triangle intertwining equation for
   adjacent columns under `ω ^ 2 + ω + 1 = 0`, vertical telescoping along a two-column transfer
   strip with domain-wall boundary spins $(0, 0)$ at the top and $(1, 1)$ at the bottom proves
   adjacent-column commutation up to the linear factor `ω * v₁ - ω ^ 2 * v₂`, and universal
   polynomial cancellation lifts adjacent swaps to arbitrary permutations `σ : Equiv.Perm (Fin n)`
   over any integral domain (`AlternatingSignMatrix.sixVertexPartitionFn_perm_right`).
2. **Parity of asymmetric zeros and uniform homogeneous evaluation**:
   `AlternatingSignMatrix.asymZeroCount` and `AlternatingSignMatrix.symZeroCount` partition the zero
   entries of an alternating sign matrix according to equality of strict incoming row and column
   sums; `AlternatingSignMatrix.even_asymZeroCount` proves that `A.asymZeroCount` is always even;
   and `AlternatingSignMatrix.sixVertexWeight_ones` and
   `AlternatingSignMatrix.sixVertexPartitionFn_ones` deduce that every `A : AlternatingSignMatrix n`
   has identical weight `(ω - ω ^ 2) ^ n * 3 ^ n.choose 2 * (-ω ^ 2) ^ n.choose 2` at `u = 1, v = 1`
   whenever `ω ^ 2 + ω + 1 = 0`.

## Main declarations

* `AlternatingSignMatrix.colRMatrix`, `AlternatingSignMatrix.colRMatrix_def`,
  `AlternatingSignMatrix.colRMatrix_zero_zero`, `AlternatingSignMatrix.colRMatrix_one_one`:
  column-intertwining $R$-matrix and its domain-wall boundary specializations.
* `AlternatingSignMatrix.col_yang_baxter`: local column Yang–Baxter star–triangle identity under
  `ω ^ 2 + ω + 1 = 0`.
* `AlternatingSignMatrix.sixVertexPartitionFn_perm_right`: full permutation symmetry of
  `sixVertexPartitionFn n ω u v` in the column parameters `v` over any commutative integral domain
  with `ω ^ 2 + ω + 1 = 0`.
* `AlternatingSignMatrix.asymZeroCount`, `AlternatingSignMatrix.symZeroCount`,
  `AlternatingSignMatrix.even_asymZeroCount`: symmetric/asymmetric zero counts and evenness of
  asymmetric zeros.
* `AlternatingSignMatrix.sixVertexWeight_ones`, `AlternatingSignMatrix.sixVertexPartitionFn_ones`:
  uniform homogeneous matrix weight and partition function evaluation at `u = 1, v = 1`.
-/

@[expose] public section

namespace AlternatingSignMatrix

/-! ### 1. Column Yang–Baxter Equation and Spectral-Parameter Symmetry -/

section YangBaxter

/-- Column-intertwining `R`-matrix for the six-vertex model. -/
def colRMatrix {R : Type*} [CommRing R] (ω v₁ v₂ : R) (t₁ t₂ m₁ m₂ : Fin 2) : R :=
  if (t₁ = 0 ∧ t₂ = 0 ∧ m₁ = 0 ∧ m₂ = 0) ∨ (t₁ = 1 ∧ t₂ = 1 ∧ m₁ = 1 ∧ m₂ = 1) then
    ω * v₁ - ω ^ 2 * v₂
  else if (t₁ = 0 ∧ t₂ = 1 ∧ m₁ = 0 ∧ m₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0 ∧ m₁ = 1 ∧ m₂ = 0) then
    v₁ - v₂
  else if t₁ = 0 ∧ t₂ = 1 ∧ m₁ = 1 ∧ m₂ = 0 then
    (ω - ω ^ 2) * v₁
  else if t₁ = 1 ∧ t₂ = 0 ∧ m₁ = 0 ∧ m₂ = 1 then
    (ω - ω ^ 2) * v₂
  else 0

theorem colRMatrix_def {R : Type*} [CommRing R] (ω v₁ v₂ : R) (t₁ t₂ m₁ m₂ : Fin 2) :
    colRMatrix ω v₁ v₂ t₁ t₂ m₁ m₂ =
      if (t₁ = 0 ∧ t₂ = 0 ∧ m₁ = 0 ∧ m₂ = 0) ∨ (t₁ = 1 ∧ t₂ = 1 ∧ m₁ = 1 ∧ m₂ = 1) then
        ω * v₁ - ω ^ 2 * v₂
      else if (t₁ = 0 ∧ t₂ = 1 ∧ m₁ = 0 ∧ m₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0 ∧ m₁ = 1 ∧ m₂ = 0) then
        v₁ - v₂
      else if t₁ = 0 ∧ t₂ = 1 ∧ m₁ = 1 ∧ m₂ = 0 then
        (ω - ω ^ 2) * v₁
      else if t₁ = 1 ∧ t₂ = 0 ∧ m₁ = 0 ∧ m₂ = 1 then
        (ω - ω ^ 2) * v₂
      else 0 := rfl

@[simp, grind =]
theorem colRMatrix_zero_zero {R : Type*} [CommRing R] (ω v₁ v₂ : R) (m₁ m₂ : Fin 2) :
    colRMatrix ω v₁ v₂ 0 0 m₁ m₂ = if m₁ = 0 ∧ m₂ = 0 then ω * v₁ - ω ^ 2 * v₂ else 0 := by
  fin_cases m₁ <;> fin_cases m₂ <;> simp [colRMatrix]

@[simp, grind =]
theorem colRMatrix_one_one {R : Type*} [CommRing R] (ω v₁ v₂ : R) (m₁ m₂ : Fin 2) :
    colRMatrix ω v₁ v₂ m₁ m₂ 1 1 = if m₁ = 1 ∧ m₂ = 1 then ω * v₁ - ω ^ 2 * v₂ else 0 := by
  fin_cases m₁ <;> fin_cases m₂ <;> simp [colRMatrix]

/-- **Column Yang–Baxter identity.** Under `ω ^ 2 + ω + 1 = 0`, intertwining two adjacent
six-vertex columns by `colRMatrix ω v₁ v₂` swaps their column parameters `v₁` and `v₂`. -/
theorem col_yang_baxter {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (u v₁ v₂ : R) (l r t₁ t₂ b₁ b₂ : Fin 2) :
    (∑ m₁ : Fin 2, ∑ m₂ : Fin 2, ∑ c : Fin 2,
      colRMatrix ω v₁ v₂ t₁ t₂ m₁ m₂ * vertexWeight ω u v₁ l m₁ c b₁ *
        vertexWeight ω u v₂ c m₂ r b₂) =
    ∑ m₁ : Fin 2, ∑ m₂ : Fin 2, ∑ c : Fin 2,
      vertexWeight ω u v₂ l t₂ c m₂ * vertexWeight ω u v₁ c t₁ r m₁ *
        colRMatrix ω v₁ v₂ m₁ m₂ b₁ b₂ := by
  have hsq : ω ^ 2 = -1 - ω := by linear_combination hω
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h4 : ω ^ 4 = ω := by linear_combination ω * (ω - 1) * hω
  fin_cases l <;> fin_cases r <;> fin_cases t₁ <;> fin_cases t₂ <;>
    fin_cases b₁ <;> fin_cases b₂ <;>
    simp only [Fin.sum_univ_two, vertexWeight_def, sixVertexCellWeight_def, colRMatrix_def,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      and_self, and_true, true_and, and_false, false_and, or_self, or_false, false_or, ite_true,
      ite_false, zero_mul, mul_zero, add_zero, zero_add, sub_self, sub_zero, zero_sub,
      Int.reduceNeg, Int.reduceEq, one_ne_zero, zero_ne_one, neg_eq_zero, hsq] <;>
    ring_nf <;> simp only [h4, h3, hsq] <;> ring

private lemma sum2_comm {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (f : α → α → β → β → R) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂) = ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ := by
  conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
  exact Finset.sum_comm

private def stripRow {R : Type*} [CommRing R] (ω u v₁ v₂ : R) (l r t₁ t₂ b₁ b₂ : Fin 2) : R :=
  ∑ c : Fin 2, vertexWeight ω u v₁ l t₁ c b₁ * vertexWeight ω u v₂ c t₂ r b₂

private lemma col_yang_baxter_strip {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (u v₁ v₂ : R) (l r t₁ t₂ b₁ b₂ : Fin 2) :
    (∑ m₁ : Fin 2, ∑ m₂ : Fin 2,
      colRMatrix ω v₁ v₂ t₁ t₂ m₁ m₂ * stripRow ω u v₁ v₂ l r m₁ m₂ b₁ b₂) =
    ∑ m₁ : Fin 2, ∑ m₂ : Fin 2,
      stripRow ω u v₂ v₁ l r t₂ t₁ m₂ m₁ * colRMatrix ω v₁ v₂ m₁ m₂ b₁ b₂ := by
  simpa only [stripRow, Finset.mul_sum, Finset.sum_mul, mul_assoc] using
    col_yang_baxter hω u v₁ v₂ l r t₁ t₂ b₁ b₂

private def twoColStrip {R : Type*} [CommRing R] :
    ∀ m : ℕ, R → (Fin m → R) → R → R → (Fin m → Fin 2) → (Fin m → Fin 2) →
      Fin 2 → Fin 2 → Fin 2 → Fin 2 → R
  | 0, _, _, _, _, _, _, t₁, t₂, b₁, b₂ => if t₁ = b₁ ∧ t₂ = b₂ then 1 else 0
  | m + 1, ω, u, v₁, v₂, l, r, t₁, t₂, b₁, b₂ =>
      ∑ s₁ : Fin 2, ∑ s₂ : Fin 2,
        stripRow ω (u 0) v₁ v₂ (l 0) (r 0) t₁ t₂ s₁ s₂ *
          twoColStrip m ω (fun i ↦ u i.succ) v₁ v₂ (fun i ↦ l i.succ) (fun i ↦ r i.succ)
            s₁ s₂ b₁ b₂

private lemma twoColStrip_yang_baxter {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    ∀ (m : ℕ) (u : Fin m → R) (v₁ v₂ : R) (l r : Fin m → Fin 2) (t₁ t₂ b₁ b₂ : Fin 2),
      (∑ m₁ : Fin 2, ∑ m₂ : Fin 2,
        colRMatrix ω v₁ v₂ t₁ t₂ m₁ m₂ * twoColStrip m ω u v₁ v₂ l r m₁ m₂ b₁ b₂) =
      ∑ m₁ : Fin 2, ∑ m₂ : Fin 2,
        twoColStrip m ω u v₂ v₁ l r t₂ t₁ m₂ m₁ * colRMatrix ω v₁ v₂ m₁ m₂ b₁ b₂
  | 0, _, _, _, _, _, t₁, t₂, b₁, b₂ => by
    fin_cases t₁ <;> fin_cases t₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [twoColStrip, Fin.sum_univ_two]
  | m + 1, u, v₁, v₂, l, r, t₁, t₂, b₁, b₂ => by
    let u' := fun i : Fin m ↦ u i.succ
    let l' := fun i : Fin m ↦ l i.succ
    let r' := fun i : Fin m ↦ r i.succ
    simp only [twoColStrip]
    calc
      (∑ m₁, ∑ m₂, colRMatrix ω v₁ v₂ t₁ t₂ m₁ m₂ *
          ∑ s₁, ∑ s₂, stripRow ω (u 0) v₁ v₂ (l 0) (r 0) m₁ m₂ s₁ s₂ *
            twoColStrip m ω u' v₁ v₂ l' r' s₁ s₂ b₁ b₂)
        = ∑ s₁, ∑ s₂,
            (∑ m₁, ∑ m₂, colRMatrix ω v₁ v₂ t₁ t₂ m₁ m₂ *
              stripRow ω (u 0) v₁ v₂ (l 0) (r 0) m₁ m₂ s₁ s₂) *
            twoColStrip m ω u' v₁ v₂ l' r' s₁ s₂ b₁ b₂ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact sum2_comm _
      _ = ∑ s₁, ∑ s₂,
            (∑ p₁, ∑ p₂, stripRow ω (u 0) v₂ v₁ (l 0) (r 0) t₂ t₁ p₂ p₁ *
              colRMatrix ω v₁ v₂ p₁ p₂ s₁ s₂) *
            twoColStrip m ω u' v₁ v₂ l' r' s₁ s₂ b₁ b₂ := by
          simp_rw [col_yang_baxter_strip hω]
      _ = ∑ p₁, ∑ p₂, stripRow ω (u 0) v₂ v₁ (l 0) (r 0) t₂ t₁ p₂ p₁ *
            (∑ s₁, ∑ s₂, colRMatrix ω v₁ v₂ p₁ p₂ s₁ s₂ *
              twoColStrip m ω u' v₁ v₂ l' r' s₁ s₂ b₁ b₂) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact sum2_comm _
      _ = ∑ p₁, ∑ p₂, stripRow ω (u 0) v₂ v₁ (l 0) (r 0) t₂ t₁ p₂ p₁ *
            (∑ m₁, ∑ m₂, twoColStrip m ω u' v₂ v₁ l' r' p₂ p₁ m₂ m₁ *
              colRMatrix ω v₁ v₂ m₁ m₂ b₁ b₂) := by
          simp_rw [twoColStrip_yang_baxter hω m u' v₁ v₂ l' r']
      _ = ∑ m₁, ∑ m₂,
            (∑ p₁, ∑ p₂, stripRow ω (u 0) v₂ v₁ (l 0) (r 0) t₂ t₁ p₁ p₂ *
              twoColStrip m ω u' v₂ v₁ l' r' p₁ p₂ m₂ m₁) *
            colRMatrix ω v₁ v₂ m₁ m₂ b₁ b₂ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [sum2_comm]
          refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
          exact Finset.sum_comm

private lemma twoColStrip_swap_clamped {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (m : ℕ) (u : Fin m → R) (v₁ v₂ : R) (l r : Fin m → Fin 2) :
    (ω * v₁ - ω ^ 2 * v₂) * twoColStrip m ω u v₁ v₂ l r 0 0 1 1 =
      (ω * v₁ - ω ^ 2 * v₂) * twoColStrip m ω u v₂ v₁ l r 0 0 1 1 := by
  have h := twoColStrip_yang_baxter hω m u v₁ v₂ l r 0 0 1 1
  simpa [Fin.sum_univ_two, mul_comm] using h

private abbrev HClamped (n : ℕ) :=
  {H : Fin n → Fin (n + 1) → Fin 2 // ∀ i, H i 0 = 0 ∧ H i (Fin.last n) = 1}

private abbrev VClamped (n : ℕ) :=
  {V : Fin (n + 1) → Fin n → Fin 2 // ∀ j, V 0 j = 0 ∧ V (Fin.last n) j = 1}

private abbrev ClampedVec (m : ℕ) (t b : Fin 2) :=
  {w : Fin (m + 1) → Fin 2 // w 0 = t ∧ w (Fin.last m) = b}

private def clampedVecSuccEquiv (m : ℕ) (t b : Fin 2) :
    ClampedVec (m + 1) t b ≃ Σ s : Fin 2, ClampedVec m s b where
  toFun w := ⟨w.1 1, ⟨fun i ↦ w.1 i.succ, rfl, w.2.2⟩⟩
  invFun sw := ⟨Fin.cons t sw.2.1, ⟨by simp, by
    have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
    rw [hlast, Fin.cons_succ]; exact sw.2.2.2⟩⟩
  left_inv w := Subtype.ext (funext fun i ↦ Fin.cases w.2.1.symm (fun _ ↦ rfl) i)
  right_inv sw := by rcases sw with ⟨s, ⟨w', rfl, hwn⟩⟩; rfl

private def funFinSuccEquiv (m : ℕ) (α : Type*) : (Fin (m + 1) → α) ≃ α × (Fin m → α) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by ext <;> rfl

private lemma funFinSuccEquiv_symm_apply (m : ℕ) (α : Type*) (p : α × (Fin m → α)) :
    (funFinSuccEquiv m α).symm p = Fin.cons p.1 p.2 := rfl

private lemma twoColStrip_eq_sum {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (ω : R) (u : Fin m → R) (v₁ v₂ : R) (l r : Fin m → Fin 2) (t₁ t₂ b₁ b₂ : Fin 2),
      twoColStrip m ω u v₁ v₂ l r t₁ t₂ b₁ b₂ =
        ∑ c : Fin m → Fin 2, ∑ w₁ : ClampedVec m t₁ b₁, ∑ w₂ : ClampedVec m t₂ b₂,
          ∏ i : Fin m,
            vertexWeight ω (u i) v₁ (l i) (w₁.1 i.castSucc) (c i) (w₁.1 i.succ) *
            vertexWeight ω (u i) v₂ (c i) (w₂.1 i.castSucc) (r i) (w₂.1 i.succ)
  | 0, _, _, _, _, _, _, t₁, t₂, b₁, b₂ => by
    have hcard : ∀ t b : Fin 2,
        (Fintype.card (ClampedVec 0 t b) : R) = if t = b then 1 else 0 := by
      intro t b; by_cases h : t = b
      · subst h
        have : Unique (ClampedVec 0 t t) :=
          ⟨⟨⟨fun _ ↦ t, rfl, rfl⟩⟩, fun w ↦ Subtype.ext <| funext fun i ↦ Fin.eq_zero i ▸ w.2.1⟩
        simp
      · have : IsEmpty (ClampedVec 0 t b) := ⟨fun w ↦ h (w.2.1.symm.trans w.2.2)⟩
        simp [h]
    by_cases h1 : t₁ = b₁ <;> by_cases h2 : t₂ = b₂ <;>
      simp [twoColStrip, hcard, h1, h2]
  | m + 1, ω, u, v₁, v₂, l, r, t₁, t₂, b₁, b₂ => by
    rw [twoColStrip]
    simp_rw [twoColStrip_eq_sum m ω]
    conv_lhs => arg 2; ext s₁; arg 2; ext s₂; rw [Finset.mul_sum]
    conv_lhs => arg 2; ext s₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [← (funFinSuccEquiv m (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ c₀ : Fin 2, ∀ c' : Fin m → Fin 2,
        (∑ w₁ : ClampedVec (m + 1) t₁ b₁, ∑ w₂ : ClampedVec (m + 1) t₂ b₂,
          ∏ i : Fin (m + 1),
            vertexWeight ω (u i) v₁ (l i) (w₁.1 i.castSucc)
              (Fin.cons (α := fun _ ↦ Fin 2) c₀ c' i) (w₁.1 i.succ) *
            vertexWeight ω (u i) v₂ (Fin.cons (α := fun _ ↦ Fin 2) c₀ c' i)
              (w₂.1 i.castSucc) (r i) (w₂.1 i.succ)) =
        ∑ s₁ : Fin 2, ∑ s₂ : Fin 2,
          (vertexWeight ω (u 0) v₁ (l 0) t₁ c₀ s₁ * vertexWeight ω (u 0) v₂ c₀ t₂ (r 0) s₂) *
          ∑ w₁' : ClampedVec m s₁ b₁, ∑ w₂' : ClampedVec m s₂ b₂,
            ∏ i : Fin m,
              vertexWeight ω (u i.succ) v₁ (l i.succ) (w₁'.1 i.castSucc) (c' i) (w₁'.1 i.succ) *
              vertexWeight ω (u i.succ) v₂ (c' i) (w₂'.1 i.castSucc) (r i.succ)
                (w₂'.1 i.succ) := by
      intro c₀ c'
      rw [← (clampedVecSuccEquiv m t₁ b₁).symm.sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.sum_comm, ← (clampedVecSuccEquiv m t₂ b₂).symm.sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₁' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂' _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp [clampedVecSuccEquiv, Fin.castSucc_succ, w₁'.2.1, w₂'.2.1]
    simp_rw [funFinSuccEquiv_symm_apply, hstep]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have hswap : ∀ s₁ s₂ : Fin 2,
        stripRow ω (u 0) v₁ v₂ (l 0) (r 0) t₁ t₂ s₁ s₂ *
          (∑ w₁' : ClampedVec m s₁ b₁, ∑ w₂' : ClampedVec m s₂ b₂,
            ∏ i : Fin m,
              vertexWeight ω (u i.succ) v₁ (l i.succ) (w₁'.1 i.castSucc) (c' i) (w₁'.1 i.succ) *
              vertexWeight ω (u i.succ) v₂ (c' i) (w₂'.1 i.castSucc) (r i.succ)
                (w₂'.1 i.succ)) =
        ∑ c₀ : Fin 2,
          (vertexWeight ω (u 0) v₁ (l 0) t₁ c₀ s₁ * vertexWeight ω (u 0) v₂ c₀ t₂ (r 0) s₂) *
          (∑ w₁' : ClampedVec m s₁ b₁, ∑ w₂' : ClampedVec m s₂ b₂,
            ∏ i : Fin m,
              vertexWeight ω (u i.succ) v₁ (l i.succ) (w₁'.1 i.castSucc) (c' i) (w₁'.1 i.succ) *
              vertexWeight ω (u i.succ) v₂ (c' i) (w₂'.1 i.castSucc) (r i.succ)
                (w₂'.1 i.succ)) := fun s₁ s₂ ↦ by
      rw [stripRow, Finset.sum_mul]
    simp_rw [hswap]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private abbrev HRest {n : ℕ} (k : Fin n) :=
  {H' : Fin (n + 1) → {x : Fin (n + 2) // x ≠ k.castSucc.succ} → Fin 2 //
    ∀ i, H' i ⟨0, by simp [Fin.ext_iff]⟩ = 0 ∧
         H' i ⟨Fin.last (n + 1), by simp [Fin.ext_iff]; omega⟩ = 1}

private abbrev VRest {n : ℕ} (k : Fin n) :=
  {V' : Fin (n + 2) → {j : Fin (n + 1) // j ≠ k.castSucc ∧ j ≠ k.succ} → Fin 2 //
    ∀ j, V' 0 j = 0 ∧ V' (Fin.last (n + 1)) j = 1}

private def splitHEdgeEquiv {n : ℕ} (k : Fin n) :
    HClamped (n + 1) ≃ (Fin (n + 1) → Fin 2) × HRest k where
  toFun H := (fun i ↦ H.1 i k.castSucc.succ, ⟨fun i x ↦ H.1 i x.1, fun i ↦ H.2 i⟩)
  invFun p :=
    ⟨fun i x ↦ if hx : x = k.castSucc.succ then p.1 i else p.2.1 i ⟨x, hx⟩,
      fun i ↦ ⟨by simp [Fin.ext_iff, (p.2.2 i).1], by
        have hne : Fin.last (n + 1) ≠ k.castSucc.succ := by simp [Fin.ext_iff]; omega
        simp [hne, (p.2.2 i).2]⟩⟩
  left_inv H := by ext i x; by_cases hx : x = k.castSucc.succ <;> simp [hx]
  right_inv p := by ext i x <;> [simp; simp [x.2]]

private def splitVColsEquiv {n : ℕ} (k : Fin n) :
    VClamped (n + 1) ≃ (ClampedVec (n + 1) 0 1 × ClampedVec (n + 1) 0 1) × VRest k where
  toFun V :=
    ((⟨fun i ↦ V.1 i k.castSucc, V.2 k.castSucc⟩, ⟨fun i ↦ V.1 i k.succ, V.2 k.succ⟩),
     ⟨fun i j ↦ V.1 i j.1, fun j ↦ V.2 j.1⟩)
  invFun p :=
    ⟨fun i j ↦ if hj1 : j = k.castSucc then p.1.1.1 i
        else if hj2 : j = k.succ then p.1.2.1 i else p.2.1 i ⟨j, hj1, hj2⟩,
      fun j ↦ by
        have hne : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne.symm
        by_cases hj1 : j = k.castSucc
        · simp [hj1, p.1.1.2.1, p.1.1.2.2]
        · by_cases hj2 : j = k.succ
          · simp [hj2, hne, p.1.2.2.1, p.1.2.2.2]
          · simp [hj1, hj2, (p.2.2 ⟨j, hj1, hj2⟩).1, (p.2.2 ⟨j, hj1, hj2⟩).2]⟩
  left_inv V := by
    have hne : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne.symm
    ext i j
    by_cases hj1 : j = k.castSucc
    · simp [hj1]
    · by_cases hj2 : j = k.succ
      · simp [hj2, hne]
      · simp [hj1, hj2]
  right_inv p := by
    have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
    ext i j
    · simp
    · simp [hne.symm]
    · simp [j.2.1, j.2.2]

private def splitColsFinEquiv {n : ℕ} (k : Fin n) :
    Fin (n + 1) ≃ Fin 2 ⊕ {j : Fin (n + 1) // j ≠ k.castSucc ∧ j ≠ k.succ} where
  toFun j :=
    if hj1 : j = k.castSucc then Sum.inl 0
    else if hj2 : j = k.succ then Sum.inl 1
    else Sum.inr ⟨j, hj1, hj2⟩
  invFun
    | Sum.inl 0 => k.castSucc
    | Sum.inl 1 => k.succ
    | Sum.inr j => j.1
  left_inv j := by
    have hne : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne.symm
    by_cases hj1 : j = k.castSucc
    · simp [hj1]
    · by_cases hj2 : j = k.succ
      · simp [hj2, hne]
      · simp [hj1, hj2]
  right_inv x := by
    have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
    rcases x with a | j
    · fin_cases a
      · simp
      · simp [hne.symm]
    · simp [j.2.1, j.2.2]

private lemma mul_sixVertexPartitionFn_eq_swap_castSucc_succ {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ} (u v : Fin (n + 1) → R) (k : Fin n) :
    (ω * v k.castSucc - ω ^ 2 * v k.succ) * sixVertexPartitionFn (n + 1) ω u v =
      (ω * v k.castSucc - ω ^ 2 * v k.succ) *
        sixVertexPartitionFn (n + 1) ω u (v ∘ Equiv.swap k.castSucc k.succ) := by
  have hk_mid : k.succ.castSucc = k.castSucc.succ := by
    ext; simp [Fin.val_castSucc, Fin.val_succ]
  have hcast_ne : ∀ j : Fin (n + 1), j ≠ k.castSucc → j ≠ k.succ →
      j.castSucc ≠ k.castSucc.succ := fun j _ hj2 h ↦ hj2 <| by
    ext; simpa [Fin.val_castSucc, Fin.val_succ] using congrArg Fin.val h
  have hsucc_ne : ∀ j : Fin (n + 1), j ≠ k.castSucc → j ≠ k.succ →
      j.succ ≠ k.castSucc.succ := fun j hj1 _ h ↦ hj1 <| by
    ext; simpa [Fin.val_castSucc, Fin.val_succ] using congrArg Fin.val h
  have hl_ne : k.castSucc.castSucc ≠ k.castSucc.succ := by simp [Fin.ext_iff]
  have hr_ne : k.succ.succ ≠ k.castSucc.succ := by simp [Fin.ext_iff]
  let otherProd (w : Fin (n + 1) → R) (H' : HRest k) (V' : VRest k) : R :=
    ∏ j : {j : Fin (n + 1) // j ≠ k.castSucc ∧ j ≠ k.succ}, ∏ i : Fin (n + 1),
      vertexWeight ω (u i) (w j.1) (H'.1 i ⟨j.1.castSucc, hcast_ne j.1 j.2.1 j.2.2⟩)
        (V'.1 i.castSucc j) (H'.1 i ⟨j.1.succ, hsucc_ne j.1 j.2.1 j.2.2⟩) (V'.1 i.succ j)
  have hfactor : ∀ (w : Fin (n + 1) → R),
      sixVertexPartitionFn (n + 1) ω u w =
        ∑ H' : HRest k, ∑ V' : VRest k,
          otherProd w H' V' *
            twoColStrip (n + 1) ω u (w k.castSucc) (w k.succ)
              (fun i ↦ H'.1 i ⟨k.castSucc.castSucc, hl_ne⟩)
              (fun i ↦ H'.1 i ⟨k.succ.succ, hr_ne⟩) 0 0 1 1 := by
    intro w
    rw [sixVertexPartitionFn_eq_sum_vertexWeight]
    rw [← (splitHEdgeEquiv k).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun H' _ ↦ ?_
    simp_rw [← (splitVColsEquiv k).symm.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (c : Fin (n + 1) → Fin 2) (w₁ w₂ : ClampedVec (n + 1) 0 1)
        (V' : VRest k),
        (∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
          vertexWeight ω (u i) (w j)
            (((splitHEdgeEquiv k).symm (c, H')).1 i j.castSucc)
            (((splitVColsEquiv k).symm ((w₁, w₂), V')).1 i.castSucc j)
            (((splitHEdgeEquiv k).symm (c, H')).1 i j.succ)
            (((splitVColsEquiv k).symm ((w₁, w₂), V')).1 i.succ j)) =
        otherProd w H' V' *
          (∏ i : Fin (n + 1),
            vertexWeight ω (u i) (w k.castSucc) (H'.1 i ⟨k.castSucc.castSucc, hl_ne⟩)
              (w₁.1 i.castSucc) (c i) (w₁.1 i.succ) *
            vertexWeight ω (u i) (w k.succ) (c i) (w₂.1 i.castSucc)
              (H'.1 i ⟨k.succ.succ, hr_ne⟩) (w₂.1 i.succ)) := by
      intro c w₁ w₂ V'
      rw [Finset.prod_comm, ← (splitColsFinEquiv k).symm.prod_comp, Fintype.prod_sum_type,
        Fin.prod_univ_two, Finset.prod_mul_distrib, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        simp [splitColsFinEquiv, splitHEdgeEquiv, splitVColsEquiv, j.2.1, j.2.2,
          hcast_ne j.1 j.2.1 j.2.2, hsucc_ne j.1 j.2.1 j.2.2]
      · congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
        · simp [splitColsFinEquiv, splitHEdgeEquiv, splitVColsEquiv, hl_ne]
        · have hne : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne.symm
          simp [splitColsFinEquiv, splitHEdgeEquiv, splitVColsEquiv, hne, hk_mid, hr_ne]
    simp_rw [hsplit]
    conv_lhs =>
      arg 2; ext c; arg 2; ext w₁; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun V' _ ↦ ?_
    rw [twoColStrip_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [← Finset.mul_sum]
  rw [hfactor v, hfactor (v ∘ Equiv.swap k.castSucc k.succ), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H' _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun V' _ ↦ ?_
  have hother : otherProd (v ∘ Equiv.swap k.castSucc k.succ) H' V' = otherProd v H' V' :=
    Finset.prod_congr rfl fun j _ ↦ by
      simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne j.2.1 j.2.2]
  have hv_l : (v ∘ Equiv.swap k.castSucc k.succ) k.castSucc = v k.succ := by
    simp [Equiv.swap_apply_left]
  have hv_r : (v ∘ Equiv.swap k.castSucc k.succ) k.succ = v k.castSucc := by
    simp [Equiv.swap_apply_right]
  rw [hother, hv_l, hv_r]
  calc
    (ω * v k.castSucc - ω ^ 2 * v k.succ) * (otherProd v H' V' * twoColStrip _ _ _ _ _ _ _ _ _ _ _)
      = otherProd v H' V' * ((ω * v k.castSucc - ω ^ 2 * v k.succ) *
          twoColStrip (n + 1) ω u (v k.castSucc) (v k.succ) _ _ 0 0 1 1) := by ring
    _ = otherProd v H' V' * ((ω * v k.castSucc - ω ^ 2 * v k.succ) *
          twoColStrip (n + 1) ω u (v k.succ) (v k.castSucc) _ _ 0 0 1 1) := by
        rw [twoColStrip_swap_clamped hω]
    _ = (ω * v k.castSucc - ω ^ 2 * v k.succ) * (otherProd v H' V' *
          twoColStrip (n + 1) ω u (v k.succ) (v k.castSucc) _ _ 0 0 1 1) := by ring

private lemma sixVertexPartitionFn_swap_adj {R : Type*} [CommRing R] [IsDomain R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ} (u v : Fin (n + 1) → R) (k : Fin n) :
    sixVertexPartitionFn (n + 1) ω u (v ∘ Equiv.swap k.castSucc k.succ) =
      sixVertexPartitionFn (n + 1) ω u v := by
  let ω' : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) R := MvPolynomial.C ω
  let U : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) R :=
    fun i ↦ MvPolynomial.X (Sum.inl i)
  let V : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) R :=
    fun j ↦ MvPolynomial.X (Sum.inr j)
  have hω' : ω' ^ 2 + ω' + 1 = 0 := by
    rw [show ω' ^ 2 + ω' + 1 = MvPolynomial.C (ω ^ 2 + ω + 1) by simp [ω'], hω, map_zero]
  have hmul := mul_sixVertexPartitionFn_eq_swap_castSucc_succ hω' U V k
  have hω_ne : ω ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_add, zero_add] at hω
    exact one_ne_zero hω
  have hlin_ne : ω' * V k.castSucc - ω' ^ 2 * V k.succ ≠ 0 := by
    intro h0
    have hev0 := congrArg (MvPolynomial.eval
      (Sum.elim u fun j ↦ if j = k.castSucc then (1 : R) else 0)) h0
    have hne : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne.symm
    simp only [ω', V, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inr, ↓reduceIte, hne, mul_one, mul_zero, sub_zero, map_zero] at hev0
    exact hω_ne hev0
  have heq : sixVertexPartitionFn (n + 1) ω' U (V ∘ Equiv.swap k.castSucc k.succ) =
      sixVertexPartitionFn (n + 1) ω' U V :=
    (mul_left_cancel₀ hlin_ne hmul).symm
  have hev := congrArg (MvPolynomial.eval (Sum.elim u v)) heq
  rw [map_sixVertexPartitionFn, map_sixVertexPartitionFn] at hev
  have hω_ev : MvPolynomial.eval (Sum.elim u v) ω' = ω := by simp [ω']
  have hU_ev : (MvPolynomial.eval (Sum.elim u v) ∘ U) = u := by ext i; simp [U]
  have hV_ev : (MvPolynomial.eval (Sum.elim u v) ∘ V) = v := by ext j; simp [V]
  have hV_swap_ev : (MvPolynomial.eval (Sum.elim u v) ∘ (V ∘ Equiv.swap k.castSucc k.succ)) =
      v ∘ Equiv.swap k.castSucc k.succ := by ext j; simp [V]
  simpa [hω_ev, hU_ev, hV_ev, hV_swap_ev] using hev

/-- **Column-parameter permutation symmetry.** Over any commutative integral domain `R` with
`ω ^ 2 + ω + 1 = 0`, `sixVertexPartitionFn n ω u v` is invariant under arbitrary permutations of
the column spectral parameters `v`. -/
theorem sixVertexPartitionFn_perm_right {R : Type*} [CommRing R] [IsDomain R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ} (u v : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    sixVertexPartitionFn n ω u (v ∘ σ) = sixVertexPartitionFn n ω u v := by
  rcases n with _ | m
  · have hσ : σ = 1 := Subsingleton.elim _ _
    simp [hσ]
  · have hmem : σ ∈ Submonoid.closure (Set.range fun k : Fin m ↦ Equiv.swap k.castSucc k.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ m]
      trivial
    have hgen : ∀ τ ∈ Submonoid.closure (Set.range fun k : Fin m ↦ Equiv.swap k.castSucc k.succ),
        ∀ v : Fin (m + 1) → R,
          sixVertexPartitionFn (m + 1) ω u (v ∘ τ) = sixVertexPartitionFn (m + 1) ω u v := by
      intro τ hτ
      induction hτ using Submonoid.closure_induction with
      | mem _ h =>
        rcases h with ⟨k, rfl⟩
        exact fun v ↦ sixVertexPartitionFn_swap_adj hω u v k
      | one => exact fun _ ↦ rfl
      | mul τ₁ τ₂ _ _ ih₁ ih₂ =>
        intro v
        calc sixVertexPartitionFn (m + 1) ω u (v ∘ ⇑(τ₁ * τ₂))
            = sixVertexPartitionFn (m + 1) ω u ((v ∘ τ₁) ∘ τ₂) := rfl
          _ = sixVertexPartitionFn (m + 1) ω u (v ∘ τ₁) := ih₂ (v ∘ τ₁)
          _ = sixVertexPartitionFn (m + 1) ω u v := ih₁ v
    exact hgen σ hmem v

end YangBaxter

/-! ### 2. Homogeneous Specialization at `u = 1, v = 1` -/

section HomogeneousOnes

/-- Number of asymmetric zero entries of an alternating sign matrix `A` (entries `(i, j)` with
`A i j = 0` and `A.strictRowSum i j ≠ A.strictColSum i j`). -/
def asymZeroCount {n : ℕ} (A : AlternatingSignMatrix n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    A p.1 p.2 = 0 ∧ A.strictRowSum p.1 p.2 ≠ A.strictColSum p.1 p.2).card

theorem asymZeroCount_def {n : ℕ} (A : AlternatingSignMatrix n) :
    A.asymZeroCount = (Finset.univ.filter fun p : Fin n × Fin n ↦
      A p.1 p.2 = 0 ∧ A.strictRowSum p.1 p.2 ≠ A.strictColSum p.1 p.2).card := rfl

/-- Number of symmetric zero entries of an alternating sign matrix `A` (entries `(i, j)` with
`A i j = 0` and `A.strictRowSum i j = A.strictColSum i j`). -/
def symZeroCount {n : ℕ} (A : AlternatingSignMatrix n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    A p.1 p.2 = 0 ∧ A.strictRowSum p.1 p.2 = A.strictColSum p.1 p.2).card

theorem symZeroCount_def {n : ℕ} (A : AlternatingSignMatrix n) :
    A.symZeroCount = (Finset.univ.filter fun p : Fin n × Fin n ↦
      A p.1 p.2 = 0 ∧ A.strictRowSum p.1 p.2 = A.strictColSum p.1 p.2).card := rfl

/-- Every alternating sign matrix has an even number of asymmetric zero entries. -/
theorem even_asymZeroCount {n : ℕ} (A : AlternatingSignMatrix n) : Even A.asymZeroCount := by
  have hsum_row : (∑ i : Fin n, ∑ j : Fin n, A.strictRowSum i j) =
      ∑ j : Fin n, ∑ _l ∈ Finset.univ.filter (· < j), (1 : ℤ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [strictRowSum_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · exact A.colSum_eq_one l
    · simp
  have hsum_col : (∑ i : Fin n, ∑ j : Fin n, A.strictColSum i j) =
      ∑ i : Fin n, ∑ _k ∈ Finset.univ.filter (· < i), (1 : ℤ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [strictColSum_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · exact A.rowSum_eq_one k
    · simp
  have hsq : ∀ i j : Fin n,
      (A.strictRowSum i j - A.strictColSum i j) ^ 2 =
        if A i j = 0 ∧ A.strictRowSum i j ≠ A.strictColSum i j then (1 : ℤ) else 0 := by
    intro i j
    rcases A.entry_mem i j with hm | h0 | h1
    · rw [A.strictRowSum_of_apply_eq_neg_one hm, A.strictColSum_of_apply_eq_neg_one hm]; simp [hm]
    · rcases A.strictRowSum_eq_zero_or_one i j with hrs | hrs <;>
        rcases A.strictColSum_eq_zero_or_one i j with hcs | hcs <;> simp [h0, hrs, hcs]
    · rw [A.strictRowSum_of_apply_eq_one h1, A.strictColSum_of_apply_eq_one h1]; simp [h1]
  have hsq_expand : ∀ i j : Fin n,
      (A.strictRowSum i j - A.strictColSum i j) ^ 2 =
        A.strictRowSum i j + A.strictColSum i j - 2 * (A.strictRowSum i j * A.strictColSum i j) :=
    fun i j ↦ by
      rcases A.strictRowSum_eq_zero_or_one i j with hrs | hrs <;>
        rcases A.strictColSum_eq_zero_or_one i j with hcs | hcs <;> simp [hrs, hcs]
  have hcount : (A.asymZeroCount : ℤ) =
      ∑ i : Fin n, ∑ j : Fin n, (A.strictRowSum i j - A.strictColSum i j) ^ 2 := by
    simp_rw [hsq, asymZeroCount_def, Finset.card_eq_sum_ones, Finset.sum_filter,
      Fintype.sum_prod_type]
    push_cast; rfl
  have htwo : ∃ m : ℤ, (A.asymZeroCount : ℤ) = 2 * m := by
    refine ⟨(∑ j : Fin n, ∑ _l ∈ Finset.univ.filter (· < j), (1 : ℤ)) -
      ∑ i : Fin n, ∑ j : Fin n, A.strictRowSum i j * A.strictColSum i j, ?_⟩
    rw [hcount]
    simp_rw [hsq_expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_row, hsum_col]; ring
  obtain ⟨m, hm⟩ := htwo
  rw [Nat.even_iff]; omega

/-- Under `ω ^ 2 + ω + 1 = 0`, every `n × n` alternating sign matrix has the same homogeneous
weight at `u = 1, v = 1`: `(ω - ω ^ 2) ^ n * 3 ^ n.choose 2 * (-ω ^ 2) ^ n.choose 2`. -/
theorem sixVertexWeight_ones {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    {n : ℕ} (A : AlternatingSignMatrix n) :
    sixVertexWeight ω (fun _ ↦ 1) (fun _ ↦ 1) A =
      (ω - ω ^ 2) ^ n * (3 : R) ^ n.choose 2 * (-ω ^ 2) ^ n.choose 2 := by
  have h1_sq : (1 - ω ^ 2) ^ 2 = -3 * ω ^ 2 := by
    calc (1 - ω ^ 2) ^ 2 = (ω ^ 2 - ω + 1) * (ω ^ 2 + ω + 1) - 3 * ω ^ 2 := by ring
      _ = -3 * ω ^ 2 := by rw [hω, mul_zero, zero_sub, neg_mul]
  have h2_sq : (ω - ω ^ 2) ^ 2 * ω ^ 2 = -3 * ω ^ 2 := by
    calc (ω - ω ^ 2) ^ 2 * ω ^ 2 =
          ω ^ 2 * (ω ^ 2 - 3 * ω + 3) * (ω ^ 2 + ω + 1) - 3 * ω ^ 2 := by ring
      _ = -3 * ω ^ 2 := by rw [hω, mul_zero, zero_sub, neg_mul]
  let P₁ (p : Fin n × Fin n) : Prop := A p.1 p.2 = 1
  let P₂ (p : Fin n × Fin n) : Prop := A p.1 p.2 = -1
  let P₃ (p : Fin n × Fin n) : Prop :=
    A p.1 p.2 = 0 ∧ A.strictRowSum p.1 p.2 = A.strictColSum p.1 p.2
  let P₄ (p : Fin n × Fin n) : Prop :=
    A p.1 p.2 = 0 ∧ A.strictRowSum p.1 p.2 ≠ A.strictColSum p.1 p.2
  have hpart_cnt : ∀ p : Fin n × Fin n,
      (if P₁ p then (1 : ℕ) else 0) + (if P₂ p then 1 else 0) +
        (if P₃ p then 1 else 0) + (if P₄ p then 1 else 0) = 1 := fun p ↦ by
    rcases A.entry_mem p.1 p.2 with h | h | h <;>
      by_cases hrs : A.strictRowSum p.1 p.2 = A.strictColSum p.1 p.2 <;>
      simp [P₁, P₂, P₃, P₄, h, hrs]
  have hsum_cnt : A.oneCount + A.negOneCount + A.symZeroCount + A.asymZeroCount = n * n := by
    have hcard : ∀ (P : Fin n × Fin n → Prop) [DecidablePred P],
        (Finset.univ.filter P).card = ∑ p : Fin n × Fin n, if P p then 1 else 0 := fun P _ ↦ by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [oneCount_def, negOneCount_def, symZeroCount_def, asymZeroCount_def,
      hcard P₁, hcard P₂, hcard P₃, hcard P₄, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    simp_rw [hpart_cnt, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hcell : ∀ p : Fin n × Fin n,
      sixVertexCellWeight ω (1 : R) 1 (A.strictRowSum p.1 p.2) (A.strictColSum p.1 p.2)
          (A p.1 p.2) =
        (if P₁ p then ω - ω ^ 2 else 1) * (if P₂ p then (ω - ω ^ 2) * ω ^ 2 else 1) *
          (if P₃ p then 1 - ω ^ 2 else 1) * (if P₄ p then -(1 - ω ^ 2) else 1) := fun p ↦ by
    rcases A.entry_mem p.1 p.2 with h | h | h <;>
      by_cases hrs : A.strictRowSum p.1 p.2 = A.strictColSum p.1 p.2 <;>
      simp [P₁, P₂, P₃, P₄, h, hrs, sixVertexCellWeight_def]
  have hprod_ite : ∀ (P : Fin n × Fin n → Prop) [DecidablePred P] (c : R),
      (∏ p : Fin n × Fin n, if P p then c else 1) = c ^ (Finset.univ.filter P).card :=
    fun P _ c ↦ by rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [sixVertexWeight_def, ← Fintype.prod_prod_type']
  simp_rw [hcell, Finset.prod_mul_distrib, hprod_ite]
  rw [← oneCount_def, ← negOneCount_def, ← symZeroCount_def, ← asymZeroCount_def]
  obtain ⟨m, hm⟩ := even_asymZeroCount A
  have hone : A.oneCount = n + A.negOneCount := A.oneCount_eq_add_negOneCount
  have hch : 2 * n.choose 2 = n * n - n := by
    rw [Nat.choose_two_right]
    have hmod : n * (n - 1) % 2 = 0 := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h0 : n % 2 = 0 := by omega
        rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod]
      · have h1 : (n - 1) % 2 = 0 := by omega
        rw [Nat.mul_mod, h1, mul_zero, Nat.zero_mod]
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod), Nat.mul_sub_left_distrib, mul_one]
  have h2le : 2 * A.negOneCount ≤ 2 * n.choose 2 := by
    have hle_nn : 2 * A.negOneCount + n ≤ n * n := by
      have hadd :
          A.oneCount + A.negOneCount ≤ A.oneCount + A.negOneCount + A.symZeroCount + 2 * m := by
        omega
      calc 2 * A.negOneCount + n = (n + A.negOneCount) + A.negOneCount := by ring
        _ = A.oneCount + A.negOneCount := by rw [hone]
        _ ≤ A.oneCount + A.negOneCount + A.symZeroCount + 2 * m := hadd
        _ = n * n := by linarith [hsum_cnt, hm]
    rw [hch]
    exact le_tsub_of_add_le_right hle_nn
  have hle : A.negOneCount ≤ n.choose 2 := Nat.le_of_mul_le_mul_left h2le (by decide)
  have hzero_exp : A.symZeroCount + 2 * m = 2 * (n.choose 2 - A.negOneCount) := by
    have : 2 * (n.choose 2 - A.negOneCount) = n * n - n - 2 * A.negOneCount := by
      rw [Nat.mul_sub_left_distrib, hch]
    omega
  rw [hone, hm, ← two_mul m, show (-(1 - ω ^ 2)) ^ (2 * m) = (1 - ω ^ 2) ^ (2 * m) by
    rw [pow_mul, pow_mul, neg_sq]]
  calc
    (ω - ω ^ 2) ^ (n + A.negOneCount) * ((ω - ω ^ 2) * ω ^ 2) ^ A.negOneCount *
        (1 - ω ^ 2) ^ A.symZeroCount * (1 - ω ^ 2) ^ (2 * m)
      = (ω - ω ^ 2) ^ n * ((ω - ω ^ 2) ^ 2 * ω ^ 2) ^ A.negOneCount *
          (1 - ω ^ 2) ^ (A.symZeroCount + 2 * m) := by
        simp only [pow_add, mul_pow, pow_two]; ring
    _ = (ω - ω ^ 2) ^ n * (-3 * ω ^ 2) ^ A.negOneCount *
          (-3 * ω ^ 2) ^ (n.choose 2 - A.negOneCount) := by
        rw [h2_sq, hzero_exp, pow_mul, h1_sq]
    _ = (ω - ω ^ 2) ^ n * (-3 * ω ^ 2) ^ (A.negOneCount + (n.choose 2 - A.negOneCount)) := by
        rw [mul_assoc, ← pow_add]
    _ = (ω - ω ^ 2) ^ n * (3 : R) ^ n.choose 2 * (-ω ^ 2) ^ n.choose 2 := by
        rw [Nat.add_sub_of_le hle, show (-3 : R) * ω ^ 2 = 3 * (-ω ^ 2) by ring, mul_pow, mul_assoc]

/-- Under `ω ^ 2 + ω + 1 = 0`, the homogeneous six-vertex partition function at `u = 1, v = 1`
equals `|ASM_n|` times the uniform matrix weight
`(ω - ω ^ 2) ^ n * 3 ^ n.choose 2 * (-ω ^ 2) ^ n.choose 2`. -/
theorem sixVertexPartitionFn_ones {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (n : ℕ) :
    sixVertexPartitionFn n ω (fun _ ↦ 1) (fun _ ↦ 1) =
      (Fintype.card (AlternatingSignMatrix n) : R) *
        ((ω - ω ^ 2) ^ n * (3 : R) ^ n.choose 2 * (-ω ^ 2) ^ n.choose 2) := by
  simp [sixVertexPartitionFn_def, sixVertexWeight_ones hω]

end HomogeneousOnes

end AlternatingSignMatrix
