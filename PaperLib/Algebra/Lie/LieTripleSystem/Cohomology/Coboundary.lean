module

public import PaperLib.Algebra.Lie.LieTripleSystem.Cohomology.Basic

/-!
# Yamaguti Coboundary Operator and Cartan Magic Formula

Index embeddings, multilinear pair/bracket insertions, the Yamaguti coboundary operator
`PaperLib.LinearMap.yamagutiCoboundaryStep` (`δ_{n+1} : C^{2n+1}(L, V) →ₗ[R] C^{2n+3}(L, V)`), and
the Cartan magic formula `PaperLib.LinearMap.yamagutiContract_coboundaryStep` relating interior
contraction `ι_{a,c}`, Lie-triple derivative `L_{a,c}`, and `δ`.

## Main definitions

- `PaperLib.LinearMap.yamagutiPrefixIdx`, `PaperLib.LinearMap.yamagutiSnocIdx`,
  `PaperLib.LinearMap.yamagutiOmitPairIdx`
- `PaperLib.LinearMap.yamagutiPrefixSplitEquiv`, `PaperLib.LinearMap.yamagutiSnocSplitEquiv`,
  `PaperLib.LinearMap.yamagutiPairSplitEquiv`
- `PaperLib.LinearMap.rawPairActionMultilinear`, `PaperLib.LinearMap.rawBracketActionMultilinear`
- `PaperLib.LinearMap.yamagutiRawCoboundary`, `PaperLib.LinearMap.yamagutiCoboundaryStep`

## Main results

- `PaperLib.LinearMap.yamagutiRawContract_rawCoboundary`,
  `PaperLib.LinearMap.yamagutiRawCoboundary_mem`
- `PaperLib.LinearMap.yamagutiCoboundaryStep_apply`,
  `PaperLib.LinearMap.yamagutiCoboundaryStep_zero_apply`
- `PaperLib.LinearMap.yamagutiContract_coboundaryStep`

## References

- K. Yamaguti, *On the Cohomology Space of Lie Triple System*, Kumamoto J. Sci. Ser. A 5 (1960),
  44–52.
- B. Harris, *Cohomology of Lie Triple Systems and Lie Algebras With Involution*,
  Trans. Amer. Math. Soc. 98 (1961), 148–162. DOI: 10.1090/s0002-9947-1961-0120313-0.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994. DOI: 10.1017/cbo9781139644136.
- S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies in
  Mathematics 34, American Mathematical Society, 2001. DOI: 10.1090/gsm/034.
-/

public section

namespace PaperLib

namespace LinearMap

open _root_.LinearMap (IsLieTripleSystem isLieTripleSystem_iff)

/-! ### Part 3: Index Embeddings and Yamaguti Coboundary -/

section YamagutiCoboundary

private theorem update_cons_succ' {α : Type*} {n : ℕ} (a : α) (f : Fin n → α)
    (i : Fin n) (v : α) :
    Function.update (Fin.cons a f : Fin (n + 1) → α) i.succ v =
      Fin.cons a (Function.update f i v) := by
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · by_cases hik : k = i
    · subst hik; simp
    · simp [Function.update_of_ne, hik]

/-- Update after precomposing with an embedding `idx`. -/
theorem update_comp_embedding {α β M : Type*} [DecidableEq α] [DecidableEq β]
    (idx : α ↪ β) (x : β → M) (q : α) (v : M) :
    (Function.update x (idx q) v) ∘ idx = Function.update (x ∘ idx) q v := by
  ext p
  by_cases hp : p = q
  · subst hp; simp
  · simp [Function.update_of_ne, hp, idx.injective.ne]

/-- Updating outside the range of an embedding `idx` leaves `x ∘ idx` unchanged. -/
theorem update_of_notMem_range_comp {α β M : Type*} [DecidableEq β]
    (idx : α ↪ β) (x : β → M) {r : β} (hr : r ∉ Set.range idx) (v : M) :
    (Function.update x r v) ∘ idx = x ∘ idx := by
  ext p
  have hne : idx p ≠ r := fun h ↦ hr ⟨p, h⟩
  simp [Function.update_of_ne hne]

/-- Prefix embedding `Fin (2m + 1) ↪ Fin (2m + 3)`. -/
def yamagutiPrefixIdx (m : ℕ) : Fin (2 * m + 1) ↪ Fin (2 * m + 3) where
  toFun k := ⟨k.1, by omega⟩
  inj' k₁ k₂ h := Fin.ext (Fin.mk.inj h)

@[simp]
theorem yamagutiPrefixIdx_apply (m : ℕ) (k : Fin (2 * m + 1)) :
    yamagutiPrefixIdx m k = ⟨k.1, by omega⟩ := by rfl

/-- Snoc embedding `Fin (2m + 1) ↪ Fin (2m + 3)` skipping index `2m` and ending at `2m + 1`. -/
def yamagutiSnocIdx (m : ℕ) : Fin (2 * m + 1) ↪ Fin (2 * m + 3) where
  toFun k := if k.1 < 2 * m then ⟨k.1, by omega⟩ else ⟨2 * m + 1, by omega⟩
  inj' k₁ k₂ h := by
    by_cases h₁ : k₁.1 < 2 * m <;> by_cases h₂ : k₂.1 < 2 * m
    · simp only [h₁, h₂, ↓reduceIte, Fin.mk.injEq] at h
      exact Fin.ext h
    · simp only [h₁, h₂, ↓reduceIte, Fin.mk.injEq] at h
      omega
    · simp only [h₁, h₂, ↓reduceIte, Fin.mk.injEq] at h
      omega
    · simp only [h₁, h₂, ↓reduceIte] at h
      exact Fin.ext (by omega)

@[simp]
theorem yamagutiSnocIdx_apply (m : ℕ) (k : Fin (2 * m + 1)) :
    yamagutiSnocIdx m k = if k.1 < 2 * m then ⟨k.1, by omega⟩ else ⟨2 * m + 1, by omega⟩ := by rfl

/-- Pair-omission embedding `Fin (2m + 1) ↪ Fin (2m + 3)` skipping `(2i, 2i + 1)`. -/
def yamagutiOmitPairIdx {m : ℕ} (i : Fin (m + 1)) :
    Fin (2 * m + 1) ↪ Fin (2 * m + 3) where
  toFun k := if k.1 < 2 * i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 2, by omega⟩
  inj' k₁ k₂ h := by
    by_cases h₁ : k₁.1 < 2 * i.1 <;> by_cases h₂ : k₂.1 < 2 * i.1
    · simp only [h₁, h₂, ↓reduceIte, Fin.mk.injEq] at h
      exact Fin.ext h
    · simp only [h₁, h₂, ↓reduceIte, Fin.mk.injEq] at h
      omega
    · simp only [h₁, h₂, ↓reduceIte, Fin.mk.injEq] at h
      omega
    · simp only [h₁, h₂, ↓reduceIte, Fin.mk.injEq] at h
      exact Fin.ext (by omega)

@[simp]
theorem yamagutiOmitPairIdx_apply {m : ℕ} (i : Fin (m + 1)) (k : Fin (2 * m + 1)) :
    yamagutiOmitPairIdx i k = if k.1 < 2 * i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 2, by omega⟩ := by
  rfl

/-- Partition equivalence `Fin (2m + 1) ⊕ Fin 2 ≃ Fin (2m + 3)` for `yamagutiPrefixIdx`. -/
def yamagutiPrefixSplitEquiv (m : ℕ) : Fin (2 * m + 1) ⊕ Fin 2 ≃ Fin (2 * m + 3) where
  toFun
    | .inl k => yamagutiPrefixIdx m k
    | .inr 0 => ⟨2 * m + 1, by omega⟩
    | .inr 1 => ⟨2 * m + 2, by omega⟩
  invFun r :=
    if h : r.1 < 2 * m + 1 then .inl ⟨r.1, h⟩
    else if r.1 = 2 * m + 1 then .inr 0
    else .inr 1
  left_inv
    | .inl k => by simp [k.isLt]
    | .inr 0 => by simp
    | .inr 1 => by simp
  right_inv r := by
    by_cases h1 : r.1 < 2 * m + 1
    · ext; simp [h1]
    · by_cases h2 : r.1 = 2 * m + 1
      · simp [h2, Fin.ext_iff]
      · have h3 : r.1 = 2 * m + 2 := by omega
        simp [h3, Fin.ext_iff]

/-- Partition equivalence `Fin (2m + 1) ⊕ Fin 2 ≃ Fin (2m + 3)` for `yamagutiSnocIdx`. -/
def yamagutiSnocSplitEquiv (m : ℕ) : Fin (2 * m + 1) ⊕ Fin 2 ≃ Fin (2 * m + 3) where
  toFun
    | .inl k => yamagutiSnocIdx m k
    | .inr 0 => ⟨2 * m, by omega⟩
    | .inr 1 => ⟨2 * m + 2, by omega⟩
  invFun r :=
    if h1 : r.1 < 2 * m then .inl ⟨r.1, by omega⟩
    else if r.1 = 2 * m then .inr 0
    else if r.1 = 2 * m + 1 then .inl ⟨2 * m, by omega⟩
    else .inr 1
  left_inv
    | .inl k => by
      by_cases hk : k.1 < 2 * m
      · simp [hk]
      · have hk2 : k.1 = 2 * m := by omega
        simp [hk2, Fin.ext_iff]
    | .inr 0 => by simp
    | .inr 1 => by simp
  right_inv r := by
    by_cases h1 : r.1 < 2 * m
    · ext; simp [h1]
    · by_cases h2 : r.1 = 2 * m
      · simp [h2, Fin.ext_iff]
      · by_cases h3 : r.1 = 2 * m + 1
        · simp [h3, Fin.ext_iff]
        · have h4 : r.1 = 2 * m + 2 := by omega
          simp [h4, Fin.ext_iff]

/-- Partition equivalence `Fin 2 ⊕ Fin (2m + 1) ≃ Fin (2m + 3)` for `yamagutiOmitPairIdx`. -/
def yamagutiPairSplitEquiv (m : ℕ) (i : Fin (m + 1)) :
    Fin 2 ⊕ Fin (2 * m + 1) ≃ Fin (2 * m + 3) where
  toFun
    | .inl 0 => ⟨2 * i.1, by omega⟩
    | .inl 1 => ⟨2 * i.1 + 1, by omega⟩
    | .inr k => yamagutiOmitPairIdx i k
  invFun r :=
    if h1 : r.1 < 2 * i.1 then .inr ⟨r.1, by omega⟩
    else if r.1 = 2 * i.1 then .inl 0
    else if r.1 = 2 * i.1 + 1 then .inl 1
    else .inr ⟨r.1 - 2, by omega⟩
  left_inv
    | .inl 0 => by simp
    | .inl 1 => by simp
    | .inr k => by
      by_cases hk : k.1 < 2 * i.1
      · simp [hk]
      · have h1 : ¬ (k.1 + 2 < 2 * i.1) := by omega
        have h2 : k.1 + 2 ≠ 2 * i.1 := by omega
        have h3 : k.1 + 1 ≠ 2 * i.1 := by omega
        simp [hk, h1, h2, h3]
  right_inv r := by
    by_cases h1 : r.1 < 2 * i.1
    · ext; simp [h1]
    · by_cases h2 : r.1 = 2 * i.1
      · simp [h2, Fin.ext_iff]
      · by_cases h3 : r.1 = 2 * i.1 + 1
        · simp [h3, Fin.ext_iff]
        · have h4 : ¬ (r.1 - 2 < 2 * i.1) := by omega
          have h5 : (r.1 - 2) + 2 = r.1 := by omega
          ext; simp [h1, h2, h3, h4, h5]

@[simp]
theorem yamagutiPrefixSplitEquiv_inl (m : ℕ) (k : Fin (2 * m + 1)) :
    yamagutiPrefixSplitEquiv m (.inl k) = yamagutiPrefixIdx m k := by rfl

@[simp]
theorem yamagutiPrefixSplitEquiv_inr_zero (m : ℕ) :
    yamagutiPrefixSplitEquiv m (.inr 0) = ⟨2 * m + 1, by omega⟩ := by rfl

@[simp]
theorem yamagutiPrefixSplitEquiv_inr_one (m : ℕ) :
    yamagutiPrefixSplitEquiv m (.inr 1) = ⟨2 * m + 2, by omega⟩ := by rfl

@[simp]
theorem yamagutiSnocSplitEquiv_inl (m : ℕ) (k : Fin (2 * m + 1)) :
    yamagutiSnocSplitEquiv m (.inl k) = yamagutiSnocIdx m k := by rfl

@[simp]
theorem yamagutiSnocSplitEquiv_inr_zero (m : ℕ) :
    yamagutiSnocSplitEquiv m (.inr 0) = ⟨2 * m, by omega⟩ := by rfl

@[simp]
theorem yamagutiSnocSplitEquiv_inr_one (m : ℕ) :
    yamagutiSnocSplitEquiv m (.inr 1) = ⟨2 * m + 2, by omega⟩ := by rfl

@[simp]
theorem yamagutiPairSplitEquiv_inl_zero (m : ℕ) (i : Fin (m + 1)) :
    yamagutiPairSplitEquiv m i (.inl 0) = ⟨2 * i.1, by omega⟩ := by rfl

@[simp]
theorem yamagutiPairSplitEquiv_inl_one (m : ℕ) (i : Fin (m + 1)) :
    yamagutiPairSplitEquiv m i (.inl 1) = ⟨2 * i.1 + 1, by omega⟩ := by rfl

@[simp]
theorem yamagutiPairSplitEquiv_inr (m : ℕ) (i : Fin (m + 1)) (k : Fin (2 * m + 1)) :
    yamagutiPairSplitEquiv m i (.inr k) = yamagutiOmitPairIdx i k := by rfl

theorem yamagutiPrefixIdx_notMem_right (m : ℕ) :
    (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 3)) ∉ Set.range (yamagutiPrefixIdx m) ∧
      (⟨2 * m + 2, by omega⟩ : Fin (2 * m + 3)) ∉ Set.range (yamagutiPrefixIdx m) := by
  constructor
  · rintro ⟨k, hk⟩
    have hval := congrArg Fin.val hk
    simp only [yamagutiPrefixIdx_apply] at hval
    omega
  · rintro ⟨k, hk⟩
    have hval := congrArg Fin.val hk
    simp only [yamagutiPrefixIdx_apply] at hval
    omega

theorem yamagutiSnocIdx_notMem_right (m : ℕ) :
    (⟨2 * m, by omega⟩ : Fin (2 * m + 3)) ∉ Set.range (yamagutiSnocIdx m) ∧
      (⟨2 * m + 2, by omega⟩ : Fin (2 * m + 3)) ∉ Set.range (yamagutiSnocIdx m) := by
  constructor
  · rintro ⟨k, hk⟩
    have hval := congrArg Fin.val hk
    by_cases h : k.1 < 2 * m
    · simp only [yamagutiSnocIdx_apply, h, ↓reduceIte] at hval; omega
    · simp only [yamagutiSnocIdx_apply, h, ↓reduceIte] at hval; omega
  · rintro ⟨k, hk⟩
    have hval := congrArg Fin.val hk
    by_cases h : k.1 < 2 * m
    · simp only [yamagutiSnocIdx_apply, h, ↓reduceIte] at hval; omega
    · simp only [yamagutiSnocIdx_apply, h, ↓reduceIte] at hval; omega

theorem yamagutiOmitPairIdx_notMem_pair {m : ℕ} (i : Fin (m + 1)) :
    (⟨2 * i.1, by omega⟩ : Fin (2 * m + 3)) ∉ Set.range (yamagutiOmitPairIdx i) ∧
      (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m + 3)) ∉ Set.range (yamagutiOmitPairIdx i) := by
  constructor
  · rintro ⟨k, hk⟩
    have hval := congrArg Fin.val hk
    by_cases h : k.1 < 2 * i.1
    · simp only [yamagutiOmitPairIdx_apply, h, ↓reduceIte] at hval; omega
    · simp only [yamagutiOmitPairIdx_apply, h, ↓reduceIte] at hval; omega
  · rintro ⟨k, hk⟩
    have hval := congrArg Fin.val hk
    by_cases h : k.1 < 2 * i.1
    · simp only [yamagutiOmitPairIdx_apply, h, ↓reduceIte] at hval; omega
    · simp only [yamagutiOmitPairIdx_apply, h, ↓reduceIte] at hval; omega

private lemma cons_cons_comp_prefixIdx {L : Type*} {m : ℕ} (a c : L)
    (y : Fin (2 * m + 3) → L) :
    (Fin.cons a (Fin.cons c y)) ∘ yamagutiPrefixIdx (m + 1) =
      Fin.cons a (Fin.cons c (y ∘ yamagutiPrefixIdx m)) := by
  ext k
  refine Fin.cases rfl (fun k₁ ↦ Fin.cases rfl (fun k₂ ↦ rfl) k₁) k

private lemma cons_cons_comp_snocIdx {L : Type*} {m : ℕ} (a c : L)
    (y : Fin (2 * m + 3) → L) :
    (Fin.cons a (Fin.cons c y)) ∘ yamagutiSnocIdx (m + 1) =
      Fin.cons a (Fin.cons c (y ∘ yamagutiSnocIdx m)) := by
  ext ⟨k, hk⟩
  rcases k with _ | _ | k
  · have hlt : (⟨0, hk⟩ : Fin (2 * (m + 1) + 1)).1 < 2 * (m + 1) := by dsimp; omega
    have hidx : yamagutiSnocIdx (m + 1) ⟨0, hk⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by rw [yamagutiSnocIdx_apply, ite_eq_left_of_eq_true _ _ (eq_true hlt)])
    exact congrArg (Fin.cons a (Fin.cons c y)) hidx
  · have hlt : (⟨1, hk⟩ : Fin (2 * (m + 1) + 1)).1 < 2 * (m + 1) := by
      change 1 % (2 * (m + 1) + 1) < 2 * (m + 1)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hidx : yamagutiSnocIdx (m + 1) ⟨1, hk⟩ = ⟨1, by omega⟩ :=
      Fin.ext (by rw [yamagutiSnocIdx_apply, ite_eq_left_of_eq_true _ _ (eq_true hlt)])
    exact congrArg (Fin.cons a (Fin.cons c y)) hidx
  · obtain ⟨k₂, hk2⟩ : ∃ k₂ : Fin (2 * m + 1), k₂.1 = k := ⟨⟨k, by omega⟩, rfl⟩
    subst hk2
    have hkeq : (⟨k₂.1 + 2, hk⟩ : Fin (2 * (m + 1) + 1)) = k₂.succ.succ := rfl
    rw [hkeq]
    by_cases hkm : k₂.1 < 2 * m
    · have hlt : k₂.succ.succ.1 < 2 * (m + 1) := by dsimp; omega
      have hidx : yamagutiSnocIdx (m + 1) k₂.succ.succ = (yamagutiSnocIdx m k₂).succ.succ :=
        Fin.ext (by
          rw [yamagutiSnocIdx_apply, yamagutiSnocIdx_apply,
            ite_eq_left_of_eq_true _ _ (eq_true hlt),
            ite_eq_left_of_eq_true _ _ (eq_true hkm)]
          rfl)
      rw [Function.comp_apply, hidx]
      rfl
    · have hlt : ¬ (k₂.succ.succ.1 < 2 * (m + 1)) := by dsimp; omega
      have hidx : yamagutiSnocIdx (m + 1) k₂.succ.succ = (yamagutiSnocIdx m k₂).succ.succ :=
        Fin.ext (by
          rw [yamagutiSnocIdx_apply, yamagutiSnocIdx_apply,
            ite_eq_right_of_eq_false _ _ (eq_false hlt),
            ite_eq_right_of_eq_false _ _ (eq_false hkm)]
          rfl)
      rw [Function.comp_apply, hidx]
      rfl

private lemma cons_cons_comp_omitPairIdx_zero {L : Type*} {m : ℕ} (a c : L)
    (y : Fin (2 * m + 3) → L) :
    (Fin.cons a (Fin.cons c y)) ∘ yamagutiOmitPairIdx (0 : Fin (m + 2)) = y := by
  ext k
  have hidx : yamagutiOmitPairIdx (0 : Fin (m + 2)) k = k.succ.succ :=
    Fin.ext (by simp)
  rw [Function.comp_apply, hidx]
  rfl

private lemma cons_cons_comp_omitPairIdx_succ {L : Type*} {m : ℕ} (a c : L)
    (y : Fin (2 * m + 3) → L) (i : Fin (m + 1)) :
    (Fin.cons a (Fin.cons c y)) ∘ yamagutiOmitPairIdx i.succ =
      Fin.cons a (Fin.cons c (y ∘ yamagutiOmitPairIdx i)) := by
  ext ⟨k, hk⟩
  rcases k with _ | _ | k
  · have hlt : (⟨0, hk⟩ : Fin (2 * (m + 1) + 1)).1 < 2 * i.succ.1 := by dsimp; omega
    have hidx : yamagutiOmitPairIdx i.succ ⟨0, hk⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by rw [yamagutiOmitPairIdx_apply, ite_eq_left_of_eq_true _ _ (eq_true hlt)])
    exact congrArg (Fin.cons a (Fin.cons c y)) hidx
  · have hlt : (⟨1, hk⟩ : Fin (2 * (m + 1) + 1)).1 < 2 * i.succ.1 := by
      have h1 : (⟨1, hk⟩ : Fin (2 * (m + 1) + 1)).1 = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Fin.val_succ]
      omega
    have hidx : yamagutiOmitPairIdx i.succ ⟨1, hk⟩ = ⟨1, by omega⟩ :=
      Fin.ext (by rw [yamagutiOmitPairIdx_apply, ite_eq_left_of_eq_true _ _ (eq_true hlt)])
    exact congrArg (Fin.cons a (Fin.cons c y)) hidx
  · obtain ⟨k₂, hk2⟩ : ∃ k₂ : Fin (2 * m + 1), k₂.1 = k := ⟨⟨k, by omega⟩, rfl⟩
    subst hk2
    have hkeq : (⟨k₂.1 + 2, hk⟩ : Fin (2 * (m + 1) + 1)) = k₂.succ.succ := rfl
    rw [hkeq]
    by_cases hki : k₂.1 < 2 * i.1
    · have hlt : k₂.succ.succ.1 < 2 * i.succ.1 := by dsimp; omega
      have hidx : yamagutiOmitPairIdx i.succ k₂.succ.succ =
          (yamagutiOmitPairIdx i k₂).succ.succ :=
        Fin.ext (by
          rw [yamagutiOmitPairIdx_apply, yamagutiOmitPairIdx_apply,
            ite_eq_left_of_eq_true _ _ (eq_true hlt),
            ite_eq_left_of_eq_true _ _ (eq_true hki)]
          rfl)
      rw [Function.comp_apply, hidx]
      rfl
    · have hlt : ¬ (k₂.succ.succ.1 < 2 * i.succ.1) := by dsimp; omega
      have hidx : yamagutiOmitPairIdx i.succ k₂.succ.succ =
          (yamagutiOmitPairIdx i k₂).succ.succ :=
        Fin.ext (by
          rw [yamagutiOmitPairIdx_apply, yamagutiOmitPairIdx_apply,
            ite_eq_right_of_eq_false _ _ (eq_false hlt),
            ite_eq_right_of_eq_false _ _ (eq_false hki)]
          rfl)
      rw [Function.comp_apply, hidx]
      rfl

/-- Covering lemma for `yamagutiPrefixIdx`. -/
theorem yamagutiPrefixIdx_cover (m : ℕ) (r : Fin (2 * m + 3)) :
    r = ⟨2 * m + 1, by omega⟩ ∨ r = ⟨2 * m + 2, by omega⟩ ∨
      r ∈ Set.range (yamagutiPrefixIdx m) := by
  rcases r with ⟨r, hr⟩
  by_cases h1 : r < 2 * m + 1
  · exact Or.inr (Or.inr ⟨⟨r, h1⟩, Fin.ext rfl⟩)
  · by_cases h2 : r = 2 * m + 1
    · exact Or.inl (Fin.ext h2)
    · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))

/-- Covering lemma for `yamagutiSnocIdx`. -/
theorem yamagutiSnocIdx_cover (m : ℕ) (r : Fin (2 * m + 3)) :
    r = ⟨2 * m, by omega⟩ ∨ r = ⟨2 * m + 2, by omega⟩ ∨
      r ∈ Set.range (yamagutiSnocIdx m) := by
  rcases r with ⟨r, hr⟩
  by_cases h1 : r < 2 * m
  · exact Or.inr (Or.inr ⟨⟨r, by omega⟩, Fin.ext (by simp [h1])⟩)
  · by_cases h2 : r = 2 * m
    · exact Or.inl (Fin.ext h2)
    · by_cases h3 : r = 2 * m + 1
      · exact Or.inr (Or.inr ⟨⟨2 * m, by omega⟩, Fin.ext (by simp [h3])⟩)
      · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))

/-- Covering lemma for `yamagutiOmitPairIdx`. -/
theorem yamagutiOmitPairIdx_cover {m : ℕ} (i : Fin (m + 1)) (r : Fin (2 * m + 3)) :
    r = ⟨2 * i.1, by omega⟩ ∨ r = ⟨2 * i.1 + 1, by omega⟩ ∨
      r ∈ Set.range (yamagutiOmitPairIdx i) := by
  rcases r with ⟨r, hr⟩
  by_cases h1 : r < 2 * i.1
  · exact Or.inr (Or.inr ⟨⟨r, by omega⟩, Fin.ext (by simp [h1])⟩)
  · by_cases h2 : r = 2 * i.1
    · exact Or.inl (Fin.ext h2)
    · by_cases h3 : r = 2 * i.1 + 1
      · exact Or.inr (Or.inl (Fin.ext h3))
      · have h4 : ¬ (r - 2 < 2 * i.1) := by omega
        exact Or.inr (Or.inr ⟨⟨r - 2, by omega⟩, Fin.ext (by simp [h4]; omega)⟩)

variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup V] [Module R V]

/-- Auxiliary multilinear map applying a bilinear operator to two entries and `f` to the rest. -/
def rawPairActionMultilinear (φ : L →ₗ[R] L →ₗ[R] Module.End R V)
    {k m : ℕ} (p₁ p₂ : Fin m) (hp : p₁ ≠ p₂) (idx : Fin k ↪ Fin m)
    (hp₁ : p₁ ∉ Set.range idx) (hp₂ : p₂ ∉ Set.range idx)
    (hcover : ∀ r : Fin m, r = p₁ ∨ r = p₂ ∨ r ∈ Set.range idx)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V) :
    MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ L) V where
  toFun x := φ (x p₁) (x p₂) (f (x ∘ idx))
  map_update_add' x r u v := by
    rcases hcover r with rfl | rfl | ⟨q, rfl⟩
    · rw [Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne hp.symm, Function.update_of_ne hp.symm,
        Function.update_of_ne hp.symm, update_of_notMem_range_comp idx x hp₁,
        update_of_notMem_range_comp idx x hp₁, update_of_notMem_range_comp idx x hp₁,
        map_add]
      rfl
    · rw [Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne hp, Function.update_of_ne hp, Function.update_of_ne hp,
        update_of_notMem_range_comp idx x hp₂, update_of_notMem_range_comp idx x hp₂,
        update_of_notMem_range_comp idx x hp₂, map_add, LinearMap.add_apply]
    · have hqp1 : p₁ ≠ idx q := fun h ↦ hp₁ ⟨q, h.symm⟩
      have hqp2 : p₂ ≠ idx q := fun h ↦ hp₂ ⟨q, h.symm⟩
      rw [Function.update_of_ne hqp1, Function.update_of_ne hqp1, Function.update_of_ne hqp1,
        Function.update_of_ne hqp2, Function.update_of_ne hqp2, Function.update_of_ne hqp2,
        update_comp_embedding, update_comp_embedding, update_comp_embedding,
        f.map_update_add, map_add]
  map_update_smul' x r s u := by
    rcases hcover r with rfl | rfl | ⟨q, rfl⟩
    · rw [Function.update_self, Function.update_self, Function.update_of_ne hp.symm,
        Function.update_of_ne hp.symm, update_of_notMem_range_comp idx x hp₁,
        update_of_notMem_range_comp idx x hp₁, map_smul]
      rfl
    · rw [Function.update_self, Function.update_self, Function.update_of_ne hp,
        Function.update_of_ne hp, update_of_notMem_range_comp idx x hp₂,
        update_of_notMem_range_comp idx x hp₂, map_smul, LinearMap.smul_apply]
      rfl
    · have hqp1 : p₁ ≠ idx q := fun h ↦ hp₁ ⟨q, h.symm⟩
      have hqp2 : p₂ ≠ idx q := fun h ↦ hp₂ ⟨q, h.symm⟩
      rw [Function.update_of_ne hqp1, Function.update_of_ne hqp1,
        Function.update_of_ne hqp2, Function.update_of_ne hqp2,
        update_comp_embedding, update_comp_embedding, f.map_update_smul, map_smul]

@[simp]
theorem rawPairActionMultilinear_apply (φ : L →ₗ[R] L →ₗ[R] Module.End R V)
    {k m : ℕ} (p₁ p₂ : Fin m) (hp : p₁ ≠ p₂) (idx : Fin k ↪ Fin m)
    (hp₁ : p₁ ∉ Set.range idx) (hp₂ : p₂ ∉ Set.range idx)
    (hcover : ∀ r : Fin m, r = p₁ ∨ r = p₂ ∨ r ∈ Set.range idx)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V) (x : Fin m → L) :
    rawPairActionMultilinear φ p₁ p₂ hp idx hp₁ hp₂ hcover f x =
      φ (x p₁) (x p₂) (f (x ∘ idx)) := by rfl

/-- Auxiliary multilinear map applying a trilinear bracket inside one entry of `f`. -/
def rawBracketActionMultilinear (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    {k m : ℕ} (p₁ p₂ : Fin m) (hp : p₁ ≠ p₂) (idx : Fin k ↪ Fin m)
    (hp₁ : p₁ ∉ Set.range idx) (hp₂ : p₂ ∉ Set.range idx)
    (hcover : ∀ r : Fin m, r = p₁ ∨ r = p₂ ∨ r ∈ Set.range idx) (q₀ : Fin k)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V) :
    MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ L) V where
  toFun x := f (Function.update (x ∘ idx) q₀ (b (x p₁) (x p₂) ((x ∘ idx) q₀)))
  map_update_add' x r u v := by
    rcases hcover r with rfl | rfl | ⟨q, rfl⟩
    · have hq0 : idx q₀ ≠ r := fun h ↦ hp₁ ⟨q₀, h⟩
      simp only [Function.comp_apply]
      rw [Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne hp.symm, Function.update_of_ne hp.symm,
        Function.update_of_ne hp.symm, Function.update_of_ne hq0, Function.update_of_ne hq0,
        Function.update_of_ne hq0, update_of_notMem_range_comp idx x hp₁,
        update_of_notMem_range_comp idx x hp₁, update_of_notMem_range_comp idx x hp₁]
      simp only [map_add, LinearMap.add_apply]
      exact f.map_update_add (x ∘ idx) q₀ (b u (x p₂) (x (idx q₀))) (b v (x p₂) (x (idx q₀)))
    · have hq0 : idx q₀ ≠ r := fun h ↦ hp₂ ⟨q₀, h⟩
      simp only [Function.comp_apply]
      rw [Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne hp, Function.update_of_ne hp, Function.update_of_ne hp,
        Function.update_of_ne hq0, Function.update_of_ne hq0, Function.update_of_ne hq0,
        update_of_notMem_range_comp idx x hp₂, update_of_notMem_range_comp idx x hp₂,
        update_of_notMem_range_comp idx x hp₂]
      simp only [map_add, LinearMap.add_apply]
      exact f.map_update_add (x ∘ idx) q₀ (b (x p₁) u (x (idx q₀))) (b (x p₁) v (x (idx q₀)))
    · have hqp1 : p₁ ≠ idx q := fun h ↦ hp₁ ⟨q, h.symm⟩
      have hqp2 : p₂ ≠ idx q := fun h ↦ hp₂ ⟨q, h.symm⟩
      rw [Function.update_of_ne hqp1, Function.update_of_ne hqp1, Function.update_of_ne hqp1,
        Function.update_of_ne hqp2, Function.update_of_ne hqp2, Function.update_of_ne hqp2,
        update_comp_embedding, update_comp_embedding, update_comp_embedding]
      by_cases hqq : q = q₀
      · subst hqq
        rw [Function.update_idem, Function.update_idem, Function.update_idem,
          Function.update_self, Function.update_self, Function.update_self, map_add]
        exact f.map_update_add (x ∘ idx) q (b (x p₁) (x p₂) u) (b (x p₁) (x p₂) v)
      · rw [Function.update_of_ne (Ne.symm hqq), Function.update_of_ne (Ne.symm hqq),
          Function.update_of_ne (Ne.symm hqq),
          Function.update_comm hqq (f := x ∘ idx),
          Function.update_comm hqq (f := x ∘ idx),
          Function.update_comm hqq (f := x ∘ idx)]
        exact f.map_update_add
          (Function.update (x ∘ idx) q₀ (b (x p₁) (x p₂) (x (idx q₀)))) q u v
  map_update_smul' x r s u := by
    rcases hcover r with rfl | rfl | ⟨q, rfl⟩
    · have hq0 : idx q₀ ≠ r := fun h ↦ hp₁ ⟨q₀, h⟩
      simp only [Function.comp_apply]
      rw [Function.update_self, Function.update_self, Function.update_of_ne hp.symm,
        Function.update_of_ne hp.symm, Function.update_of_ne hq0, Function.update_of_ne hq0,
        update_of_notMem_range_comp idx x hp₁, update_of_notMem_range_comp idx x hp₁]
      simp only [map_smul, LinearMap.smul_apply]
      exact f.map_update_smul (x ∘ idx) q₀ s (b u (x p₂) (x (idx q₀)))
    · have hq0 : idx q₀ ≠ r := fun h ↦ hp₂ ⟨q₀, h⟩
      simp only [Function.comp_apply]
      rw [Function.update_self, Function.update_self, Function.update_of_ne hp,
        Function.update_of_ne hp, Function.update_of_ne hq0, Function.update_of_ne hq0,
        update_of_notMem_range_comp idx x hp₂, update_of_notMem_range_comp idx x hp₂]
      simp only [map_smul, LinearMap.smul_apply]
      exact f.map_update_smul (x ∘ idx) q₀ s (b (x p₁) u (x (idx q₀)))
    · have hqp1 : p₁ ≠ idx q := fun h ↦ hp₁ ⟨q, h.symm⟩
      have hqp2 : p₂ ≠ idx q := fun h ↦ hp₂ ⟨q, h.symm⟩
      rw [Function.update_of_ne hqp1, Function.update_of_ne hqp1,
        Function.update_of_ne hqp2, Function.update_of_ne hqp2,
        update_comp_embedding, update_comp_embedding]
      by_cases hqq : q = q₀
      · subst hqq
        rw [Function.update_idem, Function.update_idem, Function.update_self,
          Function.update_self, map_smul]
        exact f.map_update_smul (x ∘ idx) q s (b (x p₁) (x p₂) u)
      · rw [Function.update_of_ne (Ne.symm hqq), Function.update_of_ne (Ne.symm hqq),
          Function.update_comm hqq (f := x ∘ idx),
          Function.update_comm hqq (f := x ∘ idx)]
        exact f.map_update_smul
          (Function.update (x ∘ idx) q₀ (b (x p₁) (x p₂) (x (idx q₀)))) q s u

@[simp]
theorem rawBracketActionMultilinear_apply (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    {k m : ℕ} (p₁ p₂ : Fin m) (hp : p₁ ≠ p₂) (idx : Fin k ↪ Fin m)
    (hp₁ : p₁ ∉ Set.range idx) (hp₂ : p₂ ∉ Set.range idx)
    (hcover : ∀ r : Fin m, r = p₁ ∨ r = p₂ ∨ r ∈ Set.range idx) (q₀ : Fin k)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V) (x : Fin m → L) :
    rawBracketActionMultilinear b p₁ p₂ hp idx hp₁ hp₂ hcover q₀ f x =
      f (Function.update (x ∘ idx) q₀ (b (x p₁) (x p₂) ((x ∘ idx) q₀))) := by rfl

/-- Raw Yamaguti coboundary on multilinear maps `L^{2m+1} → V`. -/
def yamagutiRawCoboundary (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (m : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ L) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 3) ↦ L) V where
  toFun f :=
    rawPairActionMultilinear θ ⟨2 * m + 1, by omega⟩ ⟨2 * m + 2, by omega⟩
      (by simp [Fin.ext_iff]) (yamagutiPrefixIdx m)
      (yamagutiPrefixIdx_notMem_right m).1 (yamagutiPrefixIdx_notMem_right m).2
      (yamagutiPrefixIdx_cover m) f -
    rawPairActionMultilinear θ ⟨2 * m, by omega⟩ ⟨2 * m + 2, by omega⟩
      (by simp [Fin.ext_iff]) (yamagutiSnocIdx m)
      (yamagutiSnocIdx_notMem_right m).1 (yamagutiSnocIdx_notMem_right m).2
      (yamagutiSnocIdx_cover m) f +
    (∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
      rawPairActionMultilinear (tripleStructureOp θ) ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩
        (by simp [Fin.ext_iff]) (yamagutiOmitPairIdx i)
        (yamagutiOmitPairIdx_notMem_pair i).1 (yamagutiOmitPairIdx_notMem_pair i).2
        (yamagutiOmitPairIdx_cover i) f) -
    ∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
      ∑ k : Fin (2 * m + 1),
        if 2 * i.1 ≤ k.1 then
          rawBracketActionMultilinear b ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩
            (by simp [Fin.ext_iff]) (yamagutiOmitPairIdx i)
            (yamagutiOmitPairIdx_notMem_pair i).1 (yamagutiOmitPairIdx_notMem_pair i).2
            (yamagutiOmitPairIdx_cover i) k f
        else 0
  map_add' f g := by
    ext x
    simp only [sub_apply, add_apply, sum_apply, smul_apply,
      apply_ite (fun h : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 3) ↦ L) V ↦ h x),
      zero_apply, rawPairActionMultilinear_apply, rawBracketActionMultilinear_apply, map_add]
    have hite : ∀ (P : Prop) [Decidable P] (u v : V),
        (if P then u + v else (0 : V)) = (if P then u else 0) + (if P then v else 0) := by
      intro P _ u v; split_ifs <;> simp
    simp only [hite, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' r f := by
    ext x
    simp only [RingHom.id_apply, smul_apply, sub_apply, add_apply, sum_apply,
      apply_ite (fun h : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 3) ↦ L) V ↦ h x),
      zero_apply, rawPairActionMultilinear_apply, rawBracketActionMultilinear_apply, map_smul]
    have hite : ∀ (P : Prop) [Decidable P] (u : V),
        (if P then r • u else (0 : V)) = r • (if P then u else 0) := by
      intro P _ u; split_ifs <;> simp
    simp only [hite, Finset.smul_sum, smul_comm r, smul_sub, smul_add]

theorem yamagutiRawCoboundary_apply (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (m : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ L) V)
    (x : Fin (2 * m + 3) → L) :
    yamagutiRawCoboundary b θ m f x =
      θ (x ⟨2 * m + 1, by omega⟩) (x ⟨2 * m + 2, by omega⟩) (f (x ∘ yamagutiPrefixIdx m)) -
      θ (x ⟨2 * m, by omega⟩) (x ⟨2 * m + 2, by omega⟩) (f (x ∘ yamagutiSnocIdx m)) +
      (∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
        tripleStructureOp θ (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
          (f (x ∘ yamagutiOmitPairIdx i))) -
      ∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
        ∑ k : Fin (2 * m + 1),
          if 2 * i.1 ≤ k.1 then
            f (Function.update (x ∘ yamagutiOmitPairIdx i) k
              (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                ((x ∘ yamagutiOmitPairIdx i) k)))
          else 0 := by
  simp only [yamagutiRawCoboundary, LinearMap.coe_mk, AddHom.coe_mk, sub_apply,
    add_apply, sum_apply, smul_apply,
    apply_ite (fun h : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 3) ↦ L) V ↦ h x),
    zero_apply, rawPairActionMultilinear_apply, rawBracketActionMultilinear_apply]

theorem yamagutiRawContract_rawCoboundary (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (m : ℕ) (a c : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * (m + 1) + 1) ↦ L) V) :
    yamagutiRawContract a c (2 * (m + 1) + 1) (yamagutiRawCoboundary b θ (m + 1) f) =
      ((-1 : ℤ) ^ (m + 1)) • yamagutiRawLieDeriv b θ a c (2 * (m + 1) + 1) f +
        yamagutiRawCoboundary b θ m (yamagutiRawContract a c (2 * m + 1) f) := by
  ext y
  rw [yamagutiRawContract_apply, yamagutiRawCoboundary_apply]
  simp only [add_apply, smul_apply,
    yamagutiRawLieDeriv_apply, yamagutiRawCoboundary_apply, yamagutiRawContract_apply]
  have h2m1 : ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L)
      ⟨2 * (m + 1) + 1, by omega⟩) = y ⟨2 * m + 1, by omega⟩ := rfl
  have h2m2 : ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L)
      ⟨2 * (m + 1) + 2, by omega⟩) = y ⟨2 * m + 2, by omega⟩ := rfl
  have h2m0 : ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L)
      ⟨2 * (m + 1), by omega⟩) = y ⟨2 * m, by omega⟩ := rfl
  rw [h2m1, h2m2, h2m0, cons_cons_comp_prefixIdx, cons_cons_comp_snocIdx]
  rw [Fin.sum_univ_succ (n := m + 1), Fin.sum_univ_succ (n := m + 1)]
  have h0_1 : ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L)
      ⟨2 * (0 : Fin (m + 2)).1, by omega⟩) = a := rfl
  have h0_2 : ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L)
      ⟨2 * (0 : Fin (m + 2)).1 + 1, by omega⟩) = c := rfl
  have hBr0 :
      (∑ k : Fin (2 * (m + 1) + 1),
        if 2 * (0 : Fin (m + 2)).1 ≤ k.1 then
          f (Function.update y k (b a c (y k)))
        else 0) =
      ∑ r : Fin (2 * (m + 1) + 1), f (Function.update y r (b a c (y r))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [h0_1, h0_2, cons_cons_comp_omitPairIdx_zero, hBr0]
  simp only [Fin.val_zero, zero_add]
  have hD_succ :
      (∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i.succ.1 + (m + 1))) •
        tripleStructureOp θ
          ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L) ⟨2 * i.succ.1, by omega⟩)
          ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L) ⟨2 * i.succ.1 + 1, by omega⟩)
          (f ((Fin.cons a (Fin.cons c y)) ∘ yamagutiOmitPairIdx i.succ))) =
      ∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
        tripleStructureOp θ (y ⟨2 * i.1, by omega⟩) (y ⟨2 * i.1 + 1, by omega⟩)
          (f (Fin.cons a (Fin.cons c (y ∘ yamagutiOmitPairIdx i)))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : i.succ.1 + (m + 1) = (i.1 + m) + 2 := by simp; omega
    have hpow : ((-1 : ℤ) ^ (i.succ.1 + (m + 1))) = (-1 : ℤ) ^ (i.1 + m) := by
      rw [hexp, pow_add]; simp
    have hi1 : ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L)
        ⟨2 * i.succ.1, by omega⟩) = y ⟨2 * i.1, by omega⟩ := rfl
    have hi2 : ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L)
        ⟨2 * i.succ.1 + 1, by omega⟩) = y ⟨2 * i.1 + 1, by omega⟩ := rfl
    rw [hpow, hi1, hi2, cons_cons_comp_omitPairIdx_succ]
  have hBr_succ :
      (∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i.succ.1 + (m + 1))) •
        ∑ k : Fin (2 * (m + 1) + 1),
          if 2 * i.succ.1 ≤ k.1 then
            f (Function.update ((Fin.cons a (Fin.cons c y)) ∘ yamagutiOmitPairIdx i.succ) k
              (b ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L)
                  ⟨2 * i.succ.1, by omega⟩)
                ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L)
                  ⟨2 * i.succ.1 + 1, by omega⟩)
                (((Fin.cons a (Fin.cons c y)) ∘ yamagutiOmitPairIdx i.succ) k)))
          else 0) =
      ∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
        ∑ k : Fin (2 * m + 1),
          if 2 * i.1 ≤ k.1 then
            f (Fin.cons a (Fin.cons c (Function.update (y ∘ yamagutiOmitPairIdx i) k
              (b (y ⟨2 * i.1, by omega⟩) (y ⟨2 * i.1 + 1, by omega⟩)
                ((y ∘ yamagutiOmitPairIdx i) k)))))
          else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : i.succ.1 + (m + 1) = (i.1 + m) + 2 := by simp; omega
    have hpow : ((-1 : ℤ) ^ (i.succ.1 + (m + 1))) = (-1 : ℤ) ^ (i.1 + m) := by
      rw [hexp, pow_add]; simp
    rw [hpow, cons_cons_comp_omitPairIdx_succ]
    congr 1
    have hsplit2 : ∀ (g : Fin (2 * (m + 1) + 1) → V),
        (∑ k : Fin (2 * (m + 1) + 1), g k) =
          g 0 + g 1 + ∑ k : Fin (2 * m + 1), g ⟨k.1 + 2, by omega⟩ := by
      intro g
      rw [← Fintype.sum_equiv (finCongr (by omega : 2 * m + 3 = 2 * (m + 1) + 1))
        (fun k : Fin (2 * m + 3) ↦ g ⟨k.1, by omega⟩) g (fun _ ↦ rfl)]
      rw [Fin.sum_univ_succ (n := 2 * m + 2), Fin.sum_univ_succ (n := 2 * m + 1)]
      have h0 : (⟨(0 : Fin (2 * m + 3)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) = 0 :=
        Fin.ext rfl
      have h1 : (⟨(0 : Fin (2 * m + 2)).succ.1, by omega⟩ : Fin (2 * (m + 1) + 1)) = 1 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt])
      rw [h0, h1, add_assoc]
      rfl
    rw [hsplit2]
    have hk0 : ¬ (2 * i.succ.1 ≤ (0 : Fin (2 * (m + 1) + 1)).1) := by simp
    have hk1 : ¬ (2 * i.succ.1 ≤ (1 : Fin (2 * (m + 1) + 1)).1) := by
      simp [Nat.mod_eq_of_lt]; omega
    simp only [hk0, hk1, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle : (2 * i.succ.1 ≤ (⟨k.1 + 2, by omega⟩ : Fin (2 * (m + 1) + 1)).1) ↔
        (2 * i.1 ≤ k.1) := by
      simp; omega
    by_cases hk : 2 * i.1 ≤ k.1
    · have hk' : 2 * i.succ.1 ≤ (⟨k.1 + 2, by omega⟩ : Fin (2 * (m + 1) + 1)).1 := hle.mpr hk
      simp only [hk', hk, ↓reduceIte]
      have hi1 : ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L)
          ⟨2 * i.succ.1, by omega⟩) = y ⟨2 * i.1, by omega⟩ := rfl
      have hi2 : ((Fin.cons a (Fin.cons c y) : Fin (2 * (m + 1) + 3) → L)
          ⟨2 * i.succ.1 + 1, by omega⟩) = y ⟨2 * i.1 + 1, by omega⟩ := rfl
      have harg : ((Fin.cons a (Fin.cons c (y ∘ yamagutiOmitPairIdx i)) :
          Fin (2 * m + 3) → L) ⟨k.1 + 2, by omega⟩) = (y ∘ yamagutiOmitPairIdx i) k := rfl
      have hup :
          Function.update
            (Fin.cons a (Fin.cons c (y ∘ yamagutiOmitPairIdx i)) : Fin (2 * m + 3) → L)
            (⟨k.1 + 2, by omega⟩ : Fin (2 * (m + 1) + 1))
            (b (y ⟨2 * i.1, by omega⟩) (y ⟨2 * i.1 + 1, by omega⟩)
              ((y ∘ yamagutiOmitPairIdx i) k)) =
          Fin.cons a (Fin.cons c (Function.update (y ∘ yamagutiOmitPairIdx i) k
            (b (y ⟨2 * i.1, by omega⟩) (y ⟨2 * i.1 + 1, by omega⟩)
              ((y ∘ yamagutiOmitPairIdx i) k)))) := by
        have hkidx : (⟨k.1 + 2, by omega⟩ : Fin (2 * (m + 1) + 1)) =
            (⟨k.1 + 1, by omega⟩ : Fin (2 * m + 2)).succ := rfl
        have hkidx2 : (⟨k.1 + 1, by omega⟩ : Fin (2 * m + 2)) = k.succ := rfl
        rw [hkidx, hkidx2, update_cons_succ', update_cons_succ']
      rw [hi1, hi2, harg, hup]
    · have hk' : ¬ (2 * i.succ.1 ≤ (⟨k.1 + 2, by omega⟩ : Fin (2 * (m + 1) + 1)).1) :=
        fun h ↦ hk (hle.mp h)
      simp only [hk', hk, ↓reduceIte]
  rw [hD_succ, hBr_succ]
  simp only [smul_sub]
  abel

private lemma yamagutiRawCoboundary_zero_eval (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * 0 + 1) ↦ L) V) (u v w : L) :
    yamagutiRawCoboundary b θ 0 f
        (tripleAppend (m := 0) (fun i : Fin 0 ↦ Fin.elim0 i) u v w) =
      θ v w (f ![u]) - θ u w (f ![v]) + tripleStructureOp θ u v (f ![w]) - f ![b u v w] := by
  rw [yamagutiRawCoboundary_apply]
  have hinner : ∀ (g : Fin (2 * 0 + 1) → V), (∑ k : Fin (2 * 0 + 1), g k) = g 0 := fun g ↦
    Finset.sum_eq_single 0 (fun k _ hk ↦ absurd (Fin.ext (by omega : k.1 = 0)) hk)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [Fin.sum_univ_one, Fin.sum_univ_one, hinner]
  have hx0 : (tripleAppend (m := 0) (fun i : Fin 0 ↦ Fin.elim0 i) u v w) ⟨0, by omega⟩ = u := rfl
  have hx1 : (tripleAppend (m := 0) (fun i : Fin 0 ↦ Fin.elim0 i) u v w) ⟨1, by omega⟩ = v := rfl
  have hx2 : (tripleAppend (m := 0) (fun i : Fin 0 ↦ Fin.elim0 i) u v w) ⟨2, by omega⟩ = w := rfl
  have hp : ((tripleAppend (m := 0) (fun i : Fin 0 ↦ Fin.elim0 i) u v w) ∘
      yamagutiPrefixIdx 0) = ![u] := by ext i; fin_cases i; rfl
  have hs : ((tripleAppend (m := 0) (fun i : Fin 0 ↦ Fin.elim0 i) u v w) ∘
      yamagutiSnocIdx 0) = ![v] := by ext i; fin_cases i; simp; rfl
  have ho : ((tripleAppend (m := 0) (fun i : Fin 0 ↦ Fin.elim0 i) u v w) ∘
      yamagutiOmitPairIdx (m := 0) 0) = ![w] := by ext i; fin_cases i; simp; rfl
  have hup : Function.update ![w] (0 : Fin 1) (b u v (![w] 0)) = ![b u v w] := by
    ext i; fin_cases i; rfl
  simp only [Fin.val_zero, Nat.mul_zero, zero_add, pow_zero, one_smul, le_refl, ↓reduceIte]
  rw [hx0, hx1, hx2, hp, hs, ho, hup]

theorem yamagutiRawCoboundary_mem {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) (θ : L →ₗ[R] L →ₗ[R] Module.End R V) :
    ∀ {m : ℕ} {f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ L) V},
      IsYamagutiCochain f → IsYamagutiCochain (n := m + 1) (yamagutiRawCoboundary b θ m f)
  | 0, f, _ => by
    refine (isYamagutiCochain_succ (m := 0) (yamagutiRawCoboundary b θ 0 f)).mpr ?_
    have heval := yamagutiRawCoboundary_zero_eval b θ f
    have hf0 : f ![0] = 0 := by
      have h : (![(0 : L)] : Fin 1 → L) = Function.update ![0] 0 ((0 : R) • (0 : L)) := by
        ext i; fin_cases i; simp
      rw [h, f.map_update_smul, RingHom.id_apply, zero_smul]
    refine ⟨fun p x y ↦ ?_, fun p x y z ↦ ?_⟩
    · have hp : p = fun i : Fin 0 ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
      subst hp
      rw [heval x x y, (isLieTripleSystem_iff b).mp hb |>.1 x y, hf0]
      simp
    · have hp : p = fun i : Fin 0 ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
      subst hp
      rw [heval x y z, heval y z x, heval z x y]
      have hcyc : b x y z + b y z x + b z x y = 0 := (isLieTripleSystem_iff b).mp hb |>.2.1 x y z
      have hfcyc : f ![b x y z] + f ![b y z x] + f ![b z x y] = 0 := by
        have h0a : (![b x y z] : Fin 1 → L) = Function.update ![0] 0 (b x y z) := by
          ext i; fin_cases i; rfl
        have h0b : (![b y z x] : Fin 1 → L) = Function.update ![0] 0 (b y z x) := by
          ext i; fin_cases i; rfl
        have h0c : (![b z x y] : Fin 1 → L) = Function.update ![0] 0 (b z x y) := by
          ext i; fin_cases i; rfl
        have h0z : Function.update (![(0 : L)] : Fin 1 → L) 0 0 = ![0] := by
          ext i; fin_cases i; rfl
        rw [h0a, h0b, h0c, ← f.map_update_add, ← f.map_update_add, hcyc, h0z]
        exact hf0
      simp only [tripleStructureOp_apply, LinearMap.sub_apply]
      have hrearr :
          (θ y z (f ![x]) - θ x z (f ![y]) + (θ y x (f ![z]) - θ x y (f ![z])) - f ![b x y z]) +
            (θ z x (f ![y]) - θ y x (f ![z]) + (θ z y (f ![x]) - θ y z (f ![x])) - f ![b y z x]) +
            (θ x y (f ![z]) - θ z y (f ![x]) + (θ x z (f ![y]) - θ z x (f ![y])) - f ![b z x y]) =
            -(f ![b x y z] + f ![b y z x] + f ![b z x y]) := by
        abel
      rw [hrearr, hfcyc, neg_zero]
  | k + 1, f, hf => by
    rw [isYamagutiCochain_succ]
    refine ⟨fun p x y ↦ ?_, fun p x y z ↦ ?_⟩
    · have hp : p = Fin.cons (p 0) (Fin.cons (p 1) (fun q : Fin (2 * k) ↦ p q.succ.succ)) := by
        ext i; exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
      rw [hp, ← cons_tripleAppend]
      have hmagic := DFunLike.congr_fun
        (yamagutiRawContract_rawCoboundary b θ k (p 0) (p 1) f)
        (tripleAppend (fun q : Fin (2 * k) ↦ p q.succ.succ) x x y)
      rw [yamagutiRawContract_apply] at hmagic
      rw [hmagic]
      simp only [add_apply, smul_apply]
      have hL := (yamagutiRawLieDeriv_mem b θ (p 0) (p 1) hf).1
        (fun q : Fin (2 * k) ↦ p q.succ.succ) x y
      have hC := (yamagutiRawCoboundary_mem hb θ
        (yamagutiRawContract_mem (a := p 0) (c := p 1) hf)).1
        (fun q : Fin (2 * k) ↦ p q.succ.succ) x y
      rw [hL, hC, smul_zero, add_zero]
    · have hp : p = Fin.cons (p 0) (Fin.cons (p 1) (fun q : Fin (2 * k) ↦ p q.succ.succ)) := by
        ext i; exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
      rw [hp, ← cons_tripleAppend, ← cons_tripleAppend, ← cons_tripleAppend]
      have hmagic1 := DFunLike.congr_fun
        (yamagutiRawContract_rawCoboundary b θ k (p 0) (p 1) f)
        (tripleAppend (fun q : Fin (2 * k) ↦ p q.succ.succ) x y z)
      have hmagic2 := DFunLike.congr_fun
        (yamagutiRawContract_rawCoboundary b θ k (p 0) (p 1) f)
        (tripleAppend (fun q : Fin (2 * k) ↦ p q.succ.succ) y z x)
      have hmagic3 := DFunLike.congr_fun
        (yamagutiRawContract_rawCoboundary b θ k (p 0) (p 1) f)
        (tripleAppend (fun q : Fin (2 * k) ↦ p q.succ.succ) z x y)
      rw [yamagutiRawContract_apply] at hmagic1 hmagic2 hmagic3
      rw [hmagic1, hmagic2, hmagic3]
      simp only [add_apply, smul_apply]
      have hL := (yamagutiRawLieDeriv_mem b θ (p 0) (p 1) hf).2
        (fun q : Fin (2 * k) ↦ p q.succ.succ) x y z
      have hC := (yamagutiRawCoboundary_mem hb θ
        (yamagutiRawContract_mem (a := p 0) (c := p 1) hf)).2
        (fun q : Fin (2 * k) ↦ p q.succ.succ) x y z
      let s : ℤ := (-1 : ℤ) ^ (k + 1)
      let Lf := yamagutiRawLieDeriv b θ (p 0) (p 1) (2 * (k + 1) + 1) f
      let Cf := yamagutiRawCoboundary b θ k (yamagutiRawContract (p 0) (p 1) (2 * k + 1) f)
      let t1 := tripleAppend (fun q : Fin (2 * k) ↦ p q.succ.succ) x y z
      let t2 := tripleAppend (fun q : Fin (2 * k) ↦ p q.succ.succ) y z x
      let t3 := tripleAppend (fun q : Fin (2 * k) ↦ p q.succ.succ) z x y
      change (s • Lf t1 + Cf t1) + (s • Lf t2 + Cf t2) + (s • Lf t3 + Cf t3) = 0
      have hrearr : (s • Lf t1 + Cf t1) + (s • Lf t2 + Cf t2) + (s • Lf t3 + Cf t3) =
          s • (Lf t1 + Lf t2 + Lf t3) + (Cf t1 + Cf t2 + Cf t3) := by
        simp only [smul_add]; abel
      rw [hrearr, hL, hC, smul_zero, add_zero]

/-- The Yamaguti coboundary operator `δ_{n+1} : C^{2n+1}(L, V) →ₗ[R] C^{2n+3}(L, V)`. -/
def yamagutiCoboundaryStep (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) (n : ℕ) :
    YamagutiCochain R L V n →ₗ[R] YamagutiCochain R L V (n + 1) where
  toFun f := ⟨yamagutiRawCoboundary b θ n f.toMultilinearMap,
    yamagutiRawCoboundary_mem hb θ f.isYamaguti'⟩
  map_add' f g := YamagutiCochain.toMultilinearMap_injective
    ((yamagutiRawCoboundary b θ n).map_add f.toMultilinearMap g.toMultilinearMap)
  map_smul' r f := YamagutiCochain.toMultilinearMap_injective
    ((yamagutiRawCoboundary b θ n).map_smul r f.toMultilinearMap)

@[simp, grind =]
theorem yamagutiCoboundaryStep_apply (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) (n : ℕ)
    (f : YamagutiCochain R L V n) (x : Fin (2 * (n + 1) + 1) → L) :
    yamagutiCoboundaryStep b θ hb n f x =
      θ (x ⟨2 * n + 1, by omega⟩) (x ⟨2 * n + 2, by omega⟩) (f (x ∘ yamagutiPrefixIdx n)) -
      θ (x ⟨2 * n, by omega⟩) (x ⟨2 * n + 2, by omega⟩) (f (x ∘ yamagutiSnocIdx n)) +
      (∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i.1 + n)) •
        tripleStructureOp θ (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
          (f (x ∘ yamagutiOmitPairIdx i))) -
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i.1 + n)) •
        ∑ k : Fin (2 * n + 1),
          if 2 * i.1 ≤ k.1 then
            f (Function.update (x ∘ yamagutiOmitPairIdx i) k
              (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                ((x ∘ yamagutiOmitPairIdx i) k)))
          else 0 := by
  exact yamagutiRawCoboundary_apply b θ n f.toMultilinearMap x

/-- Explicit formula for `yamagutiCoboundaryStep` in degree `0` (`C¹(L, V) → C³(L, V)`). -/
@[grind =]
theorem yamagutiCoboundaryStep_zero_apply (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b)
    (f : YamagutiCochain R L V 0) (u v w : L) :
    yamagutiCoboundaryStep b θ hb 0 f ![u, v, w] =
      θ v w (f ![u]) - θ u w (f ![v]) + tripleStructureOp θ u v (f ![w]) - f ![b u v w] := by
  have h : (![u, v, w] : Fin 3 → L) =
      tripleAppend (m := 0) (fun i : Fin 0 ↦ Fin.elim0 i) u v w := by
    ext i; fin_cases i <;> rfl
  rw [h]
  exact yamagutiRawCoboundary_zero_eval b θ f.toMultilinearMap u v w

/-- Cartan magic formula for interior contraction and `yamagutiCoboundaryStep`. -/
theorem yamagutiContract_coboundaryStep (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) (n : ℕ)
    (a c : L) (f : YamagutiCochain R L V (n + 1)) :
    yamagutiContract a c (yamagutiCoboundaryStep b θ hb (n + 1) f) =
      ((-1 : ℤ) ^ (n + 1)) • yamagutiLieDeriv b θ a c (n + 1) f +
        yamagutiCoboundaryStep b θ hb n (yamagutiContract a c f) := by
  ext y
  have h := DFunLike.congr_fun
    (yamagutiRawContract_rawCoboundary b θ n a c f.toMultilinearMap) y
  simp only [add_apply, smul_apply] at h
  simpa only [YamagutiCochain.coe_toMultilinearMap, YamagutiCochain.add_apply,
    YamagutiCochain.zsmul_apply, yamagutiContract_apply, yamagutiCoboundaryStep_apply,
    yamagutiLieDeriv_apply, yamagutiRawContract_apply, yamagutiRawCoboundary_apply,
    yamagutiRawLieDeriv_apply] using h

end YamagutiCoboundary

end LinearMap

end PaperLib
