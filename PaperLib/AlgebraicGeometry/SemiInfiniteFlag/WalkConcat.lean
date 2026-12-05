module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.DecoratedWalk

/-!
# Concatenation of Decorated Quantum Walks and `twistShift` Factorization

Develops the concatenation theory of decorated quantum walks along concatenated alcove paths
`Γ ++ Ξ`:

1. **Concatenation of decorated walks**: index embeddings `appendIdxLeft` / `appendIdxRight`,
   walk-sequence concatenation `walkSeqAppend` and decoration concatenation `walkDecAppend`,
   the concatenated decorated walk `walkAppend`, the canonical bijection
   `decoratedWalkAppendEquiv`, and the disjoint step-set partitions `stepSet_walkAppend`,
   `downStepSet_walkAppend`, and `staySimpleSet_walkAppend`.
2. **Additivity of walk invariants**: multiplicativity of signs (`walkSign_walkAppend`),
   additivity of quantum weights and coweights (`qwt_walkAppend`, `qwtCoroot_walkAppend`),
   additivity of walk weights (`walkWt_walkAppend`), and the cross-term formulas for auxiliary
   and total degrees (`walkDeg'_walkAppend`, `walkDeg_walkAppend`).
3. **Reduced path existence and `walkSum` factorization**: `isAlcovePath_flatten`,
   `exists_isReducedAlcovePath`, and the algebraic `twistShift` factorization `walkSum_append`.

## Main declarations

* `RootPairing.SemiInfiniteFlag.appendIdxLeft`, `appendIdxRight`, `walkSeqAppend`,
  `walkDecAppend`, `walkAppend`, `decoratedWalkAppendEquiv`
* `RootPairing.SemiInfiniteFlag.walkEnd_walkAppend`, `stepSet_walkAppend`,
  `downStepSet_walkAppend`, `staySimpleSet_walkAppend`
* `RootPairing.SemiInfiniteFlag.walkSign_walkAppend`, `qwt_walkAppend`, `qwtCoroot_walkAppend`,
  `walkWt_walkAppend`, `walkDeg'_walkAppend`, `walkDeg_walkAppend`
* `RootPairing.SemiInfiniteFlag.isAlcovePath_flatten`, `exists_isReducedAlcovePath`
* `RootPairing.SemiInfiniteFlag.walkSum_append`
-/

public section

namespace RootPairing.SemiInfiniteFlag

/-! ### Private summation helpers -/

private lemma filter_lt_succ_univ {n k : ℕ} (hk : k < n) :
    (Finset.univ : Finset (Fin n)).filter (fun u ↦ u.1 < k + 1) =
      insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin n)).filter (fun u ↦ u.1 < k)) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma sum_fin_sub_eq {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n + 1) → A) :
    ∑ t : Fin n, (f t.succ - f t.castSucc) = f (Fin.last n) - f 0 := by
  have htel : ∀ k : ℕ, (hk : k ≤ n) →
      ∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ u.1 < k),
        (f t.succ - f t.castSucc) = f ⟨k, Nat.lt_succ_of_le hk⟩ - f 0 := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; have hk' : k < n := Nat.lt_of_succ_le hk
      rw [filter_lt_succ_univ hk', Finset.sum_insert (by simp), ih (Nat.le_of_lt hk')]
      change (f ⟨k + 1, Nat.lt_succ_of_le hk⟩ - f ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩) +
          (f ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩ - f 0) = _
      abel
  have hfull := htel n le_rfl
  rwa [show (Finset.univ : Finset (Fin n)).filter (fun u ↦ u.1 < n) = Finset.univ by
    ext u; simp] at hfull

private lemma list_sum_mem_weightLattice {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) {L : List M}
    (hL : ∀ x ∈ L, x ∈ P.weightLattice) : L.sum ∈ P.weightLattice := by
  induction L with
  | nil => exact zero_mem _
  | cons x L ih =>
    exact add_mem (hL x (List.mem_cons_self ..)) (ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy))

private lemma intPairing_sum_left {ι R M N α : Type*} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (s : Finset α)
    (f : α → M) (hf : ∀ a ∈ s, f a ∈ P.weightLattice) {y : N} (hy : y ∈ P.corootSpan ℤ) :
    intPairing P (∑ a ∈ s, f a) y = ∑ a ∈ s, intPairing P (f a) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      intPairing_add_left P (hf a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)) hy,
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)]

private lemma intPairing_sum_right {ι R M N α : Type*} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (s : Finset α)
    {x : M} (hx : x ∈ P.weightLattice) (g : α → N) (hg : ∀ a ∈ s, g a ∈ P.corootSpan ℤ) :
    intPairing P x (∑ a ∈ s, g a) = ∑ a ∈ s, intPairing P x (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      intPairing_add_right P hx (hg a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)),
      ih fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)]

private lemma sum_abel_intPairing {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) {n : ℕ}
    (f : Fin (n + 1) → M) (hf : ∀ i, f i ∈ P.weightLattice)
    (g : ℕ → N) (hg0 : g 0 = 0) (hg : ∀ k, g k ∈ P.corootSpan ℤ) :
    (∑ t : Fin n, intPairing P (f t.succ - f t.castSucc) (g (t.1 + 1))) -
        intPairing P (f (Fin.last n)) (g n) =
      -∑ t : Fin n, intPairing P (f t.castSucc) (g (t.1 + 1) - g t.1) := by
  have htel : ∀ k : ℕ, (hk : k ≤ n) →
      ∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ u.1 < k),
        intPairing P (f t.succ - f t.castSucc) (g (t.1 + 1)) =
      intPairing P (f ⟨k, Nat.lt_succ_of_le hk⟩) (g k) -
        ∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ u.1 < k),
          intPairing P (f t.castSucc) (g (t.1 + 1) - g t.1) := by
    intro k; induction k with
    | zero => intro _; simp [hg0]
    | succ k ih =>
      intro hk; have hk' : k < n := Nat.lt_of_succ_le hk
      rw [filter_lt_succ_univ hk', Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        ih (Nat.le_of_lt hk')]
      have h1 := intPairing_sub_left P (hf ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        (hf ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩) (hg (k + 1))
      have h2 := intPairing_sub_right P (hf ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩)
        (hg (k + 1)) (hg k)
      change intPairing P
          (f ⟨k + 1, Nat.lt_succ_of_le hk⟩ - f ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩)
          (g (k + 1)) + _ =
        intPairing P (f ⟨k + 1, Nat.lt_succ_of_le hk⟩) (g (k + 1)) -
          (intPairing P (f ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩) (g (k + 1) - g k) + _)
      rw [h1, h2]; ring
  have hfull := htel n le_rfl
  rw [show (Finset.univ : Finset (Fin n)).filter (fun u ↦ u.1 < n) = Finset.univ by
    ext u; simp] at hfull
  change (∑ t : Fin n, intPairing P (f t.succ - f t.castSucc) (g (t.1 + 1))) -
      intPairing P (f ⟨n, Nat.lt_succ_self n⟩) (g n) = _
  linarith

private lemma sum_ite_classical_eq {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℤ) :
    (∑ t : Fin n, @ite ℤ (t ∈ s) (Classical.propDecidable _) (f t) 0) = ∑ t ∈ s, f t := by
  classical
  have hfilt : (Finset.univ : Finset (Fin n)).filter (· ∈ s) = s := by ext t; simp
  rw [← hfilt, Finset.sum_filter]
  exact Finset.sum_congr rfl fun t _ ↦ by by_cases ht : t ∈ s <;> simp [ht]

/-! ### Index embeddings and concatenation of walk sequences and decorations -/

section WalkConcatIndex

variable {ι : Type*}

/-- Left index embedding `Fin Γ.length ↪ Fin (Γ ++ Ξ).length` (`Fin.castAdd` composed with
`List.length_append`). -/
def appendIdxLeft (Γ Ξ : List ι) : Fin Γ.length ↪ Fin (Γ ++ Ξ).length where
  toFun t := (Fin.castAdd Ξ.length t).cast List.length_append.symm
  inj' _ _ h := Fin.ext (by simpa using congrArg Fin.val h)

lemma appendIdxLeft_def (Γ Ξ : List ι) (t : Fin Γ.length) :
    appendIdxLeft Γ Ξ t = (Fin.castAdd Ξ.length t).cast List.length_append.symm := (rfl)

@[simp, grind =] theorem appendIdxLeft_val (Γ Ξ : List ι) (t : Fin Γ.length) :
    (appendIdxLeft Γ Ξ t).1 = t.1 := (rfl)

theorem getElem_append_appendIdxLeft (Γ Ξ : List ι) (t : Fin Γ.length) :
    (Γ ++ Ξ)[appendIdxLeft Γ Ξ t] = Γ[t] := by
  simp only [Fin.getElem_fin, appendIdxLeft_val]; exact List.getElem_append_left t.2

/-- Right index embedding `Fin Ξ.length ↪ Fin (Γ ++ Ξ).length` (`Fin.natAdd` composed with
`List.length_append`). -/
def appendIdxRight (Γ Ξ : List ι) : Fin Ξ.length ↪ Fin (Γ ++ Ξ).length where
  toFun q := (Fin.natAdd Γ.length q).cast List.length_append.symm
  inj' _ _ h := Fin.ext (by
    have hv := congrArg Fin.val h; simp only [Fin.val_cast, Fin.val_natAdd] at hv; omega)

lemma appendIdxRight_def (Γ Ξ : List ι) (q : Fin Ξ.length) :
    appendIdxRight Γ Ξ q = (Fin.natAdd Γ.length q).cast List.length_append.symm := (rfl)

@[simp, grind =] theorem appendIdxRight_val (Γ Ξ : List ι) (q : Fin Ξ.length) :
    (appendIdxRight Γ Ξ q).1 = Γ.length + q.1 := (rfl)

theorem getElem_append_appendIdxRight (Γ Ξ : List ι) (q : Fin Ξ.length) :
    (Γ ++ Ξ)[appendIdxRight Γ Ξ q] = Ξ[q] := by
  simp only [Fin.getElem_fin, appendIdxRight_val]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp

theorem disjoint_map_appendIdxLeft_appendIdxRight (Γ Ξ : List ι)
    (s₁ : Finset (Fin Γ.length)) (s₂ : Finset (Fin Ξ.length)) :
    Disjoint (s₁.map (appendIdxLeft Γ Ξ)) (s₂.map (appendIdxRight Γ Ξ)) := by
  rw [Finset.disjoint_left]
  rintro u hu₁ hu₂
  rw [Finset.mem_map] at hu₁ hu₂
  obtain ⟨t, _, rfl⟩ := hu₁; obtain ⟨q, _, hq⟩ := hu₂
  have hv := congrArg Fin.val hq; simp only [appendIdxLeft_val, appendIdxRight_val] at hv; omega

private lemma finset_append_eq_map {Γ Ξ : List ι}
    (s : Finset (Fin (Γ ++ Ξ).length)) (s₁ : Finset (Fin Γ.length)) (s₂ : Finset (Fin Ξ.length))
    (hL : ∀ t, appendIdxLeft Γ Ξ t ∈ s ↔ t ∈ s₁)
    (hR : ∀ q, appendIdxRight Γ Ξ q ∈ s ↔ q ∈ s₂) :
    s = s₁.map (appendIdxLeft Γ Ξ) ∪ s₂.map (appendIdxRight Γ Ξ) := by
  ext u; simp only [Finset.mem_union, Finset.mem_map]
  by_cases hu : u.1 < Γ.length
  · have heq : appendIdxLeft Γ Ξ ⟨u.1, hu⟩ = u := Fin.ext rfl
    rw [← heq, hL]
    refine ⟨fun h ↦ Or.inl ⟨⟨u.1, hu⟩, h, rfl⟩, ?_⟩
    rintro (⟨t, ht, htu⟩ | ⟨q, _, hqu⟩)
    · exact (appendIdxLeft Γ Ξ).injective htu ▸ ht
    · have hv := congrArg Fin.val hqu
      simp only [appendIdxLeft_val, appendIdxRight_val] at hv; omega
  · have hq : u.1 - Γ.length < Ξ.length := by have := u.2; simp at this; omega
    have heq : appendIdxRight Γ Ξ ⟨u.1 - Γ.length, hq⟩ = u := Fin.ext (by simp; omega)
    rw [← heq, hR]
    refine ⟨fun h ↦ Or.inr ⟨⟨u.1 - Γ.length, hq⟩, h, rfl⟩, ?_⟩
    rintro (⟨t, _, htu⟩ | ⟨q', hq', hqu⟩)
    · have hv := congrArg Fin.val htu
      simp only [appendIdxLeft_val, appendIdxRight_val] at hv; omega
    · exact (appendIdxRight Γ Ξ).injective hqu ▸ hq'

private lemma sum_fin_append {A : Type*} [AddCommMonoid A] (Γ Ξ : List ι)
    (f : Fin (Γ ++ Ξ).length → A) :
    ∑ u : Fin (Γ ++ Ξ).length, f u =
      (∑ t : Fin Γ.length, f (appendIdxLeft Γ Ξ t)) +
        ∑ q : Fin Ξ.length, f (appendIdxRight Γ Ξ q) := by
  have huniv : (Finset.univ : Finset (Fin (Γ ++ Ξ).length)) =
      Finset.univ.map (appendIdxLeft Γ Ξ) ∪ Finset.univ.map (appendIdxRight Γ Ξ) :=
    finset_append_eq_map Finset.univ Finset.univ Finset.univ (fun _ ↦ by simp) (fun _ ↦ by simp)
  rw [huniv, Finset.sum_union (disjoint_map_appendIdxLeft_appendIdxRight Γ Ξ _ _),
    Finset.sum_map, Finset.sum_map]

/-- Concatenation `bb * cc` of walk decorations along `Γ ++ Ξ`. -/
def walkDecAppend {Γ Ξ : List ι} (bb : Fin Γ.length → Bool) (cc : Fin Ξ.length → Bool) :
    Fin (Γ ++ Ξ).length → Bool :=
  fun u ↦
    if h : u.1 < Γ.length then bb ⟨u.1, h⟩
    else cc ⟨u.1 - Γ.length, by have := u.2; simp at this; omega⟩

lemma walkDecAppend_def {Γ Ξ : List ι} (bb : Fin Γ.length → Bool) (cc : Fin Ξ.length → Bool)
    (u : Fin (Γ ++ Ξ).length) :
    walkDecAppend bb cc u =
      if h : u.1 < Γ.length then bb ⟨u.1, h⟩
      else cc ⟨u.1 - Γ.length, by have := u.2; simp at this; omega⟩ := (rfl)

@[simp, grind =] theorem walkDecAppend_appendIdxLeft {Γ Ξ : List ι}
    (bb : Fin Γ.length → Bool) (cc : Fin Ξ.length → Bool) (t : Fin Γ.length) :
    walkDecAppend bb cc (appendIdxLeft Γ Ξ t) = bb t := by
  rw [walkDecAppend_def, dite_eq_left (show (appendIdxLeft Γ Ξ t).1 < Γ.length from t.2)]; rfl

@[simp, grind =] theorem walkDecAppend_appendIdxRight {Γ Ξ : List ι}
    (bb : Fin Γ.length → Bool) (cc : Fin Ξ.length → Bool) (q : Fin Ξ.length) :
    walkDecAppend bb cc (appendIdxRight Γ Ξ q) = cc q := by
  rw [walkDecAppend_def, dite_eq_right (show ¬ (appendIdxRight Γ Ξ q).1 < Γ.length by simp)]
  exact congrArg cc (Fin.ext (by simp))

private def walkDecSplitLeft {Γ Ξ : List ι} (dd : Fin (Γ ++ Ξ).length → Bool) :
    Fin Γ.length → Bool := fun t ↦ dd (appendIdxLeft Γ Ξ t)

private def walkDecSplitRight {Γ Ξ : List ι} (dd : Fin (Γ ++ Ξ).length → Bool) :
    Fin Ξ.length → Bool := fun q ↦ dd (appendIdxRight Γ Ξ q)

private lemma walkDecAppend_split {Γ Ξ : List ι} (dd : Fin (Γ ++ Ξ).length → Bool) :
    walkDecAppend (walkDecSplitLeft dd) (walkDecSplitRight dd) = dd := by
  funext u; rw [walkDecAppend_def]; split_ifs with h
  · exact congrArg dd (Fin.ext rfl)
  · exact congrArg dd (Fin.ext (by simp; omega))

section SeqAppend

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- Concatenation `(w₀, …, wₘ, v₁, …, vₚ)` of two Weyl-group walk sequences along `Γ ++ Ξ`. -/
def walkSeqAppend {Γ Ξ : List ι}
    (ws₁ : Fin (Γ.length + 1) → P.weylGroup) (ws₂ : Fin (Ξ.length + 1) → P.weylGroup) :
    Fin ((Γ ++ Ξ).length + 1) → P.weylGroup :=
  fun i ↦
    if h : i.1 ≤ Γ.length then ws₁ ⟨i.1, Nat.lt_succ_of_le h⟩
    else ws₂ ⟨i.1 - Γ.length, by have := i.2; simp at this; omega⟩

lemma walkSeqAppend_def {Γ Ξ : List ι}
    (ws₁ : Fin (Γ.length + 1) → P.weylGroup) (ws₂ : Fin (Ξ.length + 1) → P.weylGroup)
    (i : Fin ((Γ ++ Ξ).length + 1)) :
    walkSeqAppend P ws₁ ws₂ i =
      if h : i.1 ≤ Γ.length then ws₁ ⟨i.1, Nat.lt_succ_of_le h⟩
      else ws₂ ⟨i.1 - Γ.length, by have := i.2; simp at this; omega⟩ := (rfl)

@[simp] theorem walkSeqAppend_zero {Γ Ξ : List ι}
    (ws₁ : Fin (Γ.length + 1) → P.weylGroup) (ws₂ : Fin (Ξ.length + 1) → P.weylGroup) :
    walkSeqAppend P ws₁ ws₂ 0 = ws₁ 0 := by
  rw [walkSeqAppend_def, dite_eq_left (show (0 : Fin ((Γ ++ Ξ).length + 1)).1 ≤ Γ.length by simp)]
  rfl

theorem walkSeqAppend_left {Γ Ξ : List ι}
    (ws₁ : Fin (Γ.length + 1) → P.weylGroup) (ws₂ : Fin (Ξ.length + 1) → P.weylGroup)
    (i : Fin (Γ.length + 1)) :
    walkSeqAppend P ws₁ ws₂ ⟨i.1, by simp; omega⟩ = ws₁ i := by
  rw [walkSeqAppend_def, dite_eq_left (Nat.le_of_lt_succ i.2)]

theorem walkSeqAppend_right {Γ Ξ : List ι}
    {ws₁ : Fin (Γ.length + 1) → P.weylGroup} {ws₂ : Fin (Ξ.length + 1) → P.weylGroup}
    (hjoin : ws₂ 0 = walkEnd P ws₁) (j : Fin (Ξ.length + 1)) :
    walkSeqAppend P ws₁ ws₂ ⟨Γ.length + j.1, by simp; omega⟩ = ws₂ j := by
  rw [walkSeqAppend_def]
  split_ifs with h
  · dsimp only at h
    have hj : j = 0 := Fin.ext (by change j.1 = 0; omega)
    subst hj; rw [hjoin, walkEnd_def]; exact congrArg ws₁ (Fin.ext (by simp))
  · exact congrArg ws₂ (Fin.ext (by simp))

@[simp] theorem walkSeqAppend_appendIdxLeft_castSucc {Γ Ξ : List ι}
    (ws₁ : Fin (Γ.length + 1) → P.weylGroup) (ws₂ : Fin (Ξ.length + 1) → P.weylGroup)
    (t : Fin Γ.length) :
    walkSeqAppend P ws₁ ws₂ (appendIdxLeft Γ Ξ t).castSucc = ws₁ t.castSucc :=
  walkSeqAppend_left P ws₁ ws₂ t.castSucc

@[simp] theorem walkSeqAppend_appendIdxLeft_succ {Γ Ξ : List ι}
    (ws₁ : Fin (Γ.length + 1) → P.weylGroup) (ws₂ : Fin (Ξ.length + 1) → P.weylGroup)
    (t : Fin Γ.length) :
    walkSeqAppend P ws₁ ws₂ (appendIdxLeft Γ Ξ t).succ = ws₁ t.succ :=
  walkSeqAppend_left P ws₁ ws₂ t.succ

theorem walkSeqAppend_appendIdxRight_castSucc {Γ Ξ : List ι}
    {ws₁ : Fin (Γ.length + 1) → P.weylGroup} {ws₂ : Fin (Ξ.length + 1) → P.weylGroup}
    (hjoin : ws₂ 0 = walkEnd P ws₁) (q : Fin Ξ.length) :
    walkSeqAppend P ws₁ ws₂ (appendIdxRight Γ Ξ q).castSucc = ws₂ q.castSucc :=
  walkSeqAppend_right P hjoin q.castSucc

theorem walkSeqAppend_appendIdxRight_succ {Γ Ξ : List ι}
    {ws₁ : Fin (Γ.length + 1) → P.weylGroup} {ws₂ : Fin (Ξ.length + 1) → P.weylGroup}
    (hjoin : ws₂ 0 = walkEnd P ws₁) (q : Fin Ξ.length) :
    walkSeqAppend P ws₁ ws₂ (appendIdxRight Γ Ξ q).succ = ws₂ q.succ :=
  (congrArg (walkSeqAppend P ws₁ ws₂) (Fin.ext (by simp [Nat.add_assoc]))).trans
    (walkSeqAppend_right P hjoin q.succ)

private def walkSeqSplitLeft {Γ Ξ : List ι} (ws : Fin ((Γ ++ Ξ).length + 1) → P.weylGroup) :
    Fin (Γ.length + 1) → P.weylGroup := fun i ↦ ws ⟨i.1, by simp; omega⟩

private def walkSeqSplitRight {Γ Ξ : List ι} (ws : Fin ((Γ ++ Ξ).length + 1) → P.weylGroup) :
    Fin (Ξ.length + 1) → P.weylGroup := fun j ↦ ws ⟨Γ.length + j.1, by simp; omega⟩

private lemma walkSeqSplitRight_zero {Γ Ξ : List ι}
    (ws : Fin ((Γ ++ Ξ).length + 1) → P.weylGroup) :
    walkSeqSplitRight P ws 0 = walkEnd P (walkSeqSplitLeft P ws) := by
  rw [walkEnd_def]; exact congrArg ws (Fin.ext (by simp))

private lemma walkSeqAppend_split {Γ Ξ : List ι} (ws : Fin ((Γ ++ Ξ).length + 1) → P.weylGroup) :
    walkSeqAppend P (walkSeqSplitLeft P ws) (walkSeqSplitRight P ws) = ws := by
  funext i; rw [walkSeqAppend_def]; split_ifs with h
  · exact congrArg ws (Fin.ext rfl)
  · exact congrArg ws (Fin.ext (by simp; omega))

theorem mem_stepSet_walkSeqAppend_left {Γ Ξ : List ι}
    (ws₁ : Fin (Γ.length + 1) → P.weylGroup) (ws₂ : Fin (Ξ.length + 1) → P.weylGroup)
    (t : Fin Γ.length) :
    appendIdxLeft Γ Ξ t ∈ stepSet P (Γ ++ Ξ) (walkSeqAppend P ws₁ ws₂) ↔ t ∈ stepSet P Γ ws₁ := by
  simp [mem_stepSet]

theorem mem_stepSet_walkSeqAppend_right {Γ Ξ : List ι}
    {ws₁ : Fin (Γ.length + 1) → P.weylGroup} {ws₂ : Fin (Ξ.length + 1) → P.weylGroup}
    (hjoin : ws₂ 0 = walkEnd P ws₁) (q : Fin Ξ.length) :
    appendIdxRight Γ Ξ q ∈ stepSet P (Γ ++ Ξ) (walkSeqAppend P ws₁ ws₂) ↔ q ∈ stepSet P Ξ ws₂ := by
  simp only [mem_stepSet, walkSeqAppend_appendIdxRight_succ P hjoin,
    walkSeqAppend_appendIdxRight_castSucc P hjoin]

theorem mem_staySimpleSet_walkSeqAppend_left (b : P.Base) {Γ Ξ : List ι}
    (ws₁ : Fin (Γ.length + 1) → P.weylGroup) (ws₂ : Fin (Ξ.length + 1) → P.weylGroup)
    (t : Fin Γ.length) :
    appendIdxLeft Γ Ξ t ∈ staySimpleSet P b (Γ ++ Ξ) (walkSeqAppend P ws₁ ws₂) ↔
      t ∈ staySimpleSet P b Γ ws₁ := by
  simp [mem_staySimpleSet]

theorem mem_staySimpleSet_walkSeqAppend_right (b : P.Base) {Γ Ξ : List ι}
    {ws₁ : Fin (Γ.length + 1) → P.weylGroup} {ws₂ : Fin (Ξ.length + 1) → P.weylGroup}
    (hjoin : ws₂ 0 = walkEnd P ws₁) (q : Fin Ξ.length) :
    appendIdxRight Γ Ξ q ∈ staySimpleSet P b (Γ ++ Ξ) (walkSeqAppend P ws₁ ws₂) ↔
      q ∈ staySimpleSet P b Ξ ws₂ := by
  simp only [mem_staySimpleSet, walkSeqAppend_appendIdxRight_succ P hjoin,
    walkSeqAppend_appendIdxRight_castSucc P hjoin, getElem_append_appendIdxRight]

end SeqAppend

end WalkConcatIndex

/-! ### Concatenation of decorated quantum walks, signs, and quantum weights -/

section WalkConcatStats

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private lemma mem_downStepSet_walkSeqAppend_left {Γ Ξ : List ι}
    (ws₁ : Fin (Γ.length + 1) → P.weylGroup) (ws₂ : Fin (Ξ.length + 1) → P.weylGroup)
    (t : Fin Γ.length) :
    appendIdxLeft Γ Ξ t ∈ downStepSet P b (Γ ++ Ξ) (walkSeqAppend P ws₁ ws₂) ↔
      t ∈ downStepSet P b Γ ws₁ := by
  simp [mem_downStepSet]

private lemma mem_downStepSet_walkSeqAppend_right {Γ Ξ : List ι}
    {ws₁ : Fin (Γ.length + 1) → P.weylGroup} {ws₂ : Fin (Ξ.length + 1) → P.weylGroup}
    (hjoin : ws₂ 0 = walkEnd P ws₁) (q : Fin Ξ.length) :
    appendIdxRight Γ Ξ q ∈ downStepSet P b (Γ ++ Ξ) (walkSeqAppend P ws₁ ws₂) ↔
      q ∈ downStepSet P b Ξ ws₂ := by
  simp only [mem_downStepSet, walkSeqAppend_appendIdxRight_succ P hjoin,
    walkSeqAppend_appendIdxRight_castSucc P hjoin]

/-- Concatenation of two quantum walks is a quantum walk along `Γ ++ Ξ`. -/
theorem isQuantumWalk_walkSeqAppend {Γ Ξ : List ι} {w : P.weylGroup}
    {ws₁ : Fin (Γ.length + 1) → P.weylGroup} {ws₂ : Fin (Ξ.length + 1) → P.weylGroup}
    (hws₁ : IsQuantumWalk P b Γ w ws₁) (hws₂ : IsQuantumWalk P b Ξ (walkEnd P ws₁) ws₂) :
    IsQuantumWalk P b (Γ ++ Ξ) w (walkSeqAppend P ws₁ ws₂) := by
  rw [isQuantumWalk_iff] at hws₁ hws₂ ⊢
  refine ⟨by rw [walkSeqAppend_zero, hws₁.1], fun u ↦ ?_⟩
  by_cases hu : u.1 < Γ.length
  · have heq : appendIdxLeft Γ Ξ ⟨u.1, hu⟩ = u := Fin.ext rfl
    rw [← heq, walkSeqAppend_appendIdxLeft_succ, walkSeqAppend_appendIdxLeft_castSucc,
      getElem_append_appendIdxLeft]
    exact hws₁.2 ⟨u.1, hu⟩
  · have hq : u.1 - Γ.length < Ξ.length := by have := u.2; simp at this; omega
    have heq : appendIdxRight Γ Ξ ⟨u.1 - Γ.length, hq⟩ = u := Fin.ext (by simp; omega)
    rw [← heq, walkSeqAppend_appendIdxRight_succ P hws₂.1,
      walkSeqAppend_appendIdxRight_castSucc P hws₂.1, getElem_append_appendIdxRight]
    exact hws₂.2 ⟨u.1 - Γ.length, hq⟩

/-- Concatenation `(w * v, b * c)` of two decorated quantum walks along `Γ` and `Ξ`. -/
def walkAppend {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    DecoratedWalk P b (Γ ++ Ξ) w :=
  ⟨(walkSeqAppend P d₁.1.1 d₂.1.1, walkDecAppend d₁.1.2 d₂.1.2), by
    have hd₁ := (isDecoratedWalk_iff P b Γ w d₁.1.1 d₁.1.2).mp d₁.2
    have hd₂ := (isDecoratedWalk_iff P b Ξ (walkEnd P d₁.1.1) d₂.1.1 d₂.1.2).mp d₂.2
    have hjoin : d₂.1.1 0 = walkEnd P d₁.1.1 := ((isQuantumWalk_iff P b _ _ _).mp hd₂.1).1
    rw [isDecoratedWalk_iff]
    refine ⟨isQuantumWalk_walkSeqAppend P b hd₁.1 hd₂.1, fun u hu ↦ ?_⟩
    by_cases hlt : u.1 < Γ.length
    · have heq : appendIdxLeft Γ Ξ ⟨u.1, hlt⟩ = u := Fin.ext rfl
      have hu' : appendIdxLeft Γ Ξ ⟨u.1, hlt⟩ ∉
          staySimpleSet P b (Γ ++ Ξ) (walkSeqAppend P d₁.1.1 d₂.1.1) := by rwa [heq]
      dsimp only; rw [← heq, walkDecAppend_appendIdxLeft]
      exact hd₁.2 _ (mt (mem_staySimpleSet_walkSeqAppend_left P b d₁.1.1 d₂.1.1 _).mpr hu')
    · have hq : u.1 - Γ.length < Ξ.length := by have := u.2; simp at this; omega
      have heq : appendIdxRight Γ Ξ ⟨u.1 - Γ.length, hq⟩ = u := Fin.ext (by simp; omega)
      have hu' : appendIdxRight Γ Ξ ⟨u.1 - Γ.length, hq⟩ ∉
          staySimpleSet P b (Γ ++ Ξ) (walkSeqAppend P d₁.1.1 d₂.1.1) := by rwa [heq]
      dsimp only; rw [← heq, walkDecAppend_appendIdxRight]
      exact hd₂.2 _ (mt (mem_staySimpleSet_walkSeqAppend_right P b hjoin _).mpr hu')⟩

lemma walkAppend_def {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    (walkAppend P b d₁ d₂).1 = (walkSeqAppend P d₁.1.1 d₂.1.1, walkDecAppend d₁.1.2 d₂.1.2) :=
  (rfl)

@[simp] theorem walkAppend_fst {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    (walkAppend P b d₁ d₂).1.1 = walkSeqAppend P d₁.1.1 d₂.1.1 := (rfl)

@[simp] theorem walkAppend_snd {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    (walkAppend P b d₁ d₂).1.2 = walkDecAppend d₁.1.2 d₂.1.2 := (rfl)

private lemma walkAppend_join {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    d₂.1.1 0 = walkEnd P d₁.1.1 :=
  ((isQuantumWalk_iff P b _ _ _).mp ((isDecoratedWalk_iff P b _ _ _ _).mp d₂.2).1).1

theorem walkEnd_walkAppend {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    walkEnd P (walkAppend P b d₁ d₂).1.1 = walkEnd P d₂.1.1 := by
  rw [walkEnd_def, walkEnd_def, walkAppend_fst]
  exact (congrArg (walkSeqAppend P d₁.1.1 d₂.1.1) (Fin.ext (by simp))).trans
    (walkSeqAppend_right P (walkAppend_join P b d₁ d₂) (Fin.last Ξ.length))

/-- Partition of `stepSet` for concatenated decorated walks. -/
theorem stepSet_walkAppend {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    stepSet P (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 =
      (stepSet P Γ d₁.1.1).map (appendIdxLeft Γ Ξ) ∪
        (stepSet P Ξ d₂.1.1).map (appendIdxRight Γ Ξ) :=
  finset_append_eq_map _ _ _ (mem_stepSet_walkSeqAppend_left P d₁.1.1 d₂.1.1)
    (mem_stepSet_walkSeqAppend_right P (walkAppend_join P b d₁ d₂))

/-- Partition of `downStepSet` for concatenated decorated walks. -/
theorem downStepSet_walkAppend {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    downStepSet P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 =
      (downStepSet P b Γ d₁.1.1).map (appendIdxLeft Γ Ξ) ∪
        (downStepSet P b Ξ d₂.1.1).map (appendIdxRight Γ Ξ) :=
  finset_append_eq_map _ _ _ (mem_downStepSet_walkSeqAppend_left P b d₁.1.1 d₂.1.1)
    (mem_downStepSet_walkSeqAppend_right P b (walkAppend_join P b d₁ d₂))

/-- Partition of `staySimpleSet` for concatenated decorated walks. -/
theorem staySimpleSet_walkAppend {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    staySimpleSet P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 =
      (staySimpleSet P b Γ d₁.1.1).map (appendIdxLeft Γ Ξ) ∪
        (staySimpleSet P b Ξ d₂.1.1).map (appendIdxRight Γ Ξ) :=
  finset_append_eq_map _ _ _ (mem_staySimpleSet_walkSeqAppend_left P b d₁.1.1 d₂.1.1)
    (mem_staySimpleSet_walkSeqAppend_right P b (walkAppend_join P b d₁ d₂))

private lemma decoratedWalk_heq {Γ : List ι} {w₁ w₂ : P.weylGroup} (hw : w₁ = w₂)
    {d₁ : DecoratedWalk P b Γ w₁} {d₂ : DecoratedWalk P b Γ w₂} (hval : d₁.1 = d₂.1) :
    HEq d₁ d₂ := by
  subst hw; exact heq_of_eq (Subtype.ext hval)

/-- **Concatenation bijection for decorated quantum walks**: splitting a decorated walk along
`Γ ++ Ξ` at index `Γ.length` identifies `DecoratedWalk P b (Γ ++ Ξ) w` with the dependent pair of
a walk along `Γ` starting at `w` and a walk along `Ξ` starting at `walkEnd d₁`. -/
def decoratedWalkAppendEquiv (Γ Ξ : List ι) (w : P.weylGroup) :
    DecoratedWalk P b (Γ ++ Ξ) w ≃
      Σ d₁ : DecoratedWalk P b Γ w, DecoratedWalk P b Ξ (walkEnd P d₁.1.1) where
  toFun d :=
    have hd := (isDecoratedWalk_iff P b (Γ ++ Ξ) w d.1.1 d.1.2).mp d.2
    have hqw := (isQuantumWalk_iff P b (Γ ++ Ξ) w d.1.1).mp hd.1
    have hjoin : walkSeqSplitRight P d.1.1 0 = walkEnd P (walkSeqSplitLeft P d.1.1) :=
      walkSeqSplitRight_zero P d.1.1
    have hsplit : walkSeqAppend P (walkSeqSplitLeft P d.1.1) (walkSeqSplitRight P d.1.1) = d.1.1 :=
      walkSeqAppend_split P d.1.1
    ⟨⟨(walkSeqSplitLeft P d.1.1, walkDecSplitLeft d.1.2), by
        rw [isDecoratedWalk_iff, isQuantumWalk_iff]
        refine ⟨⟨hqw.1, fun t ↦ ?_⟩, fun t ht ↦ ?_⟩
        · have ht' := hqw.2 (appendIdxLeft Γ Ξ t)
          rwa [← hsplit, walkSeqAppend_appendIdxLeft_succ, walkSeqAppend_appendIdxLeft_castSucc,
            getElem_append_appendIdxLeft] at ht'
        · exact hd.2 (appendIdxLeft Γ Ξ t) (by
            rwa [← hsplit, mem_staySimpleSet_walkSeqAppend_left])⟩,
     ⟨(walkSeqSplitRight P d.1.1, walkDecSplitRight d.1.2), by
        rw [isDecoratedWalk_iff, isQuantumWalk_iff]
        refine ⟨⟨hjoin, fun q ↦ ?_⟩, fun q hq ↦ ?_⟩
        · have hq' := hqw.2 (appendIdxRight Γ Ξ q)
          rwa [← hsplit, walkSeqAppend_appendIdxRight_succ P hjoin,
            walkSeqAppend_appendIdxRight_castSucc P hjoin, getElem_append_appendIdxRight] at hq'
        · exact hd.2 (appendIdxRight Γ Ξ q) (by
            rwa [← hsplit, mem_staySimpleSet_walkSeqAppend_right P b hjoin])⟩⟩
  invFun p := walkAppend P b p.1 p.2
  left_inv d := Subtype.ext (Prod.ext (walkSeqAppend_split P d.1.1) (walkDecAppend_split d.1.2))
  right_inv := fun ⟨d₁, d₂⟩ ↦ by
    have hjoin := walkAppend_join P b d₁ d₂
    dsimp only
    have h1 : ∀ h, (⟨(walkSeqSplitLeft P (walkAppend P b d₁ d₂).1.1,
        walkDecSplitLeft (walkAppend P b d₁ d₂).1.2), h⟩ : DecoratedWalk P b Γ w) = d₁ :=
      fun _ ↦ Subtype.ext (Prod.ext (funext fun i ↦ walkSeqAppend_left P d₁.1.1 d₂.1.1 i)
        (funext fun t ↦ walkDecAppend_appendIdxLeft d₁.1.2 d₂.1.2 t))
    refine Sigma.ext (h1 _) (decoratedWalk_heq P b (congrArg (fun d ↦ walkEnd P d.1.1) (h1 _)) ?_)
    exact Prod.ext (funext fun j ↦ walkSeqAppend_right P hjoin j)
      (funext fun q ↦ walkDecAppend_appendIdxRight d₁.1.2 d₂.1.2 q)

@[simp] theorem decoratedWalkAppendEquiv_symm_apply (Γ Ξ : List ι) (w : P.weylGroup)
    (p : Σ d₁ : DecoratedWalk P b Γ w, DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    (decoratedWalkAppendEquiv P b Γ Ξ w).symm p = walkAppend P b p.1 p.2 := (rfl)

/-- Multiplicativity of `walkSign` under decorated-walk concatenation. -/
theorem walkSign_walkAppend {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    walkSign P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2 =
      walkSign P b Γ d₁.1.1 d₁.1.2 * walkSign P b Ξ d₂.1.1 d₂.1.2 := by
  have hjoin := walkAppend_join P b d₁ d₂
  rw [walkSign_def, walkSign_def, walkSign_def]
  have hpart : ∀ (p : Fin (Γ ++ Ξ).length → Prop) (p₁ : Fin Γ.length → Prop)
      (p₂ : Fin Ξ.length → Prop),
      (∀ t, p (appendIdxLeft Γ Ξ t) ↔ p₁ t) → (∀ q, p (appendIdxRight Γ Ξ q) ↔ p₂ q) →
      (∏ _u ∈ @Finset.filter _ p (Classical.decPred _) Finset.univ, (-1 : ℤ)) =
        (∏ _t ∈ @Finset.filter _ p₁ (Classical.decPred _) Finset.univ, (-1 : ℤ)) *
        (∏ _q ∈ @Finset.filter _ p₂ (Classical.decPred _) Finset.univ, (-1 : ℤ)) := by
    intro p p₁ p₂ hL hR
    have hs := finset_append_eq_map (@Finset.filter _ p (Classical.decPred _) Finset.univ)
      (@Finset.filter _ p₁ (Classical.decPred _) Finset.univ)
      (@Finset.filter _ p₂ (Classical.decPred _) Finset.univ)
      (fun t ↦ by simp [hL]) (fun q ↦ by simp [hR])
    rw [hs, Finset.prod_union (disjoint_map_appendIdxLeft_appendIdxRight Γ Ξ _ _),
      Finset.prod_map, Finset.prod_map]
  have h1 := hpart
    (fun u ↦ ¬ b.IsPos (Γ ++ Ξ)[u] ∧
      (TauCeti.weylCoxeterSystem P b).length ((walkAppend P b d₁ d₂).1.1 u.succ) <
        (TauCeti.weylCoxeterSystem P b).length ((walkAppend P b d₁ d₂).1.1 u.castSucc))
    (fun t ↦ ¬ b.IsPos Γ[t] ∧
      (TauCeti.weylCoxeterSystem P b).length (d₁.1.1 t.succ) <
        (TauCeti.weylCoxeterSystem P b).length (d₁.1.1 t.castSucc))
    (fun q ↦ ¬ b.IsPos Ξ[q] ∧
      (TauCeti.weylCoxeterSystem P b).length (d₂.1.1 q.succ) <
        (TauCeti.weylCoxeterSystem P b).length (d₂.1.1 q.castSucc))
    (fun t ↦ by simp [walkAppend_def])
    (fun q ↦ by simp [walkAppend_def, walkSeqAppend_appendIdxRight_succ P hjoin,
      walkSeqAppend_appendIdxRight_castSucc P hjoin])
  have h2 := hpart
    (fun u ↦ b.IsPos (Γ ++ Ξ)[u] ∧
      (TauCeti.weylCoxeterSystem P b).length ((walkAppend P b d₁ d₂).1.1 u.castSucc) <
        (TauCeti.weylCoxeterSystem P b).length ((walkAppend P b d₁ d₂).1.1 u.succ))
    (fun t ↦ b.IsPos Γ[t] ∧
      (TauCeti.weylCoxeterSystem P b).length (d₁.1.1 t.castSucc) <
        (TauCeti.weylCoxeterSystem P b).length (d₁.1.1 t.succ))
    (fun q ↦ b.IsPos Ξ[q] ∧
      (TauCeti.weylCoxeterSystem P b).length (d₂.1.1 q.castSucc) <
        (TauCeti.weylCoxeterSystem P b).length (d₂.1.1 q.succ))
    (fun t ↦ by simp [walkAppend_def])
    (fun q ↦ by simp [walkAppend_def, walkSeqAppend_appendIdxRight_succ P hjoin,
      walkSeqAppend_appendIdxRight_castSucc P hjoin])
  have h3 : (∏ u ∈ staySimpleSet P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1,
        if (walkAppend P b d₁ d₂).1.2 u then (-1 : ℤ) else 1) =
      (∏ t ∈ staySimpleSet P b Γ d₁.1.1, if d₁.1.2 t then (-1 : ℤ) else 1) *
        ∏ q ∈ staySimpleSet P b Ξ d₂.1.1, if d₂.1.2 q then (-1 : ℤ) else 1 := by
    rw [staySimpleSet_walkAppend P b d₁ d₂,
      Finset.prod_union (disjoint_map_appendIdxLeft_appendIdxRight Γ Ξ _ _),
      Finset.prod_map, Finset.prod_map]
    simp only [walkAppend_def, walkDecAppend_appendIdxLeft, walkDecAppend_appendIdxRight]
  rw [h1, h2, h3]; ring

private lemma qwtStep_walkAppend_left {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1))
    (t : Fin Γ.length) :
    qwtStep P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2
        (appendIdxLeft Γ Ξ t) =
      qwtStep P b Γ d₁.1.1 d₁.1.2 t := by
  rw [qwtStep_def, qwtStep_def]
  simp only [walkAppend_def, mem_downStepSet_walkSeqAppend_left,
    mem_staySimpleSet_walkSeqAppend_left, walkDecAppend_appendIdxLeft,
    walkSeqAppend_appendIdxLeft_succ, getElem_append_appendIdxLeft]
  split_ifs <;> rfl

private lemma qwtStep_walkAppend_right {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1))
    (q : Fin Ξ.length) :
    qwtStep P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2
        (appendIdxRight Γ Ξ q) =
      qwtStep P b Ξ d₂.1.1 d₂.1.2 q := by
  have hjoin := walkAppend_join P b d₁ d₂
  rw [qwtStep_def, qwtStep_def]
  simp only [walkAppend_def, mem_downStepSet_walkSeqAppend_right P b hjoin,
    mem_staySimpleSet_walkSeqAppend_right P b hjoin, walkDecAppend_appendIdxRight,
    walkSeqAppend_appendIdxRight_succ P hjoin, getElem_append_appendIdxRight]
  split_ifs <;> rfl

private lemma qwtCorootStep_walkAppend_left {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1))
    (t : Fin Γ.length) :
    qwtCorootStep P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2
        (appendIdxLeft Γ Ξ t) =
      qwtCorootStep P b Γ d₁.1.1 d₁.1.2 t := by
  rw [qwtCorootStep_def, qwtCorootStep_def]
  simp only [walkAppend_def, mem_downStepSet_walkSeqAppend_left,
    mem_staySimpleSet_walkSeqAppend_left, walkDecAppend_appendIdxLeft,
    walkSeqAppend_appendIdxLeft_succ, getElem_append_appendIdxLeft]
  split_ifs <;> rfl

private lemma qwtCorootStep_walkAppend_right {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1))
    (q : Fin Ξ.length) :
    qwtCorootStep P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2
        (appendIdxRight Γ Ξ q) =
      qwtCorootStep P b Ξ d₂.1.1 d₂.1.2 q := by
  have hjoin := walkAppend_join P b d₁ d₂
  rw [qwtCorootStep_def, qwtCorootStep_def]
  simp only [walkAppend_def, mem_downStepSet_walkSeqAppend_right P b hjoin,
    mem_staySimpleSet_walkSeqAppend_right P b hjoin, walkDecAppend_appendIdxRight,
    walkSeqAppend_appendIdxRight_succ P hjoin, getElem_append_appendIdxRight]
  split_ifs <;> rfl

/-- Additivity of `qwt` under decorated-walk concatenation. -/
theorem qwt_walkAppend {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    qwt P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2 =
      qwt P b Γ d₁.1.1 d₁.1.2 + qwt P b Ξ d₂.1.1 d₂.1.2 := by
  rw [qwt_eq_sum, qwt_eq_sum, qwt_eq_sum, sum_fin_append]
  simp only [qwtStep_walkAppend_left, qwtStep_walkAppend_right]

/-- Additivity of `qwtCoroot` under decorated-walk concatenation. -/
theorem qwtCoroot_walkAppend {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    qwtCoroot P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2 =
      qwtCoroot P b Γ d₁.1.1 d₁.1.2 + qwtCoroot P b Ξ d₂.1.1 d₂.1.2 := by
  rw [qwtCoroot_eq_sum, qwtCoroot_eq_sum, qwtCoroot_eq_sum, sum_fin_append]
  simp only [qwtCorootStep_walkAppend_left, qwtCorootStep_walkAppend_right]

private lemma qwtCorootPrefix_walkAppend_left {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1))
    {k : ℕ} (hk : k ≤ Γ.length) :
    qwtCorootPrefix P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2 k =
      qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2 k := by
  rw [qwtCorootPrefix_def, qwtCorootPrefix_def]
  have hs := finset_append_eq_map
    ((Finset.univ : Finset (Fin (Γ ++ Ξ).length)).filter (fun u ↦ u.1 < k))
    ((Finset.univ : Finset (Fin Γ.length)).filter (fun t ↦ t.1 < k)) ∅
    (fun t ↦ by simp) (fun q ↦ by simp; omega)
  rw [hs, Finset.map_empty, Finset.union_empty, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ ↦ qwtCorootStep_walkAppend_left P b d₁ d₂ t

private lemma qwtCorootPrefix_walkAppend_right {Γ Ξ : List ι} {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) (k : ℕ) :
    qwtCorootPrefix P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2
        (Γ.length + k) =
      qwtCoroot P b Γ d₁.1.1 d₁.1.2 + qwtCorootPrefix P b Ξ d₂.1.1 d₂.1.2 k := by
  rw [qwtCorootPrefix_def, qwtCoroot_eq_sum, qwtCorootPrefix_def]
  have hs := finset_append_eq_map
    ((Finset.univ : Finset (Fin (Γ ++ Ξ).length)).filter (fun u ↦ u.1 < Γ.length + k))
    Finset.univ ((Finset.univ : Finset (Fin Ξ.length)).filter (fun q ↦ q.1 < k))
    (fun t ↦ by have := t.2; simp; omega) (fun q ↦ by simp)
  rw [hs, Finset.sum_union (disjoint_map_appendIdxLeft_appendIdxRight Γ Ξ _ _),
    Finset.sum_map, Finset.sum_map]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ ↦ qwtCorootStep_walkAppend_left P b d₁ d₂ t)
    (Finset.sum_congr rfl fun q _ ↦ qwtCorootStep_walkAppend_right P b d₁ d₂ q)

/-- Symmetry of the integer pairing between quantum weights and quantum coweights of two decorated
walks when the Cartan pairing is symmetric. -/
theorem intPairing_qwt_qwtCoroot_comm (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {Γ Ξ : List ι} (ws₁ : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool)
    (ws₂ : Fin (Ξ.length + 1) → P.weylGroup) (cc : Fin Ξ.length → Bool) :
    intPairing P (qwt P b Γ ws₁ bb) (qwtCoroot P b Ξ ws₂ cc) =
      intPairing P (qwt P b Ξ ws₂ cc) (qwtCoroot P b Γ ws₁ bb) := by
  rw [qwt_eq_sum, qwtCoroot_eq_sum, qwt_eq_sum, qwtCoroot_eq_sum,
    intPairing_sum_left P _ _
      (fun u _ ↦ P.rootSpan_le_weightLattice (qwtStep_mem_rootSpan P b Γ ws₁ bb u))
      (Submodule.sum_mem _ fun v _ ↦ qwtCorootStep_mem_corootSpan P b Ξ ws₂ cc v),
    intPairing_sum_left P _ _
      (fun v _ ↦ P.rootSpan_le_weightLattice (qwtStep_mem_rootSpan P b Ξ ws₂ cc v))
      (Submodule.sum_mem _ fun u _ ↦ qwtCorootStep_mem_corootSpan P b Γ ws₁ bb u)]
  simp_rw [intPairing_sum_right P _
    (P.rootSpan_le_weightLattice (qwtStep_mem_rootSpan P b _ _ _ _)) _
    (fun _ _ ↦ qwtCorootStep_mem_corootSpan P b _ _ _ _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [qwtStep_def, qwtCorootStep_def, qwtStep_def, qwtCorootStep_def]
  split_ifs <;> simp only [intPairing_root_coroot, intPairing_zero_left, intPairing_zero_right,
    hcomm]

end WalkConcatStats

/-! ### Additivity of walk weight and quadratic walk degree -/

section WalkConcatWeightDegree

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)

private lemma coLevel_append_left {lam mu : M} (hlam : lam ∈ P.weightLattice)
    (hmu : mu ∈ P.weightLattice) {Γ Ξ : List ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam Γ) (hΞ : AlcovePath.IsAlcovePath P b mu Ξ)
    (t : Fin Γ.length) :
    (AlcovePath.alcoveStepCoLevels P b (lam + mu) (Γ ++ Ξ))[(appendIdxLeft Γ Ξ t).1]'(by
        simp only [appendIdxLeft_val, AlcovePath.length_alcoveStepCoLevels, List.length_append]
        exact Nat.lt_add_right _ t.2) =
      AlcovePath.corootInt P Γ[t] mu +
        (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp) := by
  simp only [AlcovePath.alcoveStepCoLevels_append P b hlam hmu hΓ hΞ, appendIdxLeft_val]
  rw [List.getElem_append_left (by simp), List.getElem_zipWith]; rfl

private lemma coLevel_append_right {lam mu : M} (hlam : lam ∈ P.weightLattice)
    (hmu : mu ∈ P.weightLattice) {Γ Ξ : List ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam Γ) (hΞ : AlcovePath.IsAlcovePath P b mu Ξ)
    (q : Fin Ξ.length) :
    (AlcovePath.alcoveStepCoLevels P b (lam + mu) (Γ ++ Ξ))[(appendIdxRight Γ Ξ q).1]'(by simp) =
      (AlcovePath.alcoveStepCoLevels P b mu Ξ)[q.1]'(by simp) := by
  simp only [AlcovePath.alcoveStepCoLevels_append P b hlam hmu hΓ hΞ, appendIdxRight_val]
  rw [List.getElem_append_right (by simp)]; simp

private lemma wtStep_walkAppend_left {lam mu : M} (hlam : lam ∈ P.weightLattice)
    (hmu : mu ∈ P.weightLattice) {Γ Ξ : List ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam Γ) (hΞ : AlcovePath.IsAlcovePath P b mu Ξ)
    {w : P.weylGroup} (d₁ : DecoratedWalk P b Γ w)
    (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) (t : Fin Γ.length) :
    wtStep P b (lam + mu) (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (appendIdxLeft Γ Ξ t) =
      wtStep P b lam Γ d₁.1.1 t + ((d₁.1.1 t.succ)⁻¹ • mu - (d₁.1.1 t.castSucc)⁻¹ • mu) := by
  have hws₁ := ((isDecoratedWalk_iff P b _ _ _ _).mp d₁.2).1
  have hws := ((isDecoratedWalk_iff P b _ _ _ _).mp (walkAppend P b d₁ d₂).2).1
  rw [wtStep_eq P b hws (add_mem hlam hmu), wtStep_eq P b hws₁ hlam, walkAppend_fst,
    mem_stepSet_walkSeqAppend_left, walkSeqAppend_appendIdxLeft_castSucc,
    getElem_append_appendIdxLeft]
  by_cases ht : t ∈ stepSet P Γ d₁.1.1
  · simp only [ht, ↓reduceIte]
    have hstep : (d₁.1.1 t.succ)⁻¹ • mu - (d₁.1.1 t.castSucc)⁻¹ • mu =
        -(AlcovePath.corootInt P Γ[t] mu) •
          P.root (P.weylGroupToPerm (d₁.1.1 t.castSucc)⁻¹ Γ[t]) := by
      have hinv : (d₁.1.1 t.succ)⁻¹ =
          (d₁.1.1 t.castSucc)⁻¹ * RootPairing.weylGroup.ofIdx P Γ[t] := by
        rw [(mem_stepSet_iff_eq_ofIdx_mul P b hws₁).mp ht, mul_inv_rev,
          RootPairing.weylGroup.ofIdx_inv_eq]
      rw [hinv, mul_smul]
      change (d₁.1.1 t.castSucc)⁻¹ • P.reflection Γ[t] mu - (d₁.1.1 t.castSucc)⁻¹ • mu = _
      rw [P.reflection_apply, smul_sub, smul_comm, P.weylGroup_apply_root,
        ← AlcovePath.cast_corootInt P hmu, Int.cast_smul_eq_zsmul R, neg_smul]
      abel
    rw [coLevel_append_left P b hlam hmu hΓ hΞ t, hstep, neg_add, add_smul]; abel
  · simp only [ht, ↓reduceIte]
    rw [not_ne_iff.mp (mt (mem_stepSet P).mpr ht), sub_self, add_zero]

private lemma wtStep_walkAppend_right {lam mu : M} (hlam : lam ∈ P.weightLattice)
    (hmu : mu ∈ P.weightLattice) {Γ Ξ : List ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam Γ) (hΞ : AlcovePath.IsAlcovePath P b mu Ξ)
    {w : P.weylGroup} (d₁ : DecoratedWalk P b Γ w)
    (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) (q : Fin Ξ.length) :
    wtStep P b (lam + mu) (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (appendIdxRight Γ Ξ q) =
      wtStep P b mu Ξ d₂.1.1 q := by
  have hws₂ := ((isDecoratedWalk_iff P b _ _ _ _).mp d₂.2).1
  have hws := ((isDecoratedWalk_iff P b _ _ _ _).mp (walkAppend P b d₁ d₂).2).1
  have hjoin := walkAppend_join P b d₁ d₂
  rw [wtStep_eq P b hws (add_mem hlam hmu), wtStep_eq P b hws₂ hmu, walkAppend_fst,
    mem_stepSet_walkSeqAppend_right P hjoin, walkSeqAppend_appendIdxRight_castSucc P hjoin,
    getElem_append_appendIdxRight, coLevel_append_right P b hlam hmu hΓ hΞ q]

/-- **Additivity of walk weights** under decorated-walk concatenation. -/
theorem walkWt_walkAppend {lam mu : M} (hlam : lam ∈ P.weightLattice)
    (hmu : mu ∈ P.weightLattice) {Γ Ξ : List ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam Γ) (hΞ : AlcovePath.IsAlcovePath P b mu Ξ)
    {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    walkWt P b (lam + mu) (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 =
      walkWt P b lam Γ d₁.1.1 + walkWt P b mu Ξ d₂.1.1 := by
  have hjoin := walkAppend_join P b d₁ d₂
  rw [walkWt_eq_sum, walkWt_eq_sum, walkWt_eq_sum, sum_fin_append]
  simp_rw [wtStep_walkAppend_left P b hlam hmu hΓ hΞ d₁ d₂,
    wtStep_walkAppend_right P b hlam hmu hΓ hΞ d₁ d₂]
  rw [walkAppend_fst, walkSeqAppend_zero, smul_add, Finset.sum_add_distrib,
    sum_fin_sub_eq (fun i ↦ (d₁.1.1 i)⁻¹ • mu), ← walkEnd_def P d₁.1.1, hjoin]
  abel

omit [Archimedean R] [Nonempty ι] [P.IsIrreducible] in
private lemma neg_intPairing_inv_smul_qwtCorootStep {mu : M} (hmu : mu ∈ P.weightLattice)
    {Γ : List ι} {w : P.weylGroup} (d₁ : DecoratedWalk P b Γ w) (t : Fin Γ.length) :
    -intPairing P ((d₁.1.1 t.castSucc)⁻¹ • mu) (qwtCorootStep P b Γ d₁.1.1 d₁.1.2 t) =
      (@ite ℤ (t ∈ downStepSet P b Γ d₁.1.1) (Classical.propDecidable _)
        (rootSign P b Γ[t] * AlcovePath.corootInt P Γ[t] mu) 0) +
      (@ite ℤ (t ∈ staySimpleSet P b Γ d₁.1.1 ∧ d₁.1.2 t = true) (Classical.propDecidable _)
        (AlcovePath.corootInt P Γ[t] mu) 0) := by
  have hws₁ := ((isDecoratedWalk_iff P b _ _ _ _).mp d₁.2).1
  rw [qwtCorootStep_def]
  by_cases htd : t ∈ downStepSet P b Γ d₁.1.1
  · have hns : t ∉ staySimpleSet P b Γ d₁.1.1 :=
      Finset.disjoint_left.mp (disjoint_downStepSet_staySimpleSet P b Γ d₁.1.1) htd
    simp only [htd, hns, false_and, ↓reduceIte, add_zero]
    have hmul : d₁.1.1 t.succ = RootPairing.weylGroup.ofIdx P Γ[t] * d₁.1.1 t.castSucc :=
      (mem_stepSet_iff_eq_ofIdx_mul P b hws₁).mp (downStepSet_subset_stepSet P b Γ d₁.1.1 htd)
    have hlt := (mem_downStepSet P b).mp htd
    have hcancel : P.weylGroupToPerm (d₁.1.1 t.castSucc)
        (P.weylGroupToPerm (d₁.1.1 t.castSucc)⁻¹ Γ[t]) = Γ[t] := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [hmul, ← mul_ofIdx_inv_weylGroupToPerm, TauCeti.length_mul_ofIdx_lt_length_iff,
      hcancel] at hlt
    have hsgn : rootSign P b (P.weylGroupToPerm (d₁.1.1 t.castSucc)⁻¹ Γ[t]) =
        -rootSign P b Γ[t] := by
      by_cases hγ : b.IsPos Γ[t]
      · rw [rootSign_of_isPos P b hγ, rootSign_of_isNeg P b (hlt.mp hγ)]
      · rw [rootSign_of_isNeg P b hγ,
          rootSign_of_isPos P b (not_not.mp (hlt.not.mp hγ)), neg_neg]
    rw [hmul, weylGroupToPerm_inv_ofIdx_mul, posRootAbs_negRoot,
      ← rootSign_smul_coroot P b (P.weylGroupToPerm (d₁.1.1 t.castSucc)⁻¹ Γ[t]), hsgn,
      intPairing_zsmul_right P _ (P.weylGroup_smul_mem_weightLattice _ hmu)
        (Submodule.subset_span ⟨_, rfl⟩),
      intPairing_weylGroup_smul, intPairing_coroot_eq_corootInt P hmu]
    ring
  · simp only [htd, ↓reduceIte, zero_add]
    by_cases hts : t ∈ staySimpleSet P b Γ d₁.1.1 ∧ d₁.1.2 t = true
    · rw [ite_eq_left hts, ite_eq_left hts, ((mem_staySimpleSet P b).mp hts.1).1, coroot_negRoot,
        intPairing_neg_right P (P.weylGroup_smul_mem_weightLattice _ hmu)
          (Submodule.subset_span ⟨_, rfl⟩),
        neg_neg, intPairing_weylGroup_smul, intPairing_coroot_eq_corootInt P hmu]
    · rw [ite_eq_right hts, ite_eq_right hts, intPairing_zero_right, neg_zero]

/-- **Cross-term formula for `walkDeg'`** under decorated-walk
concatenation. -/
theorem walkDeg'_walkAppend {lam mu : M} (hlam : lam ∈ P.weightLattice)
    (hmu : mu ∈ P.weightLattice) {Γ Ξ : List ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam Γ) (hΞ : AlcovePath.IsAlcovePath P b mu Ξ)
    {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    walkDeg' P b (lam + mu) (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2 =
      walkDeg' P b lam Γ d₁.1.1 d₁.1.2 + walkDeg' P b mu Ξ d₂.1.1 d₂.1.2 +
        intPairing P (walkWt P b mu Ξ d₂.1.1) (qwtCoroot P b Γ d₁.1.1 d₁.1.2) := by
  have hws₁ := ((isDecoratedWalk_iff P b _ _ _ _).mp d₁.2).1
  have hws₂ := ((isDecoratedWalk_iff P b _ _ _ _).mp d₂.2).1
  have hjoin := walkAppend_join P b d₁ d₂
  have hpairL : (∑ t : Fin Γ.length,
        intPairing P
          (wtStep P b (lam + mu) (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (appendIdxLeft Γ Ξ t))
          (qwtCorootPrefix P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2
            ((appendIdxLeft Γ Ξ t).1 + 1))) =
      (∑ t : Fin Γ.length,
        intPairing P (wtStep P b lam Γ d₁.1.1 t) (qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2 (t.1 + 1))) +
      ∑ t : Fin Γ.length,
        intPairing P ((d₁.1.1 t.succ)⁻¹ • mu - (d₁.1.1 t.castSucc)⁻¹ • mu)
          (qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2 (t.1 + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [wtStep_walkAppend_left P b hlam hmu hΓ hΞ d₁ d₂, appendIdxLeft_val,
      qwtCorootPrefix_walkAppend_left P b d₁ d₂ (Nat.succ_le_of_lt t.2),
      intPairing_add_left P
        (P.rootSpan_le_weightLattice (wtStep_mem_rootSpan P b hws₁ hlam t))
        (sub_mem (P.weylGroup_smul_mem_weightLattice _ hmu)
          (P.weylGroup_smul_mem_weightLattice _ hmu))
        (qwtCorootPrefix_mem_corootSpan P b Γ d₁.1.1 d₁.1.2 _)]
  have hpairR : (∑ q : Fin Ξ.length,
        intPairing P
          (wtStep P b (lam + mu) (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (appendIdxRight Γ Ξ q))
          (qwtCorootPrefix P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2
            ((appendIdxRight Γ Ξ q).1 + 1))) =
      intPairing P (walkWt P b mu Ξ d₂.1.1) (qwtCoroot P b Γ d₁.1.1 d₁.1.2) -
        intPairing P ((walkEnd P d₁.1.1)⁻¹ • mu) (qwtCoroot P b Γ d₁.1.1 d₁.1.2) +
        ∑ q : Fin Ξ.length,
          intPairing P (wtStep P b mu Ξ d₂.1.1 q)
            (qwtCorootPrefix P b Ξ d₂.1.1 d₂.1.2 (q.1 + 1)) := by
    have hsplitR : (∑ q : Fin Ξ.length,
          intPairing P
            (wtStep P b (lam + mu) (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (appendIdxRight Γ Ξ q))
            (qwtCorootPrefix P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2
              ((appendIdxRight Γ Ξ q).1 + 1))) =
        (∑ q : Fin Ξ.length,
          intPairing P (wtStep P b mu Ξ d₂.1.1 q) (qwtCoroot P b Γ d₁.1.1 d₁.1.2)) +
        ∑ q : Fin Ξ.length,
          intPairing P (wtStep P b mu Ξ d₂.1.1 q)
            (qwtCorootPrefix P b Ξ d₂.1.1 d₂.1.2 (q.1 + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [wtStep_walkAppend_right P b hlam hmu hΓ hΞ d₁ d₂, appendIdxRight_val, Nat.add_assoc,
        qwtCorootPrefix_walkAppend_right P b d₁ d₂ (q.1 + 1),
        intPairing_add_right P
          (P.rootSpan_le_weightLattice (wtStep_mem_rootSpan P b hws₂ hmu q))
          (qwtCoroot_mem_corootSpan P b Γ d₁.1.1 d₁.1.2)
          (qwtCorootPrefix_mem_corootSpan P b Ξ d₂.1.1 d₂.1.2 _)]
    have hsumwt : (∑ q : Fin Ξ.length, wtStep P b mu Ξ d₂.1.1 q) =
        walkWt P b mu Ξ d₂.1.1 - (walkEnd P d₁.1.1)⁻¹ • mu := by
      rw [walkWt_eq_sum, hjoin, add_sub_cancel_left]
    rw [hsplitR, ← intPairing_sum_left P Finset.univ _
        (fun q _ ↦ P.rootSpan_le_weightLattice (wtStep_mem_rootSpan P b hws₂ hmu q))
        (qwtCoroot_mem_corootSpan P b Γ d₁.1.1 d₁.1.2), hsumwt,
      intPairing_sub_left P (walkWt_mem_weightLattice P b hws₂ hmu)
        (P.weylGroup_smul_mem_weightLattice _ hmu) (qwtCoroot_mem_corootSpan P b Γ d₁.1.1 d₁.1.2)]
  have habel := sum_abel_intPairing P (fun i : Fin (Γ.length + 1) ↦ (d₁.1.1 i)⁻¹ • mu)
    (fun _ ↦ P.weylGroup_smul_mem_weightLattice _ hmu) (qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2)
    (qwtCorootPrefix_zero P b Γ d₁.1.1 d₁.1.2)
    (qwtCorootPrefix_mem_corootSpan P b Γ d₁.1.1 d₁.1.2)
  have habel_step : -∑ t : Fin Γ.length,
        intPairing P ((d₁.1.1 t.castSucc)⁻¹ • mu)
          (qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2 (t.1 + 1) -
            qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2 t.1) =
      (∑ t ∈ downStepSet P b Γ d₁.1.1, rootSign P b Γ[t] * AlcovePath.corootInt P Γ[t] mu) +
        ∑ t ∈ staySimpleSet P b Γ d₁.1.1,
          if d₁.1.2 t then AlcovePath.corootInt P Γ[t] mu else 0 := by
    rw [← Finset.sum_neg_distrib]
    have hterm : ∀ t : Fin Γ.length,
        -intPairing P ((d₁.1.1 t.castSucc)⁻¹ • mu)
            (qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2 (t.1 + 1) -
              qwtCorootPrefix P b Γ d₁.1.1 d₁.1.2 t.1) =
          (@ite ℤ (t ∈ downStepSet P b Γ d₁.1.1) (Classical.propDecidable _)
            (rootSign P b Γ[t] * AlcovePath.corootInt P Γ[t] mu) 0) +
          (@ite ℤ (t ∈ staySimpleSet P b Γ d₁.1.1 ∧ d₁.1.2 t = true) (Classical.propDecidable _)
            (AlcovePath.corootInt P Γ[t] mu) 0) := fun t ↦ by
      rw [qwtCorootPrefix_succ P b Γ d₁.1.1 d₁.1.2 t.2, add_sub_cancel_left]
      exact neg_intPairing_inv_smul_qwtCorootStep P b hmu d₁ t
    simp_rw [hterm, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (sum_ite_classical_eq _ _) ?_
    have hfilt : (∑ t : Fin Γ.length,
          @ite ℤ (t ∈ staySimpleSet P b Γ d₁.1.1 ∧ d₁.1.2 t = true) (Classical.propDecidable _)
            (AlcovePath.corootInt P Γ[t] mu) 0) =
        ∑ t : Fin Γ.length, @ite ℤ (t ∈ (staySimpleSet P b Γ d₁.1.1).filter (fun t ↦ d₁.1.2 t))
            (Classical.propDecidable _) (AlcovePath.corootInt P Γ[t] mu) 0 :=
      Finset.sum_congr rfl fun t _ ↦ by
        simp only [Finset.mem_filter]; split_ifs <;> rfl
    rw [hfilt, sum_ite_classical_eq, Finset.sum_filter]
  have hdown : (∑ u ∈ downStepSet P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1,
        rootSign P b (Γ ++ Ξ)[u] *
          (AlcovePath.alcoveStepCoLevels P b (lam + mu) (Γ ++ Ξ))[u.1]'(by
            rw [AlcovePath.length_alcoveStepCoLevels]; exact u.2)) =
      (∑ t ∈ downStepSet P b Γ d₁.1.1, rootSign P b Γ[t] * AlcovePath.corootInt P Γ[t] mu) +
      (∑ t ∈ downStepSet P b Γ d₁.1.1,
        rootSign P b Γ[t] * (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) +
      ∑ q ∈ downStepSet P b Ξ d₂.1.1,
        rootSign P b Ξ[q] * (AlcovePath.alcoveStepCoLevels P b mu Ξ)[q.1]'(by simp) := by
    rw [downStepSet_walkAppend P b d₁ d₂,
      Finset.sum_union (disjoint_map_appendIdxLeft_appendIdxRight Γ Ξ _ _),
      Finset.sum_map, Finset.sum_map]
    simp_rw [getElem_append_appendIdxLeft, getElem_append_appendIdxRight,
      coLevel_append_left P b hlam hmu hΓ hΞ, coLevel_append_right P b hlam hmu hΓ hΞ,
      mul_add, Finset.sum_add_distrib]
  have hstay : (∑ u ∈ staySimpleSet P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1,
        if (walkAppend P b d₁ d₂).1.2 u then
          (AlcovePath.alcoveStepCoLevels P b (lam + mu) (Γ ++ Ξ))[u.1]'(by
            rw [AlcovePath.length_alcoveStepCoLevels]; exact u.2)
        else 0) =
      (∑ t ∈ staySimpleSet P b Γ d₁.1.1, if d₁.1.2 t then AlcovePath.corootInt P Γ[t] mu else 0) +
      (∑ t ∈ staySimpleSet P b Γ d₁.1.1,
        if d₁.1.2 t then (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp) else 0) +
      ∑ q ∈ staySimpleSet P b Ξ d₂.1.1,
        if d₂.1.2 q then (AlcovePath.alcoveStepCoLevels P b mu Ξ)[q.1]'(by simp) else 0 := by
    rw [staySimpleSet_walkAppend P b d₁ d₂,
      Finset.sum_union (disjoint_map_appendIdxLeft_appendIdxRight Γ Ξ _ _),
      Finset.sum_map, Finset.sum_map]
    simp_rw [walkAppend_snd, walkDecAppend_appendIdxLeft, walkDecAppend_appendIdxRight,
      coLevel_append_left P b hlam hmu hΓ hΞ, coLevel_append_right P b hlam hmu hΓ hΞ]
    rw [← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ ↦ by cases d₁.1.2 t <;> simp) rfl
  rw [walkDeg'_def, walkDeg'_def, walkDeg'_def, sum_fin_append, hpairL, hpairR, hdown, hstay]
  rw [← walkEnd_def P d₁.1.1, ← qwtCoroot_def P b Γ d₁.1.1 d₁.1.2] at habel
  linarith [habel.trans habel_step]

/-- **Total degree formula** under decorated-walk concatenation for symmetric Cartan
pairings. -/
theorem walkDeg_walkAppend (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam mu : M} (hlam : lam ∈ P.weightLattice) (hmu : mu ∈ P.weightLattice)
    {Γ Ξ : List ι} (hΓ : AlcovePath.IsAlcovePath P b lam Γ)
    (hΞ : AlcovePath.IsAlcovePath P b mu Ξ) {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    walkDeg P b (lam + mu) (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2 =
      walkDeg P b lam Γ d₁.1.1 d₁.1.2 + walkDeg P b mu Ξ d₂.1.1 d₂.1.2 +
        intPairing P (walkWt P b mu Ξ d₂.1.1 + qwt P b Ξ d₂.1.1 d₂.1.2)
          (qwtCoroot P b Γ d₁.1.1 d₁.1.2) := by
  have hws₂ := ((isDecoratedWalk_iff P b _ _ _ _).mp d₂.2).1
  have h2all := two_mul_halfQwtNorm_eq P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1
    (walkAppend P b d₁ d₂).1.2 hcomm
  have h2₁ := two_mul_halfQwtNorm_eq P b Γ d₁.1.1 d₁.1.2 hcomm
  have h2₂ := two_mul_halfQwtNorm_eq P b Ξ d₂.1.1 d₂.1.2 hcomm
  have hnorm : intPairing P (qwt P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2)
        (qwtCoroot P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2) =
      intPairing P (qwt P b Γ d₁.1.1 d₁.1.2) (qwtCoroot P b Γ d₁.1.1 d₁.1.2) +
      intPairing P (qwt P b Ξ d₂.1.1 d₂.1.2) (qwtCoroot P b Ξ d₂.1.1 d₂.1.2) +
      2 * intPairing P (qwt P b Ξ d₂.1.1 d₂.1.2) (qwtCoroot P b Γ d₁.1.1 d₁.1.2) := by
    rw [qwt_walkAppend P b d₁ d₂, qwtCoroot_walkAppend P b d₁ d₂,
      intPairing_add_left P (qwt_mem_weightLattice P b Γ d₁.1.1 d₁.1.2)
        (qwt_mem_weightLattice P b Ξ d₂.1.1 d₂.1.2)
        (add_mem (qwtCoroot_mem_corootSpan P b Γ d₁.1.1 d₁.1.2)
          (qwtCoroot_mem_corootSpan P b Ξ d₂.1.1 d₂.1.2)),
      intPairing_add_right P (qwt_mem_weightLattice P b Γ d₁.1.1 d₁.1.2)
        (qwtCoroot_mem_corootSpan P b Γ d₁.1.1 d₁.1.2)
        (qwtCoroot_mem_corootSpan P b Ξ d₂.1.1 d₂.1.2),
      intPairing_add_right P (qwt_mem_weightLattice P b Ξ d₂.1.1 d₂.1.2)
        (qwtCoroot_mem_corootSpan P b Γ d₁.1.1 d₁.1.2)
        (qwtCoroot_mem_corootSpan P b Ξ d₂.1.1 d₂.1.2),
      intPairing_qwt_qwtCoroot_comm P b hcomm d₁.1.1 d₁.1.2 d₂.1.1 d₂.1.2]
    ring
  have hhalf : intPairing P (qwt P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2)
        (qwtCoroot P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2) / 2 =
      intPairing P (qwt P b Γ d₁.1.1 d₁.1.2) (qwtCoroot P b Γ d₁.1.1 d₁.1.2) / 2 +
      intPairing P (qwt P b Ξ d₂.1.1 d₂.1.2) (qwtCoroot P b Ξ d₂.1.1 d₂.1.2) / 2 +
      intPairing P (qwt P b Ξ d₂.1.1 d₂.1.2) (qwtCoroot P b Γ d₁.1.1 d₁.1.2) := by
    omega
  rw [walkDeg_def, walkDeg_def, walkDeg_def, hhalf,
    walkDeg'_walkAppend P b hlam hmu hΓ hΞ d₁ d₂,
    intPairing_add_left P (walkWt_mem_weightLattice P b hws₂ hmu)
      (qwt_mem_weightLattice P b Ξ d₂.1.1 d₂.1.2) (qwtCoroot_mem_corootSpan P b Γ d₁.1.1 d₁.1.2)]
  ring

end WalkConcatWeightDegree

/-! ### Alcove-path flattening and existence of reduced alcove paths -/

section PathHelpers

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)

/-- Concatenating a finite list of alcove paths `Γ_u ∈ AP(ν_u)` yields an alcove path in
`AP(∑ ν_u)`. -/
theorem isAlcovePath_flatten (L : List (M × List ι))
    (hL : ∀ p ∈ L, p.1 ∈ P.weightLattice ∧ AlcovePath.IsAlcovePath P b p.1 p.2) :
    AlcovePath.IsAlcovePath P b (L.map Prod.fst).sum (L.map Prod.snd).flatten := by
  induction L with
  | nil => exact AlcovePath.isAlcovePath_zero_nil P b
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons]
    exact (hL p (List.mem_cons_self ..)).2.append P b (hL p (List.mem_cons_self ..)).1
      (ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq))

/-- Every weight `λ ∈ P.weightLattice` admits a reduced alcove path `Γ ∈ RAP(λ)`. -/
theorem exists_isReducedAlcovePath {lam : M} (hlam : lam ∈ P.weightLattice) :
    ∃ Γ : List ι, AlcovePath.IsReducedAlcovePath P b lam Γ := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  obtain ⟨ω, hω_red, hω_prod⟩ :=
    (AffineCoxeter.affineCoxeterSystem P.flip b.flip).exists_isReduced
      (AlcovePath.alcoveTranslation P b hlam)
  have hprod : AffineCoxeter.affineWordProd P.flip b.flip ω =
      AlcovePath.alcoveTranslation P b hlam := by
    rw [← AffineCoxeter.affineCoxeterSystem_wordProd]; exact hω_prod.symm
  have hap : AlcovePath.IsAlcovePath P b lam (AlcovePath.wordToAlcoveRoots P b ω) :=
    AlcovePath.isAlcovePath_wordToAlcoveRoots P b hlam hprod
  refine ⟨AlcovePath.wordToAlcoveRoots P b ω,
    (AlcovePath.isReducedAlcovePath_iff_isReduced P b hlam ⟨_, hap⟩).mpr ?_⟩
  have hsub : (AlcovePath.alcovePathEquivAffineWord P b hlam).symm ⟨ω, hprod⟩ =
      ⟨AlcovePath.wordToAlcoveRoots P b ω, hap⟩ :=
    Subtype.ext (AlcovePath.alcovePathEquivAffineWord_symm_apply P b hlam ⟨ω, hprod⟩)
  have hω_eq : (AlcovePath.alcovePathEquivAffineWord P b hlam ⟨_, hap⟩).1 = ω := by
    rw [← hsub, Equiv.apply_symm_apply]
  rwa [hω_eq]

end PathHelpers

/-! ### Factorization of `walkSum` under alcove-path concatenation -/

section WalkSumConcat

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [P.IsRootSystem] (b : P.Base)

omit [P.IsRootSystem] in
private lemma walkTerm_walkAppend (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam mu : M} (hlam : lam ∈ P.weightLattice) (hmu : mu ∈ P.weightLattice)
    {Γ Ξ : List ι} (hΓ : AlcovePath.IsAlcovePath P b lam Γ)
    (hΞ : AlcovePath.IsAlcovePath P b mu Ξ) {w : P.weylGroup}
    (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ (walkEnd P d₁.1.1)) :
    walkTerm P b (lam + mu) (add_mem hlam hmu) (Γ ++ Ξ) w (walkAppend P b d₁ d₂) =
      (LaurentPolynomial.C (walkSign P b Γ d₁.1.1 d₁.1.2) *
        LaurentPolynomial.T (walkDeg P b lam Γ d₁.1.1 d₁.1.2)) •
      twistShift P b
        ⟨qwtCoroot P b Γ d₁.1.1 d₁.1.2, qwtCoroot_mem_corootSpan P b Γ d₁.1.1 d₁.1.2⟩
        ⟨-(TauCeti.longestElement P b • walkWt P b lam Γ d₁.1.1) -
            TauCeti.longestElement P b • qwt P b Γ d₁.1.1 d₁.1.2,
          sub_mem (neg_mem (P.weylGroup_smul_mem_weightLattice _
            (walkWt_mem_weightLattice P b
              ((isDecoratedWalk_iff P b Γ w d₁.1.1 d₁.1.2).mp d₁.2).1 hlam)))
            (P.weylGroup_smul_mem_weightLattice _
              (qwt_mem_weightLattice P b Γ d₁.1.1 d₁.1.2))⟩
        (walkTerm P b mu hmu Ξ (walkEnd P d₁.1.1) d₂) := by
  rw [walkTerm_def, walkTerm_def, map_smul, twistShift_schubertLineBundle, smul_smul, smul_smul]
  have hw₀ : ∀ x : M, TauCeti.longestElement P b • (TauCeti.longestElement P b • x) = x :=
    fun x ↦ by rw [← mul_smul, ← sq, TauCeti.longestElement_sq, one_smul]
  have hneg : -(TauCeti.longestElement P b •
        (-(TauCeti.longestElement P b • walkWt P b mu Ξ d₂.1.1) -
          TauCeti.longestElement P b • qwt P b Ξ d₂.1.1 d₂.1.2)) =
      walkWt P b mu Ξ d₂.1.1 + qwt P b Ξ d₂.1.1 d₂.1.2 := by
    rw [smul_sub, smul_neg, hw₀, hw₀]; abel
  have hcoeff : LaurentPolynomial.C
        (walkSign P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2) *
        LaurentPolynomial.T
          (walkDeg P b (lam + mu) (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2) =
      LaurentPolynomial.C (walkSign P b Γ d₁.1.1 d₁.1.2) *
        LaurentPolynomial.T (walkDeg P b lam Γ d₁.1.1 d₁.1.2) *
      (LaurentPolynomial.C (walkSign P b Ξ d₂.1.1 d₂.1.2) *
        LaurentPolynomial.T (walkDeg P b mu Ξ d₂.1.1 d₂.1.2) *
        LaurentPolynomial.T
          (intPairing P
            (-(TauCeti.longestElement P b •
              (-(TauCeti.longestElement P b • walkWt P b mu Ξ d₂.1.1) -
                TauCeti.longestElement P b • qwt P b Ξ d₂.1.1 d₂.1.2)))
            (qwtCoroot P b Γ d₁.1.1 d₁.1.2))) := by
    rw [hneg, walkSign_walkAppend P b d₁ d₂, walkDeg_walkAppend P b hcomm hlam hmu hΓ hΞ d₁ d₂,
      map_mul, LaurentPolynomial.T_add, LaurentPolynomial.T_add]
    ring
  rw [hcoeff, walkEnd_walkAppend]
  have hξ : (⟨qwtCoroot P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1 (walkAppend P b d₁ d₂).1.2,
        qwtCoroot_mem_corootSpan P b _ _ _⟩ : P.corootSpan ℤ) =
      ⟨qwtCoroot P b Γ d₁.1.1 d₁.1.2, qwtCoroot_mem_corootSpan P b _ _ _⟩ +
      ⟨qwtCoroot P b Ξ d₂.1.1 d₂.1.2, qwtCoroot_mem_corootSpan P b _ _ _⟩ :=
    Subtype.ext (qwtCoroot_walkAppend P b d₁ d₂)
  refine congrArg₂ (· • ·) (by ring)
    (congrArg₂ (schubertLineBundle P (walkEnd P d₂.1.1)) hξ (Subtype.ext ?_))
  change -(TauCeti.longestElement P b • walkWt P b (lam + mu) (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1) -
      TauCeti.longestElement P b • qwt P b (Γ ++ Ξ) (walkAppend P b d₁ d₂).1.1
        (walkAppend P b d₁ d₂).1.2 =
    (-(TauCeti.longestElement P b • walkWt P b lam Γ d₁.1.1) -
        TauCeti.longestElement P b • qwt P b Γ d₁.1.1 d₁.1.2) +
    (-(TauCeti.longestElement P b • walkWt P b mu Ξ d₂.1.1) -
        TauCeti.longestElement P b • qwt P b Ξ d₂.1.1 d₂.1.2)
  rw [walkWt_walkAppend P b hlam hmu hΓ hΞ d₁ d₂, qwt_walkAppend P b d₁ d₂, smul_add, smul_add]
  abel

/-- **Algebraic `twistShift` factorization of `walkSum`** along a concatenated alcove path
`Γ ++ Ξ` (under standard Lean axioms). -/
theorem walkSum_append (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {lam mu : M} (hlam : lam ∈ P.weightLattice) (hmu : mu ∈ P.weightLattice)
    {Γ Ξ : List ι} (hΓ : AlcovePath.IsAlcovePath P b lam Γ)
    (hΞ : AlcovePath.IsAlcovePath P b mu Ξ) (w : P.weylGroup) :
    walkSum P b (lam + mu) (add_mem hlam hmu) (Γ ++ Ξ) w =
      ∑ d₁ : DecoratedWalk P b Γ w,
        (LaurentPolynomial.C (walkSign P b Γ d₁.1.1 d₁.1.2) *
          LaurentPolynomial.T (walkDeg P b lam Γ d₁.1.1 d₁.1.2)) •
        twistShift P b
          ⟨qwtCoroot P b Γ d₁.1.1 d₁.1.2, qwtCoroot_mem_corootSpan P b Γ d₁.1.1 d₁.1.2⟩
          ⟨-(TauCeti.longestElement P b • walkWt P b lam Γ d₁.1.1) -
              TauCeti.longestElement P b • qwt P b Γ d₁.1.1 d₁.1.2,
            sub_mem (neg_mem (P.weylGroup_smul_mem_weightLattice _
              (walkWt_mem_weightLattice P b
                ((isDecoratedWalk_iff P b Γ w d₁.1.1 d₁.1.2).mp d₁.2).1 hlam)))
              (P.weylGroup_smul_mem_weightLattice _
                (qwt_mem_weightLattice P b Γ d₁.1.1 d₁.1.2))⟩
          (walkSum P b mu hmu Ξ (walkEnd P d₁.1.1)) := by
  rw [walkSum_def,
    Fintype.sum_equiv (decoratedWalkAppendEquiv P b Γ Ξ w) _
      (fun p ↦ walkTerm P b (lam + mu) (add_mem hlam hmu) (Γ ++ Ξ) w (walkAppend P b p.1 p.2))
      (fun d ↦ by
        have h := (decoratedWalkAppendEquiv P b Γ Ξ w).symm_apply_apply d
        rw [decoratedWalkAppendEquiv_symm_apply] at h; rw [h]),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [walkSum_def, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d₂ _ ↦ walkTerm_walkAppend P b hcomm hlam hmu hΓ hΞ d₁ d₂

end WalkSumConcat

end RootPairing.SemiInfiniteFlag
