module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition

/-!
# Solid Partitions, Layer Slicing, and Small-Value Enumeration

Combinatorial theory of $3$-dimensional **solid partitions** (`SolidPartition`), equivalent to
$4$-dimensional Young diagrams: finitely supported antitone functions
$\pi \colon \mathbb{N} \to \mathbb{N} \to \mathbb{N} \to \mathbb{N}$. We establish the order,
support, volume, $a \times b \times c \times d$ box bounds (`SolidPartition.FitsInBox`), finiteness
of fixed-volume slices, order embedding `SolidPartition.ofPlanePartition` from `PlanePartition`,
antitone layer slicing (`SolidPartition.layer`, `SolidPartition.volume_eq_sum_layer`), non-vacuity
and plane-vs-solid separation witnesses, and a certified recursive enumeration proving the exact
counts $1, 1, 4, 10, 26, 59, 140$ for $0 \le n \le 6$ (`SolidPartition.count_fin_seven`).

## Main declarations
- `SolidPartition`, `SolidPartition.support`, `SolidPartition.volume`, `SolidPartition.unitPart`,
  `SolidPartition.FitsInBox`, `SolidPartition.fitsInBox_of_volume_le`,
  `SolidPartition.finite_fitsInBox`, `SolidPartition.finite_volume_eq`, `SolidPartition.count`.
- `SolidPartition.ofPlanePartition`, `SolidPartition.volume_ofPlanePartition`,
  `SolidPartition.layer`, `SolidPartition.antitone_layer`,
  `SolidPartition.layer_ofPlanePartition_zero`, `SolidPartition.layer_ofPlanePartition_succ`,
  `SolidPartition.volume_eq_sum_layer`, `SolidPartition.natCard_planePartition_le_count`.
- `SolidPartition.count_zero`, `SolidPartition.count_one`, `SolidPartition.count_two`,
  `SolidPartition.count_three`, `SolidPartition.count_four`, `SolidPartition.count_five`,
  `SolidPartition.count_six`, `SolidPartition.count_fin_seven`.
- `SolidPartition.exists_nontrivial_fitsInBox`, `SolidPartition.exists_nontrivial_not_fitsInBox`,
  `SolidPartition.twoStackPart`, `SolidPartition.twoStackPart_not_mem_range_ofPlanePartition`,
  `SolidPartition.exists_volume_two_not_mem_range_ofPlanePartition`,
  `SolidPartition.count_two_ne_natCard_planePartition_two`,
  `SolidPartition.natCard_planePartition_two_lt_count_two`.
-/

@[expose] public section

/-! ### Solid partitions, order, support, volume, and box bounds -/

/-- A **solid partition** is a finitely supported function
$\pi \colon \mathbb{N} \to \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ that is antitone (weakly
decreasing) in all three coordinates, equivalently representing a $4$-dimensional Young diagram. -/
@[ext]
structure SolidPartition where
  /-- Entry $\pi(i, j, k) \in \mathbb{N}$ at coordinates $(i, j, k)$. -/
  entry : ℕ → ℕ → ℕ → ℕ
  /-- Weak decrease in all three coordinates:
  $i_1 \le i_2 \wedge j_1 \le j_2 \wedge k_1 \le k_2 \implies
  \pi(i_2, j_2, k_2) \le \pi(i_1, j_1, k_1)$. -/
  antitone : ∀ ⦃i₁ i₂ j₁ j₂ k₁ k₂ : ℕ⦄,
    i₁ ≤ i₂ → j₁ ≤ j₂ → k₁ ≤ k₂ → entry i₂ j₂ k₂ ≤ entry i₁ j₁ k₁
  /-- Finiteness of the support $\{(i, j, k) \in \mathbb{N}^3 \mid \pi(i, j, k) \neq 0\}$. -/
  finite_support : {p : ℕ × ℕ × ℕ | entry p.1 p.2.1 p.2.2 ≠ 0}.Finite

namespace SolidPartition
/-- `FunLike` coercion of a `SolidPartition` to `ℕ → ℕ → ℕ → ℕ`. -/
instance instFunLike : FunLike SolidPartition ℕ (ℕ → ℕ → ℕ) where
  coe π := π.entry
  coe_injective π₁ π₂ h := by cases π₁; cases π₂; congr

/-- The `entry` field of a `SolidPartition` agrees with its `FunLike` coercion. -/
@[simp] theorem entry_eq_coe (π : SolidPartition) : π.entry = (π : ℕ → ℕ → ℕ → ℕ) := rfl

/-- Evaluating `SolidPartition.mk e ha hf` at `(i, j, k)` returns `e i j k`. -/
@[simp] theorem mk_apply (e : ℕ → ℕ → ℕ → ℕ) (ha hf) (i j k : ℕ) :
    (mk e ha hf : SolidPartition) i j k = e i j k := rfl

/-- Pointwise extensionality of solid partitions. -/
theorem ext_iff_apply {π₁ π₂ : SolidPartition} : π₁ = π₂ ↔ ∀ i j k, π₁ i j k = π₂ i j k :=
  ⟨fun h _ _ _ ↦ h ▸ rfl, fun h ↦ SolidPartition.ext (funext fun i ↦ funext fun j ↦ funext (h i j))⟩

/-- Pointwise partial order on `SolidPartition`. -/
instance instPartialOrder : PartialOrder SolidPartition where
  le π₁ π₂ := ∀ i j k, π₁ i j k ≤ π₂ i j k
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ i j k := (h₁₂ i j k).trans (h₂₃ i j k)
  le_antisymm _ _ h₁₂ h₂₁ := ext_iff_apply.mpr fun i j k ↦ le_antisymm (h₁₂ i j k) (h₂₁ i j k)

/-- Pointwise characterization of the partial order on `SolidPartition`. -/
@[grind =] theorem le_def {π₁ π₂ : SolidPartition} :
    π₁ ≤ π₂ ↔ ∀ i j k, π₁ i j k ≤ π₂ i j k := Iff.rfl

/-- The identically zero solid partition as bottom element. -/
instance instOrderBot : OrderBot SolidPartition where
  bot := ⟨fun _ _ _ ↦ 0, fun _ _ _ _ _ _ _ _ _ ↦ le_rfl, by simp⟩
  bot_le _ _ _ _ := Nat.zero_le _

/-- Every entry of the empty solid partition `⊥` equals `0`. -/
@[simp] theorem bot_apply (i j k : ℕ) : (⊥ : SolidPartition) i j k = 0 := rfl

/-- The finite support $\{(i, j, k) \in \mathbb{N}^3 \mid \pi(i, j, k) \neq 0\}$. -/
noncomputable def support (π : SolidPartition) : Finset (ℕ × ℕ × ℕ) := π.finite_support.toFinset

/-- Explicit finset formula for `SolidPartition.support`. -/
theorem support_def (π : SolidPartition) : π.support = π.finite_support.toFinset := rfl

/-- A triple `(i, j, k)` lies in `π.support` if and only if `π i j k ≠ 0`. -/
@[simp, grind =] theorem mem_support {π : SolidPartition} {p : ℕ × ℕ × ℕ} :
    p ∈ π.support ↔ π p.1 p.2.1 p.2.2 ≠ 0 := π.finite_support.mem_toFinset

/-- The support of the empty solid partition `⊥` is `∅`. -/
@[simp] theorem support_bot : (⊥ : SolidPartition).support = ∅ := by ext; simp

/-- The **volume** $|\pi| = \sum_{(i, j, k) \in \mathrm{supp}(\pi)} \pi(i, j, k)$. -/
noncomputable def volume (π : SolidPartition) : ℕ := ∑ p ∈ π.support, π p.1 p.2.1 p.2.2

/-- Explicit support-sum formula for `SolidPartition.volume`. -/
theorem volume_def (π : SolidPartition) : π.volume = ∑ p ∈ π.support, π p.1 p.2.1 p.2.2 := rfl

/-- The empty solid partition `⊥` has volume `0`. -/
@[simp] theorem volume_bot : (⊥ : SolidPartition).volume = 0 := by simp [volume_def]

/-- A solid partition has volume `0` if and only if it is the empty solid partition `⊥`. -/
theorem volume_eq_zero_iff {π : SolidPartition} : π.volume = 0 ↔ π = ⊥ := by
  refine ⟨fun h ↦ ext_iff_apply.mpr fun i j k ↦ ?_, fun h ↦ by subst h; exact volume_bot⟩
  rw [bot_apply]; by_contra hne
  have hm : (i, j, k) ∈ π.support := mem_support.mpr hne
  have hle : π i j k ≤ π.volume :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ × ℕ ↦ π p.1 p.2.1 p.2.2) (fun _ _ ↦ Nat.zero_le _) hm
  omega

/-- Volume is monotone with respect to the pointwise partial order on solid partitions. -/
theorem volume_mono {π₁ π₂ : SolidPartition} (h : π₁ ≤ π₂) : π₁.volume ≤ π₂.volume := by
  have hsub : π₁.support ⊆ π₂.support := fun p hp ↦ by
    rw [mem_support] at hp ⊢; have := h p.1 p.2.1 p.2.2; omega
  rw [volume_def, volume_def]
  exact (Finset.sum_le_sum fun p _ ↦ h p.1 p.2.1 p.2.2).trans (Finset.sum_le_sum_of_subset hsub)

/-- Single-cell solid partition of height $1$ at $(0, 0, 0)$. -/
def unitPart : SolidPartition :=
  ⟨fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0,
    fun _ _ _ _ _ _ _ _ _ ↦ by split_ifs <;> omega,
    (Set.finite_singleton (0, 0, 0)).subset fun ⟨_, _, _⟩ h ↦ by
      simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_forall, one_ne_zero,
        not_false_eq_true, exists_prop, and_true] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩

/-- Function-level formula for `SolidPartition.unitPart`. -/
theorem unitPart_def :
    (unitPart : ℕ → ℕ → ℕ → ℕ) = fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0 := rfl

/-- Entry values of the single-cell solid partition `unitPart`. -/
@[simp, grind =] theorem unitPart_apply (i j k : ℕ) :
    unitPart i j k = if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0 := rfl

/-- The single-cell solid partition `unitPart` has volume `1`. -/
@[simp] theorem volume_unitPart : unitPart.volume = 1 := by
  have hs : unitPart.support = {(0, 0, 0)} := by ext ⟨i, j, k⟩; simp
  rw [volume_def, hs, Finset.sum_singleton]; rfl

/-- Distinct solid partitions (`⊥` vs `unitPart`). -/
instance instNontrivial : Nontrivial SolidPartition :=
  ⟨⟨⊥, unitPart, fun h ↦ by have := congrArg volume h; simp at this⟩⟩

/-- Predicate asserting that a solid partition $\pi$ fits inside the $a \times b \times c \times d$
box: $\pi(i, j, k) = 0$ whenever $a \le i$, $b \le j$, or $c \le k$, and $\pi(i, j, k) \le d$. -/
def FitsInBox (a b c d : ℕ) (π : SolidPartition) : Prop :=
  ∀ i j k, (a ≤ i ∨ b ≤ j ∨ c ≤ k → π i j k = 0) ∧ π i j k ≤ d

/-- Explicit proposition formula for `SolidPartition.FitsInBox`. -/
theorem fitsInBox_def (a b c d : ℕ) (π : SolidPartition) :
    π.FitsInBox a b c d =
      ∀ i j k, (a ≤ i ∨ b ≤ j ∨ c ≤ k → π i j k = 0) ∧ π i j k ≤ d := rfl

/-- Pointwise characterization of `SolidPartition.FitsInBox`. -/
@[grind =] theorem fitsInBox_iff {a b c d : ℕ} {π : SolidPartition} :
    π.FitsInBox a b c d ↔
      ∀ i j k, (a ≤ i ∨ b ≤ j ∨ c ≤ k → π i j k = 0) ∧ π i j k ≤ d := Iff.rfl

/-- The empty solid partition fits inside every $a \times b \times c \times d$ box. -/
theorem fitsInBox_bot (a b c d : ℕ) : (⊥ : SolidPartition).FitsInBox a b c d :=
  fun _ _ _ ↦ ⟨fun _ ↦ rfl, Nat.zero_le d⟩

/-- When $\pi$ fits inside the $a \times b \times c \times d$ box, its volume equals the triple sum
$\sum_{i < a} \sum_{j < b} \sum_{k < c} \pi(i, j, k)$. -/
theorem volume_eq_sum_range_of_fitsInBox {a b c d : ℕ} {π : SolidPartition}
    (hπ : π.FitsInBox a b c d) :
    π.volume = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range c, π i j k := by
  have hprod :
      (∑ p ∈ Finset.range a ×ˢ (Finset.range b ×ˢ Finset.range c), π p.1 p.2.1 p.2.2) =
        ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range c, π i j k := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_product (Finset.range b) (Finset.range c) (fun q : ℕ × ℕ ↦ π i q.1 q.2)
  rw [volume_def, ← hprod]
  refine Finset.sum_subset (fun p hp ↦ ?_) fun _ _ hnot ↦ by
    by_contra hne; exact hnot (mem_support.mpr hne)
  simp only [Finset.mem_product, Finset.mem_range]
  by_contra h; exact (mem_support.mp hp) ((hπ p.1 p.2.1 p.2.2).1 (by omega))

private lemma not_le_volume_of_ray {N : ℕ} {π : SolidPartition} (hvol : π.volume ≤ N)
    (emb : ℕ ↪ ℕ × ℕ × ℕ) (hpos : ∀ r ≤ N, 0 < π (emb r).1 (emb r).2.1 (emb r).2.2) : False := by
  have hsub : (Finset.range (N + 1)).map emb ⊆ π.support := fun p hp ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
    exact mem_support.mpr (hpos r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).ne'
  have hsum : N + 1 ≤ π.volume :=
    calc N + 1 = ∑ _ ∈ (Finset.range (N + 1)).map emb, 1 := by simp
      _ ≤ ∑ p ∈ (Finset.range (N + 1)).map emb, π p.1 p.2.1 p.2.2 :=
        Finset.sum_le_sum fun p hp ↦ Nat.pos_of_ne_zero (mem_support.mp (hsub hp))
      _ ≤ ∑ p ∈ π.support, π p.1 p.2.1 p.2.2 := Finset.sum_le_sum_of_subset hsub
  omega

/-- Every solid partition of volume $\le N$ fits inside the $N \times N \times N \times N$ box. -/
theorem fitsInBox_of_volume_le {N : ℕ} {π : SolidPartition} (hvol : π.volume ≤ N) :
    π.FitsInBox N N N N := fun i j k ↦
  ⟨fun hijk ↦ by
    by_contra hne; rcases hijk with hi | hj | hk
    · exact not_le_volume_of_ray hvol ⟨fun r ↦ (r, j, k), fun _ _ h ↦ by injection h⟩
        fun r hr ↦ lt_of_lt_of_le (Nat.pos_of_ne_zero hne) (π.antitone (hr.trans hi) le_rfl le_rfl)
    · exact not_le_volume_of_ray hvol
        ⟨fun s ↦ (i, s, k), fun _ _ h ↦ by injection h with _ h'; injection h'⟩
        fun s hs ↦ lt_of_lt_of_le (Nat.pos_of_ne_zero hne) (π.antitone le_rfl (hs.trans hj) le_rfl)
    · exact not_le_volume_of_ray hvol
        ⟨fun t ↦ (i, j, t), fun _ _ h ↦ by injection h with _ h'; injection h'⟩
        fun t ht ↦ lt_of_lt_of_le (Nat.pos_of_ne_zero hne) (π.antitone le_rfl le_rfl (ht.trans hk)),
   by
    by_cases h0 : π i j k = 0
    · omega
    · have hm : (i, j, k) ∈ π.support := mem_support.mpr h0
      exact (Finset.single_le_sum (f := fun p : ℕ × ℕ × ℕ ↦ π p.1 p.2.1 p.2.2)
        (fun _ _ ↦ Nat.zero_le _) hm).trans hvol⟩

/-- The set of solid partitions fitting inside the $a \times b \times c \times d$ box is finite. -/
theorem finite_fitsInBox (a b c d : ℕ) : {π : SolidPartition | π.FitsInBox a b c d}.Finite := by
  let encode : {π : SolidPartition | π.FitsInBox a b c d} →
      (Fin a × Fin b × Fin c → Fin (d + 1)) :=
    fun π p ↦ ⟨π.1 p.1.1 p.2.1.1 p.2.2.1, Nat.lt_succ_of_le (π.2 p.1.1 p.2.1.1 p.2.2.1).2⟩
  have hinj : Function.Injective encode := fun π₁ π₂ h ↦ Subtype.ext <|
    ext_iff_apply.mpr fun i j k ↦ by
      by_cases hlt : i < a ∧ j < b ∧ k < c
      · exact congrArg Fin.val (congrFun h (⟨i, hlt.1⟩, ⟨j, hlt.2.1⟩, ⟨k, hlt.2.2⟩))
      · have hge : a ≤ i ∨ b ≤ j ∨ c ≤ k := by omega
        rw [(π₁.2 i j k).1 hge, (π₂.2 i j k).1 hge]
  have : Finite {π : SolidPartition | π.FitsInBox a b c d} := Finite.of_injective encode hinj
  exact Set.toFinite _

/-- For every $n \in \mathbb{N}$, the set $\{\pi \mid |\pi| = n\}$ is finite. -/
theorem finite_volume_eq (n : ℕ) : {π : SolidPartition | π.volume = n}.Finite :=
  (finite_fitsInBox n n n n).subset fun _ hπ ↦ fitsInBox_of_volume_le hπ.le

/-- Finite-type instance on `{π : SolidPartition // π.volume = n}`. -/
instance instFiniteVolumeSubtype (n : ℕ) : Finite {π : SolidPartition // π.volume = n} :=
  finite_volume_eq n

/-- The number of solid partitions of volume $n$. -/
noncomputable def count (n : ℕ) : ℕ := Nat.card {π : SolidPartition // π.volume = n}

/-- Explicit cardinality formula for `SolidPartition.count`. -/
theorem count_def (n : ℕ) : count n = Nat.card {π : SolidPartition // π.volume = n} := rfl

/-- Positive `[Nontrivial]` witness for `SolidPartition.FitsInBox`. -/
theorem exists_nontrivial_fitsInBox : ∃ π : SolidPartition, π ≠ ⊥ ∧ π.FitsInBox 1 1 1 1 :=
  ⟨unitPart, fun h ↦ by have := congrArg volume h; simp at this,
    fun i j k ↦ ⟨fun h ↦ by simp only [unitPart_apply]; exact ite_eq_right_iff.mpr fun _ ↦ by omega,
      by simp only [unitPart_apply]; split_ifs <;> omega⟩⟩

/-- Negative `[Nontrivial]` witness for `SolidPartition.FitsInBox`. -/
theorem exists_nontrivial_not_fitsInBox (a b c d : ℕ) :
    ∃ π : SolidPartition, ¬ π.FitsInBox a b c d :=
  ⟨⟨fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 0 then d + 1 else 0,
    fun _ _ _ _ _ _ _ _ _ ↦ by split_ifs <;> omega,
    (Set.finite_singleton (0, 0, 0)).subset fun ⟨_, _, _⟩ h ↦ by
      simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_forall,
        Nat.succ_ne_zero, not_false_eq_true, exists_prop, and_true] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩,
    fun hfit ↦ by have hle := (hfit 0 0 0).2; simp at hle⟩

/-! ### Embedding of plane partitions and layer slicing -/

/-- Order embedding of `PlanePartition` into `SolidPartition` as the $k = 0$ slice. -/
def ofPlanePartition : PlanePartition ↪o SolidPartition where
  toFun π :=
    ⟨fun i j k ↦ if k = 0 then π i j else 0,
      fun _ _ _ _ _ _ hi hj hk ↦ by
        split_ifs with h2 h1
        · exact π.antitone hi hj
        · omega
        · exact Nat.zero_le _
        · exact le_rfl,
      (π.finite_support.image fun p : ℕ × ℕ ↦ (p.1, p.2, 0)).subset fun ⟨i, j, k⟩ h ↦ by
        simp only [Set.mem_ofPred_eq, ne_eq] at h
        by_cases hk : k = 0
        · subst hk; exact ⟨(i, j), by simpa using h, rfl⟩
        · simp [hk] at h⟩
  inj' π₁ π₂ h := PlanePartition.ext_iff_apply.mpr fun i j ↦ by
    have := congrArg (fun σ : SolidPartition ↦ σ i j 0) h; simpa using this
  map_rel_iff' {π₁ π₂} :=
    ⟨fun h ↦ PlanePartition.le_def.mpr fun i j ↦ h i j 0,
     fun h i j k ↦ by
      change (if k = 0 then π₁ i j else 0) ≤ (if k = 0 then π₂ i j else 0)
      split_ifs
      · exact PlanePartition.le_def.mp h i j
      · exact le_rfl⟩

/-- Explicit entry formula for `SolidPartition.ofPlanePartition`. -/
theorem ofPlanePartition_apply (π : PlanePartition) (i j k : ℕ) :
    ofPlanePartition π i j k = if k = 0 then π i j else 0 := rfl

/-- At layer `0`, `ofPlanePartition π` returns `π i j`. -/
@[simp, grind =] theorem ofPlanePartition_apply_zero (π : PlanePartition) (i j : ℕ) :
    ofPlanePartition π i j 0 = π i j := rfl

/-- At every layer `k + 1`, `ofPlanePartition π` vanishes. -/
@[simp, grind =] theorem ofPlanePartition_apply_succ (π : PlanePartition) (i j k : ℕ) :
    ofPlanePartition π i j (k + 1) = 0 := rfl

/-- Embedding the empty plane partition yields the empty solid partition. -/
@[simp] theorem ofPlanePartition_bot : ofPlanePartition ⊥ = ⊥ :=
  ext_iff_apply.mpr fun _ _ k ↦ by cases k <;> simp

/-- Support of `ofPlanePartition π` is the image of `π.support` in the $k = 0$ plane. -/
theorem support_ofPlanePartition (π : PlanePartition) :
    (ofPlanePartition π).support =
      π.support.map ⟨fun p ↦ (p.1, p.2, 0), fun _ _ h ↦ by
        injection h with h1 h'; injection h' with h2 _; exact Prod.ext h1 h2⟩ := by
  ext ⟨i, j, k⟩
  simp only [mem_support, Finset.mem_map, PlanePartition.mem_support]
  cases k with
  | zero =>
    refine ⟨fun h ↦ ⟨(i, j), h, rfl⟩, fun ⟨⟨u, v⟩, hp, heq⟩ ↦ ?_⟩
    change (u, v, 0) = (i, j, 0) at heq
    injection heq with h1 heq'; injection heq' with h2 _; subst h1 h2; exact hp
  | succ k =>
    simp only [ofPlanePartition_apply_succ, ne_eq, not_true_eq_false, false_iff, not_exists,
      not_and]
    intro ⟨u, v⟩ _ heq; change (u, v, 0) = (i, j, k + 1) at heq
    injection heq with _ heq'; injection heq' with _ h3; exact Nat.succ_ne_zero k h3.symm

/-- Embedding a plane partition into `SolidPartition` preserves volume. -/
@[simp, grind =] theorem volume_ofPlanePartition (π : PlanePartition) :
    (ofPlanePartition π).volume = π.volume := by
  rw [volume_def, support_ofPlanePartition, Finset.sum_map, PlanePartition.volume_def]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- The $k$-th horizontal slice (plane partition) of $\pi$: $(i, j) \mapsto \pi(i, j, k)$. -/
def layer (π : SolidPartition) (k : ℕ) : PlanePartition where
  entry i j := π i j k
  antitone _ _ _ _ hi hj := π.antitone hi hj le_rfl
  finite_support :=
    (π.finite_support.image fun p : ℕ × ℕ × ℕ ↦ (p.1, p.2.1)).subset fun ⟨i, j⟩ h ↦
      ⟨(i, j, k), h, rfl⟩

/-- Entries of the $k$-th layer `π.layer k` agree with `π i j k`. -/
@[simp, grind =] theorem layer_apply (π : SolidPartition) (k i j : ℕ) :
    π.layer k i j = π i j k := rfl

/-- The layer family `k ↦ π.layer k` is antitone in `k`. -/
theorem antitone_layer (π : SolidPartition) : Antitone π.layer :=
  fun _ _ hk ↦ PlanePartition.le_def.mpr fun _ _ ↦ π.antitone le_rfl le_rfl hk

/-- Every layer of the empty solid partition `⊥` is the empty plane partition `⊥`. -/
@[simp] theorem layer_bot (k : ℕ) : (⊥ : SolidPartition).layer k = ⊥ :=
  PlanePartition.ext_iff_apply.mpr fun _ _ ↦ rfl

/-- The $0$-th layer of `ofPlanePartition π` recovers `π`. -/
@[simp, grind =] theorem layer_ofPlanePartition_zero (π : PlanePartition) :
    (ofPlanePartition π).layer 0 = π := PlanePartition.ext_iff_apply.mpr fun _ _ ↦ rfl

/-- Every higher layer `k + 1` of `ofPlanePartition π` is empty. -/
@[simp, grind =] theorem layer_ofPlanePartition_succ (π : PlanePartition) (k : ℕ) :
    (ofPlanePartition π).layer (k + 1) = ⊥ := PlanePartition.ext_iff_apply.mpr fun _ _ ↦ rfl

/-- If layer $N$ vanishes, then every layer $k \ge N$ vanishes. -/
theorem layer_eq_bot_of_le {π : SolidPartition} {N k : ℕ} (hN : π.layer N = ⊥) (hk : N ≤ k) :
    π.layer k = ⊥ := le_bot_iff.mp ((π.antitone_layer hk).trans hN.le)

/-- Every layer at height $N \ge |\pi|$ vanishes. -/
theorem layer_eq_bot_of_volume_le {π : SolidPartition} {N : ℕ} (hvol : π.volume ≤ N) :
    π.layer N = ⊥ :=
  PlanePartition.ext_iff_apply.mpr fun i j ↦
    (fitsInBox_of_volume_le hvol i j N).1 (Or.inr (Or.inr le_rfl))

/-- Layer decomposition of volume: if layer $N$ vanishes, then the volume of $\pi$ is the sum of
the volumes of its first $N$ plane-partition layers. -/
theorem volume_eq_sum_layer {π : SolidPartition} {N : ℕ} (hN : π.layer N = ⊥) :
    π.volume = ∑ k ∈ Finset.range N, (π.layer k).volume := by
  rw [volume_def]
  have hmaps : ∀ p ∈ π.support, p.2.2 ∈ Finset.range N := fun p hp ↦ by
    rw [Finset.mem_range]; by_contra hge
    have h0 : π p.1 p.2.1 p.2.2 = 0 := by
      simpa using congrArg (fun q : PlanePartition ↦ q p.1 p.2.1)
        (layer_eq_bot_of_le hN (Nat.le_of_not_lt hge))
    exact (mem_support.mp hp) h0
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let emb : (ℕ × ℕ) ↪ (ℕ × ℕ × ℕ) :=
    ⟨fun q ↦ (q.1, q.2, k), fun _ _ h ↦ by
      injection h with h1 h'; injection h' with h2 _; exact Prod.ext h1 h2⟩
  have hfib : (π.support.filter fun p ↦ p.2.2 = k) = (π.layer k).support.map emb := by
    ext ⟨i, j, m⟩
    simp only [Finset.mem_filter, mem_support, Finset.mem_map, PlanePartition.mem_support,
      layer_apply]
    refine ⟨fun ⟨hne, hm⟩ ↦ ⟨(i, j), hm ▸ hne, by subst hm; rfl⟩,
      fun ⟨⟨u, v⟩, hne, heq⟩ ↦ ?_⟩
    change (u, v, k) = (i, j, m) at heq
    injection heq with h1 heq'; injection heq' with h2 h3; subst h1 h2 h3; exact ⟨hne, rfl⟩
  rw [hfib, Finset.sum_map, PlanePartition.volume_def]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Volume of $\pi$ equals the sum of volumes of its layers `0, ..., π.volume - 1`. -/
theorem volume_eq_sum_layer_volume (π : SolidPartition) :
    π.volume = ∑ k ∈ Finset.range π.volume, (π.layer k).volume :=
  volume_eq_sum_layer (layer_eq_bot_of_volume_le le_rfl)

/-- Every plane partition of volume $n$ embeds as a solid partition of volume $n$. -/
theorem natCard_planePartition_le_count (n : ℕ) :
    Nat.card {π : PlanePartition // π.volume = n} ≤ count n := by
  rw [count_def]
  exact Nat.card_le_card_of_injective
    (f := fun π : {π : PlanePartition // π.volume = n} ↦ ⟨ofPlanePartition π.1, by simp [π.2]⟩)
    fun _ _ h ↦ Subtype.ext (ofPlanePartition.injective (congrArg Subtype.val h))

/-- Explicit solid partition of volume $2$ stacked along the third axis:
$\pi(0, 0, 0) = \pi(0, 0, 1) = 1$ and $0$ elsewhere. -/
def twoStackPart : SolidPartition :=
  ⟨fun i j k ↦ if i = 0 ∧ j = 0 ∧ k ≤ 1 then 1 else 0,
    fun _ _ _ _ _ _ _ _ _ ↦ by split_ifs <;> omega,
    ({(0, 0, 0), (0, 0, 1)} : Set (ℕ × ℕ × ℕ)).toFinite.subset fun ⟨_, _, k⟩ h ↦ by
      simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_forall, one_ne_zero,
        not_false_eq_true, exists_prop, and_true] at h
      rcases h with ⟨rfl, rfl, hk⟩; have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp⟩

/-- Function-level formula for `SolidPartition.twoStackPart`. -/
theorem twoStackPart_def :
    (twoStackPart : ℕ → ℕ → ℕ → ℕ) = fun i j k ↦ if i = 0 ∧ j = 0 ∧ k ≤ 1 then 1 else 0 := rfl

/-- Entry values of `twoStackPart`. -/
@[simp, grind =] theorem twoStackPart_apply (i j k : ℕ) :
    twoStackPart i j k = if i = 0 ∧ j = 0 ∧ k ≤ 1 then 1 else 0 := rfl

/-- The two-layer stacked solid partition `twoStackPart` has volume `2`. -/
@[simp] theorem volume_twoStackPart : twoStackPart.volume = 2 := by
  have hs : twoStackPart.support = {(0, 0, 0), (0, 0, 1)} := by
    ext ⟨i, j, k⟩
    simp only [mem_support, twoStackPart_apply, ne_eq, ite_eq_right_iff, Classical.not_forall,
      one_ne_zero, not_false_eq_true, exists_prop, and_true, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [volume_def, hs, Finset.sum_pair (by decide)]; rfl

/-- `twoStackPart` does not lie in the range of `ofPlanePartition`. -/
theorem twoStackPart_not_mem_range_ofPlanePartition :
    twoStackPart ∉ Set.range ofPlanePartition := by
  rintro ⟨_, hπ⟩; have h1 := congrArg (fun σ : SolidPartition ↦ σ 0 0 1) hπ; simp at h1

/-- Existence witness of a volume-$2$ solid partition outside the embedded plane partitions. -/
theorem exists_volume_two_not_mem_range_ofPlanePartition :
    ∃ π : SolidPartition, π.volume = 2 ∧ π ∉ Set.range ofPlanePartition :=
  ⟨twoStackPart, volume_twoStackPart, twoStackPart_not_mem_range_ofPlanePartition⟩

/-! ### Certified recursive enumeration and exact counts for $0 \le n \le 6$ -/

section ChainHelpers
variable {α : Type}
private def listLe (le : α → α → Bool) : List α → List α → Bool
  | [], _ => true | _ :: _, [] => false | a :: as, b :: bs => le a b && listLe le as bs

private def listSize (size : α → ℕ) : List α → ℕ
  | [] => 0 | a :: as => size a + listSize size as

private def nthDef (d : α) : List α → ℕ → α
  | [], _ => d | a :: _, 0 => a | _ :: as, i + 1 => nthDef d as i

private lemma nthDef_mem (d : α) : ∀ {xs : List α} {i : ℕ}, i < xs.length → nthDef d xs i ∈ xs
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: _, _ + 1, h => List.mem_cons_of_mem _ (nthDef_mem d (Nat.lt_of_succ_lt_succ h))

private lemma nthDef_eq_of_length_le (d : α) {xs : List α} {i : ℕ} (h : xs.length ≤ i) :
    nthDef d xs i = d := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => simp at h | succ _ => exact ih (by simp at h; omega)

private lemma listSize_mem_le {size : α → ℕ} :
    ∀ {xs : List α} {a : α}, a ∈ xs → size a ≤ listSize size xs
  | _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_add_right _ _
    · exact (listSize_mem_le hm).trans (Nat.le_add_left _ _)

private lemma listLe_refl {le : α → α → Bool} (hr : ∀ a, le a a = true) :
    ∀ xs : List α, listLe le xs xs = true
  | [] => rfl | a :: as => by simp [listLe, hr a, listLe_refl hr as]

private lemma listLe_trans {le : α → α → Bool}
    (ht : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ {xs ys zs : List α}, listLe le xs ys = true → listLe le ys zs = true → listLe le xs zs = true
  | [], _, _, _, _ => rfl | _ :: _, [], _, h, _ => by simp [listLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [listLe] at h
  | a :: _, b :: _, c :: _, h₁, h₂ => by
    simp only [listLe, Bool.and_eq_true] at h₁ h₂ ⊢
    exact ⟨ht a b c h₁.1 h₂.1, listLe_trans ht h₁.2 h₂.2⟩

private lemma listLe_nil_eq_true {le : α → α → Bool} {xs : List α}
    (h : listLe le xs [] = true) : xs = [] := by
  cases xs with | nil => rfl | cons _ _ => simp [listLe] at h

private lemma listSize_le_of_listLe {size : α → ℕ} {le : α → α → Bool}
    (hle : ∀ a b, le a b = true → size a ≤ size b) :
    ∀ {xs ys : List α}, listLe le xs ys = true → listSize size xs ≤ listSize size ys
  | [], _, _ => Nat.zero_le _ | _ :: _, [], h => by simp [listLe] at h
  | a :: _, b :: _, h => by
    simp only [listLe, Bool.and_eq_true] at h
    exact Nat.add_le_add (hle a b h.1) (listSize_le_of_listLe hle h.2)

private lemma listSize_eq_sum_range {size : α → ℕ} {d : α} (hd : size d = 0)
    {xs : List α} {M : ℕ} (h : xs.length ≤ M) :
    listSize size xs = ∑ i ∈ Finset.range M, size (nthDef d xs i) := by
  induction xs generalizing M with
  | nil => simp [listSize, nthDef, hd]
  | cons _ _ ih =>
    cases M with
    | zero => simp at h
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [listSize, nthDef, ← ih (by simp at h; omega), Nat.add_comm]

private def IsChain (valid : α → Prop) (le : α → α → Bool) : Option α → List α → Prop
  | _, [] => True
  | b, a :: as => valid a ∧ (∀ u, b = some u → le a u = true) ∧ IsChain valid le (some a) as

private lemma isChain_none {valid : α → Prop} {le : α → α → Bool} {b : Option α} {xs : List α}
    (h : IsChain valid le b xs) : IsChain valid le none xs := by
  cases xs with | nil => trivial | cons _ _ => exact ⟨h.1, (fun _ hu ↦ by cases hu), h.2.2⟩

private lemma length_le_listSize {valid : α → Prop} {size : α → ℕ} {le : α → α → Bool}
    (hpos : ∀ a, valid a → 1 ≤ size a) :
    ∀ {xs : List α}, IsChain valid le none xs → xs.length ≤ listSize size xs
  | [], _ => le_rfl
  | a :: _, hc => by
    have := hpos a hc.1; have := length_le_listSize hpos (isChain_none hc.2.2)
    simp only [List.length_cons, listSize]; omega

private lemma valid_of_mem_isChain {valid : α → Prop} {le : α → α → Bool} :
    ∀ {xs : List α}, IsChain valid le none xs → ∀ a ∈ xs, valid a
  | [], _, _, h => by simp at h
  | _ :: _, hc, _, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc.1
    · exact valid_of_mem_isChain (isChain_none hc.2.2) _ hm

private lemma isChain_nthDef_list {β : Type} {v : β → Prop} {l : β → β → Bool}
    {valid : List β → Prop} {le : List β → List β → Bool}
    (hv : ∀ a, valid a → IsChain v l none a) {xs : List (List β)}
    (hc : IsChain valid le none xs) (i : ℕ) : IsChain v l none (nthDef [] xs i) := by
  by_cases hi : i < xs.length
  · exact hv _ (valid_of_mem_isChain hc _ (nthDef_mem [] hi))
  · rw [nthDef_eq_of_length_le [] (Nat.le_of_not_lt hi)]; trivial

private lemma listLe_iff_nthDef {d : α} {valid : α → Prop} {le : α → α → Bool}
    (hdL : ∀ a, le d a = true) (hdR : ∀ a, valid a → le a d = false) :
    ∀ {xs ys : List α}, IsChain valid le none xs →
      (listLe le xs ys = true ↔ ∀ i, le (nthDef d xs i) (nthDef d ys i) = true)
  | [], _, _ => by simp [listLe, nthDef, hdL]
  | a :: _, [], hc => by
    simp only [listLe, Bool.false_eq_true, false_iff, not_forall]
    exact ⟨0, by simp [nthDef, hdR a hc.1]⟩
  | _ :: _, _ :: _, hc => by
    simp only [listLe, Bool.and_eq_true, listLe_iff_nthDef hdL hdR (isChain_none hc.2.2)]
    exact ⟨fun ⟨h1, h2⟩ i ↦ by cases i with | zero => exact h1 | succ i => exact h2 i,
      fun h ↦ ⟨h 0, fun i ↦ h (i + 1)⟩⟩

private lemma nthDef_le_of_chain_some {d : α} {valid : α → Prop} {le : α → α → Bool}
    (hdL : ∀ a, le d a = true) (ht : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ {u : α} {xs : List α}, IsChain valid le (some u) xs → ∀ i, le (nthDef d xs i) u = true
  | _, [], _, _ => hdL _
  | u, a :: _, hc, i => by
    have hau := hc.2.1 u rfl
    cases i with
    | zero => exact hau
    | succ i => exact ht _ a u (nthDef_le_of_chain_some hdL ht hc.2.2 i) hau

private lemma antitone_nthDef {d : α} {valid : α → Prop} {le : α → α → Bool}
    (hr : ∀ a, le a a = true) (hdL : ∀ a, le d a = true)
    (ht : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ {xs : List α}, IsChain valid le none xs →
      ∀ {i₁ i₂}, i₁ ≤ i₂ → le (nthDef d xs i₂) (nthDef d xs i₁) = true
  | [], _, _, _, _ => hdL d | _ :: _, _, 0, 0, _ => hr _
  | _ :: _, hc, 0, i₂ + 1, _ => nthDef_le_of_chain_some hdL ht hc.2.2 i₂
  | _ :: _, hc, _ + 1, _ + 1, h =>
    antitone_nthDef hr hdL ht (isChain_none hc.2.2) (Nat.le_of_succ_le_succ h)

private lemma eq_of_nthDef_eq {d : α} {valid : α → Prop} {le : α → α → Bool}
    (hne : ∀ a, valid a → a ≠ d) :
    ∀ {xs ys : List α}, IsChain valid le none xs → IsChain valid le none ys →
      (∀ i, nthDef d xs i = nthDef d ys i) → xs = ys
  | [], [], _, _, _ => rfl | [], y :: _, _, h₂, heq => absurd (heq 0).symm (hne y h₂.1)
  | x :: _, [], h₁, _, heq => absurd (heq 0) (hne x h₁.1)
  | _ :: _, _ :: _, h₁, h₂, heq => congrArg₂ List.cons (heq 0)
    (eq_of_nthDef_eq hne (isChain_none h₁.2.2) (isChain_none h₂.2.2) fun i ↦ heq (i + 1))

private def mkList [DecidableEq α] (d : α) (f : ℕ → α) : ℕ → List α
  | 0 => [] | n + 1 => if f 0 = d then [] else f 0 :: mkList d (fun i ↦ f (i + 1)) n

private lemma nthDef_mkList [DecidableEq α] {d : α} {n : ℕ} {f : ℕ → α}
    (hdown : ∀ {i₁ i₂}, i₁ ≤ i₂ → f i₁ = d → f i₂ = d) (hn : f n = d) (i : ℕ) :
    nthDef d (mkList d f n) i = f i := by
  induction n generalizing f i with
  | zero => exact (hdown (Nat.zero_le i) hn).symm
  | succ n ih =>
    by_cases h0 : f 0 = d
    · simp only [mkList, h0, ↓reduceIte, nthDef]; exact (hdown (Nat.zero_le i) h0).symm
    · simp only [mkList, h0, ↓reduceIte]
      cases i with
      | zero => rfl
      | succ i => exact ih (fun h ↦ hdown (Nat.add_le_add_right h 1)) hn i

private lemma isChain_mkList [DecidableEq α] {d : α} {valid : α → Prop} {le : α → α → Bool}
    {n : ℕ} {f : ℕ → α} {b : Option α} (hv : ∀ i, f i ≠ d → valid (f i))
    (hant : ∀ {i₁ i₂}, i₁ ≤ i₂ → le (f i₂) (f i₁) = true)
    (hb : ∀ u, b = some u → f 0 ≠ d → le (f 0) u = true) :
    IsChain valid le b (mkList d f n) := by
  induction n generalizing f b with
  | zero => trivial
  | succ n ih =>
    by_cases h0 : f 0 = d
    · simp [mkList, h0, IsChain]
    · simp only [mkList, h0, ↓reduceIte, IsChain]
      exact ⟨hv 0 h0, fun u hu ↦ hb u hu h0,
        ih (fun i ↦ hv (i + 1)) (fun h ↦ hant (Nat.add_le_add_right h 1))
          (fun _ hu _ ↦ by cases hu; exact hant (Nat.zero_le 1))⟩

private lemma mkList_chain_spec [DecidableEq α] {valid : α → Prop} {size : α → ℕ}
    {le : α → α → Bool} {N : ℕ} {f : ℕ → List α} (hpos : ∀ a, valid a → 0 < size a)
    (hch : ∀ i, IsChain valid le none (f i))
    (hle : ∀ {i₁ i₂}, i₁ ≤ i₂ → listLe le (f i₂) (f i₁) = true) (hnil : f N = []) :
    (∀ i, nthDef [] (mkList [] f N) i = f i) ∧
      IsChain (fun xs ↦ IsChain valid le none xs ∧ 0 < listSize size xs) (listLe le) none
        (mkList [] f N) := by
  refine ⟨nthDef_mkList (fun hi h1 ↦ listLe_nil_eq_true (h1 ▸ hle hi)) hnil,
    isChain_mkList (fun i hne ↦ ⟨hch i, ?_⟩) hle (fun _ hu _ ↦ by cases hu)⟩
  cases h : f i with
  | nil => exact absurd h hne
  | cons a _ =>
    have hc := hch i; rw [h] at hc
    exact Nat.lt_of_lt_of_le (hpos a hc.1) (Nat.le_add_right _ _)

private def enumChainsAux (size : α → ℕ) (genAll : ℕ → List α)
    (le : α → α → Bool) : ℕ → Option α → ℕ → List (List α)
  | _, _, 0 => [[]] | 0, _, _ + 1 => []
  | fuel + 1, b, n + 1 =>
    let cap := match b with | none => n + 1 | some u => min (n + 1) (size u)
    (List.range cap).flatMap fun k ↦
      ((genAll (k + 1)).filter fun a ↦
        match b with | none => true | some u => le a u).flatMap fun a ↦
          (enumChainsAux size genAll le fuel (some a) (n - k)).map (a :: ·)

private def sumMap (f : α → ℕ) : List α → ℕ
  | [] => 0 | a :: as => f a + sumMap f as

private def countRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0 | n + 1 => countRange f n + f n

private def countChainsAux (size : α → ℕ) (genAll : ℕ → List α)
    (le : α → α → Bool) : ℕ → Option α → ℕ → ℕ
  | _, _, 0 => 1 | 0, _, _ + 1 => 0
  | fuel + 1, b, n + 1 =>
    let cap := match b with | none => n + 1 | some u => min (n + 1) (size u)
    countRange (fun k ↦ sumMap (fun a ↦ match b with
      | none => countChainsAux size genAll le fuel (some a) (n - k)
      | some u => if le a u then countChainsAux size genAll le fuel (some a) (n - k) else 0)
      (genAll (k + 1))) cap

private lemma length_flatMap_filter {β : Type} (p : α → Bool) (f : α → List β) :
    ∀ xs : List α,
      ((xs.filter p).flatMap f).length = sumMap (fun a ↦ if p a then (f a).length else 0) xs
  | [] => rfl | a :: as => by cases hp : p a <;> simp [hp, sumMap, length_flatMap_filter p f as]

private lemma length_flatMap_range (f : ℕ → List α) :
    ∀ n : ℕ, ((List.range n).flatMap f).length = countRange (fun k ↦ (f k).length) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      countRange, length_flatMap_range f n]

private lemma length_enumChainsAux (size : α → ℕ) (genAll : ℕ → List α) (le : α → α → Bool) :
    ∀ (fuel : ℕ) (b : Option α) (n : ℕ),
      (enumChainsAux size genAll le fuel b n).length = countChainsAux size genAll le fuel b n
  | fuel, _, 0 => by cases fuel <;> rfl
  | 0, _, _ + 1 => rfl
  | fuel + 1, b, n + 1 => by
    simp only [enumChainsAux, countChainsAux, length_flatMap_range]
    congr 1; funext k; rw [length_flatMap_filter]
    cases b with
    | none =>
      refine congrArg (fun g ↦ sumMap g (genAll (k + 1))) (funext fun a ↦ ?_)
      simp [length_enumChainsAux size genAll le fuel (some a) (n - k)]
    | some u =>
      refine congrArg (fun g ↦ sumMap g (genAll (k + 1))) (funext fun a ↦ ?_)
      cases hle : le a u <;> simp [length_enumChainsAux size genAll le fuel (some a) (n - k)]

private lemma mem_enumChainsAux_iff {valid : α → Prop} {size : α → ℕ} {genAll : ℕ → List α}
    {le : α → α → Bool} (hpos : ∀ a, valid a → 0 < size a)
    (hsize : ∀ a b, le a b = true → size a ≤ size b)
    (hgen : ∀ s ≥ 1, ∀ a, a ∈ genAll s ↔ valid a ∧ size a = s) :
    ∀ {fuel n : ℕ} {b : Option α} {xs : List α}, n ≤ fuel →
      (xs ∈ enumChainsAux size genAll le fuel b n ↔
        IsChain valid le b xs ∧ listSize size xs = n)
  | fuel, 0, _, xs, _ => by
    cases fuel <;> cases xs with
    | nil => simp [enumChainsAux, IsChain, listSize]
    | cons a _ =>
      simp only [enumChainsAux, List.mem_singleton, reduceCtorEq, false_iff, not_and]
      intro hc hs; have := hpos a hc.1; simp only [listSize] at hs; omega
  | 0, _ + 1, _, _, hle => by omega
  | fuel + 1, n + 1, b, xs, hle => by
    simp only [enumChainsAux, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨k, hk, a, ⟨ha, hbound⟩, as, has, rfl⟩
      have hcap : k < n + 1 := by
        cases b with | none => exact hk | some _ => exact lt_of_lt_of_le hk (Nat.min_le_left _ _)
      obtain ⟨hva, hsa⟩ := (hgen (k + 1) (Nat.succ_pos k) a).mp ha
      obtain ⟨hcas, hsas⟩ := (mem_enumChainsAux_iff hpos hsize hgen (by omega)).mp has
      exact ⟨⟨hva, (fun u hu ↦ by subst hu; exact hbound), hcas⟩,
        by simp only [listSize, hsa, hsas]; omega⟩
    · rintro ⟨hc, hs⟩
      cases xs with
      | nil => simp [listSize] at hs
      | cons a as =>
        obtain ⟨hva, hbu, hcas⟩ := hc; simp only [listSize] at hs
        have hpa := hpos a hva; let k := size a - 1
        have hk1 : k + 1 = size a := Nat.sub_add_cancel hpa
        have hmn : n - k ≤ fuel := by omega
        have hrem : listSize size as = n - k := by omega
        have has := (mem_enumChainsAux_iff hpos hsize hgen hmn).mpr ⟨hcas, hrem⟩
        cases b with
        | none =>
          have hkn : k < n + 1 := by omega
          exact ⟨k, hkn, a, ⟨(hgen (k + 1) (Nat.succ_pos k) a).mpr ⟨hva, hk1.symm⟩, rfl⟩,
            as, has, rfl⟩
        | some u =>
          have hsu := hsize a u (hbu u rfl)
          exact ⟨k, lt_min (by omega) (by omega), a,
            ⟨(hgen (k + 1) (Nat.succ_pos k) a).mpr ⟨hva, hk1.symm⟩, hbu u rfl⟩, as, has, rfl⟩

private lemma nodup_enumChainsAux {valid : α → Prop} {size : α → ℕ} {genAll : ℕ → List α}
    {le : α → α → Bool} (hgen : ∀ s ≥ 1, ∀ a, a ∈ genAll s ↔ valid a ∧ size a = s)
    (hnodup : ∀ s ≥ 1, (genAll s).Nodup) :
    ∀ {fuel n : ℕ} {b : Option α}, n ≤ fuel → (enumChainsAux size genAll le fuel b n).Nodup
  | fuel, 0, _, _ => by cases fuel <;> simp [enumChainsAux]
  | 0, _ + 1, _, hle => by omega
  | fuel + 1, n + 1, _, hle => by
    simp only [enumChainsAux]
    refine List.nodup_flatMap.mpr ⟨fun k _ ↦ ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun _ _ ↦ (nodup_enumChainsAux hgen hnodup (by omega)).map
        fun _ _ h ↦ (List.cons.inj h).2, List.Pairwise.filter _ ((hnodup (k + 1)
          (Nat.succ_pos k)).imp fun hne _ hx₁ hx₂ ↦ ?_)⟩
      simp only [List.mem_map] at hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := hx₁; obtain ⟨_, _, hcons⟩ := hx₂
      exact hne (List.cons.inj hcons).1.symm
    · refine List.nodup_range.imp_of_mem fun {k₁ k₂} _ _ hne _ hx₁ hx₂ ↦ ?_
      simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at hx₁ hx₂
      obtain ⟨a₁, ⟨ha₁, _⟩, _, _, rfl⟩ := hx₁; obtain ⟨a₂, ⟨ha₂, _⟩, _, _, hcons⟩ := hx₂
      have haeq : a₂ = a₁ := (List.cons.inj hcons).1; subst haeq
      have := ((hgen (k₁ + 1) (Nat.succ_pos k₁) a₂).mp ha₁).2
      have := ((hgen (k₂ + 1) (Nat.succ_pos k₂) a₂).mp ha₂).2; omega
end ChainHelpers

/-! #### Instantiating rows, planes, and solids; bijection with `SolidPartition` -/

private def gen0 (s : ℕ) : List ℕ := if s = 0 then [] else [s]

private abbrev size0 (x : ℕ) : ℕ := x

private abbrev rowSize : List ℕ → ℕ := listSize size0

private abbrev rowLe : List ℕ → List ℕ → Bool := listLe Nat.ble

private def enumRows (n : ℕ) : List (List ℕ) := enumChainsAux size0 gen0 Nat.ble n none n

private abbrev validRow (r : List ℕ) : Prop := IsChain (0 < ·) Nat.ble none r ∧ 0 < rowSize r

private abbrev planeSize : List (List ℕ) → ℕ := listSize rowSize

private abbrev planeLe : List (List ℕ) → List (List ℕ) → Bool := listLe rowLe

private def enumPlanes (n : ℕ) : List (List (List ℕ)) :=
  enumChainsAux rowSize enumRows rowLe n none n

private abbrev validPlane (p : List (List ℕ)) : Prop :=
  IsChain validRow rowLe none p ∧ 0 < planeSize p

private abbrev solidSize : List (List (List ℕ)) → ℕ := listSize planeSize

private def enumSolids (n : ℕ) : List (List (List (List ℕ))) :=
  enumChainsAux planeSize enumPlanes planeLe n none n

private def countSolids (n : ℕ) : ℕ := countChainsAux planeSize enumPlanes planeLe n none n

private abbrev IsCanonSolid (s : List (List (List ℕ))) : Prop := IsChain validPlane planeLe none s

private lemma ble_trans (a b c : ℕ) (h₁ : Nat.ble a b = true) (h₂ : Nat.ble b c = true) :
    Nat.ble a c = true := Nat.ble_eq.mpr ((Nat.ble_eq.mp h₁).trans (Nat.ble_eq.mp h₂))

private lemma ble_zero_false {a : ℕ} (ha : 0 < a) : Nat.ble a 0 = false := by
  cases a with | zero => exact absurd ha (Nat.lt_irrefl 0) | succ _ => rfl

private lemma rowLe_refl (r : List ℕ) : rowLe r r = true :=
  listLe_refl (fun _ ↦ Nat.ble_eq.mpr le_rfl) r

private lemma rowLe_trans (r₁ r₂ r₃ : List ℕ) (h₁ : rowLe r₁ r₂ = true)
    (h₂ : rowLe r₂ r₃ = true) : rowLe r₁ r₃ = true := listLe_trans ble_trans h₁ h₂

private lemma rowLe_size (r₁ r₂ : List ℕ) (h : rowLe r₁ r₂ = true) : rowSize r₁ ≤ rowSize r₂ :=
  listSize_le_of_listLe (fun _ _ hab ↦ Nat.ble_eq.mp hab) h

private lemma planeLe_refl (p : List (List ℕ)) : planeLe p p = true := listLe_refl rowLe_refl p

private lemma planeLe_trans (p₁ p₂ p₃ : List (List ℕ)) (h₁ : planeLe p₁ p₂ = true)
    (h₂ : planeLe p₂ p₃ = true) : planeLe p₁ p₃ = true := listLe_trans rowLe_trans h₁ h₂

private lemma planeLe_size (p₁ p₂ : List (List ℕ)) (h : planeLe p₁ p₂ = true) :
    planeSize p₁ ≤ planeSize p₂ := listSize_le_of_listLe rowLe_size h

private lemma rowLe_nil_false {r : List ℕ} (h : validRow r) : rowLe r [] = false := by
  cases r with | nil => exact absurd h.2 (by decide) | cons _ _ => rfl

private lemma row_ne_nil {r : List ℕ} (h : validRow r) : r ≠ [] := by
  rintro rfl; exact absurd h.2 (by decide)

private lemma plane_ne_nil {p : List (List ℕ)} (h : validPlane p) : p ≠ [] := by
  rintro rfl; exact absurd h.2 (by decide)

private lemma mem_gen0_iff {s : ℕ} (hs : s ≥ 1) (a : ℕ) : a ∈ gen0 s ↔ 0 < a ∧ size0 a = s := by
  have hs0 : s ≠ 0 := by omega
  simp only [gen0, hs0, ↓reduceIte, List.mem_singleton, size0]; omega

private lemma mem_enumRows_valid_iff {s : ℕ} (hs : s ≥ 1) (r : List ℕ) :
    r ∈ enumRows s ↔ validRow r ∧ rowSize r = s := by
  rw [enumRows, mem_enumChainsAux_iff (fun _ h ↦ h) (fun _ _ h ↦ Nat.ble_eq.mp h)
    (fun _ h a ↦ mem_gen0_iff h a) le_rfl]
  exact ⟨fun ⟨hc, hsz⟩ ↦ ⟨⟨hc, Nat.lt_of_lt_of_eq (Nat.pos_of_ne_zero (by omega)) hsz.symm⟩, hsz⟩,
    fun ⟨⟨hc, _⟩, hsz⟩ ↦ ⟨hc, hsz⟩⟩

private lemma nodup_enumRows (n : ℕ) : (enumRows n).Nodup :=
  nodup_enumChainsAux (fun _ hs a ↦ mem_gen0_iff hs a)
    (fun s hs ↦ by simp [gen0, show s ≠ 0 by omega]) le_rfl

private lemma mem_enumPlanes_valid_iff {s : ℕ} (hs : s ≥ 1) (p : List (List ℕ)) :
    p ∈ enumPlanes s ↔ validPlane p ∧ planeSize p = s := by
  rw [enumPlanes, mem_enumChainsAux_iff (fun _ h ↦ h.2) rowLe_size
    (fun _ h r ↦ mem_enumRows_valid_iff h r) le_rfl]
  exact ⟨fun ⟨hc, hsz⟩ ↦ ⟨⟨hc, Nat.lt_of_lt_of_eq (Nat.pos_of_ne_zero (by omega)) hsz.symm⟩, hsz⟩,
    fun ⟨⟨hc, _⟩, hsz⟩ ↦ ⟨hc, hsz⟩⟩

private lemma nodup_enumPlanes (n : ℕ) : (enumPlanes n).Nodup :=
  nodup_enumChainsAux (fun _ hs r ↦ mem_enumRows_valid_iff hs r) (fun s _ ↦ nodup_enumRows s) le_rfl

private lemma mem_enumSolids_iff (n : ℕ) (s : List (List (List ℕ))) :
    s ∈ enumSolids n ↔ IsCanonSolid s ∧ solidSize s = n :=
  mem_enumChainsAux_iff (fun _ h ↦ h.2) planeLe_size
    (fun _ hs p ↦ mem_enumPlanes_valid_iff hs p) le_rfl

private lemma nodup_enumSolids (n : ℕ) : (enumSolids n).Nodup :=
  nodup_enumChainsAux (fun _ hs p ↦ mem_enumPlanes_valid_iff hs p)
    (fun s _ ↦ nodup_enumPlanes s) le_rfl

private def solidGet (s : List (List (List ℕ))) (i j k : ℕ) : ℕ :=
  nthDef 0 (nthDef [] (nthDef [] s k) i) j

private lemma solidGet_antitone {s : List (List (List ℕ))} (hc : IsCanonSolid s)
    {i₁ i₂ j₁ j₂ k₁ k₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (hk : k₁ ≤ k₂) :
    solidGet s i₂ j₂ k₂ ≤ solidGet s i₁ j₁ k₁ := by
  have hk_le := antitone_nthDef (d := []) planeLe_refl (fun _ ↦ rfl) planeLe_trans hc hk
  have hp₂ := isChain_nthDef_list (fun _ h ↦ h.1) hc k₂
  have hp₁ := isChain_nthDef_list (fun _ h ↦ h.1) hc k₁
  have hr_k := (listLe_iff_nthDef (d := []) (fun _ ↦ rfl) (fun _ ↦ rowLe_nil_false) hp₂).mp hk_le i₂
  have hr_i := antitone_nthDef (d := []) rowLe_refl (fun _ ↦ rfl) rowLe_trans hp₁ hi
  have h1 : solidGet s i₂ j₂ k₂ ≤ solidGet s i₁ j₂ k₁ := Nat.ble_eq.mp <|
    (listLe_iff_nthDef (d := 0) (fun _ ↦ Nat.ble_eq.mpr (Nat.zero_le _)) (fun _ ↦ ble_zero_false)
      (isChain_nthDef_list (fun _ h ↦ h.1) hp₂ i₂)).mp (rowLe_trans _ _ _ hr_k hr_i) j₂
  have h2 : solidGet s i₁ j₂ k₁ ≤ solidGet s i₁ j₁ k₁ := Nat.ble_eq.mp <|
    antitone_nthDef (fun _ ↦ Nat.ble_eq.mpr le_rfl) (fun _ ↦ Nat.ble_eq.mpr (Nat.zero_le _))
      ble_trans (isChain_nthDef_list (fun _ h ↦ h.1) hp₁ i₁) hj
  exact h1.trans h2

private lemma plane_len_le {s : List (List (List ℕ))} (hc : IsCanonSolid s) (k : ℕ) :
    (nthDef [] s k).length ≤ solidSize s := by
  by_cases hk : k < s.length
  · exact (length_le_listSize (fun _ h ↦ h.2)
      (valid_of_mem_isChain hc _ (nthDef_mem [] hk)).1).trans (listSize_mem_le (nthDef_mem [] hk))
  · rw [nthDef_eq_of_length_le [] (Nat.le_of_not_lt hk)]; exact Nat.zero_le _

private lemma row_len_le {s : List (List (List ℕ))} (hc : IsCanonSolid s) (k i : ℕ) :
    (nthDef [] (nthDef [] s k) i).length ≤ solidSize s := by
  by_cases hk : k < s.length
  · have hpmem := nthDef_mem [] hk
    by_cases hi : i < (nthDef [] s k).length
    · have hrmem := nthDef_mem [] hi
      exact (length_le_listSize (fun _ h ↦ h)
        (valid_of_mem_isChain (valid_of_mem_isChain hc _ hpmem).1 _ hrmem).1).trans
        ((listSize_mem_le hrmem).trans (listSize_mem_le hpmem))
    · rw [nthDef_eq_of_length_le [] (Nat.le_of_not_lt hi)]; exact Nat.zero_le _
  · rw [nthDef_eq_of_length_le [] (Nat.le_of_not_lt hk)]; exact Nat.zero_le _

private lemma solidGet_fits_box {s : List (List (List ℕ))} (hc : IsCanonSolid s) (i j k : ℕ) :
    (solidSize s ≤ i ∨ solidSize s ≤ j ∨ solidSize s ≤ k → solidGet s i j k = 0) ∧
      solidGet s i j k ≤ solidSize s := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases h with hi | hj | hk
    · simp [solidGet, nthDef_eq_of_length_le [] ((plane_len_le hc k).trans hi), nthDef]
    · exact nthDef_eq_of_length_le 0 ((row_len_le hc k i).trans hj)
    · have hlen : s.length ≤ solidSize s := length_le_listSize (fun _ h ↦ h.2) hc
      simp [solidGet, nthDef_eq_of_length_le [] (hlen.trans hk), nthDef]
  · by_cases hk : s.length ≤ k
    · simp [solidGet, nthDef_eq_of_length_le [] hk, nthDef]
    · by_cases hi : (nthDef [] s k).length ≤ i
      · simp [solidGet, nthDef_eq_of_length_le [] hi, nthDef]
      · by_cases hj : (nthDef [] (nthDef [] s k) i).length ≤ j
        · simp [solidGet, nthDef_eq_of_length_le 0 hj]
        · exact (listSize_mem_le (size := size0) (nthDef_mem 0 (Nat.lt_of_not_le hj))).trans
            ((listSize_mem_le (nthDef_mem [] (Nat.lt_of_not_le hi))).trans
              (listSize_mem_le (nthDef_mem [] (Nat.lt_of_not_le hk))))

private def toSolidPartition (s : List (List (List ℕ))) (hc : IsCanonSolid s) : SolidPartition where
  entry := solidGet s
  antitone _ _ _ _ _ _ hi hj hk := solidGet_antitone hc hi hj hk
  finite_support := by
    let N := solidSize s
    exact ((Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)).finite_toSet).subset
      fun ⟨i, j, k⟩ h ↦ by
        simp only [Set.mem_ofPred_eq, ne_eq] at h
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        by_contra hnot; exact h ((solidGet_fits_box hc i j k).1 (by omega))

private lemma volume_toSolidPartition {s : List (List (List ℕ))} (hc : IsCanonSolid s) :
    (toSolidPartition s hc).volume = solidSize s := by
  let N := solidSize s
  rw [volume_eq_sum_range_of_fitsInBox (a := N) (b := N) (c := N) (d := N)
    (fun i j k ↦ solidGet_fits_box hc i j k)]
  have hs_sum : solidSize s = ∑ k ∈ Finset.range N, planeSize (nthDef [] s k) :=
    listSize_eq_sum_range (size := planeSize) (d := []) rfl (length_le_listSize (fun _ h ↦ h.2) hc)
  have hp_sum (k : ℕ) : planeSize (nthDef [] s k) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, solidGet s i j k :=
    (listSize_eq_sum_range (size := rowSize) (d := []) rfl (plane_len_le hc k)).trans
      (Finset.sum_congr rfl fun i _ ↦
        listSize_eq_sum_range (size := size0) (d := 0) rfl (row_len_le hc k i))
  rw [hs_sum]; simp_rw [hp_sum]
  calc ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, solidGet s i j k
      = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, solidGet s i j k :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, solidGet s i j k :=
        Finset.sum_comm

private def ofSolidList (π : SolidPartition) (N : ℕ) : List (List (List ℕ)) :=
  mkList [] (fun k ↦ mkList [] (fun i ↦ mkList 0 (fun j ↦ π i j k) N) N) N

private lemma row_ofSolidList_spec {π : SolidPartition} {N : ℕ} (hfit : π.FitsInBox N N N N)
    (i k : ℕ) :
    (∀ j, nthDef 0 (mkList 0 (fun j ↦ π i j k) N) j = π i j k) ∧
      IsChain (0 < ·) Nat.ble none (mkList 0 (fun j ↦ π i j k) N) :=
  ⟨nthDef_mkList (fun hj h0 ↦ Nat.le_zero.mp ((π.antitone le_rfl hj le_rfl).trans h0.le))
      ((hfit i N k).1 (Or.inr (Or.inl le_rfl))),
    isChain_mkList (fun _ h ↦ Nat.pos_of_ne_zero h)
      (fun hj ↦ Nat.ble_eq.mpr (π.antitone le_rfl hj le_rfl)) (fun _ hu _ ↦ by cases hu)⟩

private lemma plane_ofSolidList_spec {π : SolidPartition} {N : ℕ} (hfit : π.FitsInBox N N N N)
    (k : ℕ) :
    (∀ i, nthDef [] (mkList [] (fun i ↦ mkList 0 (fun j ↦ π i j k) N) N) i =
        mkList 0 (fun j ↦ π i j k) N) ∧
      IsChain validRow rowLe none (mkList [] (fun i ↦ mkList 0 (fun j ↦ π i j k) N) N) := by
  have hspec (i : ℕ) := row_ofSolidList_spec hfit i k
  exact mkList_chain_spec (size := size0) (fun _ h ↦ h) (fun i ↦ (hspec i).2)
    (fun hi ↦ (listLe_iff_nthDef (d := 0) (fun _ ↦ Nat.ble_eq.mpr (Nat.zero_le _))
      (fun _ ↦ ble_zero_false) (hspec _).2).mpr fun j ↦ by
        rw [(hspec _).1 j, (hspec _).1 j]; exact Nat.ble_eq.mpr (π.antitone hi le_rfl le_rfl))
    (eq_of_nthDef_eq (d := 0) (fun _ h ↦ Nat.ne_of_gt h) (hspec N).2 trivial fun j ↦ by
      rw [(hspec N).1 j]; exact (hfit N j k).1 (Or.inl le_rfl))

private lemma ofSolidList_spec {π : SolidPartition} {N : ℕ} (hfit : π.FitsInBox N N N N) :
    (∀ i j k, solidGet (ofSolidList π N) i j k = π i j k) ∧ IsCanonSolid (ofSolidList π N) := by
  have hspec (k : ℕ) := plane_ofSolidList_spec hfit k
  have hmk := mkList_chain_spec (size := rowSize) (fun _ h ↦ h.2) (fun k ↦ (hspec k).2)
    (fun {k₁ k₂} hk ↦ (listLe_iff_nthDef (d := []) (fun _ ↦ rfl) (fun _ ↦ rowLe_nil_false)
      (hspec k₂).2).mpr fun i ↦ by
        rw [(hspec k₂).1 i, (hspec k₁).1 i]
        have hr₂ := row_ofSolidList_spec hfit i k₂; have hr₁ := row_ofSolidList_spec hfit i k₁
        exact (listLe_iff_nthDef (d := 0) (fun _ ↦ Nat.ble_eq.mpr (Nat.zero_le _))
          (fun _ ↦ ble_zero_false) hr₂.2).mpr fun j ↦ by
            rw [hr₂.1 j, hr₁.1 j]; exact Nat.ble_eq.mpr (π.antitone le_rfl le_rfl hk))
    (eq_of_nthDef_eq (d := []) (fun _ ↦ row_ne_nil) (hspec N).2 trivial fun i ↦ by
      rw [(hspec N).1 i]
      exact eq_of_nthDef_eq (d := 0) (fun _ h ↦ Nat.ne_of_gt h)
        (row_ofSolidList_spec hfit i N).2 trivial fun j ↦ by
          rw [(row_ofSolidList_spec hfit i N).1 j]; exact (hfit i j N).1 (Or.inr (Or.inr le_rfl)))
  exact ⟨fun i j k ↦ by
      rw [solidGet, ofSolidList, hmk.1 k, (hspec k).1 i, (row_ofSolidList_spec hfit i k).1 j],
    hmk.2⟩

private lemma eq_of_solidGet_eq {s₁ s₂ : List (List (List ℕ))} (h₁ : IsCanonSolid s₁)
    (h₂ : IsCanonSolid s₂) (heq : ∀ i j k, solidGet s₁ i j k = solidGet s₂ i j k) : s₁ = s₂ :=
  eq_of_nthDef_eq (d := []) (fun _ ↦ plane_ne_nil) h₁ h₂ fun k ↦
    eq_of_nthDef_eq (d := []) (fun _ ↦ row_ne_nil) (isChain_nthDef_list (fun _ h ↦ h.1) h₁ k)
      (isChain_nthDef_list (fun _ h ↦ h.1) h₂ k) fun i ↦
        eq_of_nthDef_eq (d := 0) (fun _ h ↦ Nat.ne_of_gt h)
          (isChain_nthDef_list (fun _ h ↦ h.1) (isChain_nthDef_list (fun _ h ↦ h.1) h₁ k) i)
          (isChain_nthDef_list (fun _ h ↦ h.1) (isChain_nthDef_list (fun _ h ↦ h.1) h₂ k) i)
          fun j ↦ heq i j k

private lemma count_eq_countSolids (n : ℕ) : count n = countSolids n := by
  let e₁ : {s : List (List (List ℕ)) // s ∈ enumSolids n} ≃
      {π : SolidPartition // π.volume = n} :=
    { toFun s :=
        let h := (mem_enumSolids_iff n s.1).mp s.2
        ⟨toSolidPartition s.1 h.1, (volume_toSolidPartition h.1).trans h.2⟩
      invFun π :=
        let hsp := ofSolidList_spec (fitsInBox_of_volume_le π.2.le)
        ⟨ofSolidList π.1 n, (mem_enumSolids_iff n _).mpr
          ⟨hsp.2, by rw [← volume_toSolidPartition hsp.2, show toSolidPartition _ hsp.2 = π.1 from
            ext_iff_apply.mpr hsp.1, π.2]⟩⟩
      left_inv s := Subtype.ext <| by
        have h := (mem_enumSolids_iff n s.1).mp s.2
        have hsp := ofSolidList_spec
          (fitsInBox_of_volume_le ((volume_toSolidPartition h.1).trans h.2).le)
        exact eq_of_solidGet_eq hsp.2 h.1 hsp.1
      right_inv π := Subtype.ext <| ext_iff_apply.mpr
        (ofSolidList_spec (fitsInBox_of_volume_le π.2.le)).1 }
  let e₂ : Fin (enumSolids n).length ≃ {s : List (List (List ℕ)) // s ∈ enumSolids n} :=
    Equiv.ofBijective (fun i ↦ ⟨(enumSolids n)[i.1], List.getElem_mem i.2⟩)
      ⟨fun _ _ hij ↦ (List.nodup_iff_injective_getElem.mp (nodup_enumSolids n))
          (congrArg Subtype.val hij),
       fun ⟨_, hs⟩ ↦ by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs; exact ⟨⟨i, hi⟩, rfl⟩⟩
  rw [count_def, ← Nat.card_congr (e₂.trans e₁), Nat.card_eq_fintype_card, Fintype.card_fin,
    enumSolids, length_enumChainsAux]; rfl

/-- There is $1$ solid partition of volume $0$. -/
@[simp] theorem count_zero : count 0 = 1 := by rw [count_eq_countSolids]; rfl

/-- There is $1$ solid partition of volume $1$. -/
@[simp] theorem count_one : count 1 = 1 := by rw [count_eq_countSolids]; rfl

/-- There are $4$ solid partitions of volume $2$. -/
@[simp] theorem count_two : count 2 = 4 := by rw [count_eq_countSolids]; rfl

/-- There are $10$ solid partitions of volume $3$. -/
@[simp] theorem count_three : count 3 = 10 := by rw [count_eq_countSolids]; rfl

/-- There are $26$ solid partitions of volume $4$. -/
@[simp] theorem count_four : count 4 = 26 := by rw [count_eq_countSolids]; rfl

/-- There are $59$ solid partitions of volume $5$. -/
@[simp] theorem count_five : count 5 = 59 := by rw [count_eq_countSolids]; rfl

/-- There are $140$ solid partitions of volume $6$. -/
@[simp] theorem count_six : count 6 = 140 := by rw [count_eq_countSolids]; rfl

/-- Exact solid partition counts for $0 \le n \le 6$: $1, 1, 4, 10, 26, 59, 140$. -/
theorem count_fin_seven (i : Fin 7) : count i.val = ![1, 1, 4, 10, 26, 59, 140] i := by
  fin_cases i <;> simp

/-- At volume $2$, solid partitions strictly outnumber plane partitions ($4 \neq 3$). -/
theorem count_two_ne_natCard_planePartition_two :
    count 2 ≠ Nat.card {π : PlanePartition // π.volume = 2} := by
  rw [count_two, PlanePartition.natCard_volume_two]; omega

/-- At volume $2$, there are strictly fewer plane partitions ($3$) than solid partitions ($4$). -/
theorem natCard_planePartition_two_lt_count_two :
    Nat.card {π : PlanePartition // π.volume = 2} < count 2 := by
  rw [count_two, PlanePartition.natCard_volume_two]; omega

end SolidPartition
