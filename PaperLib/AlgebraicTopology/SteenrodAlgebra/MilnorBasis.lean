module

public import PaperLib.AlgebraicTopology.CharacteristicClass.MilnorBasis

/-!
# Milnor Basis Block Calculus and Lookup Tables on $\mathcal{A}(2)$ and $\mathcal{B}(2)$

This module extends `PaperLib.AlgebraicTopology.CharacteristicClass.MilnorBasis` with
top-degree and zero-degree Milnor index characterizations, basis extensionality and homogeneous
degree-bound lemmas on `AlgebraicTopology.SteenrodA2` and `AlgebraicTopology.SteenrodB2`,
finite pair-lookup and Adem-range combinators for list-parity operators over $\mathbb{F}_2$,
lower-triangular $Q_2$-block endomorphisms (`AlgebraicTopology.blockLinearMapA2`), and the
direct $k < 8$ Milnor product transition table (`AlgebraicTopology.milnorSqTermsB2Direct`) and
its parity equivalence with `AlgebraicTopology.milnorSqB2`.

## Main declarations

- `AlgebraicTopology.MilnorBasisB2.deg_eq_zero_iff`,
  `AlgebraicTopology.MilnorBasisB2.deg_eq_sixteen_iff`,
  `AlgebraicTopology.MilnorBasisA2.deg_eq_zero_iff`,
  `AlgebraicTopology.MilnorBasisA2.deg_eq_twenty_three_iff`,
  `AlgebraicTopology.MilnorBasisA2.deg_toB2_add` (building on `MilnorBasisB2`, `MilnorBasisA2`,
  `SteenrodB2`, `SteenrodA2`, `basisVec`, `basisB2`, `basisA2`, `subspaceB2`, and `subspaceA2`
  re-exported from `CharacteristicClass.MilnorBasis`): unit and top-degree characterizations and
  truncation degree decomposition.
- `AlgebraicTopology.linearMap_ext_basisVec`, `AlgebraicTopology.subspaceA2_eq_bot_of_gt`,
  `AlgebraicTopology.basisA2_mem_subspaceA2`, `AlgebraicTopology.subspaceB2_eq_bot_of_gt`,
  `AlgebraicTopology.basisB2_mem_subspaceB2`, `AlgebraicTopology.embedB2_basisB2`: basis
  extensionality and homogeneous subspace membership and vanishing bounds.
- `AlgebraicTopology.vecOfList_apply_eq_zero_of_not_mem`,
  `AlgebraicTopology.linearMapOfList_zero`, `AlgebraicTopology.linearMapOfList_smul_nat`,
  `AlgebraicTopology.linearMapOfList_eq_iff`, `AlgebraicTopology.lookupPairsB2`,
  `AlgebraicTopology.allMilnorBasisB2`, `AlgebraicTopology.ademPairs`,
  `AlgebraicTopology.listOddCount`, `AlgebraicTopology.vecOfList_apply_eq_cond_listOddCount`,
  `AlgebraicTopology.vecOfList_eq_of_oddCount_all`: list-parity extensionality, Boolean parity
  fold, and finite table-lookup combinators on $\mathcal{B}(2)$.
- `AlgebraicTopology.coeffQ2_basisA2_zero`, `AlgebraicTopology.coeffQ2_basisA2_one`,
  `AlgebraicTopology.projB2_vecOfList`, `AlgebraicTopology.coeffQ2_vecOfList`,
  `AlgebraicTopology.iotaQ2_vecOfList`, `AlgebraicTopology.blockLinearMapA2`,
  `AlgebraicTopology.blockLinearMapA2_comp`, `AlgebraicTopology.blockLinearMapA2_add`,
  `AlgebraicTopology.blockLinearMapA2_smul`, `AlgebraicTopology.blockLinearMapA2_nsmul`,
  `AlgebraicTopology.blockLinearMapA2_sum`: list-parity $Q_2$-projections and lower-triangular
  block endomorphism calculus on
  $\mathcal{A}(2) \cong \mathcal{B}(2) \oplus \Sigma^7 \mathcal{B}(2)$.
- `AlgebraicTopology.milnorSqTermsB2Direct`,
  `AlgebraicTopology.deg_of_mem_milnorSqTermsB2Direct`,
  `AlgebraicTopology.vecOfList_milnorSqTermsB2_eq_direct`,
  `AlgebraicTopology.linearMapOfList_milnorSqTermsB2_eq_direct`: degree-shift law for the direct
  $k < 8$ Milnor product transition list and parity agreement with `milnorSqTermsB2` on
  $\mathcal{B}(2)$.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### 1. Milnor basis degree characterizations and homogeneous subspaces -/

section MilnorBasisSpaces

/-- A Milnor basis index $r \in I_{\mathcal{B}(2)}$ has degree $0$ if and only if
$r = (0, 0)$. -/
@[simp]
theorem MilnorBasisB2.deg_eq_zero_iff {r : MilnorBasisB2} :
    r.deg = 0 ↔ r = MilnorBasisB2.unit := by
  rcases r with ⟨r₁, r₂⟩
  simp only [MilnorBasisB2.deg_mk, MilnorBasisB2.unit_def, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
  omega

/-- A Milnor basis index $r \in I_{\mathcal{B}(2)}$ has top degree $16$ if and only if
$r = (7, 3)$. -/
@[simp]
theorem MilnorBasisB2.deg_eq_sixteen_iff {r : MilnorBasisB2} :
    r.deg = 16 ↔ r = MilnorBasisB2.top := by
  rcases r with ⟨r₁, r₂⟩
  have h1 : r₁.val < 8 := r₁.isLt
  have h2 : r₂.val < 4 := r₂.isLt
  have htop : MilnorBasisB2.top = ((⟨7, by decide⟩ : Fin 8), (⟨3, by decide⟩ : Fin 4)) := rfl
  simp only [MilnorBasisB2.deg_mk, htop, Prod.mk.injEq, Fin.ext_iff]
  omega

/-- A Milnor basis index $r \in I_{\mathcal{A}(2)}$ has degree $0$ if and only if
$r = (0, 0, 0)$. -/
@[simp]
theorem MilnorBasisA2.deg_eq_zero_iff {r : MilnorBasisA2} :
    r.deg = 0 ↔ r = MilnorBasisA2.unit := by
  rcases r with ⟨r₁, r₂, r₃⟩
  simp only [MilnorBasisA2.deg_mk, MilnorBasisA2.unit_def, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
  omega

/-- A Milnor basis index $r \in I_{\mathcal{A}(2)}$ has top degree $23$ if and only if
$r = (7, 3, 1)$. -/
@[simp]
theorem MilnorBasisA2.deg_eq_twenty_three_iff {r : MilnorBasisA2} :
    r.deg = 23 ↔ r = MilnorBasisA2.top := by
  rcases r with ⟨r₁, r₂, r₃⟩
  have h1 : r₁.val < 8 := r₁.isLt
  have h2 : r₂.val < 4 := r₂.isLt
  have h3 : r₃.val < 2 := r₃.isLt
  have htop : MilnorBasisA2.top =
      ((⟨7, by decide⟩ : Fin 8), (⟨3, by decide⟩ : Fin 4), (⟨1, by decide⟩ : Fin 2)) := rfl
  simp only [MilnorBasisA2.deg_mk, htop, Prod.mk.injEq, Fin.ext_iff]
  omega

/-- Truncation degree decomposition $\deg(r_1, r_2) + 7 r_3 = \deg(r_1, r_2, r_3)$ on
`AlgebraicTopology.MilnorBasisA2`. -/
@[simp]
theorem MilnorBasisA2.deg_toB2_add (r : MilnorBasisA2) :
    r.toB2.deg + 7 * r.2.2.val = r.deg := by
  rcases r with ⟨r₁, r₂, r₃⟩
  rfl

/-- Non-degeneracy witness: the $\mathbb{F}_2$-coordinate space `SteenrodA2` is nontrivial. -/
theorem nontrivial_steenrodA2 : Nontrivial SteenrodA2 := inferInstance

/-- Non-degeneracy witness: the $\mathbb{F}_2$-coordinate space `SteenrodB2` is nontrivial. -/
theorem nontrivial_steenrodB2 : Nontrivial SteenrodB2 := inferInstance

/-- Diagonal evaluation of `AlgebraicTopology.basisVec` equals $1$. -/
theorem basisVec_self {I : Type} [DecidableEq I] (i : I) :
    basisVec i i = 1 := by simp

/-- Evaluation of `AlgebraicTopology.basisVec` off the diagonal vanishes. -/
theorem basisVec_of_ne {I : Type} [DecidableEq I] {i j : I} (h : j ≠ i) :
    basisVec i j = 0 := by simp [h]

/-- Two $\mathbb{F}_2$-linear maps out of a finite coordinate space $I \to \mathbb{F}_2$ are
equal whenever they agree on all Kronecker basis vectors `AlgebraicTopology.basisVec`. -/
theorem linearMap_ext_basisVec {I : Type} [Fintype I] [DecidableEq I]
    {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {f g : (I → ZMod 2) →ₗ[ZMod 2] M}
    (h : ∀ r ∈ (Finset.univ : Finset I), f (basisVec r) = g (basisVec r)) :
    f = g := by
  refine LinearMap.ext fun x ↦ ?_
  rw [← sum_smul_basisVec x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [map_smul, map_smul, h r hr]

/-- Above top degree $23$, the homogeneous subspace `AlgebraicTopology.subspaceA2` vanishes. -/
theorem subspaceA2_eq_bot_of_gt {d : ℕ} (hd : 23 < d) : subspaceA2 d = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  ext r
  have hr := MilnorBasisA2.deg_le_twenty_three r
  exact (mem_subspaceA2_iff d x).mp hx r (by omega)

/-- Each Milnor basis vector $e^{\mathcal{A}(2)}_r$ belongs to the homogeneous subspace of degree
$\deg r$. -/
theorem basisA2_mem_subspaceA2 (r : MilnorBasisA2) :
    basisA2 r ∈ subspaceA2 r.deg := by
  rw [mem_subspaceA2_iff]
  intro s hs
  have hne : s ≠ r := fun h ↦ hs (congrArg MilnorBasisA2.deg h)
  simp [hne]

/-- Above top degree $16$, the homogeneous subspace `AlgebraicTopology.subspaceB2` vanishes. -/
theorem subspaceB2_eq_bot_of_gt {d : ℕ} (hd : 16 < d) : subspaceB2 d = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  ext r
  have hr := MilnorBasisB2.deg_le_sixteen r
  exact (mem_subspaceB2_iff d x).mp hx r (by omega)

/-- Each Milnor basis vector $e^{\mathcal{B}(2)}_r$ belongs to the homogeneous subspace of degree
$\deg r$. -/
theorem basisB2_mem_subspaceB2 (r : MilnorBasisB2) :
    basisB2 r ∈ subspaceB2 r.deg := by
  rw [mem_subspaceB2_iff]
  intro s hs
  have hne : s ≠ r := fun h ↦ hs (congrArg MilnorBasisB2.deg h)
  simp [hne]

end MilnorBasisSpaces

/-! ### 2. List-parity transition combinators and lookup tables -/

section ListParityOperators

/-- If $s$ does not occur in $L$, then `AlgebraicTopology.vecOfList` at $L$ has coordinate $0$ at
$s$. -/
theorem vecOfList_apply_eq_zero_of_not_mem {I : Type} [DecidableEq I]
    {L : List I} {s : I} (hs : s ∉ L) : vecOfList L s = 0 := by
  simp [List.count_eq_zero_of_not_mem hs]

/-- The empty transition list induces the zero $\mathbb{F}_2$-linear endomorphism. -/
@[simp]
theorem linearMapOfList_zero {I : Type} [Fintype I] [DecidableEq I] :
    linearMapOfList (fun _ : I ↦ ([] : List I)) = 0 := by
  refine linearMap_ext_basisVec fun r _ ↦ ?_
  simp

/-- Natural-number scalar multiplication `c • linearMapOfList f` gates each transition list on the
parity condition `c % 2 = 1`. -/
theorem linearMapOfList_smul_nat {I : Type} [Fintype I] [DecidableEq I]
    (c : ℕ) (f : I → List I) :
    c • linearMapOfList f = linearMapOfList (fun r ↦ if c % 2 = 1 then f r else []) := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2) c (linearMapOfList f), linearMapOfList_smul]
  congr 1
  funext r
  have hiff : ((c : ZMod 2) = 1) ↔ c % 2 = 1 := by
    rw [← (ZMod.val_injective 2).eq_iff, ZMod.val_natCast, ZMod.val_one]
  simp [hiff]

/-- Two list-induced $\mathbb{F}_2$-linear endomorphisms are equal if and only if their transition
vectors agree at every target index occurring in `f r ++ g r`. -/
theorem linearMapOfList_eq_iff {I : Type} [Fintype I] [DecidableEq I]
    (f g : I → List I) :
    linearMapOfList f = linearMapOfList g ↔
      ∀ (r : I) (s : I), s ∈ f r ++ g r → vecOfList (f r) s = vecOfList (g r) s := by
  refine ⟨fun h r s _ ↦ ?_, fun h ↦ linearMap_ext_basisVec fun r _ ↦ ?_⟩
  · have hr := LinearMap.congr_fun h (basisVec r)
    rw [linearMapOfList_basisVec, linearMapOfList_basisVec] at hr
    exact congrFun hr s
  · rw [linearMapOfList_basisVec, linearMapOfList_basisVec]
    ext s
    by_cases hs : s ∈ f r ++ g r
    · exact h r s hs
    · rw [List.mem_append, not_or] at hs
      rw [vecOfList_apply_eq_zero_of_not_mem hs.1, vecOfList_apply_eq_zero_of_not_mem hs.2]

/-- Lookup all target Milnor basis indices paired with $r$ in an explicit transition list on
$\mathcal{B}(2)$. -/
def lookupPairsB2 (pairs : List (MilnorBasisB2 × MilnorBasisB2)) (r : MilnorBasisB2) :
    List MilnorBasisB2 :=
  (pairs.filter fun p ↦ p.1 == r).map Prod.snd

/-- Unfolding formula for `AlgebraicTopology.lookupPairsB2`. -/
theorem lookupPairsB2_def (pairs : List (MilnorBasisB2 × MilnorBasisB2)) (r : MilnorBasisB2) :
    lookupPairsB2 pairs r = (pairs.filter fun p ↦ p.1 == r).map Prod.snd := rfl

/-- Lookup in an empty transition table returns the empty list `[]`. -/
@[simp, grind =]
theorem lookupPairsB2_nil (r : MilnorBasisB2) : lookupPairsB2 [] r = [] := rfl

/-- Explicit enumeration of all $32$ Milnor basis indices in $I_{\mathcal{B}(2)}$. -/
def allMilnorBasisB2 : List MilnorBasisB2 :=
  (List.finRange 8).flatMap fun r₁ ↦ (List.finRange 4).map fun r₂ ↦ (r₁, r₂)

/-- Unfolding formula for `AlgebraicTopology.allMilnorBasisB2`. -/
theorem allMilnorBasisB2_def :
    allMilnorBasisB2 =
      (List.finRange 8).flatMap fun r₁ ↦ (List.finRange 4).map fun r₂ ↦ (r₁, r₂) := rfl

/-- Every Milnor basis index of $\mathcal{B}(2)$ occurs in `AlgebraicTopology.allMilnorBasisB2`. -/
@[simp]
theorem mem_allMilnorBasisB2 (r : MilnorBasisB2) : r ∈ allMilnorBasisB2 := by
  revert r
  decide

/-- Filtered list of inadmissible Adem degree pairs $(a, b)$ satisfying
$a_{\mathrm{lo}} \le a < a_{\mathrm{hi}}$, $b_{\mathrm{lo}} \le b < b_{\mathrm{hi}}$,
$0 < a < 2b$, and $a + b \le m$. -/
def ademPairs (aLo aHi bLo bHi m : ℕ) : List (ℕ × ℕ) :=
  ((List.range aHi).filter fun a ↦ decide (aLo ≤ a)).flatMap fun a ↦
    ((List.range bHi).filter fun b ↦
      decide (bLo ≤ b ∧ 0 < a ∧ a < 2 * b ∧ a + b ≤ m)).map fun b ↦ (a, b)

/-- Unfolding formula for `AlgebraicTopology.ademPairs`. -/
theorem ademPairs_def (aLo aHi bLo bHi m : ℕ) :
    ademPairs aLo aHi bLo bHi m =
      ((List.range aHi).filter fun a ↦ decide (aLo ≤ a)).flatMap fun a ↦
        ((List.range bHi).filter fun b ↦
          decide (bLo ≤ b ∧ 0 < a ∧ a < 2 * b ∧ a + b ≤ m)).map fun b ↦ (a, b) := rfl

/-- Arithmetic membership criterion for `AlgebraicTopology.ademPairs`. -/
theorem mem_ademPairs {aLo aHi bLo bHi m a b : ℕ}
    (haLo : aLo ≤ a) (haHi : a < aHi) (hbLo : bLo ≤ b) (hbHi : b < bHi)
    (ha0 : 0 < a) (hab : a < 2 * b) (hsum : a + b ≤ m) :
    (a, b) ∈ ademPairs aLo aHi bLo bHi m := by
  simp only [ademPairs, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨a, ⟨haHi, haLo⟩, b, ⟨hbHi, hbLo, ha0, hab, hsum⟩, rfl, rfl⟩

/-- Boolean parity of the multiplicity of $s$ in a list $L$, computed by toggling a Boolean
accumulator over `List.foldr`. -/
def listOddCount {I : Type*} [DecidableEq I] (L : List I) (s : I) : Bool :=
  L.foldr (fun r b ↦ if s = r then !b else b) false

/-- Unfolding formula for `AlgebraicTopology.listOddCount`. -/
theorem listOddCount_def {I : Type*} [DecidableEq I] (L : List I) (s : I) :
    listOddCount L s = L.foldr (fun r b ↦ if s = r then !b else b) false := rfl

/-- Multiplicity parity of any element in the empty list `[]` is `false`. -/
@[simp, grind =]
theorem listOddCount_nil {I : Type*} [DecidableEq I] (s : I) :
    listOddCount ([] : List I) s = false := rfl

/-- Cons recursion for `AlgebraicTopology.listOddCount`. -/
@[simp, grind =]
theorem listOddCount_cons {I : Type*} [DecidableEq I] (r : I) (L : List I) (s : I) :
    listOddCount (r :: L) s = if s = r then !listOddCount L s else listOddCount L s := rfl

/-- Coordinate evaluation of `AlgebraicTopology.vecOfList` agrees with the Boolean parity fold
`AlgebraicTopology.listOddCount`. -/
theorem vecOfList_apply_eq_cond_listOddCount {I : Type} [DecidableEq I]
    (L : List I) (s : I) :
    vecOfList L s = cond (listOddCount L s) 1 0 := by
  induction L with
  | nil => simp
  | cons r L ih =>
    rw [vecOfList_cons, Pi.add_apply, ih, basisVec_apply, listOddCount_cons]
    by_cases hsr : s = r
    · subst hsr
      simp only [↓reduceIte]
      cases listOddCount L s <;> rfl
    · simp only [hsr, ↓reduceIte, zero_add]

/-- Pointwise equality of `AlgebraicTopology.vecOfList` transitions on $\mathcal{B}(2)$ from a
closed Boolean `List.all` parity check via `AlgebraicTopology.listOddCount` over a pair list and
`AlgebraicTopology.allMilnorBasisB2`. -/
theorem vecOfList_eq_of_oddCount_all (pairs : List (ℕ × ℕ))
    (L₁ L₂ : ℕ → ℕ → MilnorBasisB2 → List MilnorBasisB2) {a b : ℕ}
    (hp : (a, b) ∈ pairs) (r s : MilnorBasisB2) (hs : s ∈ L₁ a b r ++ L₂ a b r)
    (hall : (pairs.all fun p ↦
      allMilnorBasisB2.all fun r ↦
        (L₁ p.1 p.2 r ++ L₂ p.1 p.2 r).all fun s ↦
          listOddCount (L₁ p.1 p.2 r) s == listOddCount (L₂ p.1 p.2 r) s) = true) :
    vecOfList (L₁ a b r) s = vecOfList (L₂ a b r) s := by
  have hp' := List.all_eq_true.mp hall (a, b) hp
  have hr := List.all_eq_true.mp hp' r (mem_allMilnorBasisB2 r)
  have hb : listOddCount (L₁ a b r) s = listOddCount (L₂ a b r) s :=
    beq_iff_eq.mp (List.all_eq_true.mp hr s hs)
  rw [vecOfList_apply_eq_cond_listOddCount, vecOfList_apply_eq_cond_listOddCount, hb]

end ListParityOperators

/-! ### 3. $Q_2$-splitting projections on lists and lower-triangular block operators -/

section Q2SplittingAndBlocks

/-- Action of `AlgebraicTopology.embedB2` on a Milnor basis vector $(s_1, s_2)$ yields
$(s_1, s_2, 0)$. -/
@[simp, grind =]
theorem embedB2_basisB2 (s₁ : Fin 8) (s₂ : Fin 4) :
    embedB2 (basisB2 (s₁, s₂)) = basisA2 (s₁, s₂, 0) := by
  ext ⟨r₁, r₂, r₃⟩
  rcases eq_or_ne r₃ 0 with rfl | hr₃
  · simp [Prod.ext_iff]
  · rw [Fin.eq_one_of_ne_zero r₃ hr₃]
    simp [Prod.ext_iff]

/-- Action of `AlgebraicTopology.coeffQ2` on a Milnor basis vector $(r_1, r_2, 0)$ vanishes. -/
@[simp, grind =]
theorem coeffQ2_basisA2_zero (r₁ : Fin 8) (r₂ : Fin 4) :
    coeffQ2 (basisA2 (r₁, r₂, 0)) = 0 := by
  rw [← embedB2_basisB2, coeffQ2_embedB2]

/-- Action of `AlgebraicTopology.coeffQ2` on a Milnor basis vector $(r_1, r_2, 1)$ yields
$(r_1, r_2)$. -/
@[simp, grind =]
theorem coeffQ2_basisA2_one (r₁ : Fin 8) (r₂ : Fin 4) :
    coeffQ2 (basisA2 (r₁, r₂, 1)) = basisB2 (r₁, r₂) := by
  have hi : iotaQ2 (basisB2 (r₁, r₂)) = basisA2 (r₁, r₂, 1) := iotaQ2_basisB2 (r₁, r₂)
  rw [← hi, coeffQ2_iotaQ2]

/-- Action of `AlgebraicTopology.projB2` on a list-parity vector filters for entries with
$t_3 = 0$. -/
theorem projB2_vecOfList (L : List MilnorBasisA2) :
    projB2 (vecOfList L) =
      vecOfList (L.flatMap fun t ↦ if t.2.2 = 0 then [t.toB2] else []) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rcases t with ⟨t₁, t₂, t₃⟩
    rcases eq_or_ne t₃ 0 with rfl | ht₃
    · simp only [List.flatMap_cons, ↓reduceIte, MilnorBasisA2.toB2_mk, List.singleton_append,
        vecOfList_cons, map_add, ih, projB2_basisA2_zero]
    · obtain rfl := Fin.eq_one_of_ne_zero t₃ ht₃
      simp only [List.flatMap_cons, ht₃, ↓reduceIte, List.nil_append, vecOfList_cons, map_add, ih,
        projB2_basisA2_one, zero_add]

/-- Action of `AlgebraicTopology.coeffQ2` on a list-parity vector filters for entries with
$t_3 = 1$. -/
theorem coeffQ2_vecOfList (L : List MilnorBasisA2) :
    coeffQ2 (vecOfList L) =
      vecOfList (L.flatMap fun t ↦ if t.2.2 = 1 then [t.toB2] else []) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rcases t with ⟨t₁, t₂, t₃⟩
    rcases eq_or_ne t₃ 0 with rfl | ht₃
    · simp only [List.flatMap_cons, zero_ne_one, ↓reduceIte, List.nil_append, vecOfList_cons,
        map_add, ih, coeffQ2_basisA2_zero, zero_add]
    · obtain rfl := Fin.eq_one_of_ne_zero t₃ ht₃
      simp only [List.flatMap_cons, ↓reduceIte, MilnorBasisA2.toB2_mk, List.singleton_append,
        vecOfList_cons, map_add, ih, coeffQ2_basisA2_one]

/-- Action of `AlgebraicTopology.iotaQ2` on a list-parity vector on $\mathcal{B}(2)$ lifts each
entry $(s_1, s_2)$ to $(s_1, s_2, 1)$. -/
theorem iotaQ2_vecOfList (L : List MilnorBasisB2) :
    iotaQ2 (vecOfList L) = vecOfList (L.map fun s ↦ (s.1, s.2, 1)) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rcases s with ⟨s₁, s₂⟩
    rw [List.map_cons, vecOfList_cons, vecOfList_cons, map_add, ih, iotaQ2_basisB2]

/-- Lower-triangular block $\mathbb{F}_2$-linear endomorphism of
$\mathcal{A}(2) \cong \mathcal{B}(2) \oplus \Sigma^7 \mathcal{B}(2)$ with diagonal block $f$ and
lower-left block $g$. -/
def blockLinearMapA2 (f g : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    SteenrodA2 →ₗ[ZMod 2] SteenrodA2 :=
  embedB2 ∘ₗ f ∘ₗ projB2 + iotaQ2 ∘ₗ (f ∘ₗ coeffQ2 + g ∘ₗ projB2)

/-- Unfolding formula for `AlgebraicTopology.blockLinearMapA2`. -/
theorem blockLinearMapA2_def (f g : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    blockLinearMapA2 f g =
      embedB2 ∘ₗ f ∘ₗ projB2 + iotaQ2 ∘ₗ (f ∘ₗ coeffQ2 + g ∘ₗ projB2) := rfl

/-- Evaluation of `AlgebraicTopology.blockLinearMapA2` via `splitA2Equiv.symm`. -/
theorem blockLinearMapA2_apply_eq_splitA2Equiv_symm
    (f g : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) (x : SteenrodA2) :
    blockLinearMapA2 f g x =
      splitA2Equiv.symm (f (projB2 x), f (coeffQ2 x) + g (projB2 x)) := rfl

/-- Post-composition of `AlgebraicTopology.blockLinearMapA2` with `projB2` recovers
$f \circ \pi$. -/
@[simp, grind =]
theorem projB2_comp_blockLinearMapA2 (f g : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    projB2 ∘ₗ blockLinearMapA2 f g = f ∘ₗ projB2 := by
  ext x
  simp [blockLinearMapA2_apply_eq_splitA2Equiv_symm]

/-- Post-composition of `AlgebraicTopology.blockLinearMapA2` with `coeffQ2` gives
$f \circ \kappa_{Q_2} + g \circ \pi$. -/
@[simp, grind =]
theorem coeffQ2_comp_blockLinearMapA2 (f g : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    coeffQ2 ∘ₗ blockLinearMapA2 f g = f ∘ₗ coeffQ2 + g ∘ₗ projB2 := by
  ext x
  simp [blockLinearMapA2_apply_eq_splitA2Equiv_symm]

/-- Congruence of `AlgebraicTopology.blockLinearMapA2` in its diagonal and lower-left blocks. -/
theorem blockLinearMapA2_ext {f₁ g₁ f₂ g₂ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2}
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    blockLinearMapA2 f₁ g₁ = blockLinearMapA2 f₂ g₂ := by
  subst hf hg
  rfl

/-- Lower-triangular block multiplication rule for `AlgebraicTopology.blockLinearMapA2`. -/
@[simp, grind =]
theorem blockLinearMapA2_comp (f₁ g₁ f₂ g₂ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    blockLinearMapA2 f₁ g₁ ∘ₗ blockLinearMapA2 f₂ g₂ =
      blockLinearMapA2 (f₁ ∘ₗ f₂) (g₁ ∘ₗ f₂ + f₁ ∘ₗ g₂) := by
  refine LinearMap.ext fun x ↦ splitA2Equiv.injective ?_
  ext <;> simp [splitA2Equiv_apply, blockLinearMapA2]
  abel

/-- Blockwise additivity of `AlgebraicTopology.blockLinearMapA2` over $\mathbb{F}_2$. -/
@[simp, grind =]
theorem blockLinearMapA2_add (f₁ g₁ f₂ g₂ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    blockLinearMapA2 f₁ g₁ + blockLinearMapA2 f₂ g₂ =
      blockLinearMapA2 (f₁ + f₂) (g₁ + g₂) := by
  refine LinearMap.ext fun x ↦ splitA2Equiv.injective ?_
  ext <;> simp [splitA2Equiv_apply, blockLinearMapA2]
  abel

/-- Blockwise $\mathbb{F}_2$-scalar multiplication rule for `AlgebraicTopology.blockLinearMapA2`. -/
@[simp, grind =]
theorem blockLinearMapA2_smul (c : ZMod 2) (f g : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    c • blockLinearMapA2 f g = blockLinearMapA2 (c • f) (c • g) := by
  refine LinearMap.ext fun x ↦ splitA2Equiv.injective ?_
  ext <;> simp [splitA2Equiv_apply, blockLinearMapA2, smul_add]

/-- Blockwise natural-number scalar multiplication rule for
`AlgebraicTopology.blockLinearMapA2`. -/
@[grind =]
theorem blockLinearMapA2_nsmul (n : ℕ) (f g : SteenrodB2 →ₗ[ZMod 2] SteenrodB2) :
    n • blockLinearMapA2 f g = blockLinearMapA2 (n • f) (n • g) := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), blockLinearMapA2_smul,
    Nat.cast_smul_eq_nsmul (ZMod 2), Nat.cast_smul_eq_nsmul (ZMod 2)]

/-- Finite sums commute with `AlgebraicTopology.blockLinearMapA2` in both block arguments. -/
theorem blockLinearMapA2_sum (m : ℕ) (F G : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2)) :
    (∑ j ∈ Finset.range m, blockLinearMapA2 (F j) (G j)) =
      blockLinearMapA2 (∑ j ∈ Finset.range m, F j) (∑ j ∈ Finset.range m, G j) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact LinearMap.ext fun x ↦ by simp [blockLinearMapA2]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      blockLinearMapA2_add]

end Q2SplittingAndBlocks

/-! ### 4. Direct $k < 8$ Milnor enumeration and degree-shift laws -/

section DirectMilnorEnumeration

/-- Direct $x_2 = 0$ enumeration of the Milnor product transition list on $\mathcal{B}(2)$ for
$k < 8$ over pairs $(x_0, x_1)$ with $x_0 + 2 x_1 = k$ (and `[]` for $8 \le k$). -/
def milnorSqTermsB2Direct (k : ℕ) (r : MilnorBasisB2) : List MilnorBasisB2 :=
  if k < 8 then
    (List.range (k + 1)).flatMap fun x₀ ↦
      (List.range (r.1.val + 1)).flatMap fun x₁ ↦
        let t₁ := r.1.val - x₁ + x₀
        let t₂ := r.2.val + x₁
        if h : x₀ + 2 * x₁ = k ∧ t₁ < 8 ∧ t₂ < 4 ∧
            (t₁.choose x₀ * t₂.choose x₁) % 2 = 1 then
          [(⟨t₁, h.2.1⟩, ⟨t₂, h.2.2.1⟩)]
        else []
  else []

/-- Unfolding formula for `AlgebraicTopology.milnorSqTermsB2Direct`. -/
theorem milnorSqTermsB2Direct_def (k : ℕ) (r : MilnorBasisB2) :
    milnorSqTermsB2Direct k r =
      if k < 8 then
        (List.range (k + 1)).flatMap fun x₀ ↦
          (List.range (r.1.val + 1)).flatMap fun x₁ ↦
            let t₁ := r.1.val - x₁ + x₀
            let t₂ := r.2.val + x₁
            if h : x₀ + 2 * x₁ = k ∧ t₁ < 8 ∧ t₂ < 4 ∧
                (t₁.choose x₀ * t₂.choose x₁) % 2 = 1 then
              [(⟨t₁, h.2.1⟩, ⟨t₂, h.2.2.1⟩)]
            else []
      else [] := rfl

/-- Every target $s$ occurring in `milnorSqTermsB2Direct k r` has topological degree
$\deg r + k$. -/
theorem deg_of_mem_milnorSqTermsB2Direct {k : ℕ} {r s : MilnorBasisB2}
    (hs : s ∈ milnorSqTermsB2Direct k r) : s.deg = r.deg + k := by
  rcases r with ⟨r₁, r₂⟩
  rw [milnorSqTermsB2Direct_def] at hs
  split_ifs at hs with hk
  · simp only [List.mem_flatMap, List.mem_range] at hs
    rcases hs with ⟨x₀, _, x₁, _, hs⟩
    split_ifs at hs with h
    · simp only [List.mem_singleton] at hs
      subst hs
      simp only [MilnorBasisB2.deg_mk]
      omega
    · nomatch hs
  · nomatch hs

private lemma count_mod_two_milnorSqTermsB2_lo {k : ℕ} (hk : k < 4)
    (r s : MilnorBasisB2) (hs : s ∈ milnorSqTermsB2 k r ++ milnorSqTermsB2Direct k r) :
    (milnorSqTermsB2 k r).count s % 2 = (milnorSqTermsB2Direct k r).count s % 2 := by
  have hall : ((List.range 4).all fun k ↦
      allMilnorBasisB2.all fun r ↦
        (milnorSqTermsB2 k r ++ milnorSqTermsB2Direct k r).all fun s ↦
          decide ((milnorSqTermsB2 k r).count s % 2 =
            (milnorSqTermsB2Direct k r).count s % 2)) = true := by
    decide
  have hk' := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
  have hr := List.all_eq_true.mp hk' r (mem_allMilnorBasisB2 r)
  exact of_decide_eq_true (List.all_eq_true.mp hr s hs)

private lemma count_mod_two_milnorSqTermsB2_hi {k : ℕ} (hk4 : 4 ≤ k) (hk8 : k < 8)
    (r s : MilnorBasisB2) (hs : s ∈ milnorSqTermsB2 k r ++ milnorSqTermsB2Direct k r) :
    (milnorSqTermsB2 k r).count s % 2 = (milnorSqTermsB2Direct k r).count s % 2 := by
  have hall : (((List.range 8).filter fun k ↦ decide (4 ≤ k)).all fun k ↦
      allMilnorBasisB2.all fun r ↦
        (milnorSqTermsB2 k r ++ milnorSqTermsB2Direct k r).all fun s ↦
          decide ((milnorSqTermsB2 k r).count s % 2 =
            (milnorSqTermsB2Direct k r).count s % 2)) = true := by
    decide
  have hkmem : k ∈ (List.range 8).filter fun k ↦ decide (4 ≤ k) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hk8, decide_eq_true hk4⟩
  have hk' := List.all_eq_true.mp hall k hkmem
  have hr := List.all_eq_true.mp hk' r (mem_allMilnorBasisB2 r)
  exact of_decide_eq_true (List.all_eq_true.mp hr s hs)

/-- For $0 \le k < 8$, the list-parity vector of `AlgebraicTopology.milnorSqTermsB2` coincides with
that of the direct $(x_0, x_1)$ enumeration `AlgebraicTopology.milnorSqTermsB2Direct`. -/
theorem vecOfList_milnorSqTermsB2_eq_direct {k : ℕ} (hk : k < 8) (r : MilnorBasisB2) :
    vecOfList (milnorSqTermsB2 k r) = vecOfList (milnorSqTermsB2Direct k r) := by
  ext s
  by_cases hs : s ∈ milnorSqTermsB2 k r ++ milnorSqTermsB2Direct k r
  · have hmod : (milnorSqTermsB2 k r).count s % 2 =
        (milnorSqTermsB2Direct k r).count s % 2 := by
      by_cases hk4 : k < 4
      · exact count_mod_two_milnorSqTermsB2_lo hk4 r s hs
      · exact count_mod_two_milnorSqTermsB2_hi (Nat.le_of_not_lt hk4) hk r s hs
    rw [vecOfList_apply, vecOfList_apply, ← (ZMod.val_injective 2).eq_iff,
      ZMod.val_natCast, ZMod.val_natCast]
    exact hmod
  · rw [List.mem_append, not_or] at hs
    rw [vecOfList_apply_eq_zero_of_not_mem hs.1, vecOfList_apply_eq_zero_of_not_mem hs.2]

/-- For $0 \le k < 8$, the $\mathbb{F}_2$-linear operator induced by `milnorSqTermsB2 k` coincides
with `linearMapOfList (milnorSqTermsB2Direct k)`. -/
theorem linearMapOfList_milnorSqTermsB2_eq_direct {k : ℕ} (hk : k < 8) :
    linearMapOfList (milnorSqTermsB2 k) = linearMapOfList (milnorSqTermsB2Direct k) :=
  linearMap_ext_basisVec fun r _ ↦ by
    rw [linearMapOfList_basisVec, linearMapOfList_basisVec,
      vecOfList_milnorSqTermsB2_eq_direct hk r]

end DirectMilnorEnumeration

end AlgebraicTopology
