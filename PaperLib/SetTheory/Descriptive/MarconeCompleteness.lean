module

public import PaperLib.SetTheory.Descriptive.PrunedTree
public import PaperLib.SetTheory.Descriptive.ShiftReduction

import PaperLib.Logic.ReverseMathematics.KleeneBrouwer

/-!
# Polish Space of Quasi-Orders, $\boldsymbol{\Pi}^1_1$-Hardness, and Marcone's Theorem

This module formalizes the compact Polish space of quasi-orders on $\mathbb{N}$, the set
`Descriptive.bqoSet` of better-quasi-orders on $\mathbb{N}$, its projective upper and lower
bounds, and Marcone's $\boldsymbol{\Pi}^1_2$-completeness theorem:

1. **Compact Polish space of quasi-orders and $\boldsymbol{\Pi}^1_2$ upper bound**:
   `Descriptive.NatQuasiOrder`, `Descriptive.isClosed_setOf_quasiOrder_bool`,
   `Descriptive.instCompactSpaceNatQuasiOrder`, `Descriptive.instPolishSpaceNatQuasiOrder`, the
   continuous forgetful map `Descriptive.natQuasiOrderToReflRel` into reflexive relations,
   `Descriptive.bqoSet`, `Descriptive.preimage_bbrSet_natQuasiOrderToReflRel`,
   `Descriptive.isProjectivePi_two_bqoSet`, and hardness transfer
   `Descriptive.IsProjectivePiHard.bbrSet_of_bqoSet`.
2. **$\boldsymbol{\Pi}^1_1$-hardness via Kleene–Brouwer and level sharpness ($n \ge 3$
   refutation)**:
   - Reuses the canonical Kleene–Brouwer linear order `List.kleeneBrouwerLE` and Kleene–Brouwer
     well-foundedness bridge `Descriptive.Tree.wellFoundedOn_kleeneBrouwerLT_iff_isWellFounded`
     (`PaperLib.Logic.ReverseMathematics.KleeneBrouwer`) to establish coanalytic hardness
     `Descriptive.isProjectivePiHard_one_bqoSet` and `Descriptive.isProjectivePiHard_one_bbrSet`
     (whence `Descriptive.not_isProjectiveSigma_one_bqoSet`,
     `Descriptive.not_isProjectiveSigma_one_bbrSet`, `Descriptive.not_measurableSet_bqoSet`, and
     `Descriptive.not_measurableSet_bbrSet`).
   - Concrete witnesses `Descriptive.leNatQuasiOrder_mem_bqoSet` and
     `Descriptive.geNatQuasiOrder_notMem_bqoSet`, and level sharpness
     `Descriptive.not_isProjectivePiHard_bqoSet_of_three_le` and
     `Descriptive.not_isProjectivePiHard_bbrSet_of_three_le` refuting
     $\boldsymbol{\Pi}^1_n$-hardness for every $n \ge 3$.
3. **Marcone's $\boldsymbol{\Pi}^1_2$-hardness and completeness theorems**:
   `Descriptive.marcone_isProjectivePi2Hard_bqoSet` (Marcone 1995) and its corollaries
   `Descriptive.isProjectivePi2Complete_bqoSet`, `Descriptive.not_isProjectiveSigma_two_bqoSet`,
   `Descriptive.not_isProjectiveDelta_two_bqoSet`, `Descriptive.isProjectivePi2Hard_bbrSet`,
   `Descriptive.isProjectivePi2Complete_bbrSet`, `Descriptive.not_isProjectiveSigma_two_bbrSet`,
   and `Descriptive.not_isProjectiveDelta_two_bbrSet`.

## Main declarations

- `Descriptive.NatQuasiOrder`, `Descriptive.natQuasiOrderToReflRel`, `Descriptive.bqoSet`,
  `Descriptive.preimage_bbrSet_natQuasiOrderToReflRel`, `Descriptive.isProjectivePi_two_bqoSet`,
  `Descriptive.IsProjectivePiHard.bbrSet_of_bqoSet`.
- `Descriptive.isProjectivePiHard_one_bqoSet`, `Descriptive.isProjectivePiHard_one_bbrSet`,
  `Descriptive.not_isProjectiveSigma_one_bqoSet`, `Descriptive.not_isProjectiveSigma_one_bbrSet`,
  `Descriptive.not_measurableSet_bqoSet`, `Descriptive.not_measurableSet_bbrSet`,
  `Descriptive.leNatQuasiOrder_mem_bqoSet`, `Descriptive.geNatQuasiOrder_notMem_bqoSet`,
  `Descriptive.not_isProjectivePiHard_bqoSet_of_three_le`,
  `Descriptive.not_isProjectivePiHard_bbrSet_of_three_le`.
- `Descriptive.marcone_isProjectivePi2Hard_bqoSet`,
  `Descriptive.isProjectivePi2Complete_bqoSet`, `Descriptive.not_isProjectiveSigma_two_bqoSet`,
  `Descriptive.not_isProjectiveDelta_two_bqoSet`, `Descriptive.isProjectivePi2Hard_bbrSet`,
  `Descriptive.isProjectivePi2Complete_bbrSet`, `Descriptive.not_isProjectiveSigma_two_bbrSet`,
  `Descriptive.not_isProjectiveDelta_two_bbrSet`.
-/

@[expose] public section

namespace Descriptive

-- ### 1. Compact Polish Space of Quasi-Orders on `ℕ` and `bqoSet`

section NatQuasiOrderSpace

open Set

/-- The space $\mathcal{Q}$ of Boolean quasi-orders (reflexive, transitive binary relations) on
$\mathbb{N}$, equipped with the subspace topology from `ℕ × ℕ → Bool`. -/
abbrev NatQuasiOrder : Type :=
  {Q : ℕ × ℕ → Bool //
    (∀ n : ℕ, Q (n, n) = true) ∧
      ∀ i j k : ℕ, Q (i, j) = true → Q (j, k) = true → Q (i, k) = true}

/-- The set of reflexive, transitive Boolean binary relations on $\mathbb{N}$ is closed in
`ℕ × ℕ → Bool`. -/
theorem isClosed_setOf_quasiOrder_bool :
    IsClosed {Q : ℕ × ℕ → Bool |
      (∀ n : ℕ, Q (n, n) = true) ∧
        ∀ i j k : ℕ, Q (i, j) = true → Q (j, k) = true → Q (i, k) = true} := by
  have hEq :
      {Q : ℕ × ℕ → Bool |
        (∀ n : ℕ, Q (n, n) = true) ∧
          ∀ i j k : ℕ, Q (i, j) = true → Q (j, k) = true → Q (i, k) = true} =
      {Q : ℕ × ℕ → Bool | ∀ n : ℕ, Q (n, n) = true} ∩
        ⋂ (i : ℕ) (j : ℕ) (k : ℕ),
          ({Q : ℕ × ℕ → Bool | Q (i, j) = false} ∪
            {Q : ℕ × ℕ → Bool | Q (j, k) = false} ∪
            {Q : ℕ × ℕ → Bool | Q (i, k) = true}) := by
    ext Q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_union, Bool.eq_false_iff, ne_eq]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun j ↦
      forall_congr' fun k ↦ ?_
    cases Q (i, j) <;> cases Q (j, k) <;> cases Q (i, k) <;> decide
  rw [hEq]
  refine isClosed_setOf_refl_bool.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_iInter fun k ↦ ?_)
  exact (((isClosed_discrete ({false} : Set Bool)).preimage
    (continuous_apply (A := fun _ : ℕ × ℕ ↦ Bool) (i, j))).union
    ((isClosed_discrete ({false} : Set Bool)).preimage
      (continuous_apply (A := fun _ : ℕ × ℕ ↦ Bool) (j, k)))).union
    ((isClosed_discrete ({true} : Set Bool)).preimage
      (continuous_apply (A := fun _ : ℕ × ℕ ↦ Bool) (i, k)))

/-- `NatQuasiOrder` is a compact space. -/
instance instCompactSpaceNatQuasiOrder : CompactSpace NatQuasiOrder :=
  isCompact_iff_compactSpace.mp isClosed_setOf_quasiOrder_bool.isCompact

/-- `NatQuasiOrder` is a Polish space. -/
instance instPolishSpaceNatQuasiOrder : PolishSpace NatQuasiOrder :=
  isClosed_setOf_quasiOrder_bool.polishSpace

/-- Forgetful inclusion from `NatQuasiOrder` into the space
`{P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}` of reflexive binary relations on $\mathbb{N}$. -/
def natQuasiOrderToReflRel (Q : NatQuasiOrder) :
    {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true} :=
  ⟨Q.1, Q.2.1⟩

lemma natQuasiOrderToReflRel_def (Q : NatQuasiOrder) :
    natQuasiOrderToReflRel Q = ⟨Q.1, Q.2.1⟩ := rfl

@[simp, grind =]
lemma val_natQuasiOrderToReflRel (Q : NatQuasiOrder) :
    (natQuasiOrderToReflRel Q).1 = Q.1 := rfl

/-- `natQuasiOrderToReflRel` is continuous. -/
theorem continuous_natQuasiOrderToReflRel : Continuous natQuasiOrderToReflRel :=
  continuous_subtype_val.subtype_mk _

/-- `natQuasiOrderToReflRel` is injective. -/
theorem injective_natQuasiOrderToReflRel : Function.Injective natQuasiOrderToReflRel :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun R : {P : ℕ × ℕ → Bool // ∀ n, P (n, n) = true} ↦ R.1) h)

/-- The set `bqoSet` ($\mathcal{Q}_{\mathrm{BQO}}$) of better-quasi-orders inside
`NatQuasiOrder`. -/
def bqoSet : Set NatQuasiOrder :=
  {Q : NatQuasiOrder | IsBetterQuasiOrder (fun m n : ℕ ↦ Q.1 (m, n) = true)}

lemma bqoSet_def :
    bqoSet = {Q : NatQuasiOrder | IsBetterQuasiOrder (fun m n : ℕ ↦ Q.1 (m, n) = true)} :=
  rfl

@[simp, grind =]
lemma mem_bqoSet_iff {Q : NatQuasiOrder} :
    Q ∈ bqoSet ↔ IsBetterQuasiOrder (fun m n : ℕ ↦ Q.1 (m, n) = true) :=
  Iff.rfl

/-- A quasi-order $Q \in \mathcal{Q}$ is a better-quasi-order if and only if its underlying
reflexive relation is a better-binary-relation (`natQuasiOrderToReflRel ⁻¹' bbrSet = bqoSet`). -/
theorem preimage_bbrSet_natQuasiOrderToReflRel :
    natQuasiOrderToReflRel ⁻¹' bbrSet = bqoSet := by
  ext Q
  simp only [mem_preimage, mem_bbrSet_iff, val_natQuasiOrderToReflRel, mem_bqoSet_iff,
    isBetterQuasiOrder_iff]
  exact ⟨fun h ↦ ⟨h, ⟨fun i j k ↦ Q.2.2 i j k⟩⟩, fun h ↦ h.1⟩

/-- `bqoSet` belongs to $\boldsymbol{\Pi}^1_2(\mathrm{NatQuasiOrder})$. -/
theorem isProjectivePi_two_bqoSet : IsProjectivePi 2 bqoSet := by
  rw [← preimage_bbrSet_natQuasiOrderToReflRel]
  exact isProjectivePi_two_bbrSet.preimage continuous_natQuasiOrderToReflRel

/-- Hardness transfer: if `bqoSet` is $\boldsymbol{\Pi}^1_n$-hard, then `bbrSet` is
$\boldsymbol{\Pi}^1_n$-hard. -/
theorem IsProjectivePiHard.bbrSet_of_bqoSet {n : ℕ} (h : IsProjectivePiHard n bqoSet) :
    IsProjectivePiHard n bbrSet := by
  intro A hA
  obtain ⟨g, hg_cont, hg_pre⟩ := h A hA
  refine ⟨natQuasiOrderToReflRel ∘ g, continuous_natQuasiOrderToReflRel.comp hg_cont, ?_⟩
  rw [preimage_comp, preimage_bbrSet_natQuasiOrderToReflRel, hg_pre]

/-- Standard order `m ≤ n` packaged in `NatQuasiOrder`. -/
def leNatQuasiOrder : NatQuasiOrder :=
  ⟨fun p ↦ decide (p.1 ≤ p.2),
    ⟨fun n ↦ decide_eq_true (le_refl n),
      fun _ _ _ hij hjk ↦
        decide_eq_true (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))⟩⟩

lemma leNatQuasiOrder_def :
    leNatQuasiOrder =
      ⟨fun p ↦ decide (p.1 ≤ p.2),
        ⟨fun n ↦ decide_eq_true (le_refl n),
          fun _ _ _ hij hjk ↦
            decide_eq_true (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))⟩⟩ :=
  rfl

@[simp, grind =]
lemma leNatQuasiOrder_val (m n : ℕ) : leNatQuasiOrder.1 (m, n) = decide (m ≤ n) := rfl

/-- Dual order `n ≤ m` packaged in `NatQuasiOrder`. -/
def geNatQuasiOrder : NatQuasiOrder :=
  ⟨fun p ↦ decide (p.2 ≤ p.1),
    ⟨fun n ↦ decide_eq_true (le_refl n),
      fun _ _ _ hij hjk ↦
        decide_eq_true (le_trans (of_decide_eq_true hjk) (of_decide_eq_true hij))⟩⟩

lemma geNatQuasiOrder_def :
    geNatQuasiOrder =
      ⟨fun p ↦ decide (p.2 ≤ p.1),
        ⟨fun n ↦ decide_eq_true (le_refl n),
          fun _ _ _ hij hjk ↦
            decide_eq_true (le_trans (of_decide_eq_true hjk) (of_decide_eq_true hij))⟩⟩ :=
  rfl

@[simp, grind =]
lemma geNatQuasiOrder_val (m n : ℕ) : geNatQuasiOrder.1 (m, n) = decide (n ≤ m) := rfl

/-- `NatQuasiOrder` is inhabited by `leNatQuasiOrder`. -/
instance instInhabitedNatQuasiOrder : Inhabited NatQuasiOrder := ⟨leNatQuasiOrder⟩

/-- `NatQuasiOrder` is nontrivial (`leNatQuasiOrder ≠ geNatQuasiOrder`). -/
instance instNontrivialNatQuasiOrder : Nontrivial NatQuasiOrder where
  exists_pair_ne := ⟨leNatQuasiOrder, geNatQuasiOrder, fun h ↦ by
    have h01 := congrFun (congrArg Subtype.val h) (0, 1)
    simp at h01⟩

/-- Positive witness: `leNatQuasiOrder ∈ bqoSet`. -/
theorem leNatQuasiOrder_mem_bqoSet : leNatQuasiOrder ∈ bqoSet := by
  rw [← preimage_bbrSet_natQuasiOrderToReflRel, mem_preimage]
  have hEq : natQuasiOrderToReflRel leNatQuasiOrder = reflLeNatRel := Subtype.ext rfl
  rw [hEq]
  exact reflLeNatRel_mem_bbrSet

/-- Negative witness: `geNatQuasiOrder ∉ bqoSet`. -/
theorem geNatQuasiOrder_notMem_bqoSet : geNatQuasiOrder ∉ bqoSet := by
  rw [← preimage_bbrSet_natQuasiOrderToReflRel, mem_preimage]
  have hEq : natQuasiOrderToReflRel geNatQuasiOrder = reflGeNatRel := Subtype.ext rfl
  rw [hEq]
  exact reflGeNatRel_notMem_bbrSet

/-- `bqoSet` is not $\boldsymbol{\Pi}^1_n$-hard for any $n \ge 3$, since `bqoSet` is
$\boldsymbol{\Pi}^1_2$ and hence $\boldsymbol{\Sigma}^1_n$. -/
theorem not_isProjectivePiHard_bqoSet_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsProjectivePiHard n bqoSet := fun hHard ↦
  hHard.not_isProjectiveSigma
    ((isProjectivePi_two_bqoSet.isProjectiveSigma_succ (by omega)).mono hn)

/-- `bbrSet` is not $\boldsymbol{\Pi}^1_n$-hard for any $n \ge 3$. -/
theorem not_isProjectivePiHard_bbrSet_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsProjectivePiHard n bbrSet := fun hHard ↦
  hHard.not_isProjectiveSigma
    ((isProjectivePi_two_bbrSet.isProjectiveSigma_succ (by omega)).mono hn)

end NatQuasiOrderSpace

-- ### 2. Kleene–Brouwer Order and $\boldsymbol{\Pi}^1_1$-Hardness of `bqoSet`

section KleeneBrouwerPi11Hardness

open Set

private def activeListNode (f : List ℕ → Bool) (m : ℕ) : Option (List ℕ) :=
  let u := Denumerable.ofNat (List ℕ) m
  if f u then some u else none

private lemma activeListNode_encode_of_true {f : List ℕ → Bool} {u : List ℕ} (hu : f u = true) :
    activeListNode f (Encodable.encode u) = some u := by
  simp [activeListNode, hu]

private lemma encode_eq_and_true_of_activeListNode_eq_some {f : List ℕ → Bool} {m : ℕ} {u : List ℕ}
    (h : activeListNode f m = some u) : Encodable.encode u = m ∧ f u = true := by
  dsimp only [activeListNode] at h
  split_ifs at h with hfu
  cases h
  exact ⟨Denumerable.encode_ofNat m, hfu⟩

private def kbLinearBoolRel (f : List ℕ → Bool) (p : ℕ × ℕ) : Bool :=
  match activeListNode f p.1, activeListNode f p.2 with
  | none, none => decide (p.1 ≤ p.2)
  | none, some _ => true
  | some _, none => false
  | some u, some v => decide (List.kleeneBrouwerLE u v)

private lemma kbLinearBoolRel_refl (f : List ℕ → Bool) (n : ℕ) :
    kbLinearBoolRel f (n, n) = true := by
  dsimp only [kbLinearBoolRel]
  cases activeListNode f n with
  | none => exact decide_eq_true (le_refl n)
  | some u => exact decide_eq_true (List.kleeneBrouwerLE_refl u)

private lemma kbLinearBoolRel_trans (f : List ℕ → Bool) {i j k : ℕ}
    (hij : kbLinearBoolRel f (i, j) = true) (hjk : kbLinearBoolRel f (j, k) = true) :
    kbLinearBoolRel f (i, k) = true := by
  dsimp only [kbLinearBoolRel] at hij hjk ⊢
  cases hi : activeListNode f i <;> cases hj : activeListNode f j <;>
    cases hk : activeListNode f k <;> simp only [hi, hj, hk] at hij hjk ⊢
  · simp only [decide_eq_true_eq] at hij hjk ⊢
    exact le_trans hij hjk
  · exact False.elim (Bool.noConfusion hjk)
  · exact False.elim (Bool.noConfusion hij)
  · exact False.elim (Bool.noConfusion hij)
  · exact False.elim (Bool.noConfusion hjk)
  · simp only [decide_eq_true_eq] at hij hjk ⊢
    exact List.kleeneBrouwerLE_trans hij hjk

private lemma kbLinearBoolRel_antisymm (f : List ℕ → Bool) {m n : ℕ}
    (hmn : kbLinearBoolRel f (m, n) = true) (hnm : kbLinearBoolRel f (n, m) = true) :
    m = n := by
  dsimp only [kbLinearBoolRel] at hmn hnm
  cases hm : activeListNode f m <;> cases hn : activeListNode f n <;>
    simp only [hm, hn] at hmn hnm
  · simp only [decide_eq_true_eq] at hmn hnm
    exact le_antisymm hmn hnm
  · exact False.elim (Bool.noConfusion hnm)
  · exact False.elim (Bool.noConfusion hmn)
  · simp only [decide_eq_true_eq] at hmn hnm
    have hEq := List.kleeneBrouwerLE_antisymm hmn hnm
    subst hEq
    exact (encode_eq_and_true_of_activeListNode_eq_some hm).1.symm.trans
      (encode_eq_and_true_of_activeListNode_eq_some hn).1

private lemma kbLinearBoolRel_total (f : List ℕ → Bool) (m n : ℕ) :
    kbLinearBoolRel f (m, n) = true ∨ kbLinearBoolRel f (n, m) = true := by
  dsimp only [kbLinearBoolRel]
  cases activeListNode f m <;> cases activeListNode f n
  · simp only [decide_eq_true_eq]
    exact le_total m n
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp only [decide_eq_true_eq]
    exact List.kleeneBrouwerLE_total _ _

private def kbQuasiOrderOfBool (f : List ℕ → Bool) : NatQuasiOrder :=
  ⟨kbLinearBoolRel f, ⟨kbLinearBoolRel_refl f, fun _ _ _ ↦ kbLinearBoolRel_trans f⟩⟩

private lemma continuous_kbQuasiOrderOfBool : Continuous kbQuasiOrderOfBool := by
  refine (continuous_pi fun p ↦ ?_).subtype_mk _
  let u := Denumerable.ofNat (List ℕ) p.1
  let v := Denumerable.ofNat (List ℕ) p.2
  let step : Bool × Bool → Bool := fun q ↦
    match (if q.1 then some u else none), (if q.2 then some v else none) with
    | none, none => decide (p.1 ≤ p.2)
    | none, some _ => true
    | some _, none => false
    | some u', some v' => decide (List.kleeneBrouwerLE u' v')
  exact (continuous_of_discreteTopology (f := step)).comp
    ((continuous_apply (A := fun _ : List ℕ ↦ Bool) u).prodMk
      (continuous_apply (A := fun _ : List ℕ ↦ Bool) v))

private structure KBLinearCarrier (f : List ℕ → Bool) where
  val : ℕ

private instance instLinearOrderKBLinearCarrier (f : List ℕ → Bool) :
    LinearOrder (KBLinearCarrier f) where
  le x y := kbLinearBoolRel f (x.val, y.val) = true
  lt x y := kbLinearBoolRel f (x.val, y.val) = true ∧ x.val ≠ y.val
  le_refl x := kbLinearBoolRel_refl f x.val
  le_trans _ _ _ := kbLinearBoolRel_trans f
  le_antisymm x y hxy hyx := by
    cases x; cases y
    congr
    exact kbLinearBoolRel_antisymm f hxy hyx
  le_total x y := kbLinearBoolRel_total f x.val y.val
  toDecidableLE x y := inferInstanceAs (Decidable (kbLinearBoolRel f (x.val, y.val) = true))
  lt_iff_le_not_ge x y := by
    refine ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, fun hge ↦ hne (kbLinearBoolRel_antisymm f hle hge)⟩, ?_⟩
    rintro ⟨hle, hnge⟩
    exact ⟨hle, fun hEq ↦ hnge (hEq ▸ kbLinearBoolRel_refl f x.val)⟩

private noncomputable def treeIndicatorBool (T : tree ℕ) (u : List ℕ) : Bool := by
  classical
  exact decide (u ∈ T)

private lemma treeIndicatorBool_eq_true_iff (T : tree ℕ) (u : List ℕ) :
    treeIndicatorBool T u = true ↔ u ∈ T := by
  classical
  simp [treeIndicatorBool]

private lemma kbQuasiOrderOfBool_mem_bqoSet_iff_isWellFounded (T : tree ℕ) :
    kbQuasiOrderOfBool (treeIndicatorBool T) ∈ bqoSet ↔ Tree.IsWellFounded T := by
  let f : List ℕ → Bool := treeIndicatorBool T
  rw [mem_bqoSet_iff]
  constructor
  · intro hBQO
    by_contra hnot
    obtain ⟨g, hg⟩ := Tree.not_isWellFounded_iff_nonempty_body.mp hnot
    obtain ⟨i, j, hij, hrel⟩ := hBQO.exists_lt (fun n : ℕ ↦ Encodable.encode (seqPrefix g n))
    have hact_i : activeListNode f (Encodable.encode (seqPrefix g i)) = some (seqPrefix g i) :=
      activeListNode_encode_of_true ((treeIndicatorBool_eq_true_iff T _).mpr (hg i))
    have hact_j : activeListNode f (Encodable.encode (seqPrefix g j)) = some (seqPrefix g j) :=
      activeListNode_encode_of_true ((treeIndicatorBool_eq_true_iff T _).mpr (hg j))
    have hle_ij : List.kleeneBrouwerLE (seqPrefix g i) (seqPrefix g j) := by
      change kbLinearBoolRel f
        (Encodable.encode (seqPrefix g i), Encodable.encode (seqPrefix g j)) = true at hrel
      dsimp only [kbLinearBoolRel] at hrel
      simpa [hact_i, hact_j] using hrel
    have hpref : seqPrefix g i <+: seqPrefix g j := seqPrefix_prefix_of_le g hij.le
    have hne : seqPrefix g j ≠ seqPrefix g i := fun hEq ↦ by
      have hlen := congrArg List.length hEq
      simp only [length_seqPrefix] at hlen
      omega
    have hlt_ji : List.kleeneBrouwerLT (seqPrefix g j) (seqPrefix g i) :=
      List.kleeneBrouwerLT_of_isPrefix_ne hpref hne
    exact (List.not_kleeneBrouwerLE_iff.mpr hlt_ji) hle_ij
  · intro hWF
    have hKB : (T : Set (List ℕ)).WellFoundedOn List.kleeneBrouwerLT :=
      (Tree.wellFoundedOn_kleeneBrouwerLT_iff_isWellFounded T).mpr hWF
    have hNoneAcc : ∀ m : ℕ, activeListNode f m = none →
        Acc ((· < ·) : KBLinearCarrier f → KBLinearCarrier f → Prop) (KBLinearCarrier.mk m) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro hm_none
        refine Acc.intro (KBLinearCarrier.mk m) fun k hk_lt ↦ ?_
        obtain ⟨hkm_le, hkm_ne⟩ : kbLinearBoolRel f (k.val, m) = true ∧ k.val ≠ m := hk_lt
        cases hk : activeListNode f k.val with
        | none =>
          have hk_le : k.val ≤ m := by
            dsimp only [kbLinearBoolRel] at hkm_le
            simpa [hk, hm_none] using hkm_le
          cases k
          exact ihm _ (lt_of_le_of_ne hk_le hkm_ne) hk
        | some u =>
          dsimp only [kbLinearBoolRel] at hkm_le
          simp [hk, hm_none] at hkm_le
    have hSomeAcc : ∀ u : T,
        Acc ((· < ·) : KBLinearCarrier f → KBLinearCarrier f → Prop)
          (KBLinearCarrier.mk (Encodable.encode u.1)) := by
      intro u
      refine WellFounded.induction
        (C := fun u : T ↦
          Acc ((· < ·) : KBLinearCarrier f → KBLinearCarrier f → Prop)
            (KBLinearCarrier.mk (Encodable.encode u.1)))
        hKB u ?_
      intro u ihu
      have hu_act : activeListNode f (Encodable.encode u.1) = some u.1 :=
        activeListNode_encode_of_true ((treeIndicatorBool_eq_true_iff T _).mpr u.2)
      refine Acc.intro (KBLinearCarrier.mk (Encodable.encode u.1)) fun k hk_lt ↦ ?_
      obtain ⟨hku_le, hku_ne⟩ :
          kbLinearBoolRel f (k.val, Encodable.encode u.1) = true ∧
            k.val ≠ Encodable.encode u.1 := hk_lt
      cases hk : activeListNode f k.val with
      | none =>
        cases k
        exact hNoneAcc _ hk
      | some v =>
        obtain ⟨hv_enc, hv_mem⟩ := encode_eq_and_true_of_activeListNode_eq_some hk
        have hvT : v ∈ T := (treeIndicatorBool_eq_true_iff T v).mp hv_mem
        have hv_le_u : List.kleeneBrouwerLE v u.1 := by
          dsimp only [kbLinearBoolRel] at hku_le
          simpa [hk, hu_act] using hku_le
        have hvu_ne : v ≠ u.1 := fun hEq ↦ hku_ne (hv_enc ▸ congrArg Encodable.encode hEq)
        have hvu_lt : List.kleeneBrouwerLT v u.1 :=
          (List.kleeneBrouwerLE_iff.mp hv_le_u).resolve_right hvu_ne
        cases k
        simpa [hv_enc] using ihu ⟨v, hvT⟩ hvu_lt
    have hWF_lin : WellFounded ((· < ·) : KBLinearCarrier f → KBLinearCarrier f → Prop) :=
      ⟨fun ⟨m⟩ ↦ by
        cases hm : activeListNode f m with
        | none => exact hNoneAcc m hm
        | some u =>
          obtain ⟨hu_enc, hu_mem⟩ := encode_eq_and_true_of_activeListNode_eq_some hm
          simpa [hu_enc] using hSomeAcc ⟨u, (treeIndicatorBool_eq_true_iff T u).mp hu_mem⟩⟩
    have : WellFoundedLT (KBLinearCarrier f) := hWF_lin
    have hBQO_lin : IsBetterQuasiOrder ((· ≤ ·) : KBLinearCarrier f → KBLinearCarrier f → Prop) :=
      isBetterQuasiOrder_le_of_wellFoundedLT (A := KBLinearCarrier f)
    exact ⟨hBQO_lin.1.comap (f := KBLinearCarrier.mk),
      ⟨fun _ _ _ ↦ kbLinearBoolRel_trans f⟩⟩

/-- **$\boldsymbol{\Pi}^1_1$-Hardness of `bqoSet`**: every coanalytic subset
$A \in \boldsymbol{\Pi}^1_1(\mathbb{N} \to \mathbb{N})$ is a continuous preimage of `bqoSet`. -/
theorem isProjectivePiHard_one_bqoSet : IsProjectivePiHard 1 bqoSet := by
  classical
  intro A hA
  rcases hA with ⟨F, hF, hAc⟩
  let S : Set (ℕ → ℕ) := baireProdHomeomorph.symm ⁻¹' F
  have hS : IsClosed S := hF.preimage baireProdHomeomorph.symm.continuous
  let T₀ : tree ℕ := Tree.prefixTree S
  have hbodyT₀ : Tree.body T₀ = S := Tree.body_prefixTree_eq_of_isClosed hS
  let secTree : (ℕ → ℕ) → tree ℕ := fun x ↦
    { val := {u : List ℕ | List.ofFn (fun i : Fin u.length ↦ Nat.pair (x i.1) u[i.1]) ∈ T₀}
      property := by
        intro u a hu
        change List.ofFn (fun i : Fin (u ++ [a]).length ↦
          Nat.pair (x i.1) (u ++ [a])[i.1]) ∈ T₀ at hu
        have hEq :
            List.ofFn (fun i : Fin (u ++ [a]).length ↦ Nat.pair (x i.1) (u ++ [a])[i.1]) =
              List.ofFn (fun i : Fin u.length ↦ Nat.pair (x i.1) u[i.1]) ++
                [Nat.pair (x u.length) a] := by
          refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
          rw [List.getElem_ofFn]
          rcases lt_or_ge i u.length with hiu | hiu
          · rw [List.getElem_append_left hiu, List.getElem_append_left (by simpa using hiu),
              List.getElem_ofFn]
          · have hi_eq : i = u.length := by
              simp only [List.length_ofFn, List.length_append, List.length_singleton] at hi₁
              omega
            subst hi_eq
            simp
        rw [hEq] at hu
        exact T₀.property hu }
  let treeInd : (ℕ → ℕ) → (List ℕ → Bool) := fun x ↦ treeIndicatorBool (secTree x)
  have htreeInd_cont : Continuous treeInd := by
    refine continuous_pi fun u ↦ ?_
    let proj : (ℕ → ℕ) → (Fin u.length → ℕ) := fun x i ↦ x i.1
    have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_apply i.1
    let evalU : (Fin u.length → ℕ) → Bool :=
      fun p ↦ treeIndicatorBool T₀ (List.ofFn (fun i : Fin u.length ↦ Nat.pair (p i) u[i.1]))
    have heval : (fun x : ℕ → ℕ ↦ treeInd x u) = evalU ∘ proj := by
      ext x
      dsimp only [treeInd, Function.comp_apply]
      cases h : evalU (proj x) with
      | false =>
        exact Bool.eq_false_iff.mpr fun hx ↦ Bool.noConfusion
          (h.symm.trans ((treeIndicatorBool_eq_true_iff T₀ _).mpr
            ((treeIndicatorBool_eq_true_iff (secTree x) u).mp hx)))
      | true =>
        exact (treeIndicatorBool_eq_true_iff (secTree x) u).mpr
          ((treeIndicatorBool_eq_true_iff T₀ _).mp h)
    rw [heval]
    exact (continuous_of_discreteTopology (f := evalU)).comp hproj_cont
  refine ⟨kbQuasiOrderOfBool ∘ treeInd, continuous_kbQuasiOrderOfBool.comp htreeInd_cont, ?_⟩
  ext x
  rw [mem_preimage, Function.comp_apply, kbQuasiOrderOfBool_mem_bqoSet_iff_isWellFounded,
    Tree.isWellFounded_iff_body_eq_empty]
  have hbody_sec : Tree.body (secTree x) = {y : ℕ → ℕ | (x, y) ∈ F} := by
    ext y
    simp only [mem_ofPred_eq]
    have hmemS : baireProdHomeomorph (x, y) ∈ S ↔ (x, y) ∈ F := by
      simp [S]
    rw [← hmemS, ← hbodyT₀, Tree.mem_body_iff, Tree.mem_body_iff]
    refine forall_congr' fun n ↦ ?_
    have hpref :
        List.ofFn (fun i : Fin (seqPrefix y n).length ↦ Nat.pair (x i.1) (seqPrefix y n)[i.1]) =
          seqPrefix (baireProdHomeomorph (x, y)) n := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp
    change List.ofFn (fun i : Fin (seqPrefix y n).length ↦
      Nat.pair (x i.1) (seqPrefix y n)[i.1]) ∈ T₀ ↔ _
    rw [hpref]
  rw [hbody_sec]
  have hxA : x ∈ A ↔ x ∉ Aᶜ := by simp
  rw [hxA, hAc]
  simp [Set.eq_empty_iff_forall_notMem]

/-- Coanalytic hardness of `bbrSet`: every $A \in \boldsymbol{\Pi}^1_1(\mathbb{N} \to \mathbb{N})$
is a continuous preimage of `bbrSet`. -/
theorem isProjectivePiHard_one_bbrSet : IsProjectivePiHard 1 bbrSet :=
  isProjectivePiHard_one_bqoSet.bbrSet_of_bqoSet

/-- `bqoSet` is not $\boldsymbol{\Sigma}^1_1$ in `NatQuasiOrder`. -/
theorem not_isProjectiveSigma_one_bqoSet : ¬ IsProjectiveSigma 1 bqoSet :=
  isProjectivePiHard_one_bqoSet.not_isProjectiveSigma

/-- `bbrSet` is not $\boldsymbol{\Sigma}^1_1$ in
`{P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}`. -/
theorem not_isProjectiveSigma_one_bbrSet : ¬ IsProjectiveSigma 1 bbrSet :=
  isProjectivePiHard_one_bbrSet.not_isProjectiveSigma

/-- `bqoSet` is not Borel measurable in `NatQuasiOrder`. -/
theorem not_measurableSet_bqoSet : ¬ MeasurableSet bqoSet :=
  fun h ↦ not_isProjectiveSigma_one_bqoSet h.analyticSet.isProjectiveSigma_one

/-- `bbrSet` is not Borel measurable in `{P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}`. -/
theorem not_measurableSet_bbrSet : ¬ MeasurableSet bbrSet :=
  fun h ↦ not_isProjectiveSigma_one_bbrSet h.analyticSet.isProjectiveSigma_one

end KleeneBrouwerPi11Hardness

-- ### 3. Marcone's $\boldsymbol{\Pi}^1_2$-Hardness Theorem and Corollaries

section MarconePouzetReduction

open Set

private def pouzetBool (P : ℕ × ℕ → Bool) (m n : ℕ) : Bool :=
  if m = n then true
  else if m < n then
    P (m, n) && (List.range m).attach.all fun ⟨k, hk⟩ ↦
      have : k < m := List.mem_range.mp hk
      !(pouzetBool P k m) || P (k, n)
  else false
termination_by m

private lemma pouzetBool_eq_true_iff (P : ℕ × ℕ → Bool) (m n : ℕ) :
    pouzetBool P m n = true ↔
      m = n ∨ (m < n ∧ P (m, n) = true ∧ ∀ k < m, pouzetBool P k m = true → P (k, n) = true) := by
  rw [pouzetBool]
  by_cases hmn : m = n
  · simp [hmn]
  · by_cases hlt : m < n
    · simp only [hmn, ↓reduceIte, hlt, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', false_or, true_and]
      refine and_congr_right fun _ ↦
        ⟨fun h k hk hkm ↦ (h ⟨k, List.mem_range.mpr hk⟩ (List.mem_attach _ _)).resolve_left
          (by simp [hkm]),
         fun h ⟨k, hk⟩ _ ↦ by
          cases hkm : pouzetBool P k m
          · exact Or.inl rfl
          · exact Or.inr (h k (List.mem_range.mp hk) hkm)⟩
    · simp [hmn, hlt]

private lemma pouzetBool_refl (P : ℕ × ℕ → Bool) (n : ℕ) : pouzetBool P n n = true :=
  (pouzetBool_eq_true_iff P n n).mpr (Or.inl rfl)

private lemma pouzetBool_le {P : ℕ × ℕ → Bool} {m n : ℕ} (h : pouzetBool P m n = true) :
    m ≤ n := by
  rcases (pouzetBool_eq_true_iff P m n).mp h with rfl | ⟨hlt, -, -⟩
  · exact le_rfl
  · exact hlt.le

private lemma pouzetBool_imp {P : ℕ × ℕ → Bool} (hrefl : ∀ n : ℕ, P (n, n) = true) {m n : ℕ}
    (h : pouzetBool P m n = true) : P (m, n) = true := by
  rcases (pouzetBool_eq_true_iff P m n).mp h with rfl | ⟨-, hP, -⟩
  · exact hrefl m
  · exact hP

private lemma pouzetBool_trans (P : ℕ × ℕ → Bool) {a b d : ℕ}
    (hab : pouzetBool P a b = true) (hbd : pouzetBool P b d = true) :
    pouzetBool P a d = true := by
  induction d using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
    rcases (pouzetBool_eq_true_iff P a b).mp hab with rfl | ⟨hab_lt, -, -⟩
    · exact hbd
    · rcases (pouzetBool_eq_true_iff P b d).mp hbd with rfl | ⟨hbd_lt, -, hbd_all⟩
      · exact hab
      · refine (pouzetBool_eq_true_iff P a d).mpr
          (Or.inr ⟨hab_lt.trans hbd_lt, hbd_all a hab_lt hab, fun c hca hca_Q ↦ ?_⟩)
        exact hbd_all c (hca.trans hab_lt) (ih b hbd_lt hca_Q hab)

private lemma pouzetBool_congr {P₁ P₂ : ℕ × ℕ → Bool} {N : ℕ}
    (hP : ∀ i ≤ N, ∀ j ≤ N, P₁ (i, j) = P₂ (i, j)) {m n : ℕ} (hm : m ≤ N) (hn : n ≤ N) :
    pouzetBool P₁ m n = pouzetBool P₂ m n := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    refine Bool.eq_iff_iff.mpr ?_
    rw [pouzetBool_eq_true_iff, pouzetBool_eq_true_iff, hP m hm n hn]
    refine or_congr_right (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
    refine forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
    have hkN : k ≤ N := hk.le.trans hm
    rw [ih k hk hkN hm, hP k hkN n hn]

private def pouzetQuasiOrder (R : {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}) :
    NatQuasiOrder :=
  ⟨fun p ↦ pouzetBool R.1 p.1 p.2, ⟨pouzetBool_refl R.1, fun _ _ _ ↦ pouzetBool_trans R.1⟩⟩

private lemma continuous_pouzetQuasiOrder : Continuous pouzetQuasiOrder := by
  refine (continuous_pi fun p ↦ ?_).subtype_mk _
  let N := max p.1 p.2 + 1
  let proj : {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true} → (Fin N × Fin N → Bool) :=
    fun R q ↦ R.1 (q.1.1, q.2.1)
  have hproj_cont : Continuous proj :=
    continuous_pi fun q ↦
      (continuous_apply (A := fun _ : ℕ × ℕ ↦ Bool) (q.1.1, q.2.1)).comp continuous_subtype_val
  let extBool : (Fin N × Fin N → Bool) → (ℕ × ℕ → Bool) :=
    fun g ij ↦ if hi : ij.1 < N then if hj : ij.2 < N then g (⟨ij.1, hi⟩, ⟨ij.2, hj⟩)
      else false else false
  let evalP : (Fin N × Fin N → Bool) → Bool := fun g ↦ pouzetBool (extBool g) p.1 p.2
  have heq : (fun R : {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true} ↦
      pouzetBool R.1 p.1 p.2) = evalP ∘ proj := by
    ext R
    refine pouzetBool_congr (N := max p.1 p.2) (fun i hi j hj ↦ ?_)
      (le_max_left p.1 p.2) (le_max_right p.1 p.2)
    have hiN : i < N := Nat.lt_succ_of_le hi
    have hjN : j < N := Nat.lt_succ_of_le hj
    simp [extBool, proj, hiN, hjN]
  rw [heq]
  exact (continuous_of_discreteTopology (f := evalP)).comp hproj_cont

private lemma preimage_bqoSet_pouzetQuasiOrder :
    pouzetQuasiOrder ⁻¹' bqoSet = bbrSet := by
  classical
  ext R
  rw [mem_preimage, mem_bqoSet_iff, mem_bbrSet_iff]
  refine ⟨fun hBQO ↦ hBQO.1.mono fun m n hmn ↦ pouzetBool_imp R.2 hmn, fun hBBR ↦ ?_⟩
  let R₁ : ℕ → ℕ → Prop := fun a b ↦ a ≤ b ∧ R.1 (a, b) = true
  have hR₁_bbr : IsBetterBinaryRelation R₁ := isBetterBinaryRelation_le_nat.and hBBR
  let Q : ℕ → ℕ → Prop := fun a b ↦ pouzetBool R.1 a b = true
  have hQ_imp_R₁ : ∀ a b : ℕ, Q a b → R₁ a b :=
    fun a b h ↦ ⟨pouzetBool_le h, pouzetBool_imp R.2 h⟩
  refine ⟨?_, ⟨fun _ _ _ ↦ pouzetBool_trans R.1⟩⟩
  by_contra hnot_bbr
  rw [isBetterBinaryRelation_iff] at hnot_bbr
  push Not at hnot_bbr
  obtain ⟨φ₀, hφ₀_open, hφ₀_bad⟩ := hnot_bbr
  let prec : ℕ → ℕ → Prop := fun x y ↦ x < y ∧ Q x y
  have hwf_prec : WellFounded prec :=
    Subrelation.wf (r := (· < ·)) (fun h ↦ h.1) Nat.lt_wfRel.wf
  have : IsTrans ℕ prec :=
    ⟨fun _ _ _ ⟨h₁, hQ₁⟩ ⟨h₂, hQ₂⟩ ↦ ⟨h₁.trans h₂, pouzetBool_trans R.1 hQ₁ hQ₂⟩⟩
  have hbad₀ : IsBadArrayOn Q InfSubNat.univ φ₀ :=
    ⟨IsDiscreteMeasurable.of_forall_isOpen hφ₀_open, fun X _ ↦ hφ₀_bad X⟩
  obtain ⟨Z, φ, -, hφ_bad, hφ_min⟩ :=
    exists_minimal_isBadArrayOn (R := Q) (prec := prec) hwf_prec
      (fun _ _ _ hxy hyz ↦ pouzetBool_trans R.1 hxy hyz.2) hbad₀
  obtain ⟨V, hVZ, hV_good⟩ := hR₁_bbr.exists_infSubCube_forall_of_isDiscreteMeasurable hφ_bad.1 Z
  let skolem (a b : ℕ) : ℕ :=
    if h : ∃ c : ℕ, c < a ∧ Q c a ∧ ¬ R₁ c b then Classical.choose h else a
  let ψ : InfSubNat → ℕ := fun X ↦ skolem (φ X) (φ (shiftMap X))
  have hψ_meas : IsDiscreteMeasurable ψ := hφ_bad.1.comp₂_shiftMap skolem
  have hψ_spec : ∀ {X : InfSubNat}, X ∈ infSubCube V →
      prec (ψ X) (φ X) ∧ ¬ R₁ (ψ X) (φ (shiftMap X)) := by
    intro X hXV
    have hR₁X : R₁ (φ X) (φ (shiftMap X)) := hV_good X hXV
    have hnotQX : ¬ Q (φ X) (φ (shiftMap X)) := hφ_bad.2 X (infSubCube_mono hVZ hXV)
    have hlt : φ X < φ (shiftMap X) :=
      lt_of_le_of_ne hR₁X.1 fun hEq ↦ hnotQX (hEq ▸ pouzetBool_refl R.1 (φ X))
    have hex : ∃ c : ℕ, c < φ X ∧ Q c (φ X) ∧ ¬ R₁ c (φ (shiftMap X)) := by
      by_contra! hall
      refine hnotQX ((pouzetBool_eq_true_iff R.1 (φ X) (φ (shiftMap X))).mpr ?_)
      exact Or.inr ⟨hlt, hR₁X.2, fun c hc hQc ↦ (hall c hc hQc).2⟩
    have hsk_eq : skolem (φ X) (φ (shiftMap X)) = Classical.choose hex := by
      simp only [skolem, hex, ↓reduceDIte]
    obtain ⟨hc_lt, hc_Q, hc_notR⟩ := Classical.choose_spec hex
    exact ⟨⟨by simpa [ψ, hsk_eq] using hc_lt, by simpa [ψ, hsk_eq] using hc_Q⟩,
      by simpa [ψ, hsk_eq] using hc_notR⟩
  have hψ_bad : IsBadArrayOn Q V ψ := ⟨hψ_meas, fun X hXV hQψ ↦
    (hψ_spec hXV).2 (hQ_imp_R₁ _ _
      (pouzetBool_trans R.1 hQψ (hψ_spec (InfSubNat.isShiftInvariant_infSubCube V hXV)).1.2))⟩
  exact hφ_min ⟨V, ψ, hVZ, hψ_bad, fun _ hXV ↦ (hψ_spec hXV).1⟩

private lemma isProjectivePiHard_bqoSet_of_bbrSet {n : ℕ} (h : IsProjectivePiHard n bbrSet) :
    IsProjectivePiHard n bqoSet := by
  intro A hA
  obtain ⟨f, hf_cont, hf_pre⟩ := h A hA
  refine ⟨pouzetQuasiOrder ∘ f, continuous_pouzetQuasiOrder.comp hf_cont, ?_⟩
  rw [preimage_comp, preimage_bqoSet_pouzetQuasiOrder, hf_pre]

end MarconePouzetReduction

section MarconeBoundedBranchKonig

open Set

private def zip3Nat (u v w : List ℕ) : List ℕ :=
  List.zipWith Nat.pair (List.zipWith Nat.pair u v) w

private lemma zip3Nat_take (u v w : List ℕ) (k : ℕ) :
    zip3Nat (u.take k) (v.take k) (w.take k) = (zip3Nat u v w).take k := by
  apply List.ext_getElem
  · simp only [zip3Nat, List.length_zipWith, List.length_take]
    omega
  · intro i hi₁ hi₂
    simp [zip3Nat]

private lemma zip3Nat_seqPrefix (x α β : ℕ → ℕ) (k : ℕ) :
    zip3Nat (seqPrefix x k) (seqPrefix α k) (seqPrefix β k) =
      seqPrefix (baireProdHomeomorph (baireProdHomeomorph (x, α), β)) k := by
  apply List.ext_getElem
  · simp [zip3Nat]
  · intro i hi₁ hi₂
    simp [zip3Nat]

private def boundedLists : List ℕ → List (List ℕ)
  | [] => [[]]
  | b :: s => (List.range (b + 1)).flatMap fun c ↦ (boundedLists s).map (c :: ·)

private lemma mem_boundedLists_iff {s w : List ℕ} :
    w ∈ boundedLists s ↔
      w.length = s.length ∧ ∀ (i : ℕ) (hi : i < w.length) (hs : i < s.length), w[i] ≤ s[i] := by
  induction s generalizing w with
  | nil =>
    cases w with
    | nil => simp [boundedLists]
    | cons a w => simp [boundedLists]
  | cons b s ih =>
    cases w with
    | nil => simp [boundedLists]
    | cons a w =>
      simp only [boundedLists, List.mem_flatMap, List.mem_range, List.mem_map,
        List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨c, hcb, u, hu, rfl, rfl⟩
        obtain ⟨hlen, hle⟩ := ih.mp hu
        refine ⟨congrArg (· + 1) hlen, fun i hi hs ↦ ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          omega
        | succ j =>
          exact hle j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hs)
      · rintro ⟨hlen, hle⟩
        have hlen' : w.length = s.length := Nat.succ.inj hlen
        refine ⟨a, ?_, w, ih.mpr ⟨hlen', fun j hj hs ↦ ?_⟩, rfl, rfl⟩
        · have h0 := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at h0
          omega
        · exact hle (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hs)

private noncomputable def aliveAt (T₀ : tree ℕ) (u v s : List ℕ) : Bool :=
  (boundedLists s).any fun w ↦ treeIndicatorBool T₀ (zip3Nat u v w)

private lemma aliveAt_eq_true_iff (T₀ : tree ℕ) (u v s : List ℕ) :
    aliveAt T₀ u v s = true ↔
      ∃ w : List ℕ, w.length = s.length ∧
        (∀ (i : ℕ) (hi : i < w.length) (hs : i < s.length), w[i] ≤ s[i]) ∧
        zip3Nat u v w ∈ T₀ := by
  simp only [aliveAt, List.any_eq_true, mem_boundedLists_iff, treeIndicatorBool_eq_true_iff]
  exact ⟨fun ⟨w, ⟨h1, h2⟩, h3⟩ ↦ ⟨w, h1, h2, h3⟩, fun ⟨w, h1, h2, h3⟩ ↦ ⟨w, ⟨h1, h2⟩, h3⟩⟩

private lemma aliveAt_mono_bound {T₀ : tree ℕ} {u v s₁ s₂ : List ℕ}
    (hlen : s₁.length = s₂.length)
    (hle_s : ∀ (i : ℕ) (h₁ : i < s₁.length) (h₂ : i < s₂.length), s₁[i] ≤ s₂[i])
    (h : aliveAt T₀ u v s₁ = true) :
    aliveAt T₀ u v s₂ = true := by
  obtain ⟨w, hwlen, hwle, hmem⟩ := (aliveAt_eq_true_iff T₀ u v s₁).mp h
  refine (aliveAt_eq_true_iff T₀ u v s₂).mpr ⟨w, hwlen.trans hlen, fun i hi hs₂ ↦ ?_, hmem⟩
  exact (hwle i hi (hlen.symm ▸ hs₂)).trans (hle_s i (hlen.symm ▸ hs₂) hs₂)

private lemma forall_aliveAt_iff_exists_branch (T₀ : tree ℕ) (x α b : ℕ → ℕ) :
    (∀ k : ℕ, aliveAt T₀ (seqPrefix x k) (seqPrefix α k) (seqPrefix b k) = true) ↔
      ∃ β : ℕ → ℕ, (∀ i : ℕ, β i ≤ b i) ∧
        ∀ k : ℕ, zip3Nat (seqPrefix x k) (seqPrefix α k) (seqPrefix β k) ∈ T₀ := by
  constructor
  · intro hall
    let Box : Set (ℕ → ℕ) := univ.pi fun i : ℕ ↦ (Finset.Iic (b i) : Set ℕ)
    have hBox_compact : IsCompact Box :=
      isCompact_univ_pi fun i ↦ (Finset.Iic (b i)).finite_toSet.isCompact
    let C : ℕ → Set (ℕ → ℕ) := fun k ↦
      {β : ℕ → ℕ | zip3Nat (seqPrefix x k) (seqPrefix α k) (seqPrefix β k) ∈ T₀}
    have hC_closed : ∀ k : ℕ, IsClosed (C k) := fun k ↦
      (isClosed_discrete {g : Fin k → ℕ |
        zip3Nat (seqPrefix x k) (seqPrefix α k) (List.ofFn g) ∈ T₀}).preimage
          (continuous_pi fun i ↦ continuous_apply i.1)
    have hC_anti : Antitone C := fun k₁ k₂ hk β hβ ↦ by
      have htake : (zip3Nat (seqPrefix x k₂) (seqPrefix α k₂) (seqPrefix β k₂)).take k₁ =
          zip3Nat (seqPrefix x k₁) (seqPrefix α k₁) (seqPrefix β k₁) := by
        rw [← zip3Nat_take, take_seqPrefix, take_seqPrefix, take_seqPrefix, Nat.min_eq_left hk]
      rw [mem_ofPred_eq, ← htake]
      exact Tree.mem_of_prefix (List.take_prefix k₁ _) hβ
    have hKC_ne : ∀ k : ℕ, (Box ∩ C k).Nonempty := fun k ↦ by
      obtain ⟨w, hwlen, hwle, hmem⟩ := (aliveAt_eq_true_iff T₀ _ _ _).mp (hall k)
      have hwlen' : w.length = k := hwlen.trans (length_seqPrefix b k)
      let β₀ : ℕ → ℕ := fun i ↦ if hi : i < w.length then w[i] else 0
      have hβ₀_box : β₀ ∈ Box := fun i _ ↦ by
        simp only [Finset.coe_Iic, mem_Iic, β₀]
        split_ifs with hi
        · have hs : i < (seqPrefix b k).length := by simp [hwlen'.symm ▸ hi]
          exact getElem_seqPrefix b k i hs ▸ hwle i hi hs
        · exact Nat.zero_le _
      have hpref : seqPrefix β₀ k = w :=
        List.ext_getElem (by simp [hwlen']) fun i hi₁ hi₂ ↦ by simp [β₀, hi₂]
      exact ⟨β₀, hβ₀_box, by simpa [C, hpref] using hmem⟩
    have hInter_ne : (Box ∩ ⋂ k : ℕ, C k).Nonempty := by
      by_contra hEmpty
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hEmpty
      obtain ⟨t, ht⟩ := hBox_compact.elim_finite_subfamily_closed C hC_closed hEmpty
      obtain ⟨β, hβBox, hβM⟩ := hKC_ne (t.sup id)
      exact Set.disjoint_left.mp ht hβBox
        (mem_iInter₂.mpr fun k hkt ↦ hC_anti (Finset.le_sup (f := id) hkt) hβM)
    obtain ⟨β, hβBox, hβC⟩ := hInter_ne
    exact ⟨β, fun i ↦ by simpa [Box, Finset.coe_Iic] using hβBox i (mem_univ i),
      fun k ↦ mem_iInter.mp hβC k⟩
  · rintro ⟨β, hβ_le, hβ_mem⟩ k
    exact (aliveAt_eq_true_iff T₀ _ _ _).mpr
      ⟨seqPrefix β k, by simp, fun i _ _ ↦ by simpa using hβ_le i, hβ_mem k⟩

end MarconeBoundedBranchKonig

section MarconeBBRHardness

open Set

private def lastElemZero (s : List ℕ) : ℕ :=
  if h : 0 < s.length then s[s.length - 1] else 0

private lemma le_getElem_of_pairwise_lt {s : List ℕ} (hs : s.Pairwise (· < ·)) :
    ∀ (i : ℕ) (hi : i < s.length), i ≤ s[i]
  | 0, _ => Nat.zero_le _
  | i + 1, hi => by
    have hi₀ : i < s.length := Nat.lt_of_succ_lt hi
    have hlt := List.pairwise_iff_getElem.mp hs i (i + 1) hi₀ hi (Nat.lt_succ_self i)
    exact Nat.succ_le_of_lt ((le_getElem_of_pairwise_lt hs i hi₀).trans_lt hlt)

private noncomputable def isMinDeadPrefix (T₀ : tree ℕ) (u : List ℕ) (p : List ℕ × List ℕ) :
    Bool :=
  let v := p.1
  let s := p.2
  let k := s.length - 2
  decide (2 ≤ s.length) && decide (s.Pairwise (· < ·)) &&
    decide (v.length = lastElemZero s + 1) && !aliveAt T₀ u (v.take k) (s.take k) &&
    (List.range k).all fun j ↦ aliveAt T₀ (u.take j) (v.take j) (s.take j)

private noncomputable def isMinDead (T₀ : tree ℕ) (x : ℕ → ℕ) (p : List ℕ × List ℕ) : Bool :=
  isMinDeadPrefix T₀ (seqPrefix x (p.2.length - 2)) p

private lemma continuous_isMinDead (T₀ : tree ℕ) (p : List ℕ × List ℕ) :
    Continuous (fun x : ℕ → ℕ ↦ isMinDead T₀ x p) :=
  (continuous_of_discreteTopology
    (f := fun f : Fin (p.2.length - 2) → ℕ ↦ isMinDeadPrefix T₀ (List.ofFn f) p)).comp
    (continuous_pi fun i ↦ continuous_apply i.1)

private noncomputable def activeDeadNode (T₀ : tree ℕ) (x : ℕ → ℕ) (m : ℕ) :
    Option (List ℕ × List ℕ) :=
  match Encodable.decode₂ (List ℕ × List ℕ) m with
  | some p => if isMinDead T₀ x p then some p else none
  | none => none

private lemma activeDeadNode_encode_of_true {T₀ : tree ℕ} {x : ℕ → ℕ} {p : List ℕ × List ℕ}
    (hp : isMinDead T₀ x p = true) :
    activeDeadNode T₀ x (Encodable.encode p) = some p := by
  simp [activeDeadNode, hp]

private lemma encode_eq_and_true_of_activeDeadNode_eq_some {T₀ : tree ℕ} {x : ℕ → ℕ} {m : ℕ}
    {p : List ℕ × List ℕ} (h : activeDeadNode T₀ x m = some p) :
    Encodable.encode p = m ∧ isMinDead T₀ x p = true := by
  dsimp only [activeDeadNode] at h
  cases hdec : Encodable.decode₂ (List ℕ × List ℕ) m with
  | none => simp [hdec] at h
  | some q =>
    simp only [hdec] at h
    split_ifs at h with hq
    cases h
    exact ⟨Encodable.decode₂_eq_some.mp hdec, hq⟩

private def badDeadStep (p₁ p₂ : List ℕ × List ℕ) : Bool :=
  decide (p₁.1 <+: p₂.1 ∧ p₁.1.length < p₂.1.length ∧ p₁.2.tail <+: p₂.2)

private noncomputable def deadBoolRel (T₀ : tree ℕ) (x : ℕ → ℕ) (mn : ℕ × ℕ) : Bool :=
  match activeDeadNode T₀ x mn.1, activeDeadNode T₀ x mn.2 with
  | none, none => decide (mn.1 ≤ mn.2)
  | none, some _ => true
  | some _, none => false
  | some p₁, some p₂ => !badDeadStep p₁ p₂

private lemma deadBoolRel_refl (T₀ : tree ℕ) (x : ℕ → ℕ) (n : ℕ) :
    deadBoolRel T₀ x (n, n) = true := by
  dsimp only [deadBoolRel]
  cases activeDeadNode T₀ x n with
  | none => exact decide_eq_true (le_refl n)
  | some p => simp [badDeadStep]

private noncomputable def deadReflRel (T₀ : tree ℕ) (x : ℕ → ℕ) :
    {P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true} :=
  ⟨deadBoolRel T₀ x, deadBoolRel_refl T₀ x⟩

private lemma continuous_deadReflRel (T₀ : tree ℕ) : Continuous (deadReflRel T₀) := by
  refine (continuous_pi fun mn ↦ ?_).subtype_mk _
  let bDead (m : ℕ) (x : ℕ → ℕ) : Bool :=
    match Encodable.decode₂ (List ℕ × List ℕ) m with
    | some p => isMinDead T₀ x p
    | none => false
  have hb_cont : ∀ m : ℕ, Continuous (bDead m) := fun m ↦ by
    dsimp only [bDead]
    cases Encodable.decode₂ (List ℕ × List ℕ) m with
    | none => exact continuous_const
    | some p => exact continuous_isMinDead T₀ p
  let optDead (m : ℕ) (b : Bool) : Option (List ℕ × List ℕ) :=
    match Encodable.decode₂ (List ℕ × List ℕ) m with
    | some p => if b then some p else none
    | none => none
  have hopt : ∀ (m : ℕ) (x : ℕ → ℕ), activeDeadNode T₀ x m = optDead m (bDead m x) := fun m x ↦ by
    dsimp only [activeDeadNode, optDead, bDead]
    cases Encodable.decode₂ (List ℕ × List ℕ) m <;> rfl
  let step : Bool × Bool → Bool := fun q ↦
    match optDead mn.1 q.1, optDead mn.2 q.2 with
    | none, none => decide (mn.1 ≤ mn.2)
    | none, some _ => true
    | some _, none => false
    | some p₁, some p₂ => !badDeadStep p₁ p₂
  have heq : (fun x : ℕ → ℕ ↦ deadBoolRel T₀ x mn) =
      step ∘ fun x : ℕ → ℕ ↦ (bDead mn.1 x, bDead mn.2 x) := by
    ext x
    dsimp only [deadBoolRel, step, Function.comp_apply]
    rw [hopt mn.1 x, hopt mn.2 x]
  rw [heq]
  exact (continuous_of_discreteTopology (f := step)).comp ((hb_cont mn.1).prodMk (hb_cont mn.2))

private lemma shiftMap_iterate_appendFinset {s : Finset ℕ} {U : InfSubNat}
    (hsU : FinsetLtInfSub s U) :
    (shiftMap^[s.card]) (InfSubNat.appendFinset s U) = U := by
  let W := InfSubNat.appendFinset s U
  have hs_eq : (s : Set ℕ) = {n : ℕ | n ∈ W ∧ n < W.enum s.card} :=
    isNatInitialSegment_coe_iff_eq_setOf_lt_enum_card.mp
      (InfSubNat.isNatInitialSegment_appendFinset hsU)
  refine SetLike.ext fun n ↦ ?_
  rw [← SetLike.mem_coe, ← ((shiftMap^[s.card]) W).range_enum]
  simp only [Set.mem_range, enum_iterate_shiftMap]
  constructor
  · rintro ⟨i, rfl⟩
    have hge : ¬ W.enum (s.card + i) < W.enum s.card := by rw [W.enum_lt_enum]; omega
    have hnots : W.enum (s.card + i) ∉ (s : Set ℕ) := fun h ↦ hge (hs_eq ▸ h).2
    exact (InfSubNat.mem_appendFinset_iff.mp (W.enum_mem (s.card + i))).resolve_left hnots
  · intro hnU
    have hmemW : n ∈ W := InfSubNat.mem_appendFinset_iff.mpr (Or.inr hnU)
    obtain ⟨j, rfl⟩ := W.mem_iff_exists_enum_eq.mp hmemW
    have hnots : W.enum j ∉ (s : Set ℕ) := fun hns ↦ (hsU _ hns _ hnU).ne rfl
    have hge : s.card ≤ j := by
      by_contra! hlt
      exact hnots (hs_eq.symm ▸ ⟨hmemW, W.enum_lt_enum.mpr hlt⟩)
    exact ⟨j - s.card, congrArg W.enum (by omega)⟩

private lemma eq_univ_of_continuous_shiftInvariant {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {g : InfSubNat → A} (hg : Continuous g)
    (hshift : ∀ X : InfSubNat, g (shiftMap X) = g X) (X : InfSubNat) :
    g X = g InfSubNat.univ := by
  have hiter : ∀ (n : ℕ) (Y : InfSubNat), g ((shiftMap^[n]) Y) = g Y := fun n ↦ by
    induction n with
    | zero => intro Y; rfl
    | succ n ih => intro Y; rw [Function.iterate_succ_apply', hshift, ih]
  have hOpen : IsOpen (g ⁻¹' {g InfSubNat.univ}) := (isOpen_discrete _).preimage hg
  obtain ⟨m, -, hm_sub⟩ := hOpen.exists_initialFinset_infSubCylinder_subset rfl 0
  let s := InfSubNat.univ.initialFinset m
  let M := InfSubNat.univ.enum m
  let X' := (shiftMap^[M]) X
  have hsX' : FinsetLtInfSub s X' := fun a ha b hb ↦ by
    have ha_lt : a < M := (InfSubNat.mem_initialFinset.mp ha).2
    have hb_ge : X'.min ≤ b := X'.min_le hb
    have hmin_eq : X'.min = X.enum M := min_iterate_shiftMap X M
    have hM_le : M ≤ X.enum M := X.le_enum M
    omega
  let Y := InfSubNat.appendFinset s X'
  have hgY : g Y = g InfSubNat.univ :=
    hm_sub (mem_infSubCylinder_iff.mpr (InfSubNat.isNatInitialSegment_appendFinset hsX'))
  calc
    g X = g X' := (hiter M X).symm
    _ = g ((shiftMap^[s.card]) Y) := by rw [shiftMap_iterate_appendFinset hsX']
    _ = g Y := hiter s.card Y
    _ = g InfSubNat.univ := hgY

private lemma min_le_of_lt_shiftMap {a : InfSubNat → ℕ}
    (hlt : ∀ X : InfSubNat, a X < a (shiftMap X)) (U : InfSubNat) :
    U.min ≤ a U := by
  have hiter : ∀ (n : ℕ) (W : InfSubNat), a W + n ≤ a ((shiftMap^[n]) W) := fun n ↦ by
    induction n with
    | zero => intro W; simp
    | succ n ih =>
      intro W
      have hstep : a ((shiftMap^[n]) W) < a ((shiftMap^[n + 1]) W) := by
        rw [Function.iterate_succ_apply']
        exact hlt ((shiftMap^[n]) W)
      have hprev := ih W
      omega
  let s := Finset.range U.min
  have hsU : FinsetLtInfSub s U := fun m hm b hb ↦
    (Finset.mem_range.mp hm).trans_le (U.min_le hb)
  have hshiftW : (shiftMap^[s.card]) (InfSubNat.appendFinset s U) = U :=
    shiftMap_iterate_appendFinset hsU
  rw [Finset.card_range] at hshiftW
  have hle := hiter U.min (InfSubNat.appendFinset s U)
  rw [hshiftW] at hle
  omega

private lemma tail_seqPrefix_enum (X : InfSubNat) (k : ℕ) :
    (seqPrefix X.enum (k + 1)).tail = seqPrefix (shiftMap X).enum k :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma eq_true_of_ne_false_bool {b : Bool} (h : b ≠ false) : b = true := by
  cases b
  · exact False.elim (h rfl)
  · rfl

private lemma notMem_bbrSet_deadReflRel_of_forall_not_branch {T₀ : tree ℕ} {x α : ℕ → ℕ}
    (hno : ∀ β : ℕ → ℕ,
      ¬ ∀ k : ℕ, zip3Nat (seqPrefix x k) (seqPrefix α k) (seqPrefix β k) ∈ T₀) :
    deadReflRel T₀ x ∉ bbrSet := by
  classical
  have hex_dead : ∀ X : InfSubNat,
      ∃ k : ℕ, aliveAt T₀ (seqPrefix x k) (seqPrefix α k) (seqPrefix X.enum k) = false := by
    intro X
    by_contra! hall
    obtain ⟨β, -, hβ⟩ := (forall_aliveAt_iff_exists_branch T₀ x α X.enum).mp
      fun k ↦ eq_true_of_ne_false_bool (hall k)
    exact hno β hβ
  let kX : InfSubNat → ℕ := fun X ↦ Nat.find (hex_dead X)
  let nodeX : InfSubNat → List ℕ × List ℕ := fun X ↦
    (seqPrefix α (X.enum (kX X + 1) + 1), seqPrefix X.enum (kX X + 2))
  have hnode_minDead : ∀ X : InfSubNat, isMinDead T₀ x (nodeX X) = true := by
    intro X
    set k := kX X
    have hk_spec : aliveAt T₀ (seqPrefix x k) (seqPrefix α k) (seqPrefix X.enum k) = false :=
      Nat.find_spec (hex_dead X)
    have hk_min : ∀ j < k,
        aliveAt T₀ (seqPrefix x j) (seqPrefix α j) (seqPrefix X.enum j) = true :=
      fun j hj ↦ eq_true_of_ne_false_bool (Nat.find_min (hex_dead X) hj)
    have hpair : (seqPrefix X.enum (k + 2)).Pairwise (· < ·) :=
      List.pairwise_ofFn.mpr fun i j hij ↦ X.enum_lt_enum.mpr hij
    have hlast : lastElemZero (seqPrefix X.enum (k + 2)) = X.enum (k + 1) := by
      simp [lastElemZero]
    have hkle : k ≤ X.enum (k + 1) + 1 := by have := X.le_enum (k + 1); omega
    dsimp only [isMinDead, isMinDeadPrefix, nodeX]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
      decide_eq_true_eq, length_seqPrefix, Nat.add_sub_cancel, take_seqPrefix]
    refine ⟨⟨⟨⟨by omega, hpair⟩, by rw [hlast]⟩, ?_⟩, fun j hj ↦ ?_⟩
    · rw [Nat.min_eq_left hkle, Nat.min_eq_left (by omega : k ≤ k + 2)]
      exact hk_spec
    · rw [Nat.min_eq_left hj.le, Nat.min_eq_left (hj.le.trans hkle),
        Nat.min_eq_left (by omega : j ≤ k + 2)]
      exact hk_min j hj
  have hnode_open : ∀ q : List ℕ × List ℕ, IsOpen (nodeX ⁻¹' {q}) := by
    intro q
    rw [isOpen_iff_forall_mem_open]
    intro X hXq
    rw [mem_preimage, mem_singleton_iff] at hXq
    let m := kX X + 2
    refine ⟨infSubCylinder (X.initialFinset m), ?_, isOpen_infSubCylinder _,
      X.isNatInitialSegment_initialFinset m⟩
    intro Y hY
    rw [mem_preimage, mem_singleton_iff, ← hXq]
    have henum_eq : ∀ i < m, Y.enum i = X.enum i := by
      intro i hi
      have hYs' : IsNatInitialSegment (X.initialFinset m) ↑Y := hY
      rw [isNatInitialSegment_coe_iff_eq_image_enum_Iio, X.card_initialFinset,
        X.coe_initialFinset] at hYs'
      have hfY : StrictMono (fun j : Fin m ↦ Y.enum j.1) := fun a b hab ↦ Y.enum_lt_enum.mpr hab
      have hfX : StrictMono (fun j : Fin m ↦ X.enum j.1) := fun a b hab ↦ X.enum_lt_enum.mpr hab
      have hrange : Set.range (fun j : Fin m ↦ Y.enum j.1) =
          Set.range (fun j : Fin m ↦ X.enum j.1) := by
        ext n
        simpa [Fin.exists_iff] using Set.ext_iff.mp hYs'.symm n
      exact congrFun ((hfY.range_inj_of_wellFoundedLT hfX).mp hrange) ⟨i, hi⟩
    have hpref_eq : ∀ j ≤ kX X + 2, seqPrefix Y.enum j = seqPrefix X.enum j := fun j hj ↦
      List.ext_getElem (by simp) fun i hi₁ _ ↦ by
        rw [getElem_seqPrefix, getElem_seqPrefix]
        exact henum_eq i (by simp at hi₁; omega)
    have hkY_eq : kX Y = kX X := by
      refine le_antisymm (Nat.find_min' (hex_dead Y) ?_) ?_
      · rw [hpref_eq (kX X) (by omega)]
        exact Nat.find_spec (hex_dead X)
      · by_contra! hlt
        have h1 := Nat.find_spec (hex_dead Y)
        rw [hpref_eq (kX Y) (by omega)] at h1
        exact absurd h1 (Nat.find_min (hex_dead X) hlt)
    dsimp only [nodeX]
    rw [hkY_eq, hpref_eq (kX X + 2) le_rfl, henum_eq (kX X + 1) (by omega)]
  have hbad_step : ∀ X : InfSubNat, badDeadStep (nodeX X) (nodeX (shiftMap X)) = true := by
    intro X
    have hk_le : kX X ≤ kX (shiftMap X) := by
      by_contra! hlt
      have hspec := Nat.find_spec (hex_dead (shiftMap X))
      have hmin := eq_true_of_ne_false_bool (Nat.find_min (hex_dead X) hlt)
      have halive : aliveAt T₀ (seqPrefix x (kX (shiftMap X))) (seqPrefix α (kX (shiftMap X)))
          (seqPrefix (shiftMap X).enum (kX (shiftMap X))) = true :=
        aliveAt_mono_bound (by simp) (fun i _ _ ↦ by
          rw [getElem_seqPrefix, getElem_seqPrefix, enum_shiftMap]
          exact (X.enum_lt_enum.mpr (Nat.lt_succ_self i)).le) hmin
      exact Bool.noConfusion (hspec.symm.trans halive)
    have hlt_enum : X.enum (kX X + 1) < (shiftMap X).enum (kX (shiftMap X) + 1) := by
      rw [enum_shiftMap]
      exact X.enum_lt_enum.mpr (by omega)
    dsimp only [badDeadStep, nodeX]
    rw [decide_eq_true_eq]
    refine ⟨seqPrefix_prefix_of_le α (by omega), by simp only [length_seqPrefix]; omega, ?_⟩
    rw [tail_seqPrefix_enum]
    exact seqPrefix_prefix_of_le (shiftMap X).enum (by omega)
  intro hbbr
  rw [mem_bbrSet_iff, isBetterBinaryRelation_iff] at hbbr
  let φ : InfSubNat → ℕ := fun X ↦ Encodable.encode (nodeX X)
  have hφ_open : ∀ m : ℕ, IsOpen (φ ⁻¹' {m}) := fun m ↦ by
    have hpre : φ ⁻¹' {m} =
        ⋃ q ∈ {q : List ℕ × List ℕ | Encodable.encode q = m}, nodeX ⁻¹' {q} := by
      ext X; simp [φ]
    rw [hpre]
    exact isOpen_biUnion fun q _ ↦ hnode_open q
  obtain ⟨X, hX⟩ := hbbr φ hφ_open
  change deadBoolRel T₀ x (φ X, φ (shiftMap X)) = true at hX
  dsimp only [deadBoolRel, φ] at hX
  rw [activeDeadNode_encode_of_true (hnode_minDead X),
    activeDeadNode_encode_of_true (hnode_minDead (shiftMap X))] at hX
  dsimp only at hX
  rw [hbad_step X] at hX
  exact Bool.noConfusion hX

private lemma exists_forall_not_branch_of_notMem_bbrSet {T₀ : tree ℕ} {x : ℕ → ℕ}
    (hnot : deadReflRel T₀ x ∉ bbrSet) :
    ∃ α : ℕ → ℕ, ∀ β : ℕ → ℕ,
      ¬ ∀ k : ℕ, zip3Nat (seqPrefix x k) (seqPrefix α k) (seqPrefix β k) ∈ T₀ := by
  rw [mem_bbrSet_iff, isBetterBinaryRelation_iff] at hnot
  push Not at hnot
  obtain ⟨φ₀, hφ₀_open, hφ₀_bad⟩ := hnot
  have hφ₀_cont : Continuous φ₀ := continuous_discrete_rng.mpr hφ₀_open
  have hact_some : ∀ X : InfSubNat, ∃ p : List ℕ × List ℕ, activeDeadNode T₀ x (φ₀ X) = some p := by
    intro X₀
    cases h0 : activeDeadNode T₀ x (φ₀ X₀) with
    | some p => exact ⟨p, rfl⟩
    | none =>
      exfalso
      have hdesc : ∀ n : ℕ,
          activeDeadNode T₀ x (φ₀ ((shiftMap^[n]) X₀)) = none ∧
            φ₀ ((shiftMap^[n]) X₀) + n ≤ φ₀ X₀ := by
        intro n
        induction n with
        | zero => exact ⟨h0, by simp⟩
        | succ n ih =>
          have hbadY : deadBoolRel T₀ x
              (φ₀ ((shiftMap^[n]) X₀), φ₀ (shiftMap ((shiftMap^[n]) X₀))) = false :=
            Bool.eq_false_iff.mpr (hφ₀_bad ((shiftMap^[n]) X₀))
          dsimp only [deadBoolRel] at hbadY
          rw [ih.1] at hbadY
          cases hSY : activeDeadNode T₀ x (φ₀ (shiftMap ((shiftMap^[n]) X₀))) with
          | some _ => simp [hSY] at hbadY
          | none =>
            simp only [hSY, decide_eq_false_iff_not, not_le] at hbadY
            rw [Function.iterate_succ_apply']
            exact ⟨hSY, by have := ih.2; omega⟩
      have hbadN := (hdesc (φ₀ X₀ + 1)).2
      omega
  let pX : InfSubNat → List ℕ × List ℕ := fun X ↦ Classical.choose (hact_some X)
  have hpX_spec : ∀ X : InfSubNat, activeDeadNode T₀ x (φ₀ X) = some (pX X) :=
    fun X ↦ Classical.choose_spec (hact_some X)
  have hpX_minDead : ∀ X : InfSubNat, isMinDead T₀ x (pX X) = true :=
    fun X ↦ (encode_eq_and_true_of_activeDeadNode_eq_some (hpX_spec X)).2
  have hpX_enc : ∀ X : InfSubNat, Encodable.encode (pX X) = φ₀ X :=
    fun X ↦ (encode_eq_and_true_of_activeDeadNode_eq_some (hpX_spec X)).1
  have hpX_step : ∀ X : InfSubNat,
      (pX X).1 <+: (pX (shiftMap X)).1 ∧
        (pX X).1.length < (pX (shiftMap X)).1.length ∧
        (pX X).2.tail <+: (pX (shiftMap X)).2 := by
    intro X
    have hbadX : deadBoolRel T₀ x (φ₀ X, φ₀ (shiftMap X)) = false :=
      Bool.eq_false_iff.mpr (hφ₀_bad X)
    dsimp only [deadBoolRel] at hbadX
    rw [hpX_spec X, hpX_spec (shiftMap X)] at hbadX
    dsimp only at hbadX
    simpa [badDeadStep] using hbadX
  have hs_len : ∀ X : InfSubNat, 2 ≤ (pX X).2.length := fun X ↦ by
    have hm := hpX_minDead X
    dsimp only [isMinDead, isMinDeadPrefix] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1.1.1.1
  have hs_pair : ∀ X : InfSubNat, (pX X).2.Pairwise (· < ·) := fun X ↦ by
    have hm := hpX_minDead X
    dsimp only [isMinDead, isMinDeadPrefix] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1.1.1.2
  have hv_len_eq : ∀ X : InfSubNat, (pX X).1.length = lastElemZero (pX X).2 + 1 := fun X ↦ by
    have hm := hpX_minDead X
    dsimp only [isMinDead, isMinDeadPrefix] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1.1.2
  have hv_dead : ∀ X : InfSubNat,
      aliveAt T₀ (seqPrefix x ((pX X).2.length - 2))
        ((pX X).1.take ((pX X).2.length - 2)) ((pX X).2.take ((pX X).2.length - 2)) = false :=
    fun X ↦ by
      have hm := hpX_minDead X
      dsimp only [isMinDead, isMinDeadPrefix] at hm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
      exact hm.1.2
  have hv_iter_len : ∀ (n : ℕ) (X : InfSubNat), n < (pX ((shiftMap^[n]) X)).1.length := fun n ↦ by
    induction n with
    | zero => intro X; rw [Function.iterate_zero_apply, hv_len_eq X]; omega
    | succ n ih =>
      intro X
      have h1 := ih X
      have h2 := (hpX_step ((shiftMap^[n]) X)).2.1
      rw [Function.iterate_succ_apply']
      omega
  have hv_iter_pref : ∀ (n : ℕ) (X : InfSubNat), (pX X).1 <+: (pX ((shiftMap^[n]) X)).1 :=
    fun n ↦ by
      induction n with
      | zero => intro X; exact List.prefix_refl _
      | succ n ih =>
        intro X
        rw [Function.iterate_succ_apply']
        exact (ih X).trans (hpX_step ((shiftMap^[n]) X)).1
  have hpref_get : ∀ {u v : List ℕ} (h : u <+: v) {j : ℕ} (hu : j < u.length)
      (hv : j < v.length), u[j]'hu = v[j]'hv := by
    rintro u _ ⟨t, rfl⟩ j hu _
    exact (List.getElem_append_left hu).symm
  let αMap : InfSubNat → ℕ → ℕ := fun X i ↦
    ((pX ((shiftMap^[i]) X)).1)[i]'(hv_iter_len i X)
  have hα_shift : ∀ (i : ℕ) (X : InfSubNat), αMap (shiftMap X) i = αMap X i := by
    intro i X
    dsimp only [αMap]
    have hEq : (shiftMap^[i]) (shiftMap X) = shiftMap ((shiftMap^[i]) X) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hlen' : i < (pX (shiftMap ((shiftMap^[i]) X))).1.length :=
      hEq ▸ hv_iter_len i (shiftMap X)
    have h1 : ((pX ((shiftMap^[i]) (shiftMap X))).1)[i]'(hv_iter_len i (shiftMap X)) =
        ((pX (shiftMap ((shiftMap^[i]) X))).1)[i]'hlen' := by simp [hEq]
    exact h1.trans (hpref_get (hpX_step ((shiftMap^[i]) X)).1 (hv_iter_len i X) hlen').symm
  have hα_cont : ∀ i : ℕ, Continuous (fun X : InfSubNat ↦ αMap X i) := fun i ↦ by
    let decCoord (m : ℕ) : ℕ :=
      match Encodable.decode₂ (List ℕ × List ℕ) m with
      | some p => p.1.getD i 0
      | none => 0
    have hEq : (fun X : InfSubNat ↦ αMap X i) = decCoord ∘ φ₀ ∘ (shiftMap^[i]) := by
      ext X
      dsimp only [αMap, decCoord, Function.comp_apply]
      rw [← hpX_enc ((shiftMap^[i]) X), Encodable.decode₂_encode]
      simp [List.getD_eq_getElem?_getD, hv_iter_len i X]
    rw [hEq]
    exact (continuous_of_discreteTopology (f := decCoord)).comp
      (hφ₀_cont.comp (continuous_shiftMap.iterate i))
  let αStar : ℕ → ℕ := αMap InfSubNat.univ
  have hα_eq : ∀ (X : InfSubNat) (i : ℕ), αMap X i = αStar i :=
    fun X i ↦ eq_univ_of_continuous_shiftInvariant (hα_cont i) (hα_shift i) X
  have hv_eq_seqPrefix : ∀ X : InfSubNat, (pX X).1 = seqPrefix αStar (pX X).1.length := fun X ↦
    List.ext_getElem (by simp) fun j hj₁ _ ↦ by
      rw [getElem_seqPrefix, ← hα_eq X j]
      exact hpref_get (hv_iter_pref j X) hj₁ (hv_iter_len j X)
  let aMap : InfSubNat → ℕ := fun X ↦ ((pX X).2)[0]'(by have := hs_len X; omega)
  have ha_lt_shift : ∀ X : InfSubNat, aMap X < aMap (shiftMap X) := by
    intro X
    have h2 := hs_len X
    have hlen_tail : 0 < (pX X).2.tail.length := by simp; omega
    have hget_shift : aMap (shiftMap X) = ((pX X).2.tail)[0]'hlen_tail :=
      (hpref_get (hpX_step X).2.2 hlen_tail (by have := hs_len (shiftMap X); omega)).symm
    rw [hget_shift, show ((pX X).2.tail)[0]'hlen_tail = ((pX X).2)[1]'(by omega) by simp]
    exact List.pairwise_iff_getElem.mp (hs_pair X) 0 1 (by omega) (by omega) Nat.zero_lt_one
  have hs_getElem_eq : ∀ (i : ℕ) (X : InfSubNat) (hi : i < (pX X).2.length),
      ((pX X).2)[i]'hi = aMap ((shiftMap^[i]) X) := fun i ↦ by
    induction i with
    | zero => intro X hi; rfl
    | succ i ih =>
      intro X hi
      have hlen_tail : i < (pX X).2.tail.length := by simp; omega
      have hlen_shift : i < (pX (shiftMap X)).2.length :=
        lt_of_lt_of_le hlen_tail (hpX_step X).2.2.length_le
      rw [show ((pX X).2)[i + 1]'hi = ((pX X).2.tail)[i]'hlen_tail by simp,
        hpref_get (hpX_step X).2.2 hlen_tail hlen_shift, ih (shiftMap X) hlen_shift,
        Function.iterate_succ_apply]
  refine ⟨αStar, fun β hβ ↦ ?_⟩
  let domFn : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup β + n
  have hdom_strict : StrictMono domFn := fun m n hmn ↦ by
    have hsup := Finset.sup_mono (f := β) (Finset.range_mono (by omega : m + 1 ≤ n + 1))
    dsimp only [domFn]; omega
  let X₀ : InfSubNat := InfSubNat.ofStrictMono domFn hdom_strict
  have hβ_le_enum : ∀ i : ℕ, β i ≤ X₀.enum i := fun i ↦ by
    rw [InfSubNat.enum_ofStrictMono]
    have hle_sup := Finset.le_sup (f := β) (Finset.mem_range.mpr (by omega : i < i + 1))
    dsimp only [domFn]; omega
  set k := (pX X₀).2.length - 2
  have hk_dead : aliveAt T₀ (seqPrefix x k) ((pX X₀).1.take k) ((pX X₀).2.take k) = false :=
    hv_dead X₀
  have hlast_ge : k + 1 ≤ lastElemZero (pX X₀).2 := by
    have h2 := hs_len X₀
    have hpos : 0 < (pX X₀).2.length := by omega
    dsimp only [lastElemZero]
    rw [dite_eq_left hpos]
    have hle := le_getElem_of_pairwise_lt (hs_pair X₀) ((pX X₀).2.length - 1) (by omega)
    omega
  have hv_take : (pX X₀).1.take k = seqPrefix αStar k := by
    rw [hv_eq_seqPrefix X₀, take_seqPrefix, Nat.min_eq_left (by rw [hv_len_eq X₀]; omega)]
  have hk_alive : aliveAt T₀ (seqPrefix x k) ((pX X₀).1.take k) ((pX X₀).2.take k) = true := by
    rw [hv_take]
    refine (aliveAt_eq_true_iff T₀ _ _ _).mpr ⟨seqPrefix β k, ?_, ?_, hβ k⟩
    · have := hs_len X₀; simp only [length_seqPrefix, List.length_take]; omega
    · intro i hi _
      have hik : i < k := by simpa using hi
      have his : i < (pX X₀).2.length := by have := hs_len X₀; omega
      rw [getElem_seqPrefix, List.getElem_take, hs_getElem_eq i X₀ his]
      have hmin_le := min_le_of_lt_shiftMap ha_lt_shift ((shiftMap^[i]) X₀)
      rw [min_iterate_shiftMap] at hmin_le
      exact (hβ_le_enum i).trans hmin_le
  exact Bool.noConfusion (hk_dead.symm.trans hk_alive)

private lemma isProjectivePi2Hard_bbrSet_aux : IsProjectivePi2Hard bbrSet := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := (isProjectivePi_succ_iff (n := 1) le_rfl).mp hA
  obtain ⟨F, hF, rfl⟩ := isProjectiveSigma_one_iff_setOf_exists.mp hB
  let e : (((ℕ → ℕ) × (ℕ → ℕ)) × (ℕ → ℕ)) ≃ₜ (ℕ → ℕ) :=
    (baireProdHomeomorph.prodCongr (Homeomorph.refl (ℕ → ℕ))).trans baireProdHomeomorph
  let S : Set (ℕ → ℕ) := e.symm ⁻¹' F
  have hS : IsClosed S := hF.preimage e.symm.continuous
  let T₀ : tree ℕ := Tree.prefixTree S
  have hbodyT₀ : Tree.body T₀ = S := Tree.body_prefixTree_eq_of_isClosed hS
  have hmemF_iff : ∀ x α β : ℕ → ℕ,
      ((x, α), β) ∈ F ↔
        ∀ k : ℕ, zip3Nat (seqPrefix x k) (seqPrefix α k) (seqPrefix β k) ∈ T₀ := by
    intro x α β
    have hmemS : e ((x, α), β) ∈ S ↔ ((x, α), β) ∈ F := by simp [S]
    rw [← hmemS, ← hbodyT₀, Tree.mem_body_iff]
    refine forall_congr' fun k ↦ ?_
    rw [zip3Nat_seqPrefix]
    rfl
  refine ⟨deadReflRel T₀, continuous_deadReflRel T₀, ?_⟩
  ext x
  simp only [mem_preimage, mem_ofPred_eq]
  constructor
  · intro hx_bbr α
    by_contra hno_β
    push Not at hno_β
    exact notMem_bbrSet_deadReflRel_of_forall_not_branch
      (fun β ↦ (hmemF_iff x α β).not.mp (hno_β β)) hx_bbr
  · intro hxA
    by_contra hnot_bbr
    obtain ⟨α, hα⟩ := exists_forall_not_branch_of_notMem_bbrSet hnot_bbr
    obtain ⟨β, hβF⟩ := hxA α
    exact hα β ((hmemF_iff x α β).mp hβF)

end MarconeBBRHardness

section MarconeHardness

/-- **Marcone's $\boldsymbol{\Pi}^1_2$-Hardness Theorem** (Marcone 1995, *Math. Logic Quart.* 41,
373–383): the set `bqoSet` of better-quasi-orders on $\mathbb{N}$ is $\boldsymbol{\Pi}^1_2$-hard in
the compact Polish space `NatQuasiOrder`. -/
theorem marcone_isProjectivePi2Hard_bqoSet : IsProjectivePi2Hard bqoSet :=
  isProjectivePiHard_bqoSet_of_bbrSet isProjectivePi2Hard_bbrSet_aux

/-- **Marcone's $\boldsymbol{\Pi}^1_2$-Completeness Theorem for `bqoSet`** (Marcone 1995):
`bqoSet` is $\boldsymbol{\Pi}^1_2$-complete in `NatQuasiOrder`. -/
theorem isProjectivePi2Complete_bqoSet : IsProjectivePi2Complete bqoSet :=
  ⟨isProjectivePi_two_bqoSet, marcone_isProjectivePi2Hard_bqoSet⟩

/-- `bqoSet` does not belong to $\boldsymbol{\Sigma}^1_2(\mathrm{NatQuasiOrder})$. -/
theorem not_isProjectiveSigma_two_bqoSet : ¬ IsProjectiveSigma 2 bqoSet :=
  isProjectivePi2Complete_bqoSet.not_isProjectiveSigma_two

/-- `bqoSet` does not belong to $\boldsymbol{\Delta}^1_2(\mathrm{NatQuasiOrder})$. -/
theorem not_isProjectiveDelta_two_bqoSet : ¬ IsProjectiveDelta 2 bqoSet :=
  IsProjectivePiComplete.not_isProjectiveDelta isProjectivePi2Complete_bqoSet

/-- **Marcone's $\boldsymbol{\Pi}^1_2$-Hardness Theorem for `bbrSet`** (Marcone 1994; Marcone 1995):
the set `bbrSet` of better-binary-relations on $\mathbb{N}$ is $\boldsymbol{\Pi}^1_2$-hard in
`{P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}`. -/
theorem isProjectivePi2Hard_bbrSet : IsProjectivePi2Hard bbrSet :=
  marcone_isProjectivePi2Hard_bqoSet.bbrSet_of_bqoSet

/-- **Marcone's $\boldsymbol{\Pi}^1_2$-Completeness Theorem for `bbrSet`** (Marcone 1994; Marcone
1995): `bbrSet` is $\boldsymbol{\Pi}^1_2$-complete in
`{P : ℕ × ℕ → Bool // ∀ n : ℕ, P (n, n) = true}`. -/
theorem isProjectivePi2Complete_bbrSet : IsProjectivePi2Complete bbrSet :=
  ⟨isProjectivePi_two_bbrSet, isProjectivePi2Hard_bbrSet⟩

/-- `bbrSet` does not belong to
$\boldsymbol{\Sigma}^1_2(\{P : \mathbb{N} \times \mathbb{N} \to \mathrm{Bool} \mid \forall n,\;
P(n, n) = \mathrm{true}\})$. -/
theorem not_isProjectiveSigma_two_bbrSet : ¬ IsProjectiveSigma 2 bbrSet :=
  isProjectivePi2Complete_bbrSet.not_isProjectiveSigma_two

/-- `bbrSet` does not belong to
$\boldsymbol{\Delta}^1_2(\{P : \mathbb{N} \times \mathbb{N} \to \mathrm{Bool} \mid \forall n,\;
P(n, n) = \mathrm{true}\})$. -/
theorem not_isProjectiveDelta_two_bbrSet : ¬ IsProjectiveDelta 2 bbrSet :=
  IsProjectivePiComplete.not_isProjectiveDelta isProjectivePi2Complete_bbrSet

end MarconeHardness

end Descriptive
