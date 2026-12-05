module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.SymbolicDynamics.WangShift.Morphism
public import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.Hausdorff

/-!
# Multidimensional Marker Sets and Marker Desubstitution

Develops the `d`-dimensional theory of marker sets and marker desubstitution for subshifts over
`ℤ^d` (Labbé, 2019, 2021): merging each marker hyperplane with its adjacent non-marker layer on
the right or left yields a closed, shift-invariant preimage subshift and a positive, injective,
recognizable substitution rule whose shift closure recovers `X` under standard Lean axioms.

## Main definitions

* `PaperLib.SymbolicDynamics.FullShift.IsMarkerSet`: directional marker subsets of an alphabet.
* `PaperLib.SymbolicDynamics.FullShift.WordRule.preimageSubshift`, `markerWord1`, `markerWord2`:
  preimage subshifts under `d`-dimensional word rules and `1 × 1`/`1 × 2` marker words.
* `PaperLib.SymbolicDynamics.FullShift.MarkerRightAlphabet`, `markerRightRule`,
  `markerRightSubshift`, `MarkerLeftAlphabet`, `markerLeftRule`, `markerLeftSubshift`: right and
  left marker desubstitution alphabets, rules, and preimage subshifts.
* `PaperLib.SymbolicDynamics.FullShift.altColSubshift`, `altColConfig`, `constTrueSubshift`:
  alternating-column and constant-true witnesses.

## Main results

* `PaperLib.SymbolicDynamics.FullShift.IsMarkerSet.layer_iff`,
  `PaperLib.SymbolicDynamics.FullShift.IsMarkerSet.not_mem_add_single`,
  `PaperLib.SymbolicDynamics.FullShift.IsMarkerSet.ssubset_univ`: layer invariance, non-adjacency,
  and properness of marker sets.
* `PaperLib.SymbolicDynamics.FullShift.exists_markerDesubstitution_right`,
  `PaperLib.SymbolicDynamics.FullShift.exists_markerDesubstitution_left`: right and left
  multidimensional marker desubstitution theorems.
* `PaperLib.SymbolicDynamics.FullShift.isMarkerSet_altColSubshift`,
  `PaperLib.SymbolicDynamics.FullShift.not_isMarkerSet_constTrueSubshift`: positive and negative
  witnesses.

## References

* N. Pytheas Fogg, *Substitutions in Dynamics, Arithmetics and Combinatorics*, Lecture Notes in
  Math. **1794**, Springer, 2002, doi:10.1007/b13861.
* S. Labbé, *Substitutive structure of Jeandel–Rao aperiodic tilings*, Discrete Comput. Geom.
  **65** (2021), 800–855, doi:10.1007/s00454-019-00153-3.

## Tags

symbolic dynamics, marker set, marker desubstitution, multidimensional subshift, recognizability
-/

public section

open Set _root_.SymbolicDynamics.FullShift

namespace PaperLib.SymbolicDynamics.FullShift

/-! ### 1. Marker Sets -/
section MarkerSet
variable {d : ℕ} {α : Type*}
/-- A subset `M ⊆ α` is a **marker set** for `X ⊆ α^(ℤ^d)` in direction `i : Fin d` if `M` is
nonempty and, for every `w ∈ X`, there exists `P ⊆ ℤ` with no two consecutive integers
(`∀ a ∈ P, ∀ b ∈ P, b - a ≠ 1`) such that `w n ∈ M ↔ n i ∈ P` for all `n`. -/
@[expose] def IsMarkerSet (X : Set ((Fin d → ℤ) → α)) (i : Fin d) (M : Set α) : Prop :=
  M.Nonempty ∧
    ∀ w ∈ X, ∃ P : Set ℤ, (∀ n : Fin d → ℤ, w n ∈ M ↔ n i ∈ P) ∧ ∀ a ∈ P, ∀ b ∈ P, b - a ≠ 1

/-- Definitional expansion of `IsMarkerSet`. -/
theorem isMarkerSet_def (X : Set ((Fin d → ℤ) → α)) (i : Fin d) (M : Set α) :
    IsMarkerSet X i M = (M.Nonempty ∧ ∀ w ∈ X, ∃ P : Set ℤ,
      (∀ n : Fin d → ℤ, w n ∈ M ↔ n i ∈ P) ∧ ∀ a ∈ P, ∀ b ∈ P, b - a ≠ 1) := rfl
section
variable {X : Set ((Fin d → ℤ) → α)} {i : Fin d} {M : Set α}
@[grind =] theorem isMarkerSet_iff : IsMarkerSet X i M ↔ M.Nonempty ∧ ∀ w ∈ X,
    ∃ P : Set ℤ, (∀ n : Fin d → ℤ, w n ∈ M ↔ n i ∈ P) ∧ ∀ a ∈ P, ∀ b ∈ P, b - a ≠ 1 := Iff.rfl

/-- A marker set is nonempty. -/
theorem IsMarkerSet.nonempty (hM : IsMarkerSet X i M) : M.Nonempty := hM.1

/-- Membership in a direction-`i` marker set depends only on the `i`-th coordinate. -/
theorem IsMarkerSet.mem_iff_of_coord_eq (hM : IsMarkerSet X i M) {w : (Fin d → ℤ) → α} (hw : w ∈ X)
    {m n : Fin d → ℤ} (hmn : m i = n i) : w m ∈ M ↔ w n ∈ M := by
  obtain ⟨P, hP, _⟩ := hM.2 w hw; rw [hP m, hP n, hmn]

/-- Membership of `w n` in `M` coincides with membership at `Pi.single i (n i)`. -/
theorem IsMarkerSet.layer_iff (hM : IsMarkerSet X i M) {w : (Fin d → ℤ) → α} (hw : w ∈ X)
    (n : Fin d → ℤ) : w n ∈ M ↔ w (Pi.single i (n i)) ∈ M := hM.mem_iff_of_coord_eq hw (by simp)

/-- No two adjacent layers `n` and `n + Pi.single i 1` along axis `i` both belong to `M`. -/
theorem IsMarkerSet.not_mem_add_single (hM : IsMarkerSet X i M) {w : (Fin d → ℤ) → α} (hw : w ∈ X)
    {n : Fin d → ℤ} (hn : w n ∈ M) : w (n + Pi.single i 1) ∉ M := fun hn1 ↦ by
  obtain ⟨P, hP, hgap⟩ := hM.2 w hw
  exact hgap _ ((hP n).mp hn) _ (by simpa using (hP (n + Pi.single i 1)).mp hn1) (by omega)

/-- No two adjacent layers `n - Pi.single i 1` and `n` along axis `i` both belong to `M`. -/
theorem IsMarkerSet.not_mem_sub_single (hM : IsMarkerSet X i M) {w : (Fin d → ℤ) → α} (hw : w ∈ X)
    {n : Fin d → ℤ} (hn : w n ∈ M) : w (n - Pi.single i 1) ∉ M := fun hn1 ↦ by
  have h := hM.not_mem_add_single hw hn1; rw [sub_add_cancel] at h; exact h hn

/-- A marker set on a nonempty configuration set cannot be the whole alphabet. -/
theorem IsMarkerSet.ne_univ (hX : X.Nonempty) (hM : IsMarkerSet X i M) : M ≠ univ := fun hEq ↦ by
  obtain ⟨w, hw⟩ := hX
  exact hM.not_mem_add_single hw (n := 0) (by rw [hEq]; trivial) (by rw [hEq]; trivial)

/-- A marker set on a nonempty configuration set is a proper subset of `Set.univ`. -/
theorem IsMarkerSet.ssubset_univ (hX : X.Nonempty) (hM : IsMarkerSet X i M) : M ⊂ univ :=
  ssubset_univ_iff.mpr (hM.ne_univ hX)
end
end MarkerSet

/-! ### 2. Closed, Shift-Invariant Preimage Subshift under a Positive Rule -/
section PreimageSubshift
variable {d : ℕ} {α β : Type*} [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace β]

private lemma isClosed_preimageCarrier (rule : WordRule d α β) (hpos : IsPosRule rule)
    (X : Subshift β (Fin d → ℤ)) :
    IsClosed {y : (Fin d → ℤ) → α | ∃ hcomp : IsRuleCompatible rule y,
      rule.applyConfig y (fun _ _ ↦ hpos _ _) hcomp ∈ (X : Set ((Fin d → ℤ) → β))} := by
  classical
  have hstep : ∀ (y : (Fin d → ℤ) → α) (j : Fin d) (n : ℕ),
      (n : ℤ) ≤ axisPartition rule y j (n : ℤ) ∧ axisPartition rule y j (-(n : ℤ)) ≤ -(n : ℤ) := by
    intro y j n; induction n with
    | zero => simp
    | succ n ih =>
      have := Int.natCast_pos.mpr (hpos (y (Pi.single j (n : ℤ))) j)
      have := Int.natCast_pos.mpr (hpos (y (Pi.single j (-(n : ℤ) - 1))) j)
      have hn := axisPartition_add_one rule y j (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at hn
      rw [Nat.cast_succ, axisPartition_add_one, show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring]; omega
  have hag_p : ∀ {y y' : (Fin d → ℤ) → α} (j : Fin d) {B k : ℤ}, -B ≤ k → k ≤ B →
      (∀ s, -B ≤ s → s ≤ B → y' (Pi.single j s) = y (Pi.single j s)) →
      axisPartition rule y' j k = axisPartition rule y j k := by
    intro y y' j B k hk1 hk2 hag; induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [axisPartition_add_one, axisPartition_add_one, ih (by omega) (by omega),
        hag (n : ℤ) (by omega) (by omega)]
    | pred n ih =>
      have h1 := axisPartition_add_one rule y' j (-(n : ℤ) - 1)
      have h2 := axisPartition_add_one rule y j (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h1 h2
      have := ih (by omega) (by omega); rw [hag (-(n : ℤ) - 1) hk1 (by omega)] at h1; omega
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro y hy
  by_cases hcomp : IsRuleCompatible rule y
  · obtain ⟨W, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem X.isClosed (hy ⟨hcomp, ·⟩)
    let hpy : ∀ n j, 0 < (rule (y n)).shape j := fun _ _ ↦ hpos _ _
    let fU (z : Fin d → ℤ) : Finset (Fin d → ℤ) :=
      insert (fun j ↦ partitionCell rule y hpy j (z j)) (Finset.univ.biUnion fun j : Fin d ↦
        (Finset.Icc (-(|z j| + 1)) (|z j| + 1)).image (Pi.single j))
    refine ⟨cylinder (W.biUnion fU) y, fun y' hy' ⟨hcomp', hx'⟩ ↦ hdisj.le_bot ⟨fun z hz ↦ ?_, hx'⟩,
      isOpen_cylinder _ y, fun _ _ ↦ rfl⟩
    have hag : ∀ v ∈ fU z, y' v = y v := fun v hv ↦ hy' v (Finset.mem_biUnion.mpr ⟨z, hz, hv⟩)
    let q : Fin d → ℤ := fun j ↦ partitionCell rule y hpy j (z j)
    have hq_eq : y' q = y q := hag q (Finset.mem_insert_self _ _)
    have hpart : ∀ j, axisPartition rule y' j (q j) = axisPartition rule y j (q j) := fun j ↦ by
      have hsp : axisPartition rule y j (q j) ≤ z j ∧ z j < axisPartition rule y j (q j + 1) :=
        partitionCell_spec _ _ _ _ _
      have hm := axisPartition_strictMono hpy j; have hz0 := axisPartition_zero rule y j
      have hbd : -(|z j| + 1) ≤ q j ∧ q j ≤ |z j| + 1 := by
        by_cases h : 0 ≤ z j
        · have h0 : 0 ≤ q j := by
            have := hm.lt_iff_lt.mp (hz0.symm ▸ lt_of_le_of_lt h hsp.2); omega
          have hge := (hstep y j (q j).toNat).1; rw [Int.toNat_of_nonneg h0] at hge
          have := hge.trans hsp.1; rw [abs_of_nonneg h]; omega
        · have hqneg : q j + 1 ≤ 0 := by
            have := hm.lt_iff_lt.mp (hz0.symm ▸ lt_of_le_of_lt hsp.1 (not_le.mp h)); omega
          have hle := (hstep y j (-(q j + 1)).toNat).2
          rw [show -(((-(q j + 1)).toNat : ℕ) : ℤ) = q j + 1 by omega] at hle
          have := lt_of_lt_of_le hsp.2 hle; rw [abs_of_neg (not_le.mp h)]; omega
      exact hag_p j hbd.1 hbd.2 fun s hs1 hs2 ↦ hag _ (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs1, hs2⟩, rfl⟩⟩))
    let p : ∀ j : Fin d, Fin ((rule (y q)).shape j) := fun j ↦
      ⟨(z j - axisPartition rule y j (q j)).toNat, partitionCell_sub_lt rule y hpy hcomp z j⟩
    have hz_eq : ∀ j, z j = axisPartition rule y j (q j) + (p j).1 := fun j ↦ by
      have h1 := (partitionCell_spec rule y hpy j (z j)).1; dsimp only [p, q] at h1 ⊢; omega
    let p' : ∀ j, Fin ((rule (y' q)).shape j) := fun j ↦ ⟨(p j).1, hq_eq.symm ▸ (p j).2⟩
    rw [rule.applyConfig_eq_entry y' (fun _ _ ↦ hpos _ _) hcomp' q p' (z := z)
        (fun j ↦ hpart j ▸ hz_eq j), rule.applyConfig_eq_entry y hpy hcomp q p hz_eq]
    exact (fun (a b : α) (hab : a = b) (r : ∀ j, Fin ((rule a).shape j)) ↦ by subst hab; rfl :
      ∀ a b (hab : a = b) r, (rule a).entry r = (rule b).entry fun j ↦ ⟨(r j).1, hab ▸ (r j).2⟩)
      (y' q) (y q) hq_eq p'
  · rw [isRuleCompatible_iff] at hcomp; push Not at hcomp; obtain ⟨n, j₁, j₂, hne, hsh⟩ := hcomp
    refine ⟨cylinder {n, n + Pi.single j₁ 1} y, fun y' hy' ⟨hcomp', _⟩ ↦ ?_,
      isOpen_cylinder _ y, fun _ _ ↦ rfl⟩
    have h3 := hcomp' n j₁ j₂ hne; rw [hy' n (by simp), hy' _ (by simp)] at h3; exact hsh h3

/-- The preimage subshift of `X : Subshift β (Fin d → ℤ)` under a positive substitution rule
`rule : WordRule d α β` over a discrete source alphabet `α`. -/
noncomputable def WordRule.preimageSubshift (rule : WordRule d α β) (hpos : IsPosRule rule)
    (X : Subshift β (Fin d → ℤ)) : Subshift α (Fin d → ℤ) where
  carrier := {y | ∃ hcomp : IsRuleCompatible rule y,
    rule.applyConfig y (fun _ _ ↦ hpos _ _) hcomp ∈ (X : Set ((Fin d → ℤ) → β))}
  isClosed := isClosed_preimageCarrier rule hpos X
  mapsTo g y := fun ⟨hcomp, hyX⟩ ↦ by
    refine ⟨hcomp.shift g, ?_⟩; let hpy : ∀ n j, 0 < (rule (y n)).shape j := fun _ _ ↦ hpos _ _
    let w : Fin d → ℤ := fun j ↦ axisPartition rule y j (g j)
    have hsh := rule.shift_applyConfig y hpy hcomp w
    have hq : (fun j ↦ partitionCell rule y hpy j (w j)) = g := funext fun j ↦
      axisPartition_cell_unique hpy (partitionCell_spec rule y hpy j (w j)) ⟨le_rfl, by
        dsimp only [w]; rw [axisPartition_add_one]
        have := Int.natCast_pos.mpr (hpos (y (Pi.single j (g j))) j); omega⟩
    have hr : (fun j ↦ w j - axisPartition rule y j (partitionCell rule y hpy j (w j))) = 0 :=
      funext fun j ↦ by rw [congrFun hq j]; dsimp only [w]; simp
    dsimp only at hsh; rw [hr, shift_zero] at hsh
    have hcongr : ∀ {y₁ y₂ : (Fin d → ℤ) → α} (_ : y₁ = y₂) (hp₁ : ∀ n j, 0 < (rule (y₁ n)).shape j)
        hc₁ (hp₂ : ∀ n j, 0 < (rule (y₂ n)).shape j) hc₂,
        rule.applyConfig y₁ hp₁ hc₁ = rule.applyConfig y₂ hp₂ hc₂ := by
      rintro y₁ y₂ rfl hp₁ hc₁ _ _; rfl
    rw [← hsh.trans (hcongr (congrArg (fun q' ↦ shift q' y) hq) _ _ _ _)]; exact X.mapsTo w hyX

/-- Carrier formula for `WordRule.preimageSubshift`. -/
theorem WordRule.preimageSubshift_def (rule : WordRule d α β) (hpos : IsPosRule rule)
    (X : Subshift β (Fin d → ℤ)) : (rule.preimageSubshift hpos X).carrier = {y | ∃ hcomp :
      IsRuleCompatible rule y, rule.applyConfig y (fun _ _ ↦ hpos _ _) hcomp ∈ (X : Set _)} := by
  rfl

@[simp, norm_cast] theorem WordRule.coe_preimageSubshift (rule : WordRule d α β)
    (hpos : IsPosRule rule) (X : Subshift β (Fin d → ℤ)) :
    ((rule.preimageSubshift hpos X : Subshift α (Fin d → ℤ)) : Set ((Fin d → ℤ) → α)) =
      {y | ∃ hcomp : IsRuleCompatible rule y,
        rule.applyConfig y (fun _ _ ↦ hpos _ _) hcomp ∈ (X : Set ((Fin d → ℤ) → β))} := by rfl

@[grind =] theorem WordRule.mem_preimageSubshift_iff {rule : WordRule d α β}
    {hpos : IsPosRule rule} {X : Subshift β (Fin d → ℤ)} {y : (Fin d → ℤ) → α} :
    y ∈ rule.preimageSubshift hpos X ↔ ∃ hcomp : IsRuleCompatible rule y,
      rule.applyConfig y (fun _ _ ↦ hpos _ _) hcomp ∈ (X : Set ((Fin d → ℤ) → β)) := by rfl

/-- Every configuration in `rule.preimageSubshift hpos X` is compatible with `rule`. -/
theorem WordRule.isRuleCompatible_of_mem_preimageSubshift {rule : WordRule d α β}
    {hpos : IsPosRule rule} {X : Subshift β (Fin d → ℤ)} {y : (Fin d → ℤ) → α}
    (hy : y ∈ rule.preimageSubshift hpos X) : IsRuleCompatible rule y := hy.1

/-- The shift closure of `rule.preimageSubshift hpos X` under `rule` is contained in `X`. -/
theorem WordRule.shiftClosure_preimageSubshift_subset (rule : WordRule d α β)
    (hpos : IsPosRule rule) (X : Subshift β (Fin d → ℤ)) :
    rule.shiftClosure (rule.preimageSubshift hpos X : Set ((Fin d → ℤ) → α)) ⊆
      (X : Set ((Fin d → ℤ) → β)) := by rintro _ ⟨y, ⟨_, hyX⟩, _, _, k, rfl⟩; exact X.mapsTo k hyX
end PreimageSubshift

/-! ### 3. Marker Words and Gap-At-Most-2 Desubstitution Engine -/
section Gap2Engine
variable {d : ℕ} {α : Type*}
/-- The `1 × ⋯ × 1` `d`-dimensional word containing the single letter `a`. -/
@[expose] def markerWord1 (a : α) : WordND d α := ⟨fun _ ↦ 1, fun _ ↦ a⟩

/-- Definitional expansion of `markerWord1`. -/
theorem markerWord1_def (a : α) : markerWord1 (d := d) a = ⟨fun _ ↦ 1, fun _ ↦ a⟩ := rfl

@[simp, grind =] theorem shape_markerWord1 (a : α) (j : Fin d) :
    (markerWord1 (d := d) a).shape j = 1 := rfl

@[simp, grind =] theorem entry_markerWord1 (a : α)
    (p : ∀ j : Fin d, Fin ((markerWord1 (d := d) a).shape j)) :
    (markerWord1 (d := d) a).entry p = a := rfl

/-- The `d`-dimensional domino word of length `2` along axis `i` (entry `a` at `0`, `b` at `1`)
and length `1` along every other axis `j ≠ i`. -/
@[expose] def markerWord2 (i : Fin d) (a b : α) : WordND d α :=
  ⟨Function.update (fun _ ↦ 1) i 2, fun p ↦ if (p i).1 = 0 then a else b⟩

/-- Definitional expansion of `markerWord2`. -/
theorem markerWord2_def (i : Fin d) (a b : α) :
    markerWord2 i a b = ⟨Function.update (fun _ ↦ 1) i 2, fun p ↦ if (p i).1 = 0 then a else b⟩ :=
  rfl

@[simp, grind =] theorem shape_markerWord2_self (i : Fin d) (a b : α) :
    (markerWord2 i a b).shape i = 2 := by simp [markerWord2]

@[simp, grind =] theorem shape_markerWord2_ne {i j : Fin d} (hj : j ≠ i) (a b : α) :
    (markerWord2 i a b).shape j = 1 := by simp [markerWord2, hj]

/-- Entry of `markerWord2 i a b` at axis-`i` coordinate `0`. -/
theorem entry_markerWord2_zero (i : Fin d) (a b : α)
    (p : ∀ j : Fin d, Fin ((markerWord2 i a b).shape j)) (hp : (p i).1 = 0) :
    (markerWord2 i a b).entry p = a := by simp [markerWord2, hp]

/-- Entry of `markerWord2 i a b` at axis-`i` coordinate `1`. -/
theorem entry_markerWord2_one (i : Fin d) (a b : α)
    (p : ∀ j : Fin d, Fin ((markerWord2 i a b).shape j)) (hp : (p i).1 = 1) :
    (markerWord2 i a b).entry p = b := by simp [markerWord2, hp]

/-- `markerWord2 i a b` is the axis-`i` concatenation of `markerWord1 a` and `markerWord1 b`. -/
theorem markerWord2_eq_concat (i : Fin d) (a b : α) :
    markerWord2 i a b = (markerWord1 (d := d) a).concat i
      (show ∀ j ≠ i, (markerWord1 (d := d) a).shape j = (markerWord1 (d := d) b).shape j from
        fun _ _ ↦ rfl) := by
  refine WordND.ext_of_shape (funext fun j ↦ by by_cases hj : j = i <;> simp [hj]) fun p ↦ ?_
  by_cases hp : (p i).1 = 0
  · rw [entry_markerWord2_zero i a b p hp, WordND.entry_concat_lt i _ _ (by simp [hp])]; rfl
  · have : (p i).1 < 2 := by simpa only [shape_markerWord2_self] using (p i).2
    rw [entry_markerWord2_one i a b p (by omega),
      WordND.entry_concat_ge i _ _ (by simp; omega)]; rfl

private lemma entry_eq_of_markerWord1 {u : WordND d α} {a : α} (h : u = markerWord1 a)
    (p : ∀ j, Fin (u.shape j)) : u.entry p = a := by subst h; rfl

private lemma entry_eq_of_markerWord2 {u : WordND d α} {i : Fin d} {a b : α}
    (h : u = markerWord2 i a b) (p : ∀ j, Fin (u.shape j)) :
    u.entry p = if (p i).1 = 0 then a else b := by subst h; rfl

private lemma markerWord1_inj {a b : α} (h : markerWord1 (d := d) a = markerWord1 (d := d) b) :
    a = b := congrFun (eq_of_heq (WordND.mk.inj h).2) fun _ ↦ ⟨0, Nat.zero_lt_one⟩

private lemma markerWord2_inj {i : Fin d} {a₁ b₁ a₂ b₂ : α}
    (h : markerWord2 i a₁ b₁ = markerWord2 i a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  let he := eq_of_heq (WordND.mk.inj h).2
  ⟨by simpa using congrFun he fun j ↦ ⟨0, by by_cases hj : j = i <;> simp [hj]⟩,
   by simpa using congrFun he fun j ↦
     if hj : j = i then ⟨1, by subst hj; simp⟩ else ⟨0, by simp [hj]⟩⟩

private noncomputable def gap2Next (S : Set ℤ) (k : ℤ) : ℤ :=
  @ite _ (k + 1 ∈ S) (Classical.propDecidable _) (k + 1) (k + 2)

private noncomputable def gap2Prev (S : Set ℤ) (k : ℤ) : ℤ :=
  @ite _ (k - 1 ∈ S) (Classical.propDecidable _) (k - 1) (k - 2)

private noncomputable def gap2Enum (S : Set ℤ) : ℤ → ℤ
  | Int.ofNat n => (gap2Next S)^[n] (@ite _ (0 ∈ S) (Classical.propDecidable _) 0 (-1))
  | Int.negSucc n => (gap2Prev S)^[n + 1] (@ite _ (0 ∈ S) (Classical.propDecidable _) 0 (-1))

private lemma gap2Enum_spec {S : Set ℤ} (hS : ∀ k : ℤ, k ∈ S ∨ k + 1 ∈ S) :
    (∀ t, gap2Enum S t ∈ S) ∧ (∀ t, gap2Enum S (t + 1) = gap2Next S (gap2Enum S t)) ∧
      (gap2Enum S 0 ≤ 0 ∧ 0 < gap2Enum S 1) := by
  classical
  have hN : ∀ k, gap2Next S k ∈ S := fun k ↦ by
    dsimp only [gap2Next]; split_ifs with h1; · exact h1
    · exact (hS (k + 1)).elim (absurd · h1) fun h ↦ by simpa [add_assoc] using h
  have hP : ∀ k, gap2Prev S k ∈ S := fun k ↦ by
    dsimp only [gap2Prev]; split_ifs with h1; · exact h1
    · exact (hS (k - 2)).elim id fun h ↦ absurd (by rwa [show k - 2 + 1 = k - 1 by omega] at h) h1
  have hNP : ∀ {k}, k ∈ S → gap2Next S (gap2Prev S k) = k := fun {k} hk ↦ by
    dsimp only [gap2Next, gap2Prev]; split_ifs with h1 h2 h3 <;> try omega
    · rw [show k - 1 + 1 = k by omega] at h2; exact absurd hk h2
    · rw [show k - 2 + 1 = k - 1 by omega] at h3; exact absurd h3 h1
  have hB : (@ite _ (0 ∈ S) (Classical.propDecidable _) (0 : ℤ) (-1)) ∈ S := by
    split_ifs with h0; · exact h0
    · exact (hS (-1)).elim id fun h ↦ absurd (by simpa using h) h0
  have hmem : ∀ t, gap2Enum S t ∈ S
    | Int.ofNat 0 => hB
    | Int.ofNat (n + 1) => by simpa [gap2Enum, Function.iterate_succ_apply'] using hN _
    | Int.negSucc _ => by simpa [gap2Enum, Function.iterate_succ_apply'] using hP _
  have hadd : ∀ t, gap2Enum S (t + 1) = gap2Next S (gap2Enum S t)
    | Int.ofNat n => by
      change gap2Enum S (Int.ofNat (n + 1)) = _; simp [gap2Enum, Function.iterate_succ_apply']
    | Int.negSucc 0 => (hNP hB).symm
    | Int.negSucc (n + 1) => by
      rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n from rfl,
        show gap2Enum S (Int.negSucc (n + 1)) = gap2Prev S (gap2Enum S (Int.negSucc n)) from
          Function.iterate_succ_apply' (gap2Prev S) (n + 1) _]
      exact (hNP (hmem (Int.negSucc n))).symm
  refine ⟨hmem, hadd, ?_⟩; rw [show (1 : ℤ) = 0 + 1 by rfl, hadd 0]
  change (@ite _ (0 ∈ S) (Classical.propDecidable _) (0 : ℤ) (-1)) ≤ 0 ∧
    0 < gap2Next S (@ite _ (0 ∈ S) (Classical.propDecidable _) 0 (-1))
  dsimp only [gap2Next]; by_cases h0 : 0 ∈ S
  · simp only [h0, ↓reduceIte]; split_ifs <;> omega
  · simp only [h0, ↓reduceIte, show (-1 : ℤ) + 1 = 0 by omega]; omega

private lemma axisPartition_eq_id_of_shape_one {β : Type*} {rule : WordRule d α β}
    {y : (Fin d → ℤ) → α} {j : Fin d} (h1 : ∀ a, (rule a).shape j = 1) (t : ℤ) :
    axisPartition rule y j t = t := by
  induction t using Int.induction_on with
  | zero => simp
  | succ n ih => rw [axisPartition_add_one, ih, h1]; omega
  | pred n ih =>
    have h := axisPartition_add_one rule y j (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, h1] at h; omega

private lemma marker_unique_of_range_eq {β : Type*} {rule : WordRule d β α} {i : Fin d}
    (hshape_ne : ∀ c (j : Fin d), j ≠ i → (rule c).shape j = 1) (hinj : Function.Injective rule)
    {w : (Fin d → ℤ) → α} {y₁ y₂ : (Fin d → ℤ) → β} {k₁ k₂ : Fin d → ℤ}
    (hp₁ : IsCenteredPreimage rule w y₁ k₁) (hp₂ : IsCenteredPreimage rule w y₂ k₂)
    (hrange : range (fun t ↦ axisPartition rule y₁ i t - k₁ i) =
      range (fun t ↦ axisPartition rule y₂ i t - k₂ i)) : y₁ = y₂ ∧ k₁ = k₂ := by
  obtain ⟨hpos₁, hcomp₁, hk₁, hw₁⟩ := hp₁; obtain ⟨hpos₂, hcomp₂, hk₂, hw₂⟩ := hp₂
  have hle : ∀ {g₁ g₂ : ℤ → ℤ} {a b : ℤ}, StrictMono g₂ → range g₁ = range g₂ →
      g₁ a < g₂ b → g₁ a ≤ g₂ (b - 1) := fun {g₁ g₂ a b} hg₂ hrg hlt ↦ by
    obtain ⟨c, hc⟩ : g₁ a ∈ range g₂ := hrg ▸ mem_range_self a
    have : c < b := hg₂.lt_iff_lt.mp (hc ▸ hlt); exact hc ▸ hg₂.monotone (by omega)
  have hge : ∀ {g₁ g₂ : ℤ → ℤ} {a b : ℤ}, StrictMono g₂ → range g₁ = range g₂ →
      g₂ b < g₁ a → g₂ (b + 1) ≤ g₁ a := fun {g₁ g₂ a b} hg₂ hrg hlt ↦ by
    obtain ⟨c, hc⟩ : g₁ a ∈ range g₂ := hrg ▸ mem_range_self a
    have : b < c := hg₂.lt_iff_lt.mp (hc ▸ hlt); exact hc ▸ hg₂.monotone (by omega)
  have hf_b : ∀ (y : (Fin d → ℤ) → β) (k : Fin d → ℤ),
      (0 ≤ k i ∧ k i < ((rule (y 0)).shape i : ℤ)) →
      axisPartition rule y i 0 - k i ≤ 0 ∧ 0 < axisPartition rule y i 1 - k i := fun y k hk ↦ by
    rw [axisPartition_zero, show (1 : ℤ) = 0 + 1 by rfl, axisPartition_add_one,
      axisPartition_zero, zero_add, show (Pi.single i (0 : ℤ) : Fin d → ℤ) = 0 by simp]; omega
  let f₁ : ℤ → ℤ := fun t ↦ axisPartition rule y₁ i t - k₁ i
  let f₂ : ℤ → ℤ := fun t ↦ axisPartition rule y₂ i t - k₂ i
  have hfeq : f₁ = f₂ := by
    have hm₁ : StrictMono f₁ := fun _ _ h ↦ sub_lt_sub_right (axisPartition_strictMono hpos₁ i h) _
    have hm₂ : StrictMono f₂ := fun _ _ h ↦ sub_lt_sub_right (axisPartition_strictMono hpos₂ i h) _
    have hb₁ := hf_b y₁ k₁ (hk₁ i); have hb₂ := hf_b y₂ k₂ (hk₂ i)
    funext t; induction t using Int.induction_on with
    | zero =>
      exact le_antisymm
        (by simpa using hle (g₁ := f₁) (g₂ := f₂) hm₂ hrange (lt_of_le_of_lt hb₁.1 hb₂.2))
        (by simpa using hle (g₁ := f₂) (g₂ := f₁) hm₁ hrange.symm (lt_of_le_of_lt hb₂.1 hb₁.2))
    | succ n ih =>
      exact le_antisymm (hge (g₁ := f₂) (g₂ := f₁) hm₁ hrange.symm (ih ▸ hm₂ (lt_add_one (n : ℤ))))
        (hge (g₁ := f₁) (g₂ := f₂) hm₂ hrange (ih ▸ hm₁ (lt_add_one (n : ℤ))))
    | pred n ih =>
      exact le_antisymm (hle (g₁ := f₁) (g₂ := f₂) hm₂ hrange (ih ▸ hm₁ (sub_one_lt (-(n : ℤ)))))
        (hle (g₁ := f₂) (g₂ := f₁) hm₁ hrange.symm (ih ▸ hm₂ (sub_one_lt (-(n : ℤ)))))
  have hkeq : k₁ = k₂ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; have h0 := congrFun hfeq 0; simp only [f₁, f₂, axisPartition_zero] at h0; omega
    · have h1 := hk₁ j; have h2 := hk₂ j; rw [hshape_ne _ j hj] at h1 h2; omega
  have hpart_eq : ∀ j t, axisPartition rule y₁ j t = axisPartition rule y₂ j t := fun j t ↦ by
    by_cases hj : j = i
    · subst hj; have ht := congrFun hfeq t; dsimp only [f₁, f₂] at ht; rw [hkeq] at ht; omega
    · rw [axisPartition_eq_id_of_shape_one (fun c ↦ hshape_ne c j hj),
        axisPartition_eq_id_of_shape_one (fun c ↦ hshape_ne c j hj)]
  refine ⟨funext fun q ↦ hinj ?_, hkeq⟩
  have hsh_eq : (rule (y₁ q)).shape = (rule (y₂ q)).shape := funext fun j ↦ by
    by_cases hj : j = i
    · rw [hj, hcomp₁.shape_eq_single q i, hcomp₂.shape_eq_single q i]
      have ha1 := axisPartition_add_one rule y₁ i (q i)
      have ha2 := axisPartition_add_one rule y₂ i (q i)
      rw [hpart_eq i (q i), hpart_eq i (q i + 1)] at ha1; omega
    · rw [hshape_ne _ j hj, hshape_ne _ j hj]
  refine WordND.ext_of_shape hsh_eq fun p ↦ ?_
  let z : Fin d → ℤ := fun j ↦ axisPartition rule y₁ j (q j) + (p j).1 - k₁ j
  have h1 := rule.applyConfig_eq_entry y₁ hpos₁ hcomp₁ q p (z := k₁ + z) fun j ↦ by
    change k₁ j + z j = _; dsimp only [z]; omega
  have h2 := rule.applyConfig_eq_entry y₂ hpos₂ hcomp₂ q
    (fun j ↦ (p j).cast (congrFun hsh_eq j)) (z := k₂ + z) fun j ↦ by
    change k₂ j + z j = _; dsimp only [z]; rw [← hpart_eq j (q j), hkeq]; simp
  have hwz := congrFun (hw₁.symm.trans hw₂) z; simp only [shift_apply] at hwz
  exact h1.symm.trans (hwz.trans h2)

private lemma gap2_desubstitution {β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [DiscreteTopology β] {rule : WordRule d β α} {hpos : IsPosRule rule} {i : Fin d}
    (hshape_ne : ∀ c (j : Fin d), j ≠ i → (rule c).shape j = 1) (hinj : Function.Injective rule)
    (X : Subshift α (Fin d → ℤ))
    (hcent_data : ∀ w ∈ (X : Set ((Fin d → ℤ) → α)),
      ∃ (S : Set ℤ) (y : (Fin d → ℤ) → β), (∀ z : ℤ, z ∈ S ∨ z + 1 ∈ S) ∧
        (∀ q, gap2Enum S (q i) + 1 ∈ S →
          rule (y q) = markerWord1 (w (Function.update q i (gap2Enum S (q i))))) ∧
        (∀ q, gap2Enum S (q i) + 1 ∉ S →
          rule (y q) = markerWord2 i (w (Function.update q i (gap2Enum S (q i))))
            (w (Function.update q i (gap2Enum S (q i)) + Pi.single i 1))) ∧
        (∀ y' k', IsCenteredPreimage rule w y' k' →
          range (fun t ↦ axisPartition rule y' i t - k' i) = S)) :
    (∀ y ∈ (rule.preimageSubshift hpos X : Set _), IsRuleCompatible rule y) ∧
      rule.shiftClosure (rule.preimageSubshift hpos X : Set _) = (X : Set _) ∧
      IsRecognizableOn rule (rule.preimageSubshift hpos X : Set _) (X : Set _) := by
  classical
  have hrec : IsRecognizableOn rule (rule.preimageSubshift hpos X : Set _) (X : Set _) := by
    intro w hw; obtain ⟨S, y, hS, hy_inl, hy_inr, hrange⟩ := hcent_data w hw
    obtain ⟨_, hadd, hb0⟩ := gap2Enum_spec hS
    have hshape_i : ∀ q : Fin d → ℤ,
        ((rule (y q)).shape i : ℤ) = gap2Enum S (q i + 1) - gap2Enum S (q i) := fun q ↦ by
      rw [hadd (q i)]; dsimp only [gap2Next]
      by_cases h1 : gap2Enum S (q i) + 1 ∈ S <;> [rw [hy_inl q h1]; rw [hy_inr q h1]] <;> simp [h1]
    have hcomp : IsRuleCompatible rule y := fun n j₁ j₂ hne ↦ by
      by_cases hj₂ : j₂ = i
      · subst hj₂; have h1 := hshape_i n; have h2 := hshape_i (n + Pi.single j₁ 1)
        rw [show (n + (Pi.single j₁ 1 : Fin d → ℤ)) j₂ = n j₂ by simp [hne]] at h2; omega
      · rw [hshape_ne _ j₂ hj₂, hshape_ne _ j₂ hj₂]
    have hpart_i : ∀ t : ℤ, axisPartition rule y i t = gap2Enum S t - gap2Enum S 0 := fun t ↦ by
      induction t using Int.induction_on with
      | zero => simp
      | succ n ih => rw [axisPartition_add_one, ih, hshape_i (Pi.single i (n : ℤ))]; simp
      | pred n ih =>
        have h1 := axisPartition_add_one rule y i (-(n : ℤ) - 1)
        rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, ih,
          hshape_i (Pi.single i (-(n : ℤ) - 1))] at h1
        simp only [Pi.single_eq_same, show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h1; omega
    let k : Fin d → ℤ := Pi.single i (-gap2Enum S 0)
    have hk_bnd : ∀ j : Fin d, 0 ≤ k j ∧ k j < ((rule (y 0)).shape j : ℤ) := fun j ↦ by
      by_cases hj : j = i
      · subst hj; have hs0 := hshape_i 0
        simp only [Pi.zero_apply, zero_add, k, Pi.single_eq_same] at hs0 ⊢; omega
      · simp [k, hj, hshape_ne _ j hj]
    have hpy : ∀ n j, 0 < (rule (y n)).shape j := fun _ _ ↦ hpos _ _
    have hweq : w = shift k (rule.applyConfig y hpy hcomp) := funext fun z ↦ by
      rw [shift_apply]; set t := partitionCell rule y hpy i (k i + z i)
      have hsp : axisPartition rule y i t ≤ k i + z i ∧
          k i + z i < axisPartition rule y i (t + 1) := partitionCell_spec _ _ _ _ _
      simp only [hpart_i, k, Pi.single_eq_same] at hsp
      let q : Fin d → ℤ := Function.update z i t
      have hsh_q : ((rule (y q)).shape i : ℤ) = gap2Enum S (t + 1) - gap2Enum S t := by
        simpa [q] using hshape_i q
      let p : ∀ j : Fin d, Fin ((rule (y q)).shape j) := fun j ↦
        if hj : j = i then (⟨(z i - gap2Enum S t).toNat, by omega⟩ :
          Fin ((rule (y q)).shape i)).cast (congrArg (rule (y q)).shape hj.symm)
        else ⟨0, by rw [hshape_ne _ j hj]; exact Nat.zero_lt_one⟩
      rw [rule.applyConfig_eq_entry y hpy hcomp q p (z := k + z) fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp only [Pi.add_apply, k, Pi.single_eq_same, q, Function.update_self,
            hpart_i, p, ↓reduceDIte, Fin.val_cast]; omega
        · rw [axisPartition_eq_id_of_shape_one (fun c ↦ hshape_ne c j hj)]; simp [k, hj, q, p]]
      have hupd : Function.update q i (gap2Enum S (q i)) = Function.update z i (gap2Enum S t) := by
        ext j; by_cases hj : j = i <;> simp [q, hj]
      have hstep_e := hadd t; dsimp only [gap2Next] at hstep_e
      by_cases h1 : gap2Enum S (q i) + 1 ∈ S
      · have h1' : gap2Enum S t + 1 ∈ S := by simpa [q] using h1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1' h] at hstep_e
        rw [entry_eq_of_markerWord1 (hy_inl q h1) p, hupd,
          show gap2Enum S t = z i by omega, Function.update_eq_self]
      · have h1' : gap2Enum S t + 1 ∉ S := by simpa [q] using h1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1'] at hstep_e
        rw [entry_eq_of_markerWord2 (hy_inr q h1) p, hupd]
        split_ifs with hp0
        · rw [show gap2Enum S t = z i by simp only [p, ↓reduceDIte, Fin.val_cast] at hp0; omega,
            Function.update_eq_self]
        · congr 1; ext j; by_cases hj : j = i
          · simp only [p, ↓reduceDIte, Fin.val_cast] at hp0; simp [hj]; omega
          · simp [hj]
    have hp : IsCenteredPreimage rule w y k := ⟨hpy, hcomp, hk_bnd, hweq⟩
    exact ⟨y, k, ⟨hcomp, by
      rw [show rule.applyConfig y hpy hcomp = shift (-k) w by
        rw [hweq, ← shift_add, add_neg_cancel, shift_zero]]; exact X.mapsTo (-k) hw⟩, hp,
      fun y' k' _ hp' ↦ marker_unique_of_range_eq hshape_ne hinj hp' hp
        ((hrange y' k' hp').trans (hrange y k hp).symm)⟩
  refine ⟨fun _ hy ↦ hy.1, Subset.antisymm (rule.shiftClosure_preimageSubshift_subset hpos X)
    fun w hw ↦ ?_, hrec⟩
  obtain ⟨y, k, hyY, ⟨hpy, hcomp, _, hweq⟩, _⟩ := hrec w hw; exact ⟨y, hyY, hpy, hcomp, k, hweq⟩

private lemma centered_axis_eval {β : Type*} {rule : WordRule d β α} {i : Fin d}
    (hshape_ne : ∀ c (j : Fin d), j ≠ i → (rule c).shape j = 1) {w : (Fin d → ℤ) → α}
    {y : (Fin d → ℤ) → β} {k : Fin d → ℤ} (hp : IsCenteredPreimage rule w y k)
    (z s : ℤ) {r : ℕ} (hr : r < (rule (y (Pi.single i s))).shape i)
    (hpos_eq : k i + z = axisPartition rule y i s + r) :
    ∃ p : ∀ j : Fin d, Fin ((rule (y (Pi.single i s))).shape j),
      (p i).1 = r ∧ w (Pi.single i z) = (rule (y (Pi.single i s))).entry p := by
  obtain ⟨hpos, hcomp, hk, hw⟩ := hp
  have hkj : ∀ j ≠ i, k j = 0 := fun j hj ↦ by have := hk j; rw [hshape_ne _ j hj] at this; omega
  let p : ∀ j : Fin d, Fin ((rule (y (Pi.single i s))).shape j) := fun j ↦
    if hj : j = i then (⟨r, hr⟩ : Fin ((rule (y (Pi.single i s))).shape i)).cast
      (congrArg (rule (y (Pi.single i s))).shape hj.symm)
    else ⟨0, by rw [hshape_ne _ j hj]; exact Nat.zero_lt_one⟩
  refine ⟨p, by simp [p], ?_⟩; rw [hw, shift_apply]
  refine rule.applyConfig_eq_entry y hpos hcomp (Pi.single i s) p fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    simpa only [Pi.add_apply, Pi.single_eq_same, p, ↓reduceDIte, Fin.val_cast] using hpos_eq
  · rw [axisPartition_eq_id_of_shape_one (fun c ↦ hshape_ne c j hj)]; simp [p, hj, hkj j hj]

private lemma mem_range_axisPartition_sub_iff {β : Type*} {rule : WordRule d β α}
    {y : (Fin d → ℤ) → β} (hpos : ∀ n j, 0 < (rule (y n)).shape j) (i : Fin d) (ki z : ℤ) :
    (z ∈ range (fun t ↦ axisPartition rule y i t - ki)) ↔
      ki + z = axisPartition rule y i (partitionCell rule y hpos i (ki + z)) := by
  rw [mem_range]; set t := partitionCell rule y hpos i (ki + z)
  have hsp : axisPartition rule y i t ≤ ki + z ∧ ki + z < axisPartition rule y i (t + 1) :=
    partitionCell_spec _ _ _ _ _
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ⟨t, by omega⟩⟩
  have hst : s = t := axisPartition_cell_unique hpos ⟨by omega, by
    rw [axisPartition_add_one]; have := Int.natCast_pos.mpr (hpos (Pi.single i s) i); omega⟩ hsp
  subst hst; omega
end Gap2Engine

/-! ### 4. Marker Desubstitution on the Right -/
section MarkerRight
variable {d : ℕ} {α : Type*}
/-- The right-marker alphabet `(\alpha \setminus M) \cup ((\alpha \setminus M) \times M)`. -/
abbrev MarkerRightAlphabet (α : Type*) (M : Set α) :=
  {a : α // a ∉ M} ⊕ ({a : α // a ∉ M} × {m : α // m ∈ M})

/-- The `d`-dimensional substitution rule placing markers on the right along axis `i`. -/
@[expose] def markerRightRule (i : Fin d) (M : Set α) : WordRule d (MarkerRightAlphabet α M) α
  | .inl a => markerWord1 a.1 | .inr (a, m) => markerWord2 i a.1 m.1

/-- Definitional expansion of `markerRightRule`. -/
theorem markerRightRule_def (i : Fin d) (M : Set α) (c : MarkerRightAlphabet α M) :
    markerRightRule i M c = match c with
      | .inl a => markerWord1 a.1 | .inr (a, m) => markerWord2 i a.1 m.1 := rfl

@[simp, grind =] theorem markerRightRule_inl (i : Fin d) (M : Set α) (a : {a : α // a ∉ M}) :
    markerRightRule i M (.inl a) = markerWord1 a.1 := rfl

@[simp, grind =] theorem markerRightRule_inr (i : Fin d) (M : Set α) (a : {a : α // a ∉ M})
    (m : {m : α // m ∈ M}) : markerRightRule i M (.inr (a, m)) = markerWord2 i a.1 m.1 := rfl

@[simp, grind =] theorem shape_markerRightRule_ne {i j : Fin d} (hj : j ≠ i) (M : Set α)
    (c : MarkerRightAlphabet α M) : (markerRightRule i M c).shape j = 1 := by
  rcases c with _ | ⟨_, _⟩ <;> simp [hj]

/-- `markerRightRule i M` is a positive substitution rule. -/
theorem isPosRule_markerRightRule (i : Fin d) (M : Set α) : IsPosRule (markerRightRule i M) := by
  rintro (_ | ⟨_, _⟩) j <;> [simp; (by_cases hj : j = i <;> simp [hj])]

/-- `markerRightRule i M` is injective on `MarkerRightAlphabet α M`. -/
theorem markerRightRule_injective (i : Fin d) (M : Set α) :
    Function.Injective (markerRightRule i M)
  | .inl _, .inl _, h => congrArg Sum.inl (Subtype.ext (markerWord1_inj h))
  | .inl _, .inr (_, _), h | .inr (_, _), .inl _, h =>
    absurd (congrArg (fun w ↦ w.shape i) h) (by simp)
  | .inr (_, _), .inr (_, _), h =>
    congrArg Sum.inr (Prod.ext (Subtype.ext (markerWord2_inj h).1)
      (Subtype.ext (markerWord2_inj h).2))

/-- Every image under `markerRightRule i M` is a singleton in `Mᶜ` or `Mᶜ ⊙^i M`. -/
theorem markerRightRule_mem_range_image (i : Fin d) (M : Set α) (c : MarkerRightAlphabet α M) :
    (∃ a ∉ M, markerRightRule i M c = markerWord1 a) ∨ (∃ a ∉ M, ∃ m ∈ M,
      markerRightRule i M c = (markerWord1 (d := d) a).concat i
        (show ∀ j ≠ i, (markerWord1 (d := d) a).shape j = (markerWord1 (d := d) m).shape j from
          fun _ _ ↦ rfl)) := match c with
  | .inl a => Or.inl ⟨a.1, a.2, rfl⟩
  | .inr (a, m) => Or.inr ⟨a.1, a.2, m.1, m.2, markerWord2_eq_concat i a.1 m.1⟩
section
variable [TopologicalSpace α] [DiscreteTopology α]
/-- The preimage subshift of `X` under `markerRightRule i M`. -/
noncomputable def markerRightSubshift (X : Subshift α (Fin d → ℤ)) (i : Fin d) (M : Set α) :
    Subshift (MarkerRightAlphabet α M) (Fin d → ℤ) :=
  (markerRightRule i M).preimageSubshift (isPosRule_markerRightRule i M) X

/-- Definitional expansion of `markerRightSubshift`. -/
theorem markerRightSubshift_def (X : Subshift α (Fin d → ℤ)) (i : Fin d) (M : Set α) :
    markerRightSubshift X i M =
      (markerRightRule i M).preimageSubshift (isPosRule_markerRightRule i M) X := by rfl

@[simp, norm_cast] theorem coe_markerRightSubshift (X : Subshift α (Fin d → ℤ)) (i : Fin d)
    (M : Set α) : ((markerRightSubshift X i M : Subshift (MarkerRightAlphabet α M) (Fin d → ℤ)) :
      Set ((Fin d → ℤ) → MarkerRightAlphabet α M)) = {y | ∃ hcomp : IsRuleCompatible
        (markerRightRule i M) y, (markerRightRule i M).applyConfig y
          (fun _ _ ↦ isPosRule_markerRightRule i M _ _) hcomp ∈ (X : Set _)} := by rfl

@[grind =] theorem mem_markerRightSubshift_iff {X : Subshift α (Fin d → ℤ)} {i : Fin d}
    {M : Set α} {y : (Fin d → ℤ) → MarkerRightAlphabet α M} :
    y ∈ markerRightSubshift X i M ↔ ∃ hcomp : IsRuleCompatible (markerRightRule i M) y,
      (markerRightRule i M).applyConfig y
        (fun _ _ ↦ isPosRule_markerRightRule i M _ _) hcomp ∈ (X : Set ((Fin d → ℤ) → α)) := by rfl

/-- **Marker desubstitution on the right**: if `M` is a marker set in direction `i` for a subshift
`X` over discrete `α`, then `markerRightSubshift X i M` gives a recognizable desubstitution. -/
theorem exists_markerDesubstitution_right (X : Subshift α (Fin d → ℤ)) (i : Fin d) (M : Set α)
    (hM : IsMarkerSet (X : Set _) i M) :
    ∃ (Y : Subshift (MarkerRightAlphabet α M) (Fin d → ℤ)),
      (∀ y ∈ (Y : Set _), IsRuleCompatible (markerRightRule i M) y) ∧
      (markerRightRule i M).shiftClosure (Y : Set _) = (X : Set _) ∧
      IsRecognizableOn (markerRightRule i M) (Y : Set _) (X : Set _) := by
  classical
  refine ⟨markerRightSubshift X i M, gap2_desubstitution
    (fun c j hj ↦ shape_markerRightRule_ne hj M c) (markerRightRule_injective i M) X fun w hw ↦ ?_⟩
  let S : Set ℤ := {z : ℤ | w (Pi.single i z) ∉ M}
  have hS : ∀ z : ℤ, z ∈ S ∨ z + 1 ∈ S := fun z ↦ by
    by_cases hz : z ∈ S; · exact Or.inl hz
    · right
      exact (hM.mem_iff_of_coord_eq hw (by simp)).not.mp (hM.not_mem_add_single hw (not_not.mp hz))
  let y : (Fin d → ℤ) → MarkerRightAlphabet α M := fun q ↦
    let n₀ := Function.update q i (gap2Enum S (q i))
    have ha : w n₀ ∉ M := by rw [hM.layer_iff hw n₀]; simpa [n₀, S] using (gap2Enum_spec hS).1 (q i)
    if h1 : gap2Enum S (q i) + 1 ∈ S then .inl ⟨w n₀, ha⟩
    else .inr (⟨w n₀, ha⟩, ⟨w (n₀ + Pi.single i 1), by
      rw [hM.layer_iff hw]; simpa [n₀, S] using not_not.mp h1⟩)
  refine ⟨S, y, hS, fun q h1 ↦ by simp [y, h1], fun q h1 ↦ by simp [y, h1], fun y' k' hp' ↦ ?_⟩
  ext z; rw [mem_range_axisPartition_sub_iff hp'.1 i (k' i) z, mem_ofPred_eq]
  set t := partitionCell (markerRightRule i M) y' hp'.1 i (k' i + z)
  have hsp : axisPartition (markerRightRule i M) y' i t ≤ k' i + z ∧
      k' i + z < axisPartition (markerRightRule i M) y' i (t + 1) := partitionCell_spec _ _ _ _ _
  have hadd := axisPartition_add_one (markerRightRule i M) y' i t
  let r : ℕ := (k' i + z - axisPartition (markerRightRule i M) y' i t).toNat
  obtain ⟨p, hpi, hwz⟩ := centered_axis_eval (fun c j hj ↦ shape_markerRightRule_ne hj M c) hp' z t
    (r := r) (by omega) (by omega)
  have hentry : ∀ (c : MarkerRightAlphabet α M) (q : ∀ j, Fin ((markerRightRule i M c).shape j)),
      (markerRightRule i M c).entry q ∉ M ↔ (q i).1 = 0 := by
    rintro (a | ⟨a, m⟩) q
    · have := (q i).2; simp only [markerRightRule_inl, shape_markerWord1] at this
      change a.1 ∉ M ↔ _; simp [show (q i).1 = 0 by omega, a.2]
    · simp only [markerRightRule_inr]; by_cases hq0 : (q i).1 = 0
      · rw [entry_markerWord2_zero i a.1 m.1 q hq0]; simp [hq0, a.2]
      · have := (q i).2; simp only [markerRightRule_inr, shape_markerWord2_self] at this
        rw [entry_markerWord2_one i a.1 m.1 q (by omega)]; simp [hq0, m.2]
  rw [hwz, hentry, hpi]; change k' i + z = axisPartition _ y' i t ↔ r = 0; dsimp only [r]; omega
end
end MarkerRight

/-! ### 5. Marker Desubstitution on the Left -/
section MarkerLeft
variable {d : ℕ} {α : Type*}
/-- The left-marker alphabet `(\alpha \setminus M) \cup (M \times (\alpha \setminus M))`. -/
abbrev MarkerLeftAlphabet (α : Type*) (M : Set α) :=
  {a : α // a ∉ M} ⊕ ({m : α // m ∈ M} × {a : α // a ∉ M})

/-- The `d`-dimensional substitution rule placing markers on the left along axis `i`. -/
@[expose] def markerLeftRule (i : Fin d) (M : Set α) : WordRule d (MarkerLeftAlphabet α M) α
  | .inl a => markerWord1 a.1 | .inr (m, a) => markerWord2 i m.1 a.1

/-- Definitional expansion of `markerLeftRule`. -/
theorem markerLeftRule_def (i : Fin d) (M : Set α) (c : MarkerLeftAlphabet α M) :
    markerLeftRule i M c = match c with
      | .inl a => markerWord1 a.1 | .inr (m, a) => markerWord2 i m.1 a.1 := rfl

@[simp, grind =] theorem markerLeftRule_inl (i : Fin d) (M : Set α) (a : {a : α // a ∉ M}) :
    markerLeftRule i M (.inl a) = markerWord1 a.1 := rfl

@[simp, grind =] theorem markerLeftRule_inr (i : Fin d) (M : Set α) (m : {m : α // m ∈ M})
    (a : {a : α // a ∉ M}) : markerLeftRule i M (.inr (m, a)) = markerWord2 i m.1 a.1 := rfl

@[simp, grind =] theorem shape_markerLeftRule_ne {i j : Fin d} (hj : j ≠ i) (M : Set α)
    (c : MarkerLeftAlphabet α M) : (markerLeftRule i M c).shape j = 1 := by
  rcases c with _ | ⟨_, _⟩ <;> simp [hj]

/-- `markerLeftRule i M` is a positive substitution rule. -/
theorem isPosRule_markerLeftRule (i : Fin d) (M : Set α) : IsPosRule (markerLeftRule i M) := by
  rintro (_ | ⟨_, _⟩) j <;> [simp; (by_cases hj : j = i <;> simp [hj])]

/-- `markerLeftRule i M` is injective on `MarkerLeftAlphabet α M`. -/
theorem markerLeftRule_injective (i : Fin d) (M : Set α) :
    Function.Injective (markerLeftRule i M)
  | .inl _, .inl _, h => congrArg Sum.inl (Subtype.ext (markerWord1_inj h))
  | .inl _, .inr (_, _), h | .inr (_, _), .inl _, h =>
    absurd (congrArg (fun w ↦ w.shape i) h) (by simp)
  | .inr (_, _), .inr (_, _), h =>
    congrArg Sum.inr (Prod.ext (Subtype.ext (markerWord2_inj h).1)
      (Subtype.ext (markerWord2_inj h).2))

/-- Every image under `markerLeftRule i M` is a singleton in `Mᶜ` or `M ⊙^i Mᶜ`. -/
theorem markerLeftRule_mem_range_image (i : Fin d) (M : Set α) (c : MarkerLeftAlphabet α M) :
    (∃ a ∉ M, markerLeftRule i M c = markerWord1 a) ∨ (∃ m ∈ M, ∃ a ∉ M,
      markerLeftRule i M c = (markerWord1 (d := d) m).concat i
        (show ∀ j ≠ i, (markerWord1 (d := d) m).shape j = (markerWord1 (d := d) a).shape j from
          fun _ _ ↦ rfl)) := match c with
  | .inl a => Or.inl ⟨a.1, a.2, rfl⟩
  | .inr (m, a) => Or.inr ⟨m.1, m.2, a.1, a.2, markerWord2_eq_concat i m.1 a.1⟩
section
variable [TopologicalSpace α] [DiscreteTopology α]
/-- The preimage subshift of `X` under `markerLeftRule i M`. -/
noncomputable def markerLeftSubshift (X : Subshift α (Fin d → ℤ)) (i : Fin d) (M : Set α) :
    Subshift (MarkerLeftAlphabet α M) (Fin d → ℤ) :=
  (markerLeftRule i M).preimageSubshift (isPosRule_markerLeftRule i M) X

/-- Definitional expansion of `markerLeftSubshift`. -/
theorem markerLeftSubshift_def (X : Subshift α (Fin d → ℤ)) (i : Fin d) (M : Set α) :
    markerLeftSubshift X i M =
      (markerLeftRule i M).preimageSubshift (isPosRule_markerLeftRule i M) X := by rfl

@[simp, norm_cast] theorem coe_markerLeftSubshift (X : Subshift α (Fin d → ℤ)) (i : Fin d)
    (M : Set α) : ((markerLeftSubshift X i M : Subshift (MarkerLeftAlphabet α M) (Fin d → ℤ)) :
      Set ((Fin d → ℤ) → MarkerLeftAlphabet α M)) = {y | ∃ hcomp : IsRuleCompatible
        (markerLeftRule i M) y, (markerLeftRule i M).applyConfig y
          (fun _ _ ↦ isPosRule_markerLeftRule i M _ _) hcomp ∈ (X : Set _)} := by rfl

@[grind =] theorem mem_markerLeftSubshift_iff {X : Subshift α (Fin d → ℤ)} {i : Fin d}
    {M : Set α} {y : (Fin d → ℤ) → MarkerLeftAlphabet α M} :
    y ∈ markerLeftSubshift X i M ↔ ∃ hcomp : IsRuleCompatible (markerLeftRule i M) y,
      (markerLeftRule i M).applyConfig y
        (fun _ _ ↦ isPosRule_markerLeftRule i M _ _) hcomp ∈ (X : Set ((Fin d → ℤ) → α)) := by rfl

/-- **Marker desubstitution on the left**: if `M` is a marker set in direction `i` for a subshift
`X` over discrete `α`, then `markerLeftSubshift X i M` gives a recognizable desubstitution. -/
theorem exists_markerDesubstitution_left (X : Subshift α (Fin d → ℤ)) (i : Fin d) (M : Set α)
    (hM : IsMarkerSet (X : Set _) i M) :
    ∃ (Y : Subshift (MarkerLeftAlphabet α M) (Fin d → ℤ)),
      (∀ y ∈ (Y : Set _), IsRuleCompatible (markerLeftRule i M) y) ∧
      (markerLeftRule i M).shiftClosure (Y : Set _) = (X : Set _) ∧
      IsRecognizableOn (markerLeftRule i M) (Y : Set _) (X : Set _) := by
  classical
  refine ⟨markerLeftSubshift X i M, gap2_desubstitution
    (fun c j hj ↦ shape_markerLeftRule_ne hj M c) (markerLeftRule_injective i M) X fun w hw ↦ ?_⟩
  let S : Set ℤ := {z : ℤ | w (Pi.single i (z - 1)) ∉ M}
  have hS : ∀ z : ℤ, z ∈ S ∨ z + 1 ∈ S := fun z ↦ by
    by_cases hz : z ∈ S; · exact Or.inl hz
    · right
      exact (hM.mem_iff_of_coord_eq hw (by simp)).not.mp (hM.not_mem_add_single hw (not_not.mp hz))
  let y : (Fin d → ℤ) → MarkerLeftAlphabet α M := fun q ↦
    let n₀ := Function.update q i (gap2Enum S (q i))
    if h1 : gap2Enum S (q i) + 1 ∈ S then
      .inl ⟨w n₀, by rw [hM.layer_iff hw n₀]; simpa [n₀, S] using h1⟩
    else
      have hm : w n₀ ∈ M := by rw [hM.layer_iff hw n₀]; simpa [n₀, S] using not_not.mp h1
      .inr (⟨w n₀, hm⟩, ⟨w (n₀ + Pi.single i 1), hM.not_mem_add_single hw hm⟩)
  refine ⟨S, y, hS, fun q h1 ↦ by simp [y, h1], fun q h1 ↦ by simp [y, h1], fun y' k' hp' ↦ ?_⟩
  have hlf : ∀ (c : MarkerLeftAlphabet α M) (q : ∀ j, Fin ((markerLeftRule i M c).shape j)),
      ((q i).1 = (markerLeftRule i M c).shape i - 1 → (markerLeftRule i M c).entry q ∉ M) ∧
      (1 < (markerLeftRule i M c).shape i → (q i).1 = 0 → (markerLeftRule i M c).entry q ∈ M) := by
    rintro (a | ⟨m, a⟩) q
    · exact ⟨fun _ ↦ a.2, fun h _ ↦ by simp at h⟩
    · refine ⟨fun hq ↦ ?_, fun _ hq ↦ ?_⟩
      · simp only [markerLeftRule_inr, shape_markerWord2_self] at hq ⊢
        rw [entry_markerWord2_one i m.1 a.1 q hq]; exact a.2
      · simp only [markerLeftRule_inr]; rw [entry_markerWord2_zero i m.1 a.1 q hq]; exact m.2
  ext z; rw [mem_range_axisPartition_sub_iff hp'.1 i (k' i) z, mem_ofPred_eq]
  set t := partitionCell (markerLeftRule i M) y' hp'.1 i (k' i + z)
  have hsp : axisPartition (markerLeftRule i M) y' i t ≤ k' i + z ∧
      k' i + z < axisPartition (markerLeftRule i M) y' i (t + 1) := partitionCell_spec _ _ _ _ _
  have hadd := axisPartition_add_one (markerLeftRule i M) y' i t
  by_cases h0 : k' i + z = axisPartition (markerLeftRule i M) y' i t
  · rw [h0]; simp only [true_iff]
    have hprev := axisPartition_add_one (markerLeftRule i M) y' i (t - 1)
    rw [show t - 1 + 1 = t by ring] at hprev; have hpp := hp'.1 (Pi.single i (t - 1)) i
    obtain ⟨p, hpi, hwz⟩ := centered_axis_eval (fun c j hj ↦ shape_markerLeftRule_ne hj M c) hp'
      (z - 1) (t - 1) (r := (markerLeftRule i M (y' (Pi.single i (t - 1)))).shape i - 1)
      (Nat.sub_lt hpp zero_lt_one) (by omega)
    rw [hwz]; exact (hlf (y' (Pi.single i (t - 1))) p).1 hpi
  · simp only [h0, false_iff, not_not]
    have hle2 : (markerLeftRule i M (y' (Pi.single i t))).shape i ≤ 2 := by
      rcases y' (Pi.single i t) with _ | ⟨_, _⟩ <;> simp
    obtain ⟨p, hpi, hwz⟩ := centered_axis_eval (fun c j hj ↦ shape_markerLeftRule_ne hj M c) hp'
      (z - 1) t (r := 0) (hp'.1 (Pi.single i t) i) (by omega)
    rw [hwz]; exact (hlf (y' (Pi.single i t)) p).2 (by omega) hpi
end
end MarkerLeft

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/
section Witnesses
/-- The `2`-dimensional alternating-column subshift on `Bool`, alternating along direction `0`
and constant along direction `1`. -/
def altColSubshift : Subshift Bool (Fin 2 → ℤ) where
  carrier := {w | ∀ n : Fin 2 → ℤ, w n = !w (n + Pi.single 0 1) ∧ w n = w (n + Pi.single 1 1)}
  isClosed := by
    rw [show {w : (Fin 2 → ℤ) → Bool | ∀ n : Fin 2 → ℤ, w n = !w (n + Pi.single 0 1) ∧
        w n = w (n + Pi.single 1 1)} = ⋂ n : Fin 2 → ℤ, ({w | w n = !w (n + Pi.single 0 1)} ∩
          {w | w n = w (n + Pi.single 1 1)}) by ext w; simp]
    exact isClosed_iInter fun n ↦ (isClosed_eq (continuous_apply n)
      (continuous_of_discreteTopology.comp (continuous_apply _))).inter
      (isClosed_eq (continuous_apply n) (continuous_apply _))
  mapsTo g w hw n := by simpa only [shift_apply, add_assoc] using hw (g + n)

/-- Definitional expansion of `altColSubshift`. -/
theorem altColSubshift_def : altColSubshift.carrier = {w : (Fin 2 → ℤ) → Bool |
    ∀ n : Fin 2 → ℤ, w n = !w (n + Pi.single 0 1) ∧ w n = w (n + Pi.single 1 1)} := by rfl

@[grind =] theorem mem_altColSubshift_iff {w : (Fin 2 → ℤ) → Bool} : w ∈ altColSubshift ↔
    ∀ n : Fin 2 → ℤ, w n = !w (n + Pi.single 0 1) ∧ w n = w (n + Pi.single 1 1) := by rfl

/-- Concrete alternating-column configuration `(m, n) ↦ decide (m % 2 = 0)`. -/
def altColConfig : (Fin 2 → ℤ) → Bool := fun n ↦ decide (n 0 % 2 = 0)

/-- `altColConfig` lies in `altColSubshift`. -/
theorem altColConfig_mem_altColSubshift : altColConfig ∈ altColSubshift := fun n ↦
  ⟨by simp only [altColConfig, Pi.add_apply, Pi.single_eq_same]; by_cases h : n 0 % 2 = 0
      · simp [h, show (n 0 + 1) % 2 ≠ 0 by omega]
      · simp [h, show (n 0 + 1) % 2 = 0 by omega], by simp [altColConfig]⟩

/-- `altColSubshift` is nonempty. -/
theorem altColSubshift_nonempty : (altColSubshift : Set ((Fin 2 → ℤ) → Bool)).Nonempty :=
  ⟨altColConfig, altColConfig_mem_altColSubshift⟩

/-- Positive witness: `{true}` is a marker set in direction `0` for `altColSubshift`. -/
theorem isMarkerSet_altColSubshift :
    IsMarkerSet (altColSubshift : Set ((Fin 2 → ℤ) → Bool)) 0 {true} := by
  refine ⟨⟨true, rfl⟩, fun w hw ↦ ?_⟩
  have hcol : ∀ (n : Fin 2 → ℤ) (c : ℤ), w (n + Pi.single 1 c) = w n := fun n c ↦ by
    induction c using Int.induction_on with
    | zero => simp
    | succ k ih => rw [show (n + Pi.single 1 ((k : ℤ) + 1) : Fin 2 → ℤ) =
        (n + Pi.single 1 (k : ℤ)) + Pi.single 1 1 by ext j; fin_cases j <;> simp [add_assoc],
        ← (hw _).2, ih]
    | pred k ih =>
      have h2 := (hw (n + Pi.single 1 (-(k : ℤ) - 1))).2
      rw [show (n + Pi.single 1 (-(k : ℤ) - 1)) + Pi.single 1 (1 : ℤ) =
        n + Pi.single 1 (-(k : ℤ)) by ext j; fin_cases j <;> simp; omega, ih] at h2; exact h2
  refine ⟨{k : ℤ | w (Pi.single 0 k) = true}, fun n ↦ ?_, fun a ha b hb hdiff ↦ ?_⟩
  · nth_rw 1 [show n = Pi.single 0 (n 0) + Pi.single 1 (n 1) by ext j; fin_cases j <;> simp]
    rw [hcol]; simp
  · have hstep := (hw (Pi.single 0 a)).1
    rw [show (Pi.single 0 a + Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) = Pi.single 0 b by
      ext j; fin_cases j <;> simp; omega, ha, hb] at hstep; exact Bool.noConfusion hstep

/-- Non-vacuity instantiation of `exists_markerDesubstitution_right` on `altColSubshift`. -/
theorem altColSubshift_markerDesubstitution_right :
    ∃ Y : Subshift (MarkerRightAlphabet Bool {true}) (Fin 2 → ℤ),
      (∀ y ∈ (Y : Set _), IsRuleCompatible (markerRightRule (d := 2) 0 {true}) y) ∧
      (markerRightRule (d := 2) 0 {true}).shiftClosure (Y : Set _) = (altColSubshift : Set _) ∧
      IsRecognizableOn (markerRightRule (d := 2) 0 {true}) (Y : Set _) (altColSubshift : Set _) :=
  exists_markerDesubstitution_right altColSubshift 0 {true} isMarkerSet_altColSubshift

/-- Non-vacuity instantiation of `exists_markerDesubstitution_left` on `altColSubshift`. -/
theorem altColSubshift_markerDesubstitution_left :
    ∃ Y : Subshift (MarkerLeftAlphabet Bool {true}) (Fin 2 → ℤ),
      (∀ y ∈ (Y : Set _), IsRuleCompatible (markerLeftRule (d := 2) 0 {true}) y) ∧
      (markerLeftRule (d := 2) 0 {true}).shiftClosure (Y : Set _) = (altColSubshift : Set _) ∧
      IsRecognizableOn (markerLeftRule (d := 2) 0 {true}) (Y : Set _) (altColSubshift : Set _) :=
  exists_markerDesubstitution_left altColSubshift 0 {true} isMarkerSet_altColSubshift

/-- The constant-`true` singleton subshift on `Bool` in dimension `2`. -/
def constTrueSubshift : Subshift Bool (Fin 2 → ℤ) where
  carrier := {fun _ ↦ true}; isClosed := isClosed_singleton
  mapsTo _ _ hw := by rw [mem_singleton_iff] at hw ⊢; subst hw; rfl

/-- Definitional expansion of `constTrueSubshift`. -/
theorem constTrueSubshift_def :
    constTrueSubshift.carrier = ({fun _ ↦ true} : Set ((Fin 2 → ℤ) → Bool)) := by rfl

@[simp, grind =] theorem mem_constTrueSubshift_iff {w : (Fin 2 → ℤ) → Bool} :
    w ∈ constTrueSubshift ↔ w = fun _ ↦ true := by rfl

/-- Negative witness: `{true}` fails to be a marker set for `constTrueSubshift`. -/
theorem not_isMarkerSet_constTrueSubshift :
    ¬ IsMarkerSet (constTrueSubshift : Set ((Fin 2 → ℤ) → Bool)) 0 {true} := fun hM ↦
  hM.not_mem_add_single (w := fun _ ↦ true) (n := 0) (by simp) rfl rfl
end Witnesses
end PaperLib.SymbolicDynamics.FullShift
