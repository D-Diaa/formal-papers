module

public import PaperLib.Combinatorics.Enumerative.DesignatedPartition.Basic

/-!
# Bundled Carrier for Partitions with Designated Summands

Bundled structure carrier `PaperLib.Nat.Partition.DesignatedPartition` for Andrews–Lewis–Lovejoy
(2002) partitions with designated summands, together with its canonical sigma-type equivalence,
core algebraic/finiteness instances, and equivalence bridging to the `Finsupp`-indexed subtype API
in `PaperLib.Combinatorics.Enumerative.DesignatedPartition.Basic`.

A partition with designated summands of weight `n` consists of an integer partition
`p : Nat.Partition n` together with one designated occurrence among the `p.parts.count a` copies
of each occurring part size `a ∈ p.parts`, encoded canonically by a zero-based index
`designation a < p.parts.count a` defaulting to `0` outside `p.parts`.

## Main definitions

- `PaperLib.Nat.Partition.DesignatedPartition`: bundled carrier pairing a `Nat.Partition n` with a
  zero-based designation function.
- `PaperLib.Nat.Partition.designatedPartitionEquivSigma`: canonical sigma equivalence identifying
  `DesignatedPartition n` with
  `Σ p : Nat.Partition n, ∀ a : p.parts.toFinset, Fin (p.parts.count a.1)`.
- `PaperLib.Nat.Partition.designatedPartitionEquivSubtype`: canonical equivalence bridging
  `DesignatedPartition n` to `{x : Nat.Partition n × (ℕ →₀ ℕ) // IsDesignatedPartition x.1 x.2}`.
- `PaperLib.Nat.Partition.instDecidableEqDesignatedPartition`,
  `PaperLib.Nat.Partition.instFintypeDesignatedPartition`,
  `PaperLib.Nat.Partition.instInhabitedDesignatedPartition`,
  `PaperLib.Nat.Partition.instUniqueDesignatedPartitionZero`: core decidability, finiteness,
  default, and zero-weight uniqueness instances.

## Main results

- `PaperLib.Nat.Partition.DesignatedPartition.ext_mem`: extensionality on the support of the
  underlying partition.
- `PaperLib.Nat.Partition.designatedPartitionEquivSigma_apply_fst`,
  `PaperLib.Nat.Partition.designatedPartitionEquivSigma_apply_snd`,
  `PaperLib.Nat.Partition.designatedPartitionEquivSigma_symm_apply_partition`,
  `PaperLib.Nat.Partition.designatedPartitionEquivSigma_symm_apply_designation`: evaluation API
  for `designatedPartitionEquivSigma`.
- `PaperLib.Nat.Partition.designatedPartitionEquivSubtype_apply_fst`,
  `PaperLib.Nat.Partition.designatedPartitionEquivSubtype_apply_snd`,
  `PaperLib.Nat.Partition.designatedPartitionEquivSubtype_symm_partition`,
  `PaperLib.Nat.Partition.designatedPartitionEquivSubtype_symm_designation`: evaluation API for
  `designatedPartitionEquivSubtype`.
- `PaperLib.Nat.Partition.card_designatedPartition_eq_designatedPartitionCount`,
  `PaperLib.Nat.Partition.card_designatedPartition_eq_sum`: cardinality bridge to
  `Nat.Partition.designatedPartitionCount` and the fiberwise multiplicity-product sum.

## References

- G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
- G. E. Andrews, R. P. Lewis, and J. Lovejoy, *Partitions with designated summands*,
  Discrete Math. 257 (2002).
- W. Y. C. Chen, K. Q. Ji, H.-T. Jin, and E. Y. Y. Shen, *On the number of partitions with
  designated summands*, J. Number Theory 133 (2013), 2929–2938,
  `doi:10.1016/j.jnt.2013.02.010`.
-/

public section

namespace PaperLib.Nat.Partition

open _root_.Nat (Partition)
open _root_.Nat.Partition

/-! ### Carrier Structure, Equivalences, and Core Instances -/

/-- A partition with designated summands of weight `n`: an integer partition `partition` of `n`
together with a choice of one designated occurrence (encoded as a zero-based index below its
multiplicity) for each part size occurring in `partition`, defaulting canonically to `0` outside the
support of `partition`. -/
@[ext]
structure DesignatedPartition (n : ℕ) where
  /-- The underlying integer partition of `n`. -/
  partition : Partition n
  /-- Zero-based index of the designated occurrence of each part size (`0` when absent). -/
  designation : ℕ → ℕ
  /-- For each occurring part size `a`, the designated index is strictly below its multiplicity. -/
  designation_lt : ∀ {a : ℕ}, a ∈ partition.parts → designation a < partition.parts.count a
  /-- Outside the support of `partition`, the designation map defaults canonically to `0`. -/
  designation_eq_zero : ∀ {a : ℕ}, a ∉ partition.parts → designation a = 0

/-- Two `DesignatedPartition n` values are equal if and only if they have the same underlying
partition and agree on `designation a` for every occurring part size `a`. -/
theorem DesignatedPartition.ext_mem {n : ℕ} {d₁ d₂ : DesignatedPartition n} :
    d₁ = d₂ ↔
      d₁.partition = d₂.partition ∧
        ∀ a ∈ d₁.partition.parts, d₁.designation a = d₂.designation a := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ _ ↦ rfl⟩
  · rintro ⟨hp, hdes⟩
    refine DesignatedPartition.ext hp (funext fun a ↦ ?_)
    by_cases ha : a ∈ d₁.partition.parts
    · exact hdes a ha
    · have ha₂ : a ∉ d₂.partition.parts := hp ▸ ha
      rw [d₁.designation_eq_zero ha, d₂.designation_eq_zero ha₂]

/-- Canonical sigma equivalence identifying `DesignatedPartition n` with pairs consisting of an
underlying partition `p : Nat.Partition n` and a choice of index in `Fin (p.parts.count a.1)` for
each distinct part size `a ∈ p.parts.toFinset`. -/
@[expose]
def designatedPartitionEquivSigma (n : ℕ) :
    DesignatedPartition n ≃
      Σ p : Partition n, ∀ a : p.parts.toFinset, Fin (p.parts.count a.1) where
  toFun d :=
    ⟨d.partition, fun a ↦ ⟨d.designation a.1, d.designation_lt (Multiset.mem_toFinset.mp a.2)⟩⟩
  invFun y :=
    { partition := y.1
      designation := fun a ↦
        if ha : a ∈ y.1.parts then (y.2 ⟨a, Multiset.mem_toFinset.mpr ha⟩).1 else 0
      designation_lt := fun ha ↦ by simp [ha]
      designation_eq_zero := fun ha ↦ by simp [ha] }
  left_inv d := by
    refine DesignatedPartition.ext_mem.mpr ⟨rfl, fun a ha ↦ ?_⟩
    simp [ha]
  right_inv y := by
    obtain ⟨p, f⟩ := y
    refine Sigma.ext rfl (heq_of_eq (funext fun a ↦ Fin.ext ?_))
    simp [Multiset.mem_toFinset.mp a.2]

@[simp]
theorem designatedPartitionEquivSigma_apply_fst (n : ℕ) (d : DesignatedPartition n) :
    (designatedPartitionEquivSigma n d).1 = d.partition :=
  rfl

@[simp]
theorem designatedPartitionEquivSigma_apply_snd (n : ℕ) (d : DesignatedPartition n)
    (a : d.partition.parts.toFinset) :
    ((designatedPartitionEquivSigma n d).2 a).1 = d.designation a.1 :=
  rfl

@[simp]
theorem designatedPartitionEquivSigma_symm_apply_partition (n : ℕ)
    (y : Σ p : Partition n, ∀ a : p.parts.toFinset, Fin (p.parts.count a.1)) :
    ((designatedPartitionEquivSigma n).symm y).partition = y.1 :=
  rfl

@[simp]
theorem designatedPartitionEquivSigma_symm_apply_designation (n : ℕ)
    (y : Σ p : Partition n, ∀ a : p.parts.toFinset, Fin (p.parts.count a.1)) (a : ℕ) :
    ((designatedPartitionEquivSigma n).symm y).designation a =
      if ha : a ∈ y.1.parts then (y.2 ⟨a, Multiset.mem_toFinset.mpr ha⟩).1 else 0 :=
  rfl

/-- Canonical equivalence bridging the bundled carrier `DesignatedPartition n` (with zero-based
designations `0 ≤ designation a < p.parts.count a`) to the `Finsupp`-indexed subtype
`{x : Partition n × (ℕ →₀ ℕ) // IsDesignatedPartition x.1 x.2}` (with one-based designations
`1 ≤ d a ≤ p.parts.count a`). -/
@[expose]
noncomputable def designatedPartitionEquivSubtype (n : ℕ) :
    DesignatedPartition n ≃
      {x : Partition n × (ℕ →₀ ℕ) // IsDesignatedPartition x.1 x.2} where
  toFun d :=
    ⟨(d.partition,
        Finsupp.onFinset d.partition.parts.toFinset
          (fun a ↦ if a ∈ d.partition.parts then d.designation a + 1 else 0)
          (fun a ha ↦ Multiset.mem_toFinset.mpr <| by
            by_contra hnot
            simp [hnot] at ha)),
      isDesignatedPartition_iff_forall.mpr fun a ↦ by
        simp only [Finsupp.onFinset_apply]
        constructor
        · intro ha
          simp only [ha, ↓reduceIte]
          have hlt := d.designation_lt ha
          omega
        · intro ha
          simp [ha]⟩
  invFun x :=
    { partition := x.1.1
      designation := fun a ↦ if a ∈ x.1.1.parts then x.1.2 a - 1 else 0
      designation_lt := fun {a} ha ↦ by
        simp only [ha, ↓reduceIte]
        have hpos := x.2.one_le ha
        have hle := x.2.le_count a
        omega
      designation_eq_zero := fun ha ↦ by simp [ha] }
  left_inv d := by
    refine DesignatedPartition.ext_mem.mpr ⟨rfl, fun a ha ↦ ?_⟩
    simp [ha]
  right_inv x := by
    obtain ⟨⟨p, f⟩, hx⟩ := x
    refine Subtype.ext (Prod.ext rfl (Finsupp.ext fun a ↦ ?_))
    simp only [Finsupp.onFinset_apply]
    by_cases ha : a ∈ p.parts
    · simp only [ha, ↓reduceIte]
      have hpos : 1 ≤ f a := hx.one_le ha
      omega
    · simp only [ha, ↓reduceIte]
      exact (hx.apply_eq_zero_of_notMem ha).symm

@[simp]
theorem designatedPartitionEquivSubtype_apply_fst (n : ℕ) (d : DesignatedPartition n) :
    (designatedPartitionEquivSubtype n d).1.1 = d.partition :=
  rfl

@[simp]
theorem designatedPartitionEquivSubtype_apply_snd (n : ℕ) (d : DesignatedPartition n) (a : ℕ) :
    (designatedPartitionEquivSubtype n d).1.2 a =
      if a ∈ d.partition.parts then d.designation a + 1 else 0 :=
  rfl

@[simp]
theorem designatedPartitionEquivSubtype_symm_partition (n : ℕ)
    (x : {x : Partition n × (ℕ →₀ ℕ) // IsDesignatedPartition x.1 x.2}) :
    ((designatedPartitionEquivSubtype n).symm x).partition = x.1.1 :=
  rfl

@[simp]
theorem designatedPartitionEquivSubtype_symm_designation (n : ℕ)
    (x : {x : Partition n × (ℕ →₀ ℕ) // IsDesignatedPartition x.1 x.2}) (a : ℕ) :
    ((designatedPartitionEquivSubtype n).symm x).designation a =
      if a ∈ x.1.1.parts then x.1.2 a - 1 else 0 :=
  rfl

/-- Decidable equality on `DesignatedPartition n`. -/
instance instDecidableEqDesignatedPartition (n : ℕ) :
    DecidableEq (DesignatedPartition n) := fun d₁ d₂ ↦
  decidable_of_iff
    (d₁.partition = d₂.partition ∧
      ∀ a ∈ d₁.partition.parts.toFinset, d₁.designation a = d₂.designation a)
    (by simpa only [Multiset.mem_toFinset] using DesignatedPartition.ext_mem.symm)

/-- Fintype instance on `DesignatedPartition n` induced by `designatedPartitionEquivSigma`. -/
noncomputable instance instFintypeDesignatedPartition (n : ℕ) :
    Fintype (DesignatedPartition n) :=
  Fintype.ofEquiv _ (designatedPartitionEquivSigma n).symm

/-- Canonical default designated partition of `n`, taking `indiscrete n` with zero designation. -/
instance instInhabitedDesignatedPartition (n : ℕ) : Inhabited (DesignatedPartition n) where
  default :=
    { partition := indiscrete n
      designation := fun _ ↦ 0
      designation_lt := fun ha ↦ Multiset.count_pos.mpr ha
      designation_eq_zero := fun _ ↦ rfl }

/-- Uniqueness of the empty designated partition of weight `0`. -/
instance instUniqueDesignatedPartitionZero : Unique (DesignatedPartition 0) where
  uniq d :=
    DesignatedPartition.ext_mem.mpr
      ⟨Subsingleton.elim d.partition default, fun _ ha ↦ by simp at ha⟩

/-! ### Cardinality Bridge to `Basic` -/

/-- The cardinality of `DesignatedPartition n` equals `Nat.Partition.designatedPartitionCount n`. -/
theorem card_designatedPartition_eq_designatedPartitionCount (n : ℕ) :
    Fintype.card (DesignatedPartition n) = designatedPartitionCount n := by
  rw [designatedPartitionCount_def, ← Fintype.card_coe]
  exact Fintype.card_congr <|
    (designatedPartitionEquivSubtype n).trans
      (Equiv.subtypeEquivRight fun _ ↦ mem_designatedPartitions.symm)

/-- Fiberwise multiplicity-product formula for the cardinality of `DesignatedPartition n`. -/
theorem card_designatedPartition_eq_sum (n : ℕ) :
    Fintype.card (DesignatedPartition n) =
      ∑ p : Partition n, ∏ a ∈ p.parts.toFinset, p.parts.count a := by
  rw [card_designatedPartition_eq_designatedPartitionCount,
    designatedPartitionCount_eq_sum_prod_count]

/-! ### Separation Example -/

example : ∃ d₁ d₂ : DesignatedPartition 2, d₁.partition = d₂.partition ∧ d₁ ≠ d₂ := by
  let p : Partition 2 :=
    { parts := {1, 1}
      parts_pos := by intro a ha; simp at ha; omega
      parts_sum := by decide }
  let d₁ : DesignatedPartition 2 :=
    { partition := p
      designation := fun _ ↦ 0
      designation_lt := fun ha ↦ Multiset.count_pos.mpr ha
      designation_eq_zero := fun _ ↦ rfl }
  let d₂ : DesignatedPartition 2 :=
    { partition := p
      designation := fun a ↦ if a = 1 then 1 else 0
      designation_lt := fun {a} ha ↦ by
        have ha1 : a = 1 := by simpa [p] using ha
        subst ha1
        have hcnt : p.parts.count 1 = 2 := by
          change Multiset.count 1 ({1, 1} : Multiset ℕ) = 2
          decide
        simp [hcnt]
      designation_eq_zero := fun {a} ha ↦ by
        have ha1 : a ≠ 1 := fun h ↦ ha (by subst h; simp [p])
        simp [ha1] }
  refine ⟨d₁, d₂, rfl, fun h ↦ ?_⟩
  have h1 := congrArg (fun d : DesignatedPartition 2 ↦ d.designation 1) h
  simp [d₁, d₂] at h1

end PaperLib.Nat.Partition
