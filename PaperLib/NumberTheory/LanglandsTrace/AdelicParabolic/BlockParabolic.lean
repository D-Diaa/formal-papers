module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Tactic.Group

/-!
# Block Parabolic Subgroups, Levi Factorizations, and Right-Coset Descent

Ordered block parabolic partitions, left and right Levi decompositions
$P(A) = N_P(A) M_P(A) = M_P(A) N_P(A)$ via bundled Levi retractions $\pi_P \colon P(A) \to M_P(A)$,
superdiagonal unipotent characters $\psi_U$, right-coset quotients $H \backslash G$, left-invariant
coset descent, and right-invariant coset measures.

## Main declarations

- `ParabolicBlockPartition`, `IsProperBlockPartition`, `borelBlockPartitionTwo`,
  `isProperBlockPartition_borelTwo`, `not_isProperBlockPartition_single`,
  `exists_isProperBlockPartition`.
- `blockParabolicSubgroup`, `blockLeviSubgroup`, `blockUnipotentSubgroup`,
  `blockLeviSubgroup_le_parabolic`, `blockUnipotentSubgroup_le_parabolic`,
  `blockLeviSubgroup_inf_blockUnipotentSubgroup_eq_bot`, `blockLeviProj`, `blockLeviProj_inl`,
  `blockLeviProj_eq_one_iff`, `mem_ker_blockLeviProj_iff`, `ker_blockLeviProj`,
  `conj_mem_blockUnipotentSubgroup`, `unipotent_mul_levi_eq_parabolic`,
  `levi_mul_unipotent_eq_parabolic`, `blockLeviSubgroup_sup_blockUnipotentSubgroup`.
- `maxUnipotentSubgroup`, `superdiagSum`, `superdiagSum_one`, `superdiagSum_mul`,
  `genericUnipotentChar`.
- `RightCosetQuotient`, `rightMulCoset`, `IsLeftSubgroupInvariant`, `leftCosetEval`,
  `IsRightInvariantCosetMeasure`, `isRightInvariantCosetMeasure_count`,
  `exists_isLeftSubgroupInvariant`, `exists_isRightInvariantCosetMeasure`.
-/

@[expose] public section
namespace AutomorphicForm

section BlockParabolic
open Finset

/-- Ordered block partition $P = (r, b)$ of $\{0, \dots, n - 1\}$ into `numBlocks` blocks. -/
@[ext] structure ParabolicBlockPartition (n : ℕ) where
  /-- Number $r$ of blocks in the ordered partition. -/
  numBlocks : ℕ
  /-- Block index assigned to each basis coordinate $i \in \{0, \dots, n - 1\}$. -/
  blockOf : Fin n → Fin numBlocks

/-- Number of blocks of a constructed `AutomorphicForm.ParabolicBlockPartition`. -/
@[simp] lemma ParabolicBlockPartition.mk_numBlocks {n r : ℕ} (b : Fin n → Fin r) :
    (ParabolicBlockPartition.mk r b).numBlocks = r := rfl

/-- Block assignment of a constructed `AutomorphicForm.ParabolicBlockPartition`. -/
@[simp] lemma ParabolicBlockPartition.mk_blockOf {n r : ℕ} (b : Fin n → Fin r) :
    (ParabolicBlockPartition.mk r b).blockOf = b := rfl

/-- Distinct ordered block partitions exist for every rank $n$. -/
instance instNontrivialParabolicBlockPartition (n : ℕ) : Nontrivial (ParabolicBlockPartition n) :=
  ⟨⟨n + 1, fun i ↦ ⟨i.1, by omega⟩⟩, ⟨n + 2, fun i ↦ ⟨i.1, by omega⟩⟩,
    fun h ↦ by have hn := congrArg ParabolicBlockPartition.numBlocks h; dsimp at hn; omega⟩

/-- Proper standard parabolic partition predicate: $r \ge 2$, monotone, and surjective. -/
def IsProperBlockPartition {n : ℕ} (P : ParabolicBlockPartition n) : Prop :=
  2 ≤ P.numBlocks ∧ Monotone P.blockOf ∧ Function.Surjective P.blockOf

/-- Defining equality for `AutomorphicForm.IsProperBlockPartition`. -/
lemma isProperBlockPartition_def {n : ℕ} (P : ParabolicBlockPartition n) :
    IsProperBlockPartition P =
      (2 ≤ P.numBlocks ∧ Monotone P.blockOf ∧ Function.Surjective P.blockOf) := rfl

/-- Equivalence characterization of `AutomorphicForm.IsProperBlockPartition`. -/
@[simp, grind =] lemma isProperBlockPartition_iff {n : ℕ} (P : ParabolicBlockPartition n) :
    IsProperBlockPartition P ↔
      2 ≤ P.numBlocks ∧ Monotone P.blockOf ∧ Function.Surjective P.blockOf := Iff.rfl

/-- Standard Borel block partition $B_2 = (2, \mathrm{id})$ on $\mathrm{GL}_2$. -/
def borelBlockPartitionTwo : ParabolicBlockPartition 2 := ⟨2, id⟩

/-- Defining formula for `AutomorphicForm.borelBlockPartitionTwo`. -/
lemma borelBlockPartitionTwo_def : borelBlockPartitionTwo = ⟨2, id⟩ := rfl

/-- The Borel partition $B_2$ has $2$ blocks. -/
@[simp, grind =] lemma borelBlockPartitionTwo_numBlocks :
    borelBlockPartitionTwo.numBlocks = 2 := rfl

/-- The block assignment of $B_2$ is the identity map on `Fin 2`. -/
@[simp, grind =] lemma borelBlockPartitionTwo_blockOf : borelBlockPartitionTwo.blockOf = id := rfl

/-- The Borel partition $B_2 = (2, \mathrm{id})$ is a proper standard parabolic partition. -/
theorem isProperBlockPartition_borelTwo : IsProperBlockPartition borelBlockPartitionTwo :=
  ⟨le_rfl, monotone_id, Function.surjective_id⟩

/-- The single-block partition $(1, 0)$ of rank $n$ is not proper. -/
theorem not_isProperBlockPartition_single (n : ℕ) :
    ¬ IsProperBlockPartition (⟨1, fun _ ↦ 0⟩ : ParabolicBlockPartition n) := by
  rintro ⟨hr, -, -⟩; change 2 ≤ 1 at hr; omega

/-- Positive and negative witnesses for `AutomorphicForm.IsProperBlockPartition` at rank $2$. -/
theorem exists_isProperBlockPartition :
    (∃ P : ParabolicBlockPartition 2, IsProperBlockPartition P) ∧
      ∃ P : ParabolicBlockPartition 2, ¬ IsProperBlockPartition P :=
  ⟨⟨borelBlockPartitionTwo, isProperBlockPartition_borelTwo⟩, ⟨1, fun _ ↦ 0⟩,
    not_isProperBlockPartition_single 2⟩

/-- Product of two block-upper-triangular matrices remains block-upper-triangular. -/
private lemma blockUpper_mul_eq_zero {n : ℕ} (P : ParabolicBlockPartition n) {A : Type*}
    [CommRing A]
    {M₁ M₂ : Matrix (Fin n) (Fin n) A} (h₁ : ∀ i j, P.blockOf j < P.blockOf i → M₁ i j = 0)
    (h₂ : ∀ i j, P.blockOf j < P.blockOf i → M₂ i j = 0) (i j) (hij : P.blockOf j < P.blockOf i) :
    (M₁ * M₂) i j = 0 := by
  rw [Matrix.mul_apply]; refine sum_eq_zero fun k _ ↦ ?_
  by_cases hik : P.blockOf k < P.blockOf i
  · rw [h₁ i k hik, zero_mul]
  · rw [h₂ k j (lt_of_lt_of_le hij (not_lt.mp hik)), mul_zero]

/-- Diagonal-block entries of a product of block-unitriangular matrices equal $\delta_{i, j}$. -/
private lemma blockUnitri_mul_diag {n : ℕ} (P : ParabolicBlockPartition n) {A : Type*} [CommRing A]
    {M₁ M₂ : Matrix (Fin n) (Fin n) A}
    (hd₁ : ∀ i j, P.blockOf i = P.blockOf j → M₁ i j = (1 : Matrix (Fin n) (Fin n) A) i j)
    (hl₁ : ∀ i j, P.blockOf j < P.blockOf i → M₁ i j = 0)
    (hd₂ : ∀ i j, P.blockOf i = P.blockOf j → M₂ i j = (1 : Matrix (Fin n) (Fin n) A) i j)
    (hl₂ : ∀ i j, P.blockOf j < P.blockOf i → M₂ i j = 0) (i j) (hij : P.blockOf i = P.blockOf j) :
    (M₁ * M₂) i j = (1 : Matrix (Fin n) (Fin n) A) i j := by
  suffices ∑ k, M₁ i k * M₂ k j =
      ∑ k, (1 : Matrix (Fin n) (Fin n) A) i k * (1 : Matrix (Fin n) (Fin n) A) k j by
    rw [Matrix.mul_apply, this, ← Matrix.mul_apply, mul_one]
  refine sum_congr rfl fun k _ ↦ ?_
  rcases lt_trichotomy (P.blockOf k) (P.blockOf i) with hlt | heq | hgt
  · rw [hl₁ i k hlt, Matrix.one_apply_ne (fun h ↦ hlt.ne (congrArg P.blockOf h.symm)), zero_mul,
      zero_mul]
  · rw [hd₁ i k heq.symm, hd₂ k j (heq.trans hij)]
  · rw [hl₂ k j (hij ▸ hgt), Matrix.one_apply_ne (fun h ↦ hgt.ne (congrArg P.blockOf h)), mul_zero,
      zero_mul]

section RingSubgroups
variable {n : ℕ} (P : ParabolicBlockPartition n) (A : Type*) [CommRing A]
/-- Standard block parabolic subgroup $P(A) \le \mathrm{GL}_n(A)$. -/
def blockParabolicSubgroup : Subgroup (GL (Fin n) A) where
  carrier := {g | (∀ i j, P.blockOf j < P.blockOf i → g.val i j = 0) ∧
    ∀ i j, P.blockOf j < P.blockOf i → (g⁻¹).val i j = 0}
  mul_mem' ha hb := by
    refine ⟨blockUpper_mul_eq_zero P ha.1 hb.1, fun i j hij ↦ ?_⟩
    rw [mul_inv_rev]; exact blockUpper_mul_eq_zero P hb.2 ha.2 i j hij
  one_mem' := ⟨fun _ _ hij ↦ Matrix.one_apply_ne (fun h ↦ lt_irrefl _ (h ▸ hij)), fun _ _ hij ↦ by
    rw [inv_one]; exact Matrix.one_apply_ne (fun h ↦ lt_irrefl _ (h ▸ hij))⟩
  inv_mem' ha := ⟨ha.2, by simpa using ha.1⟩

/-- Underlying carrier set of `AutomorphicForm.blockParabolicSubgroup`. -/
lemma blockParabolicSubgroup_def : (blockParabolicSubgroup P A : Set (GL (Fin n) A)) =
    {g | (∀ i j, P.blockOf j < P.blockOf i → g.val i j = 0) ∧
      ∀ i j, P.blockOf j < P.blockOf i → (g⁻¹).val i j = 0} := rfl

variable {A} in
/-- Membership characterization for `AutomorphicForm.blockParabolicSubgroup`. -/
@[simp, grind =] lemma mem_blockParabolicSubgroup_iff {g : GL (Fin n) A} :
    g ∈ blockParabolicSubgroup P A ↔ (∀ i j, P.blockOf j < P.blockOf i → g.val i j = 0) ∧
      ∀ i j, P.blockOf j < P.blockOf i → (g⁻¹).val i j = 0 := Iff.rfl

/-- Standard block Levi subgroup $M_P(A) \le \mathrm{GL}_n(A)$. -/
def blockLeviSubgroup : Subgroup (GL (Fin n) A) where
  carrier := {g | (∀ i j, P.blockOf i ≠ P.blockOf j → g.val i j = 0) ∧
    ∀ i j, P.blockOf i ≠ P.blockOf j → (g⁻¹).val i j = 0}
  mul_mem' {a b} ha hb := by
    have hm (M₁ M₂ : Matrix (Fin n) (Fin n) A) (h₁ : ∀ i j, P.blockOf i ≠ P.blockOf j → M₁ i j = 0)
        (h₂ : ∀ i j, P.blockOf i ≠ P.blockOf j → M₂ i j = 0) (i j)
        (hij : P.blockOf i ≠ P.blockOf j) : (M₁ * M₂) i j = 0 := by
      rw [Matrix.mul_apply]; refine sum_eq_zero fun k _ ↦ ?_
      by_cases hik : P.blockOf i = P.blockOf k
      · rw [h₂ k j (fun h ↦ hij (hik.trans h)), mul_zero]
      · rw [h₁ i k hik, zero_mul]
    exact ⟨hm a.val b.val ha.1 hb.1, fun i j hij ↦ by
      rw [mul_inv_rev]; exact hm (b⁻¹).val (a⁻¹).val hb.2 ha.2 i j hij⟩
  one_mem' := ⟨fun _ _ hij ↦ Matrix.one_apply_ne (fun h ↦ hij (congrArg P.blockOf h)),
    fun _ _ hij ↦ by rw [inv_one]; exact Matrix.one_apply_ne (fun h ↦ hij (congrArg P.blockOf h))⟩
  inv_mem' ha := ⟨ha.2, by simpa using ha.1⟩

/-- Underlying carrier set of `AutomorphicForm.blockLeviSubgroup`. -/
lemma blockLeviSubgroup_def : (blockLeviSubgroup P A : Set (GL (Fin n) A)) =
    {g | (∀ i j, P.blockOf i ≠ P.blockOf j → g.val i j = 0) ∧
      ∀ i j, P.blockOf i ≠ P.blockOf j → (g⁻¹).val i j = 0} := rfl

variable {A} in
/-- Membership characterization for `AutomorphicForm.blockLeviSubgroup`. -/
@[simp, grind =] lemma mem_blockLeviSubgroup_iff {g : GL (Fin n) A} :
    g ∈ blockLeviSubgroup P A ↔ (∀ i j, P.blockOf i ≠ P.blockOf j → g.val i j = 0) ∧
      ∀ i j, P.blockOf i ≠ P.blockOf j → (g⁻¹).val i j = 0 := Iff.rfl

/-- Unipotent radical $N_P(A) \le \mathrm{GL}_n(A)$ of block-upper-unitriangular matrices. -/
def blockUnipotentSubgroup : Subgroup (GL (Fin n) A) where
  carrier := {u |
    (∀ i j, P.blockOf i = P.blockOf j → u.val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
    (∀ i j, P.blockOf j < P.blockOf i → u.val i j = 0) ∧
    (∀ i j, P.blockOf i = P.blockOf j → (u⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
    ∀ i j, P.blockOf j < P.blockOf i → (u⁻¹).val i j = 0}
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
    refine ⟨blockUnitri_mul_diag P ha1 ha2 hb1 hb2, blockUpper_mul_eq_zero P ha2 hb2,
      fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> rw [mul_inv_rev]
    · exact blockUnitri_mul_diag P hb3 hb4 ha3 ha4 i j hij
    · exact blockUpper_mul_eq_zero P hb4 ha4 i j hij
  one_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ hij ↦ Matrix.one_apply_ne (fun h ↦ lt_irrefl _ (h ▸ hij)),
    fun _ _ _ ↦ by rw [inv_one]; rfl, fun _ _ hij ↦ by
      rw [inv_one]; exact Matrix.one_apply_ne (fun h ↦ lt_irrefl _ (h ▸ hij))⟩
  inv_mem' := by rintro a ⟨h1, h2, h3, h4⟩; exact ⟨h3, h4, by simpa using h1, by simpa using h2⟩

/-- Underlying carrier set of `AutomorphicForm.blockUnipotentSubgroup`. -/
lemma blockUnipotentSubgroup_def : (blockUnipotentSubgroup P A : Set (GL (Fin n) A)) =
    {u | (∀ i j, P.blockOf i = P.blockOf j → u.val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
      (∀ i j, P.blockOf j < P.blockOf i → u.val i j = 0) ∧
      (∀ i j, P.blockOf i = P.blockOf j → (u⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
      ∀ i j, P.blockOf j < P.blockOf i → (u⁻¹).val i j = 0} := rfl

variable {A} in
/-- Membership characterization for `AutomorphicForm.blockUnipotentSubgroup`. -/
@[simp, grind =] lemma mem_blockUnipotentSubgroup_iff {u : GL (Fin n) A} :
    u ∈ blockUnipotentSubgroup P A ↔
      (∀ i j, P.blockOf i = P.blockOf j → u.val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
      (∀ i j, P.blockOf j < P.blockOf i → u.val i j = 0) ∧
      (∀ i j, P.blockOf i = P.blockOf j → (u⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
      ∀ i j, P.blockOf j < P.blockOf i → (u⁻¹).val i j = 0 := Iff.rfl

/-- Inclusion $M_P(A) \le P(A)$ of the Levi subgroup into the block parabolic subgroup. -/
theorem blockLeviSubgroup_le_parabolic : blockLeviSubgroup P A ≤ blockParabolicSubgroup P A :=
  fun _ hg ↦ ⟨fun i j hij ↦ hg.1 i j (ne_of_gt hij), fun i j hij ↦ hg.2 i j (ne_of_gt hij)⟩

/-- Inclusion $N_P(A) \le P(A)$ of the unipotent radical into the block parabolic subgroup. -/
theorem blockUnipotentSubgroup_le_parabolic :
    blockUnipotentSubgroup P A ≤ blockParabolicSubgroup P A := fun _ ⟨_, hu, _, hi⟩ ↦ ⟨hu, hi⟩

/-- Trivial intersection $M_P(A) \cap N_P(A) = \{I_n\}$. -/
@[simp, grind =] theorem blockLeviSubgroup_inf_blockUnipotentSubgroup_eq_bot :
    blockLeviSubgroup P A ⊓ blockUnipotentSubgroup P A = ⊥ :=
  eq_bot_iff.mpr fun g ⟨hM, hN⟩ ↦ Subgroup.mem_bot.mpr <| Units.ext <| Matrix.ext fun i j ↦ by
    by_cases hij : P.blockOf i = P.blockOf j
    · exact hN.1 i j hij
    · exact (hM.1 i j hij).trans (Matrix.one_apply_ne (fun h ↦ hij (congrArg P.blockOf h))).symm

variable {A} in
/-- Block-diagonal extraction is multiplicative on block-upper-triangular matrices. -/
private lemma blockDiag_mul {M₁ M₂ : Matrix (Fin n) (Fin n) A}
    (h₁ : ∀ i j, P.blockOf j < P.blockOf i → M₁ i j = 0)
    (h₂ : ∀ i j, P.blockOf j < P.blockOf i → M₂ i j = 0) :
    (Matrix.of fun i j ↦ if P.blockOf i = P.blockOf j then M₁ i j else 0) *
      (Matrix.of fun i j ↦ if P.blockOf i = P.blockOf j then M₂ i j else 0) =
      Matrix.of fun i j ↦ if P.blockOf i = P.blockOf j then (M₁ * M₂) i j else 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.of_apply]
  by_cases hij : P.blockOf i = P.blockOf j
  · simp only [hij, ↓reduceIte, Matrix.mul_apply]; refine sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy (P.blockOf k) (P.blockOf i) with hlt | heq | hgt
    · simp [hlt.ne', h₁ i k hlt]
    · simp [heq.symm, heq.trans hij]
    · simp [h₂ k j (hij ▸ hgt)]
  · simp only [hij, ↓reduceIte]; refine sum_eq_zero fun k _ ↦ ?_
    by_cases hik : P.blockOf i = P.blockOf k <;>
      simp [hik, show P.blockOf i = P.blockOf k → P.blockOf k ≠ P.blockOf j from
        fun h1 h2 ↦ hij (h1.trans h2)]

/-- Block-diagonal extraction fixes the identity matrix $I_n$. -/
private lemma blockDiag_one : (Matrix.of fun i j ↦
    if P.blockOf i = P.blockOf j then (1 : Matrix (Fin n) (Fin n) A) i j else 0) = 1 :=
  Matrix.ext fun i j ↦ by
    by_cases h : P.blockOf i = P.blockOf j
    · simp [h]
    · simp [h, Matrix.one_apply_ne (fun e ↦ h (congrArg P.blockOf e))]

/-- Bundled block-diagonal Levi projection homomorphism $\pi_P \colon P(A) \to M_P(A)$. -/
def blockLeviProj : blockParabolicSubgroup P A →* blockLeviSubgroup P A where
  toFun p := ⟨{ val := Matrix.of fun i j ↦ if P.blockOf i = P.blockOf j then p.1.val i j else 0
                inv := Matrix.of fun i j ↦ if P.blockOf i = P.blockOf j then (p.1⁻¹).val i j else 0
                val_inv := by rw [blockDiag_mul P p.2.1 p.2.2, Units.mul_inv, blockDiag_one]
                inv_val := by rw [blockDiag_mul P p.2.2 p.2.1, Units.inv_mul, blockDiag_one] },
    ⟨fun _ _ h ↦ by simp [h], fun _ _ h ↦ by simp [h]⟩⟩
  map_one' := by exact Subtype.ext <| Units.ext (blockDiag_one P A)
  map_mul' p q := by exact Subtype.ext <| Units.ext (blockDiag_mul P p.2.1 q.2.1).symm

variable {A} in
/-- Matrix-value formula for `AutomorphicForm.blockLeviProj`. -/
lemma blockLeviProj_def (p : blockParabolicSubgroup P A) :
    (blockLeviProj P A p).1.val =
      Matrix.of fun i j ↦ if P.blockOf i = P.blockOf j then p.1.val i j else 0 := rfl

variable {A} in
/-- Entrywise matrix evaluation of `AutomorphicForm.blockLeviProj`. -/
@[simp, grind =] lemma blockLeviProj_val_apply (p : blockParabolicSubgroup P A)
    (i j) :
    (blockLeviProj P A p).1.val i j = if P.blockOf i = P.blockOf j then p.1.val i j else 0 := rfl

variable {A} in
/-- Entrywise inverse-matrix evaluation of `AutomorphicForm.blockLeviProj`. -/
@[simp, grind =] lemma blockLeviProj_inv_apply (p : blockParabolicSubgroup P A)
    (i j) : (blockLeviProj P A p).1.inv i j =
      if P.blockOf i = P.blockOf j then (p.1⁻¹).val i j else 0 := rfl

variable {A} in
/-- The Levi projection $\pi_P \colon P(A) \to M_P(A)$ retracts $M_P(A) \hookrightarrow P(A)$. -/
@[simp, grind =] theorem blockLeviProj_inl (m : blockLeviSubgroup P A) :
    blockLeviProj P A ⟨m.1, blockLeviSubgroup_le_parabolic P A m.2⟩ = m :=
  Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
    rw [blockLeviProj_val_apply]; by_cases hij : P.blockOf i = P.blockOf j <;> simp [hij, m.2.1 i j]

variable {A} in
/-- An element $p \in P(A)$ maps to $1$ under $\pi_P$ iff its matrix lies in $N_P(A)$. -/
@[simp, grind =] theorem blockLeviProj_eq_one_iff {p : blockParabolicSubgroup P A} :
    blockLeviProj P A p = 1 ↔ p.1 ∈ blockUnipotentSubgroup P A := by
  rw [Subtype.ext_iff, Units.ext_iff]
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, p.2.1, fun i j hij ↦ ?_, p.2.2⟩,
    fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · simpa [hij] using congrArg (fun M : Matrix (Fin n) (Fin n) A ↦ M i j) h
  · have hu := congrArg Units.val (inv_eq_one.mpr (Units.ext h))
    simpa [blockLeviProj, hij] using congrArg (fun M ↦ M i j) hu
  · rw [blockLeviProj_val_apply]; by_cases hij : P.blockOf i = P.blockOf j
    · simp [hij, h.1 i j hij]
    · simp [hij, Matrix.one_apply_ne (fun h' ↦ hij (congrArg P.blockOf h'))]

variable {A} in
/-- An element $p \in P(A)$ lies in $\ker(\pi_P)$ iff its matrix lies in $N_P(A)$. -/
theorem mem_ker_blockLeviProj_iff {p : blockParabolicSubgroup P A} :
    p ∈ (blockLeviProj P A).ker ↔ p.1 ∈ blockUnipotentSubgroup P A :=
  (MonoidHom.mem_ker).trans (blockLeviProj_eq_one_iff P)

/-- Kernel identification $\ker(\pi_P) = N_P(A) \cap P(A)$ as subgroups of $P(A)$. -/
theorem ker_blockLeviProj : (blockLeviProj P A).ker =
    (blockUnipotentSubgroup P A).comap (blockParabolicSubgroup P A).subtype :=
  Subgroup.ext fun _ ↦ mem_ker_blockLeviProj_iff P

variable {A} in
/-- Parabolic normalization: $p \in P(A)$ and $u \in N_P(A)$ imply $p u p^{-1} \in N_P(A)$. -/
theorem conj_mem_blockUnipotentSubgroup {p u : GL (Fin n) A}
    (hp : p ∈ blockParabolicSubgroup P A) (hu : u ∈ blockUnipotentSubgroup P A) :
    p * u * p⁻¹ ∈ blockUnipotentSubgroup P A :=
  (mem_ker_blockLeviProj_iff P).mp ((MonoidHom.normal_ker (blockLeviProj P A)).conj_mem
    ⟨u, blockUnipotentSubgroup_le_parabolic P A hu⟩ ((mem_ker_blockLeviProj_iff P).mpr hu) ⟨p, hp⟩)

variable {A} in
/-- Right Levi factorization $P(A) = N_P(A) M_P(A)$. -/
theorem unipotent_mul_levi_eq_parabolic {p : GL (Fin n) A} (hp : p ∈ blockParabolicSubgroup P A) :
    ∃ m ∈ blockLeviSubgroup P A, ∃ u ∈ blockUnipotentSubgroup P A, p = u * m := by
  let p' : blockParabolicSubgroup P A := ⟨p, hp⟩; let m := blockLeviProj P A p'
  let m' : blockParabolicSubgroup P A := ⟨m.1, blockLeviSubgroup_le_parabolic P A m.2⟩
  have hk : p' * m'⁻¹ ∈ (blockLeviProj P A).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, blockLeviProj_inl, mul_inv_cancel]
  exact ⟨m.1, m.2, (p' * m'⁻¹).1, (mem_ker_blockLeviProj_iff P).mp hk,
    (inv_mul_cancel_right p m.1).symm⟩

variable {A} in
/-- Left Levi factorization $P(A) = M_P(A) N_P(A)$. -/
theorem levi_mul_unipotent_eq_parabolic {p : GL (Fin n) A} (hp : p ∈ blockParabolicSubgroup P A) :
    ∃ m ∈ blockLeviSubgroup P A, ∃ u ∈ blockUnipotentSubgroup P A, p = m * u := by
  let p' : blockParabolicSubgroup P A := ⟨p, hp⟩; let m := blockLeviProj P A p'
  let m' : blockParabolicSubgroup P A := ⟨m.1, blockLeviSubgroup_le_parabolic P A m.2⟩
  have hk : m'⁻¹ * p' ∈ (blockLeviProj P A).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, blockLeviProj_inl, inv_mul_cancel]
  exact ⟨m.1, m.2, (m'⁻¹ * p').1, (mem_ker_blockLeviProj_iff P).mp hk,
    (mul_inv_cancel_left m.1 p).symm⟩

/-- Subgroup join identity $M_P(A) \vee N_P(A) = P(A)$ in $\mathrm{GL}_n(A)$. -/
@[simp, grind =] theorem blockLeviSubgroup_sup_blockUnipotentSubgroup :
    blockLeviSubgroup P A ⊔ blockUnipotentSubgroup P A = blockParabolicSubgroup P A :=
  le_antisymm
    (sup_le (blockLeviSubgroup_le_parabolic P A) (blockUnipotentSubgroup_le_parabolic P A))
    fun p hp ↦ by
      obtain ⟨m, hm, u, hu, rfl⟩ := levi_mul_unipotent_eq_parabolic P hp
      exact mul_mem (Subgroup.mem_sup_left hm) (Subgroup.mem_sup_right hu)
end RingSubgroups
/-- Maximal upper-unitriangular subgroup $U_n(A) = N_{(n, \mathrm{id})}(A) \le \mathrm{GL}_n(A)$. -/
def maxUnipotentSubgroup (A : Type*) [CommRing A] (n : ℕ) : Subgroup (GL (Fin n) A) :=
  blockUnipotentSubgroup ⟨n, id⟩ A

/-- Defining formula for `AutomorphicForm.maxUnipotentSubgroup`. -/
lemma maxUnipotentSubgroup_def (A : Type*) [CommRing A] (n : ℕ) :
    maxUnipotentSubgroup A n = blockUnipotentSubgroup ⟨n, id⟩ A := rfl

/-- Superdiagonal sum $\sigma_{\mathrm{sup}}(M) = \sum_{j = i + 1} M_{i, j}$. -/
def superdiagSum {A : Type*} [AddCommMonoid A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n ↦ j.1 = i.1 + 1), M i j

/-- Defining sum formula for `AutomorphicForm.superdiagSum`. -/
lemma superdiagSum_def {A : Type*} [AddCommMonoid A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    superdiagSum M = ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n ↦ j.1 = i.1 + 1), M i j := rfl

/-- The superdiagonal sum of the zero matrix vanishes. -/
@[simp, grind =] lemma superdiagSum_zero {A : Type*} [AddCommMonoid A] {n : ℕ} :
    superdiagSum (0 : Matrix (Fin n) (Fin n) A) = 0 := by simp [superdiagSum]

/-- The superdiagonal sum of the identity matrix $I_n$ vanishes. -/
@[simp, grind =] theorem superdiagSum_one (A : Type*) [Semiring A] (n : ℕ) :
    superdiagSum (1 : Matrix (Fin n) (Fin n) A) = 0 :=
  sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦ Matrix.one_apply_ne fun h ↦ by
    have hv := congrArg Fin.val h; have hj' := (mem_filter.mp hj).2; omega

/-- On $U_n(A)$, `AutomorphicForm.superdiagSum` converts matrix multiplication into addition. -/
theorem superdiagSum_mul {A : Type*} [CommRing A] {n : ℕ} (u v : maxUnipotentSubgroup A n) :
    superdiagSum (u * v).1.val = superdiagSum u.1.val + superdiagSum v.1.val := by
  rcases u.2 with ⟨hu_d, hu_l, -, -⟩; rcases v.2 with ⟨hv_d, hv_l, -, -⟩
  rw [superdiagSum_def, superdiagSum_def, superdiagSum_def, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_; rw [← sum_add_distrib]; refine sum_congr rfl fun j hj ↦ ?_
  have hji : j.1 = i.1 + 1 := (mem_filter.mp hj).2
  change (u.1.val * v.1.val) i j = u.1.val i j + v.1.val i j; rw [Matrix.mul_apply]
  have hsub : ∑ k, u.1.val i k * v.1.val k j =
      ∑ k ∈ ({i, j} : Finset (Fin n)), u.1.val i k * v.1.val k j := by
    symm; refine sum_subset (subset_univ _) fun k _ hk ↦ ?_
    rw [mem_insert, mem_singleton, not_or] at hk; by_cases hik : k < i
    · rw [hu_l i k hik, zero_mul]
    · have hik_le : i.1 ≤ k.1 := not_lt.mp hik
      have hik_ne : k.1 ≠ i.1 := fun h ↦ hk.1 (Fin.ext h)
      have hjk_ne : k.1 ≠ j.1 := fun h ↦ hk.2 (Fin.ext h)
      have hjk : j < k := Fin.lt_def.mpr (by omega)
      rw [hv_l k j hjk, mul_zero]
  rw [hsub, sum_pair (fun h ↦ by have hv := congrArg Fin.val h; omega), hu_d i i rfl,
    hv_d j j rfl, Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, mul_one, add_comm]

/-- Generic unipotent character $\psi_U \colon U_n(A) \to C$ via $\psi(\sigma_{\mathrm{sup}})$. -/
def genericUnipotentChar {A C : Type*} [CommRing A] [CommGroup C] (n : ℕ) (ψ : AddChar A C) :
    maxUnipotentSubgroup A n →* C where
  toFun u := ψ (superdiagSum u.1.val)
  map_one' := by
    change ψ (superdiagSum (1 : Matrix (Fin n) (Fin n) A)) = 1
    rw [superdiagSum_one, AddChar.map_zero_eq_one]
  map_mul' u v := by
    change ψ (superdiagSum (u * v).1.val) = ψ (superdiagSum u.1.val) * ψ (superdiagSum v.1.val)
    rw [superdiagSum_mul, AddChar.map_add_eq_mul]

/-- Evaluation formula for `AutomorphicForm.genericUnipotentChar`. -/
@[simp, grind =] lemma genericUnipotentChar_apply {A C : Type*} [CommRing A] [CommGroup C] (n : ℕ)
    (ψ : AddChar A C) (u : maxUnipotentSubgroup A n) :
    genericUnipotentChar n ψ u = ψ (superdiagSum u.1.val) := rfl
end BlockParabolic

section RightCosetDescent
open MeasureTheory
/-- Right-coset quotient $H \backslash G$ under $x \sim y \iff y x^{-1} \in H$. -/
abbrev RightCosetQuotient {G : Type*} [Group G] (H : Subgroup G) : Type _ :=
  Quotient (QuotientGroup.rightRel H)

/-- Right-translation bijection $R_{g_0}(H x) = H(x g_0)$ on right cosets. -/
def rightMulCoset {G : Type*} [Group G] (H : Subgroup G) (g₀ : G) :
    RightCosetQuotient H ≃ RightCosetQuotient H where
  toFun := Quotient.map' (· * g₀) fun _ _ h ↦ by
    rw [QuotientGroup.rightRel_apply] at h ⊢; convert h using 1; group
  invFun := Quotient.map' (· * g₀⁻¹) fun _ _ h ↦ by
    rw [QuotientGroup.rightRel_apply] at h ⊢; convert h using 1; group
  left_inv z := Quotient.inductionOn z fun x ↦ congrArg (Quotient.mk _) (mul_inv_cancel_right x g₀)
  right_inv z := Quotient.inductionOn z fun x ↦ congrArg (Quotient.mk _) (inv_mul_cancel_right x g₀)

/-- Defining quotient-map formula for `AutomorphicForm.rightMulCoset`. -/
lemma rightMulCoset_def {G : Type*} [Group G] (H : Subgroup G) (g₀ : G)
    (z : RightCosetQuotient H) :
    rightMulCoset H g₀ z = Quotient.map' (· * g₀) (fun _ _ h ↦ by
      rw [QuotientGroup.rightRel_apply] at h ⊢; convert h using 1; group) z := rfl

/-- Action of `AutomorphicForm.rightMulCoset` on a coset representative. -/
@[simp, grind =] lemma rightMulCoset_mk {G : Type*} [Group G] (H : Subgroup G) (g₀ x : G) :
    rightMulCoset H g₀ (Quotient.mk _ x) = Quotient.mk _ (x * g₀) := rfl

/-- Inverse of `AutomorphicForm.rightMulCoset` is right translation by $g_0^{-1}$. -/
@[simp, grind =] lemma rightMulCoset_symm {G : Type*} [Group G] (H : Subgroup G) (g₀ : G) :
    (rightMulCoset H g₀).symm = rightMulCoset H g₀⁻¹ :=
  Equiv.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- Right translation by $1$ acts as the identity on right cosets. -/
@[simp, grind =] lemma rightMulCoset_one {G : Type*} [Group G] (H : Subgroup G)
    (z : RightCosetQuotient H) : rightMulCoset H 1 z = z :=
  Quotient.inductionOn z fun x ↦ congrArg (Quotient.mk _) (mul_one x)

/-- Right-action composition law for `AutomorphicForm.rightMulCoset`. -/
@[simp, grind =] lemma rightMulCoset_mul {G : Type*} [Group G] (H : Subgroup G) (g₁ g₂ : G)
    (z : RightCosetQuotient H) :
    rightMulCoset H (g₁ * g₂) z = rightMulCoset H g₂ (rightMulCoset H g₁ z) :=
  Quotient.inductionOn z fun x ↦ congrArg (Quotient.mk _) (mul_assoc x g₁ g₂).symm

/-- Left invariance $f(h g) = f(g)$ of $f \colon G \to \alpha$ under $H \le G$. -/
def IsLeftSubgroupInvariant {G α : Type*} [Group G] (H : Subgroup G) (f : G → α) : Prop :=
  ∀ h ∈ H, ∀ g : G, f (h * g) = f g

/-- Defining equality for `AutomorphicForm.IsLeftSubgroupInvariant`. -/
lemma isLeftSubgroupInvariant_def {G α : Type*} [Group G] (H : Subgroup G) (f : G → α) :
    IsLeftSubgroupInvariant H f = (∀ h ∈ H, ∀ g : G, f (h * g) = f g) := rfl

/-- Equivalence characterization of `AutomorphicForm.IsLeftSubgroupInvariant`. -/
@[simp, grind =] lemma isLeftSubgroupInvariant_iff {G α : Type*} [Group G] (H : Subgroup G)
    (f : G → α) : IsLeftSubgroupInvariant H f ↔ ∀ h ∈ H, ∀ g : G, f (h * g) = f g := Iff.rfl

/-- Left invariance under $H_1$ and $H_2$ implies left invariance under $H_1 \vee H_2$. -/
theorem IsLeftSubgroupInvariant.sup {G α : Type*} [Group G] {H₁ H₂ : Subgroup G} {f : G → α}
    (h₁ : IsLeftSubgroupInvariant H₁ f) (h₂ : IsLeftSubgroupInvariant H₂ f) :
    IsLeftSubgroupInvariant (H₁ ⊔ H₂) f := by
  let S : Subgroup G :=
    { carrier := {h | ∀ g, f (h * g) = f g}
      mul_mem' := fun ha hb g ↦ by rw [mul_assoc, ha, hb]
      one_mem' := fun g ↦ by simp
      inv_mem' := fun {a} ha g ↦ by simpa using (ha (a⁻¹ * g)).symm }
  have hle : H₁ ⊔ H₂ ≤ S := sup_le (fun x hx ↦ h₁ x hx) (fun x hx ↦ h₂ x hx)
  exact fun h hh ↦ hle hh

/-- Positive and negative `[Nontrivial]` witnesses for `AutomorphicForm.IsLeftSubgroupInvariant`. -/
theorem exists_isLeftSubgroupInvariant :
    (∃ (H : Subgroup (Multiplicative ℤ)) (f : Multiplicative ℤ → ZMod 2),
      (∃ x y, f x ≠ f y) ∧ IsLeftSubgroupInvariant H f) ∧
    ∃ (H : Subgroup (Multiplicative ℤ)) (f : Multiplicative ℤ → ℤ),
      ¬ IsLeftSubgroupInvariant H f := by
  let H : Subgroup (Multiplicative ℤ) :=
    { carrier := {x | Even (Multiplicative.toAdd x)}
      mul_mem' := fun {a b} ha hb ↦ by
        change Even (Multiplicative.toAdd (a * b)); rw [toAdd_mul]; exact ha.add hb
      one_mem' := ⟨0, rfl⟩
      inv_mem' := fun {a} ha ↦ by
        change Even (Multiplicative.toAdd a⁻¹); rw [toAdd_inv]; exact ha.neg }
  refine ⟨⟨H, fun x ↦ ((Multiplicative.toAdd x : ℤ) : ZMod 2), ⟨1, .ofAdd 1, by decide⟩,
    fun h ⟨m, hm⟩ g ↦ ?_⟩, ⟨⊤, Multiplicative.toAdd, fun h ↦ by simpa using h (.ofAdd 1) trivial 1⟩⟩
  simp [toAdd_mul, hm, Int.cast_add, show ((m + m : ℤ) : ZMod 2) = 0 by
    rw [← two_mul, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]]

/-- Descended coset evaluation $\overline{f} \colon H \backslash G \to \alpha$. -/
noncomputable def leftCosetEval {G α : Type*} [Group G] [Zero α] (H : Subgroup G) (f : G → α) :
    RightCosetQuotient H → α :=
  @dite _ (IsLeftSubgroupInvariant H f) (Classical.propDecidable _)
    (fun hf ↦ Quotient.lift f fun a b hab ↦ by
      have h1 := hf (b * a⁻¹) (QuotientGroup.rightRel_apply.mp hab) a
      rw [inv_mul_cancel_right] at h1; exact h1.symm) (fun _ ↦ 0)

/-- Defining formula for `AutomorphicForm.leftCosetEval`. -/
lemma leftCosetEval_def {G α : Type*} [Group G] [Zero α] (H : Subgroup G) (f : G → α) :
    leftCosetEval H f = @dite _ (IsLeftSubgroupInvariant H f) (Classical.propDecidable _)
      (fun hf ↦ Quotient.lift f fun a b hab ↦ by
        have h1 := hf (b * a⁻¹) (QuotientGroup.rightRel_apply.mp hab) a
        rw [inv_mul_cancel_right] at h1; exact h1.symm) (fun _ ↦ 0) := rfl

/-- Evaluation of `AutomorphicForm.leftCosetEval` at a coset representative for left $H$-invariant
$f$. -/
@[grind =] lemma leftCosetEval_mk {G α : Type*} [Group G] [Zero α] {H : Subgroup G}
    {f : G → α} (hf : IsLeftSubgroupInvariant H f) (x : G) :
    leftCosetEval H f (Quotient.mk _ x) = f x := by
  rw [leftCosetEval_def, dite_eq_left_of_eq_true (eq_true hf), Quotient.lift_mk]

/-- The zero function descends to the zero function under `AutomorphicForm.leftCosetEval`. -/
@[simp, grind =] lemma leftCosetEval_zero {G α : Type*} [Group G] [Zero α] (H : Subgroup G) :
    leftCosetEval H (0 : G → α) = 0 :=
  funext fun z ↦ Quotient.inductionOn z fun x ↦ leftCosetEval_mk (fun _ _ _ ↦ rfl) x

/-- Right $G$-invariance $(R_{g_0})_* \mu = \mu$ of a measure $\mu$ on $H \backslash G$. -/
def IsRightInvariantCosetMeasure {G : Type*} [Group G] (H : Subgroup G)
    [MeasurableSpace (RightCosetQuotient H)] (μ : Measure (RightCosetQuotient H)) : Prop :=
  ∀ g₀ : G, Measure.map (rightMulCoset H g₀) μ = μ

/-- Defining equality for `AutomorphicForm.IsRightInvariantCosetMeasure`. -/
lemma isRightInvariantCosetMeasure_def {G : Type*} [Group G] (H : Subgroup G)
    [MeasurableSpace (RightCosetQuotient H)] (μ : Measure (RightCosetQuotient H)) :
    IsRightInvariantCosetMeasure H μ = ∀ g₀ : G, Measure.map (rightMulCoset H g₀) μ = μ := rfl

/-- Equivalence characterization of `AutomorphicForm.IsRightInvariantCosetMeasure`. -/
@[simp, grind =] lemma isRightInvariantCosetMeasure_iff {G : Type*} [Group G] (H : Subgroup G)
    [MeasurableSpace (RightCosetQuotient H)] (μ : Measure (RightCosetQuotient H)) :
    IsRightInvariantCosetMeasure H μ ↔ ∀ g₀ : G, Measure.map (rightMulCoset H g₀) μ = μ := Iff.rfl

/-- Counting measure on any discrete right-coset space is right $G$-invariant. -/
theorem isRightInvariantCosetMeasure_count {G : Type*} [Group G] (H : Subgroup G) :
    @IsRightInvariantCosetMeasure G _ H ⊤ (@Measure.count _ ⊤) := by
  let _ : MeasurableSpace (RightCosetQuotient H) := ⊤; intro g₀
  let e : RightCosetQuotient H ≃ᵐ RightCosetQuotient H :=
    ⟨rightMulCoset H g₀, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  refine le_antisymm ((rightMulCoset H g₀).injective.map_count_le e.measurable) ?_
  calc (Measure.count : Measure (RightCosetQuotient H))
      = (Measure.count.map e.symm).map e := by
        rw [Measure.map_map e.measurable e.symm.measurable]; simp
    _ ≤ Measure.count.map e :=
        Measure.map_mono (e.symm.injective.map_count_le e.symm.measurable) e.measurable

/-- Positive and negative witnesses for `AutomorphicForm.IsRightInvariantCosetMeasure`. -/
theorem exists_isRightInvariantCosetMeasure :
    (∃ (H : Subgroup (Multiplicative ℤ)) (_ : Nontrivial (RightCosetQuotient H))
      (m : MeasurableSpace (RightCosetQuotient H)) (μ : @Measure (RightCosetQuotient H) m),
      μ ≠ 0 ∧ @IsRightInvariantCosetMeasure _ _ H m μ) ∧
    ∃ (H : Subgroup (Multiplicative ℤ)) (m : MeasurableSpace (RightCosetQuotient H))
      (μ : @Measure (RightCosetQuotient H) m), ¬ @IsRightInvariantCosetMeasure _ _ H m μ := by
  let H : Subgroup (Multiplicative ℤ) := ⊥; let _ : MeasurableSpace (RightCosetQuotient H) := ⊤
  have hnt : Nontrivial (RightCosetQuotient H) := ⟨Quotient.mk _ 1, Quotient.mk _ (.ofAdd 1),
    fun h ↦ by simpa [H] using QuotientGroup.rightRel_apply.mp (Quotient.exact h)⟩
  refine ⟨⟨H, hnt, ⊤, Measure.count, NeZero.ne _, isRightInvariantCosetMeasure_count H⟩,
    ⟨H, ⊤, Measure.dirac (Quotient.mk _ 1), fun h ↦ ?_⟩⟩
  let g₁ : Multiplicative ℤ := .ofAdd 1
  have hm : Measurable (rightMulCoset H g₁) := fun _ _ ↦ trivial
  have hs : MeasurableSet ({Quotient.mk (QuotientGroup.rightRel H) 1} : Set _) := trivial
  have hev := congrArg (fun ν : Measure _ ↦ ν {Quotient.mk _ 1}) (h g₁)
  rw [Measure.map_apply hm hs, Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs] at hev
  have hne : Quotient.mk (QuotientGroup.rightRel H) 1 ∉
      rightMulCoset H g₁ ⁻¹' {Quotient.mk _ 1} := fun heq ↦ by
    simpa [H, g₁] using QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
  rw [Set.indicator_of_notMem hne, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at hev
  exact zero_ne_one hev
end RightCosetDescent

end AutomorphicForm
