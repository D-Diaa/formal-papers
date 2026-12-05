module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.Basic

import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Mathieu.Eleven

/-!
# Canonical Family Predicates for Almost Simple Group Factorizations

Under standard Lean axioms, family selectors directly on `TauCeti.CFSGIndex`,
`TauCeti.ValidLieTypeIndex`,
`Equiv.Perm (Fin n)`, and `TauCeti.SporadicName` for
`PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex`:

1. **Kazarin solvable-product list**: `TauCeti.CFSGIndex.IsKazarinSolvableFactor` and
   `Group.IsKazarinSolvableFactorSimple`.
2. **Exceptional Lie-type & Hering–Liebeck–Saxl selectors**:
   `TauCeti.LieTypeIndex.IsExceptional`, `TauCeti.ValidLieTypeIndex.IsExceptional`,
   `TauCeti.LieTypeIndex.IsHLSFactorizableExceptional`,
   `TauCeti.ValidLieTypeIndex.IsHLSFactorizableExceptional`,
   `Group.IsExceptionalLieTypeSimple`, and `Group.IsHLSFactorizableExceptional`.
3. **Liebeck–Praeger–Saxl alternating factorization cases**:
   `Equiv.Perm.initialFinsetPermStabilizer`, `Equiv.Perm.alternatingPointwiseFixer`,
   `Equiv.Perm.IsKHomogeneous`, `Equiv.Perm.IsHomogeneousSubfactorPair`, and
   `Equiv.Perm.IsLPSAlternatingFactorizationCase`.
4. **Giudici sporadic solvable-factor list**:
   `TauCeti.SporadicName.IsGiudiciSolvableFactorCase`.

## Main declarations

- `TauCeti.CFSGIndex.IsKazarinSolvableFactor`, `Group.IsKazarinSolvableFactorSimple`.
- `TauCeti.ValidLieTypeIndex.IsExceptional`, `Group.IsExceptionalLieTypeSimple`,
  `Group.IsHLSFactorizableExceptional`.
- `Equiv.Perm.initialFinsetPermStabilizer`, `Equiv.Perm.alternatingPointwiseFixer`,
  `Equiv.Perm.IsKHomogeneous`, `Equiv.Perm.IsHomogeneousSubfactorPair`,
  `Equiv.Perm.IsLPSAlternatingFactorizationCase`.
- `TauCeti.SporadicName.IsGiudiciSolvableFactorCase`.
-/

@[expose] public section

/-! ### 1. Kazarin Solvable-Product Family Predicate -/

section KazarinPredicate
namespace TauCeti.CFSGIndex

/-- Kazarin's selector on `TauCeti.CFSGIndex`: $\mathrm{PSL}_2(q)$ ($q \ge 4$, incl. $A_5, A_6$),
$\mathrm{PSL}_3(q)$ ($q \in \{3, 4, 5, 7, 8\}$), $\mathrm{PSL}_4(2) \cong A_8$, $\mathrm{PSU}_3(8)$,
$\mathrm{PSU}_4(2)$, and $M_{11}$. -/
def IsKazarinSolvableFactor : TauCeti.CFSGIndex → Prop
  | .alternating n _ => n = 5 ∨ n = 6 ∨ n = 8
  | .lie ⟨.A 1 _, _⟩ => True
  | .lie ⟨.A 2 q, _⟩ => q.card = 3 ∨ q.card = 4 ∨ q.card = 5 ∨ q.card = 7 ∨ q.card = 8
  | .lie ⟨.twistedA 2 q, _⟩ => q.card = 8
  | .lie ⟨.twistedA 3 q, _⟩ => q.card = 2
  | .sporadic .M11 => True
  | _ => False

/-- Characterization unfolding `TauCeti.CFSGIndex.IsKazarinSolvableFactor`. -/
@[grind =] theorem isKazarinSolvableFactor_iff (i : TauCeti.CFSGIndex) :
    i.IsKazarinSolvableFactor ↔ match i with
      | .alternating n _ => n = 5 ∨ n = 6 ∨ n = 8
      | .lie ⟨.A 1 _, _⟩ => True
      | .lie ⟨.A 2 q, _⟩ => q.card = 3 ∨ q.card = 4 ∨ q.card = 5 ∨ q.card = 7 ∨ q.card = 8
      | .lie ⟨.twistedA 2 q, _⟩ => q.card = 8
      | .lie ⟨.twistedA 3 q, _⟩ => q.card = 2
      | .sporadic .M11 => True
      | _ => False := Iff.rfl

/-- Decidability of `TauCeti.CFSGIndex.IsKazarinSolvableFactor`. -/
instance instDecidablePredIsKazarinSolvableFactor : DecidablePred IsKazarinSolvableFactor :=
    fun i ↦ by
  cases i with
  | cyclic _ _ => exact isFalse id
  | alternating n _ => rw [isKazarinSolvableFactor_iff]; infer_instance
  | lie d =>
    rcases d with ⟨d, _⟩; cases d with
    | A r q =>
      match r with
      | 1 => exact isTrue trivial
      | 2 => change Decidable (q.card = 3 ∨ _); infer_instance
      | 0 | _ + 3 => exact isFalse id
    | twistedA r q =>
      match r with
      | 2 => change Decidable (q.card = 8); infer_instance
      | 3 => change Decidable (q.card = 2); infer_instance
      | 0 | 1 | _ + 4 => exact isFalse id
    | _ => exact isFalse id
  | sporadic s => cases s <;> first | exact isTrue trivial | exact isFalse id

/-- Every Kazarin solvable-product index is non-cyclic. -/
theorem IsKazarinSolvableFactor.not_isCyclicFamily {i : TauCeti.CFSGIndex}
    (h : i.IsKazarinSolvableFactor) : ¬ i.IsCyclicFamily := by
  cases i with | cyclic _ _ => exact h.elim | alternating _ _ | lie _ | sporadic _ => simp

/-- Every Kazarin solvable-product index carries a finite group. -/
theorem IsKazarinSolvableFactor.finite_group {i : TauCeti.CFSGIndex}
    (h : i.IsKazarinSolvableFactor) : Finite i.Group := by
  cases i with
  | cyclic _ _ => exact h.elim | alternating _ _ | lie _ => infer_instance
  | sporadic s => cases s with | M11 => infer_instance | _ => exact h.elim

end TauCeti.CFSGIndex

/-- $T$ is isomorphic to a finite nonabelian simple group in Kazarin's solvable-product list. -/
def Group.IsKazarinSolvableFactorSimple (T : Type*) [Group T] : Prop :=
  ∃ i : TauCeti.CFSGIndex, i.IsKazarinSolvableFactor ∧ Nonempty (T ≃* i.Group)

/-- Characterization unfolding `Group.IsKazarinSolvableFactorSimple`. -/
@[grind =] theorem Group.isKazarinSolvableFactorSimple_iff (T : Type*) [Group T] :
    Group.IsKazarinSolvableFactorSimple T ↔
      ∃ i : TauCeti.CFSGIndex, i.IsKazarinSolvableFactor ∧ Nonempty (T ≃* i.Group) := Iff.rfl

/-- Isomorphism invariance of `Group.IsKazarinSolvableFactorSimple`. -/
theorem MulEquiv.isKazarinSolvableFactorSimple_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : Group.IsKazarinSolvableFactorSimple G ↔ Group.IsKazarinSolvableFactorSimple H :=
  exists_congr fun _ ↦ and_congr_right' ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Every group satisfying `Group.IsKazarinSolvableFactorSimple` is finite. -/
theorem Group.IsKazarinSolvableFactorSimple.finite {T : Type*} [Group T]
    (h : Group.IsKazarinSolvableFactorSimple T) : Finite T :=
  let ⟨i, hi, ⟨e⟩⟩ := h; have := hi.finite_group; Finite.of_equiv i.Group e.symm.toEquiv

/-- Positive witness: $A_5$ lies in Kazarin's solvable-product list. -/
theorem Group.isKazarinSolvableFactorSimple_alternatingGroup_fin_five :
    Group.IsKazarinSolvableFactorSimple (alternatingGroup (Fin 5)) :=
  ⟨.alternating 5 le_rfl, Or.inl rfl, ⟨MulEquiv.refl _⟩⟩

/-- Positive witness: the Mathieu group $M_{11}$ lies in Kazarin's solvable-product list. -/
theorem Group.isKazarinSolvableFactorSimple_sporadic_M11 :
    Group.IsKazarinSolvableFactorSimple TauCeti.SporadicName.M11.Group :=
  ⟨.sporadic .M11, trivial, ⟨MulEquiv.refl _⟩⟩

/-- Negative witness: the infinite group $\mathrm{PSL}_2(\mathbb{Q})$ does not lie in Kazarin's
list. -/
theorem Group.not_isKazarinSolvableFactorSimple_psl_two_rat :
    ¬ Group.IsKazarinSolvableFactorSimple (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ) :=
  fun h ↦ TauCeti.infinite_isSimpleGroup_psl_two_rat.1.not_finite h.finite

end KazarinPredicate

/-! ### 2. Exceptional Lie-Type and Hering–Liebeck–Saxl Predicates -/

section ExceptionalLieTypePredicates
namespace TauCeti

/-- Whether a `LieTypeIndex` belongs to an exceptional Lie-type family ($E_6, E_7, E_8, F_4, G_2,
{}^2 E_6, {}^3 D_4$, Suzuki–Ree ${}^2 B_2, {}^2 G_2, {}^2 F_4$, or ${}^2 F_4(2)'$). -/
def LieTypeIndex.IsExceptional : LieTypeIndex → Prop
  | .E6 _ | .E7 _ | .E8 _ | .F4 _ | .G2 _ | .twistedE6 _ | .trialityD4 _
  | .suzuki _ | .reeG2 _ | .reeF4 _ | .tits => True
  | _ => False

/-- Characterization unfolding `TauCeti.LieTypeIndex.IsExceptional`. -/
@[simp, grind =] theorem LieTypeIndex.isExceptional_iff (d : LieTypeIndex) :
    d.IsExceptional ↔ match d with
      | .E6 _ | .E7 _ | .E8 _ | .F4 _ | .G2 _ | .twistedE6 _ | .trialityD4 _
      | .suzuki _ | .reeG2 _ | .reeF4 _ | .tits => True
      | _ => False := Iff.rfl

namespace LieTypeIndex

/-- Decidability of `TauCeti.LieTypeIndex.IsExceptional`. -/
instance instDecidablePredIsExceptional : DecidablePred LieTypeIndex.IsExceptional :=
    fun d ↦ by
  cases d <;> first | exact isTrue trivial | exact isFalse id

end LieTypeIndex

/-- Whether a `ValidLieTypeIndex` belongs to an exceptional Lie-type family. -/
def ValidLieTypeIndex.IsExceptional (d : ValidLieTypeIndex) : Prop := d.1.IsExceptional

/-- Characterization unfolding `TauCeti.ValidLieTypeIndex.IsExceptional`. -/
@[simp, grind =] theorem ValidLieTypeIndex.isExceptional_iff (d : ValidLieTypeIndex) :
    d.IsExceptional ↔ d.1.IsExceptional := Iff.rfl

namespace ValidLieTypeIndex

/-- Decidability of `TauCeti.ValidLieTypeIndex.IsExceptional`. -/
instance instDecidablePredIsExceptional :
    DecidablePred ValidLieTypeIndex.IsExceptional := fun d ↦
  inferInstanceAs (Decidable d.1.IsExceptional)

end ValidLieTypeIndex

/-- Hering–Liebeck–Saxl selector on `LieTypeIndex`: $G_2(3^f)$ ($f \ge 1$), $G_2(4)$,
$F_4(2^f)$ ($f \ge 1$), and ${}^2 E_6(2)$. -/
def LieTypeIndex.IsHLSFactorizableExceptional : LieTypeIndex → Prop
  | .G2 q => q.p = 3 ∨ q.card = 4
  | .F4 q => q.p = 2
  | .twistedE6 q => q.card = 2
  | _ => False

/-- Characterization unfolding `TauCeti.LieTypeIndex.IsHLSFactorizableExceptional`. -/
@[simp, grind =] theorem LieTypeIndex.isHLSFactorizableExceptional_iff (d : LieTypeIndex) :
    d.IsHLSFactorizableExceptional ↔ match d with
      | .G2 q => q.p = 3 ∨ q.card = 4 | .F4 q => q.p = 2
      | .twistedE6 q => q.card = 2 | _ => False := Iff.rfl

namespace LieTypeIndex

/-- Decidability of `TauCeti.LieTypeIndex.IsHLSFactorizableExceptional`. -/
instance instDecidablePredIsHLSFactorizableExceptional :
    DecidablePred LieTypeIndex.IsHLSFactorizableExceptional := fun d ↦ by
  cases d with
  | G2 q | F4 q | twistedE6 q => rw [LieTypeIndex.isHLSFactorizableExceptional_iff]; infer_instance
  | _ => exact isFalse id

end LieTypeIndex

/-- Every HLS-factorizable Lie-type index is exceptional. -/
theorem LieTypeIndex.IsHLSFactorizableExceptional.isExceptional {d : LieTypeIndex}
    (h : d.IsHLSFactorizableExceptional) : d.IsExceptional := by
  cases d with | G2 _ | F4 _ | twistedE6 _ => trivial | _ => exact h.elim

/-- Hering–Liebeck–Saxl selector on `ValidLieTypeIndex`. -/
def ValidLieTypeIndex.IsHLSFactorizableExceptional (d : ValidLieTypeIndex) : Prop :=
  d.1.IsHLSFactorizableExceptional

/-- Characterization unfolding `TauCeti.ValidLieTypeIndex.IsHLSFactorizableExceptional`. -/
@[simp, grind =] theorem ValidLieTypeIndex.isHLSFactorizableExceptional_iff
    (d : ValidLieTypeIndex) :
    d.IsHLSFactorizableExceptional ↔ d.1.IsHLSFactorizableExceptional := Iff.rfl

/-- Every HLS-factorizable valid Lie-type index is exceptional. -/
theorem ValidLieTypeIndex.IsHLSFactorizableExceptional.isExceptional {d : ValidLieTypeIndex}
    (h : d.IsHLSFactorizableExceptional) : d.IsExceptional :=
  LieTypeIndex.IsHLSFactorizableExceptional.isExceptional h

end TauCeti

/-- Predicate asserting that $L$ is isomorphic to a finite exceptional Lie-type simple group. -/
def Group.IsExceptionalLieTypeSimple (L : Type*) [Group L] : Prop :=
  ∃ d : TauCeti.ValidLieTypeIndex, d.IsExceptional ∧ Nonempty (L ≃* d.Group)

/-- Characterization unfolding `Group.IsExceptionalLieTypeSimple`. -/
@[grind =] theorem Group.isExceptionalLieTypeSimple_iff (L : Type*) [Group L] :
    Group.IsExceptionalLieTypeSimple L ↔
      ∃ d : TauCeti.ValidLieTypeIndex, d.IsExceptional ∧ Nonempty (L ≃* d.Group) := Iff.rfl

/-- Isomorphism invariance of `Group.IsExceptionalLieTypeSimple`. -/
theorem MulEquiv.isExceptionalLieTypeSimple_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsExceptionalLieTypeSimple G ↔ Group.IsExceptionalLieTypeSimple H :=
  exists_congr fun _ ↦ and_congr_right' ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Every group satisfying `Group.IsExceptionalLieTypeSimple` is finite. -/
theorem Group.IsExceptionalLieTypeSimple.finite {L : Type*} [Group L]
    (h : Group.IsExceptionalLieTypeSimple L) : Finite L :=
  let ⟨d, _, ⟨e⟩⟩ := h; Finite.of_equiv d.Group e.symm.toEquiv

/-- Predicate asserting that $L$ is isomorphic to a Hering–Liebeck–Saxl factorizable exceptional
Lie-type simple group ($G_2(3^f)$, $G_2(4)$, $F_4(2^f)$, or ${}^2 E_6(2)$). -/
def Group.IsHLSFactorizableExceptional (L : Type*) [Group L] : Prop :=
  ∃ d : TauCeti.ValidLieTypeIndex, d.IsHLSFactorizableExceptional ∧ Nonempty (L ≃* d.Group)

/-- Characterization unfolding `Group.IsHLSFactorizableExceptional`. -/
@[grind =] theorem Group.isHLSFactorizableExceptional_iff (L : Type*) [Group L] :
    Group.IsHLSFactorizableExceptional L ↔
      ∃ d : TauCeti.ValidLieTypeIndex,
        d.IsHLSFactorizableExceptional ∧ Nonempty (L ≃* d.Group) := Iff.rfl

/-- Isomorphism invariance of `Group.IsHLSFactorizableExceptional`. -/
theorem MulEquiv.isHLSFactorizableExceptional_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    Group.IsHLSFactorizableExceptional G ↔ Group.IsHLSFactorizableExceptional H :=
  exists_congr fun _ ↦ and_congr_right' ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Every HLS-factorizable simple group is an exceptional Lie-type simple group. -/
theorem Group.IsHLSFactorizableExceptional.isExceptionalLieTypeSimple {L : Type*} [Group L]
    (h : Group.IsHLSFactorizableExceptional L) : Group.IsExceptionalLieTypeSimple L :=
  let ⟨d, hd, he⟩ := h; ⟨d, hd.isExceptional, he⟩

/-- Every group satisfying `Group.IsHLSFactorizableExceptional` is finite. -/
theorem Group.IsHLSFactorizableExceptional.finite {L : Type*} [Group L]
    (h : Group.IsHLSFactorizableExceptional L) : Finite L := h.isExceptionalLieTypeSimple.finite

/-- Positive witness: the Suzuki group $\mathrm{Sz}(8)$ satisfies
`Group.IsExceptionalLieTypeSimple`. -/
theorem Group.isExceptionalLieTypeSimple_suzuki_one :
    Group.IsExceptionalLieTypeSimple
      (TauCeti.ValidLieTypeIndex.Group ⟨.suzuki 1, by simp [TauCeti.LieTypeIndex.valid_iff]⟩) :=
  ⟨⟨.suzuki 1, by simp [TauCeti.LieTypeIndex.valid_iff]⟩, trivial, ⟨MulEquiv.refl _⟩⟩

/-- Negative witness: $\mathbb{Z}$ does not satisfy `Group.IsExceptionalLieTypeSimple`. -/
theorem Group.not_isExceptionalLieTypeSimple_multiplicative_int :
    ¬ Group.IsExceptionalLieTypeSimple (Multiplicative ℤ) := fun h ↦
  have := h.finite; not_finite (Multiplicative ℤ)

end ExceptionalLieTypePredicates

/-! ### 3. Alternating Factorization Predicates -/

section AlternatingFactorizationPredicates
namespace Equiv.Perm

/-- Setwise stabilizer $\mathrm{Sym}(n)_{\{0, \dots, k-1\}} \simeq S_k \times S_{n-k}$. -/
def initialFinsetPermStabilizer (n k : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ i : Fin n, i.val < k ↔ (σ i).val < k}
  one_mem' _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ i := (hτ i).trans (hσ (τ i))
  inv_mem' {σ} hσ i := by
    have h := hσ (σ.symm i); rw [σ.apply_symm_apply] at h; exact h.symm

/-- Membership characterization for `Equiv.Perm.initialFinsetPermStabilizer`. -/
@[simp, grind =] theorem mem_initialFinsetPermStabilizer_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ ∈ initialFinsetPermStabilizer n k ↔ ∀ i : Fin n, i.val < k ↔ (σ i).val < k := Iff.rfl

/-- For $n > 0$, `initialFinsetPermStabilizer n 1` equals the point stabilizer of `0`. -/
theorem initialFinsetPermStabilizer_one_eq_stabilizer {n : ℕ} (hn : 0 < n) :
    initialFinsetPermStabilizer n 1 =
      MulAction.stabilizer (Equiv.Perm (Fin n)) (⟨0, hn⟩ : Fin n) := by
  ext σ
  simp only [mem_initialFinsetPermStabilizer_iff, MulAction.mem_stabilizer_iff,
    Equiv.Perm.smul_def, Nat.lt_one_iff]
  refine ⟨fun h ↦ Fin.ext ((h ⟨0, hn⟩).mp rfl), fun h i ↦ ⟨fun hi ↦ ?_, fun hσi ↦ ?_⟩⟩
  · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi; rw [hi0, h]
  · exact congrArg Fin.val (σ.injective ((Fin.ext hσi : σ i = ⟨0, hn⟩).trans h.symm))

/-- Pointwise fixer of $\{0, \dots, k - 1\}$ inside `alternatingGroup (Fin n)` ($\cong A_{n-k}$). -/
def alternatingPointwiseFixer (n k : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | σ ∈ alternatingGroup (Fin n) ∧ ∀ i : Fin n, i.val < k → σ i = i}
  one_mem' := ⟨(alternatingGroup (Fin n)).one_mem, fun _ _ ↦ rfl⟩
  mul_mem' h₁ h₂ := ⟨(alternatingGroup (Fin n)).mul_mem h₁.1 h₂.1,
    fun i hi ↦ by rw [Equiv.Perm.mul_apply, h₂.2 i hi, h₁.2 i hi]⟩
  inv_mem' {σ} hσ := ⟨(alternatingGroup (Fin n)).inv_mem hσ.1,
    fun i hi ↦ by simpa using congrArg (⇑σ⁻¹) (hσ.2 i hi).symm⟩

/-- Membership characterization for `Equiv.Perm.alternatingPointwiseFixer`. -/
@[simp, grind =] theorem mem_alternatingPointwiseFixer_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ ∈ alternatingPointwiseFixer n k ↔
      σ ∈ alternatingGroup (Fin n) ∧ ∀ i : Fin n, i.val < k → σ i = i := Iff.rfl

/-- Inclusion of `alternatingPointwiseFixer n k` into `initialFinsetPermStabilizer n k`. -/
theorem alternatingPointwiseFixer_le_initialFinsetPermStabilizer (n k : ℕ) :
    alternatingPointwiseFixer n k ≤ initialFinsetPermStabilizer n k := fun σ hσ i ↦
  ⟨fun hi ↦ (hσ.2 i hi).symm ▸ hi, fun hσi ↦ (σ.injective (hσ.2 (σ i) hσi)).symm ▸ hσi⟩

/-- A permutation subgroup $H \le \mathrm{Sym}(n)$ is *$k$-homogeneous* if it acts transitively on
all $k$-element subsets of $\mathrm{Fin}\,n$. -/
def IsKHomogeneous {n : ℕ} (k : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ s t : Finset (Fin n), s.card = k → t.card = k → ∃ σ ∈ H, s.image σ = t

/-- Characterization unfolding `Equiv.Perm.IsKHomogeneous`. -/
@[grind =] theorem isKHomogeneous_iff {n : ℕ} (k : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :
    IsKHomogeneous k H ↔
      ∀ s t : Finset (Fin n), s.card = k → t.card = k → ∃ σ ∈ H, s.image σ = t := Iff.rfl

/-- $1$-homogeneity on `Fin n` is equivalent to pretransitivity. -/
theorem isKHomogeneous_one_iff_isPretransitive {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :
    IsKHomogeneous 1 H ↔ MulAction.IsPretransitive H (Fin n) := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h s t hs ht ↦ ?_⟩
  · obtain ⟨σ, hσ, himg⟩ := h {x} {y} (Finset.card_singleton x) (Finset.card_singleton y)
    rw [Finset.image_singleton, Finset.singleton_inj] at himg; exact ⟨⟨σ, hσ⟩, himg⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs; obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp ht
    obtain ⟨⟨σ, hσ⟩, hσx⟩ := h.exists_smul_eq x y
    exact ⟨σ, hσ, by rw [Finset.image_singleton]; exact congrArg singleton hσx⟩

/-- For $1 \le k < n$, the trivial subgroup `⊥` is never $k$-homogeneous on `Fin n`. -/
theorem not_isKHomogeneous_bot {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ¬ IsKHomogeneous k (⊥ : Subgroup (Equiv.Perm (Fin n))) := by
  intro h
  let f : Fin k ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1, lt_trans i.2 hkn⟩, fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)⟩
  let g : Fin k ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by
      have : a.1 + 1 = b.1 + 1 := congrArg (Fin.val (n := n)) h; omega)⟩
  obtain ⟨σ, hσ, himg⟩ := h (Finset.univ.map f) (Finset.univ.map g) (by simp) (by simp)
  rw [Subgroup.mem_bot.mp hσ] at himg
  have h0s : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.map f :=
    Finset.mem_map.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have h0t : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.map g := by
    rw [← himg]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, h0s, rfl⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h0t
  have : i.1 + 1 = 0 := congrArg (Fin.val (n := n)) hi; omega

/-- Single-direction $k$-homogeneous vs. $A_{n-k}$-containing subfactor condition in
$\mathrm{Sym}(n)$. -/
def IsHomogeneousSubfactorPair {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n))
    (H K : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  IsKHomogeneous k H ∧
    alternatingPointwiseFixer n k ≤ K.map (MulAut.conj π).toMonoidHom ∧
    K.map (MulAut.conj π).toMonoidHom ≤ initialFinsetPermStabilizer n k

/-- Characterization unfolding `Equiv.Perm.IsHomogeneousSubfactorPair`. -/
@[grind =] theorem isHomogeneousSubfactorPair_iff {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n))
    (H K : Subgroup (Equiv.Perm (Fin n))) :
    IsHomogeneousSubfactorPair k π H K ↔
      IsKHomogeneous k H ∧
        alternatingPointwiseFixer n k ≤ K.map (MulAut.conj π).toMonoidHom ∧
        K.map (MulAut.conj π).toMonoidHom ≤ initialFinsetPermStabilizer n k := Iff.rfl

/-- Liebeck–Praeger–Saxl classification cases for a core-free factorization $G = H K$ of
$A_n \le G \le S_n$ ($n \ge 6$) with at least one solvable factor. -/
def IsLPSAlternatingFactorizationCase (n : ℕ)
    (G H K : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  (∃ (k : ℕ) (π : Equiv.Perm (Fin n)), 1 ≤ k ∧ k ≤ 5 ∧
    (IsHomogeneousSubfactorPair k π H K ∨ IsHomogeneousSubfactorPair k π K H)) ∨
  (n = 6 ∧ MulAction.IsPretransitive H (Fin n) ∧ MulAction.IsPretransitive K (Fin n) ∧
    ((Nat.card ↥(H ⊓ G ⊓ alternatingGroup (Fin n)) ∣ 36 ∧
        Nonempty (↥(K ⊓ alternatingGroup (Fin n)) ≃* alternatingGroup (Fin 5))) ∨
     (Nat.card ↥(K ⊓ G ⊓ alternatingGroup (Fin n)) ∣ 36 ∧
        Nonempty (↥(H ⊓ alternatingGroup (Fin n)) ≃* alternatingGroup (Fin 5))))) ∨
  (n = 8 ∧
    ((15 ∣ Nat.card H ∧
        Nonempty (K ≃* ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)))) ∨
     (15 ∣ Nat.card K ∧
        Nonempty (H ≃* ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))))))

/-- Symmetry of `Equiv.Perm.IsLPSAlternatingFactorizationCase` in `H` and `K`. -/
theorem IsLPSAlternatingFactorizationCase.symm {n : ℕ} {G H K : Subgroup (Equiv.Perm (Fin n))}
    (h : IsLPSAlternatingFactorizationCase n G H K) :
    IsLPSAlternatingFactorizationCase n G K H := by
  rcases h with ⟨k, π, h1, h5, hpair⟩ | ⟨h6, hH, hK, hcase⟩ | ⟨h8, hcase⟩
  · exact Or.inl ⟨k, π, h1, h5, hpair.symm⟩
  · exact Or.inr (Or.inl ⟨h6, hK, hH, hcase.symm⟩)
  · exact Or.inr (Or.inr ⟨h8, hcase.symm⟩)

private lemma map_mulAut_conj_one {G : Type*} [Group G] (K : Subgroup G) :
    K.map (MulAut.conj (1 : G)).toMonoidHom = K := by ext x; simp

/-- Positive witness for `Equiv.Perm.IsLPSAlternatingFactorizationCase` at $n = 6$. -/
theorem isLPSAlternatingFactorizationCase_top_fixer_six :
    IsLPSAlternatingFactorizationCase 6 ⊤ ⊤ (alternatingPointwiseFixer 6 1) := by
  refine Or.inl ⟨1, 1, le_rfl, by decide, Or.inl ⟨?_, ?_, ?_⟩⟩
  · rw [isKHomogeneous_one_iff_isPretransitive]
    exact ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
  · rw [map_mulAut_conj_one]
  · rw [map_mulAut_conj_one]; exact alternatingPointwiseFixer_le_initialFinsetPermStabilizer 6 1

/-- Negative witness: the trivial pair `(⊥, ⊥)` fails
`Equiv.Perm.IsLPSAlternatingFactorizationCase 7 ⊤`. -/
theorem not_isLPSAlternatingFactorizationCase_bot_seven :
    ¬ IsLPSAlternatingFactorizationCase 7 ⊤ ⊥ ⊥ := by
  rintro (⟨k, π, hk1, hk5, hpair⟩ | ⟨h6, _⟩ | ⟨h8, _⟩)
  · have hnot : ¬ IsHomogeneousSubfactorPair k π ⊥ ⊥ :=
      fun ⟨hkh, _⟩ ↦ not_isKHomogeneous_bot hk1 (by omega) hkh
    exact hpair.elim hnot hnot
  · omega
  · omega

end Equiv.Perm
end AlternatingFactorizationPredicates

/-! ### 4. Giudici Sporadic Solvable-Factor Predicate -/

section GiudiciSporadicPredicate
namespace TauCeti.SporadicName

/-- Giudici's (2006) exact list of sporadic simple groups whose almost simple extensions admit a
core-free factorization with a solvable factor: $M_{11}, M_{12}, M_{22}, M_{23}, M_{24}, J_2, HS,
He, Suz$. -/
def IsGiudiciSolvableFactorCase : TauCeti.SporadicName → Prop
  | .M11 | .M12 | .M22 | .M23 | .M24 | .J2 | .HS | .He | .Suz => True
  | _ => False

/-- Characterization unfolding `TauCeti.SporadicName.IsGiudiciSolvableFactorCase`. -/
@[simp, grind =] theorem isGiudiciSolvableFactorCase_iff (s : TauCeti.SporadicName) :
    s.IsGiudiciSolvableFactorCase ↔ match s with
      | .M11 | .M12 | .M22 | .M23 | .M24 | .J2 | .HS | .He | .Suz => True
      | _ => False := Iff.rfl

/-- Decidability of `TauCeti.SporadicName.IsGiudiciSolvableFactorCase`. -/
instance instDecidablePredIsGiudiciSolvableFactorCase :
    DecidablePred IsGiudiciSolvableFactorCase := fun s ↦ by
  cases s <;> first | exact isTrue trivial | exact isFalse id

end TauCeti.SporadicName
end GiudiciSporadicPredicate
