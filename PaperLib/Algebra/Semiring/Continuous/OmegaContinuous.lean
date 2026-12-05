module

public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.ENat.BigOperators

/-!
# Natural-Ordered and ω-Continuous Semirings

Develops naturally ordered semirings (`NatOrderedSemiring`), `ω`-continuous and fully
`ω`-continuous commutative semirings (`OmegaContinuousSemiring`,
`FullyOmegaContinuousSemiring`), countable sums (`omegaCountSum`), standard models (`ℕ∞`,
`BoolSemifield`, `ι → K`, `MinTropical R`), and Kleene least/greatest fixed-point theorems
(`omegaLfp`, `omegaGfp`).

## Main definitions

* `PaperLib.ContinuousSemiring.natLe`, `PaperLib.ContinuousSemiring.NatOrderedSemiring`,
  `PaperLib.ContinuousSemiring.NatMonotone`, `PaperLib.ContinuousSemiring.NatAntitone`:
  algebraic difference preorder `a ≤ₙ b ↔ ∃ c, a + c = b` and naturally ordered semirings.
* `PaperLib.ContinuousSemiring.OmegaContinuousSemiring`,
  `PaperLib.ContinuousSemiring.omegaSum`, `PaperLib.ContinuousSemiring.kleeneStar`,
  `PaperLib.ContinuousSemiring.omegaCountSum`, `PaperLib.ContinuousSemiring.IsOmegaContinuous`,
  `PaperLib.ContinuousSemiring.IsOmegaContinuousHom`: `ω`-continuous commutative semirings,
  countable sums, Kleene star, and `ω`-continuous maps and homomorphisms.
* `PaperLib.ContinuousSemiring.FullyOmegaContinuousSemiring`,
  `PaperLib.ContinuousSemiring.IsOmegaCoContinuous`, `PaperLib.ContinuousSemiring.omegaLfp`,
  `PaperLib.ContinuousSemiring.omegaGfp`: fully `ω`-continuous semirings, `ω`-co-continuous
  maps, and Kleene least and greatest fixed points.

## Main results

* `PaperLib.ContinuousSemiring.NatOrderedSemiring.toIsZeroSumFree`,
  `PaperLib.ContinuousSemiring.int_not_natOrderedSemiring`: zero-sum-freeness and non-example.
* `PaperLib.ContinuousSemiring.omegaSum_add`,
  `PaperLib.ContinuousSemiring.omegaSum_mul_omegaSum`,
  `PaperLib.ContinuousSemiring.mul_omegaSup`, `PaperLib.ContinuousSemiring.omegaSup_add`,
  `PaperLib.ContinuousSemiring.omegaSup_mul_omegaSup`,
  `PaperLib.ContinuousSemiring.isOmegaContinuousHom_iff_omegaSum`,
  `PaperLib.ContinuousSemiring.omegaCountSum_eq_omegaSum_of_equiv`,
  `PaperLib.ContinuousSemiring.omegaCountSum_mul_omegaCountSum`,
  `PaperLib.ContinuousSemiring.omegaCountSum_fiber`,
  `PaperLib.ContinuousSemiring.one_add_mul_kleeneStar`,
  `PaperLib.ContinuousSemiring.kleeneStar_least`: countable sum, distributivity, and Kleene
  star identities.
* `PaperLib.ENat.instFullyOmegaContinuousSemiring`,
  `PaperLib.BoolSemifield.instFullyOmegaContinuousSemiring`,
  `PaperLib.Pi.instOmegaContinuousSemiring`, `PaperLib.Pi.instFullyOmegaContinuousSemiring`,
  `PaperLib.ContinuousSemiring.nat_not_omegaContinuousSemiring`: standard models and `ℕ`
  non-completeness.
* `PaperLib.ContinuousSemiring.map_omegaLfp`, `PaperLib.ContinuousSemiring.omegaLfp_least`,
  `PaperLib.ContinuousSemiring.omegaLfp_affine_eq`, `PaperLib.ContinuousSemiring.map_omegaGfp`,
  `PaperLib.ContinuousSemiring.omegaGfp_greatest`,
  `PaperLib.ContinuousSemiring.enat_omegaGfp_add_one_eq_top`: Kleene least and greatest
  fixed-point theorems.

## References

* A. K. Salomaa and M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*,
  Springer-Verlag, New York, 1978, DOI `10.1007/978-1-4612-6264-0`.
* J. Esparza, S. Kiefer, and M. Luttenberger, *An Extension of Newton's Method to
  ω-Continuous Semirings*, LNCS 4583, Springer, 2007, pp. 157–168,
  DOI `10.1007/978-3-540-73208-2_17`.
* M. Naaf, *Computing Least and Greatest Fixed Points in Absorptive Semirings*, LNCS 12989,
  Springer, 2021, pp. 344–361, DOI `10.1007/978-3-030-88701-8_21`.
-/

public section

namespace PaperLib.ContinuousSemiring

/-! ### Natural Order and `NatOrderedSemiring` -/

section NatOrder
variable {M K : Type*}
/-- Algebraic difference preorder `natLe a b`, defined by `∃ c, a + c = b` (separate from `LE`
to avoid `PartialOrder` diamonds on `MinTropical R`). -/
@[expose] def natLe [Add M] (a b : M) : Prop := ∃ c : M, a + c = b

theorem natLe_def [Add M] (a b : M) : natLe a b = ∃ c : M, a + c = b := rfl

theorem natLe_iff_exists [Add M] {a b : M} : natLe a b ↔ ∃ c : M, a + c = b := Iff.rfl

@[refl] theorem natLe_refl [AddZeroClass M] (a : M) : natLe a a := ⟨0, add_zero a⟩

theorem natLe_trans [AddSemigroup M] {a b c : M} (hab : natLe a b) (hbc : natLe b c) :
    natLe a c := by
  obtain ⟨x, rfl⟩ := hab; obtain ⟨y, rfl⟩ := hbc; exact ⟨x + y, (add_assoc a x y).symm⟩

@[simp] theorem zero_natLe [AddZeroClass M] (a : M) : natLe 0 a := ⟨a, zero_add a⟩

theorem natLe_add_left [AddCommSemigroup M] (a b : M) : natLe a (b + a) := ⟨b, add_comm a b⟩

theorem natLe_add_right [Add M] (a b : M) : natLe a (a + b) := ⟨b, rfl⟩

theorem natLe.add [AddCommSemigroup M] {a₁ a₂ b₁ b₂ : M} (h₁ : natLe a₁ b₁) (h₂ : natLe a₂ b₂) :
    natLe (a₁ + a₂) (b₁ + b₂) := by
  obtain ⟨c₁, rfl⟩ := h₁; obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ + c₂, (add_add_add_comm a₁ c₁ a₂ c₂).symm⟩

theorem natLe.add_left [AddSemigroup M] (c : M) {a b : M} (h : natLe a b) : natLe (c + a) (c + b) :=
  by obtain ⟨d, rfl⟩ := h; exact ⟨d, add_assoc c a d⟩

theorem natLe.add_right [AddCommSemigroup M] {a b : M} (h : natLe a b) (c : M) :
    natLe (a + c) (b + c) := by obtain ⟨d, rfl⟩ := h; exact ⟨d, (add_right_comm a d c).symm⟩

theorem natLe.mul [NonUnitalNonAssocSemiring K] {a₁ a₂ b₁ b₂ : K} (h₁ : natLe a₁ b₁)
    (h₂ : natLe a₂ b₂) : natLe (a₁ * a₂) (b₁ * b₂) := by
  obtain ⟨c₁, rfl⟩ := h₁; obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨a₁ * c₂ + c₁ * (a₂ + c₂), by rw [← add_assoc, ← mul_add, ← add_mul]⟩

theorem natLe.mul_left [NonUnitalNonAssocSemiring K] (c : K) {a b : K} (h : natLe a b) :
    natLe (c * a) (c * b) := by obtain ⟨d, rfl⟩ := h; exact ⟨c * d, (mul_add c a d).symm⟩

theorem natLe.mul_right [NonUnitalNonAssocSemiring K] {a b : K} (h : natLe a b) (c : K) :
    natLe (a * c) (b * c) := by obtain ⟨d, rfl⟩ := h; exact ⟨d * c, (add_mul a d c).symm⟩

theorem natLe.pow [Semiring K] {a b : K} (h : natLe a b) : ∀ n : ℕ, natLe (a ^ n) (b ^ n)
  | 0 => by simpa using natLe_refl (1 : K)
  | n + 1 => by rw [pow_succ, pow_succ]; exact (natLe.pow h n).mul h

@[simp, grind =] theorem natLe_iff_le [Add M] [LE M] [CanonicallyOrderedAdd M] {a b : M} :
    natLe a b ↔ a ≤ b := by simp only [natLe_iff_exists, le_iff_exists_add, eq_comm]

theorem natLe_iff_add_eq_of_add_idem [AddSemigroup M] (h : ∀ x : M, x + x = x) {a b : M} :
    natLe a b ↔ a + b = b := ⟨by rintro ⟨c, rfl⟩; rw [← add_assoc, h a], fun hab ↦ ⟨b, hab⟩⟩

theorem natLe_iff_add_eq [Semiring K] (h : (1 : K) + 1 = 1) {a b : K} :
    natLe a b ↔ a + b = b := natLe_iff_add_eq_of_add_idem fun x ↦ by
  rw [← one_mul x, ← add_mul, h, one_mul]
end NatOrder

end PaperLib.ContinuousSemiring

namespace PaperLib.Finset
open PaperLib.ContinuousSemiring
variable {ι M : Type*}
theorem sum_natLe_sum [AddCommMonoid M] {s : Finset ι} {f g : ι → M}
    (h : ∀ i ∈ s, natLe (f i) (g i)) : natLe (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem natLe_sum_of_mem [AddCommMonoid M] {s : Finset ι} (f : ι → M) {i : ι}
    (hi : i ∈ s) : natLe (f i) (∑ j ∈ s, f j) := by
  classical
  exact ⟨∑ j ∈ s.erase i, f j, Finset.add_sum_erase s f hi⟩

theorem sum_natLe_sum_of_subset [AddCommMonoid M] {s t : Finset ι}
    (hst : s ⊆ t) (f : ι → M) : natLe (∑ i ∈ s, f i) (∑ i ∈ t, f i) := by
  classical
  exact ⟨∑ i ∈ t \ s, f i, by rw [add_comm, Finset.sum_sdiff hst]⟩
end PaperLib.Finset

namespace PaperLib.ContinuousSemiring

/-- A semiring is *naturally ordered* (`NatOrderedSemiring`) if `natLe` is antisymmetric. -/
class NatOrderedSemiring (K : Type*) [Semiring K] : Prop where
  natLe_antisymm : ∀ {a b : K}, natLe a b → natLe b a → a = b

/-- Antisymmetry of the algebraic difference preorder `natLe` in a `NatOrderedSemiring`. -/
theorem natLe_antisymm {K : Type*} [Semiring K] [NatOrderedSemiring K] {a b : K} :
    natLe a b → natLe b a → a = b :=
  NatOrderedSemiring.natLe_antisymm

@[simp, grind =] theorem natLe_zero_iff {K : Type*} [Semiring K] [NatOrderedSemiring K] {a : K} :
    natLe a 0 ↔ a = 0 := ⟨fun h ↦ natLe_antisymm h (zero_natLe a), fun h ↦ h ▸ natLe_refl (0 : K)⟩

theorem NatOrderedSemiring.of_canonicallyOrderedAdd {K : Type*} [Semiring K] [PartialOrder K]
    [CanonicallyOrderedAdd K] : NatOrderedSemiring K :=
  ⟨fun hab hba ↦ le_antisymm (natLe_iff_le.mp hab) (natLe_iff_le.mp hba)⟩

theorem NatOrderedSemiring.of_add_idem {K : Type*} [Semiring K] (h : ∀ x : K, x + x = x) :
    NatOrderedSemiring K := ⟨fun hab hba ↦ by
  rw [natLe_iff_add_eq_of_add_idem h] at hab hba; rw [← hba, add_comm, hab]⟩

theorem NatOrderedSemiring.of_one_add_one {K : Type*} [Semiring K] (h : (1 : K) + 1 = 1) :
    NatOrderedSemiring K := .of_add_idem fun x ↦ by rw [← one_mul x, ← add_mul, h, one_mul]

instance (priority := 50) NatOrderedSemiring.toIsZeroSumFree (K : Type*) [Semiring K]
    [NatOrderedSemiring K] : IsZeroSumFree K where
  eq_zero_of_add_eq_zero_left {_ b} hab := natLe_zero_iff.mp ⟨b, hab⟩
  eq_zero_of_add_eq_zero_right {a _} hab := natLe_zero_iff.mp ⟨a, add_comm _ a ▸ hab⟩

section MonotoneAntitone
variable {M K : Type*}
/-- A sequence `f : ℕ → M` is `NatMonotone` if `natLe (f n) (f (n + 1))` for all `n`. -/
@[expose] def NatMonotone [Add M] (f : ℕ → M) : Prop := ∀ n : ℕ, natLe (f n) (f (n + 1))

theorem natMonotone_def [Add M] (f : ℕ → M) :
    NatMonotone f = ∀ n : ℕ, natLe (f n) (f (n + 1)) := rfl

@[simp] theorem natMonotone_const [AddZeroClass M] (c : M) :
    NatMonotone (fun _ : ℕ ↦ c) := fun _ ↦ natLe_refl c

theorem NatMonotone.natLe_of_le [AddMonoid M] {f : ℕ → M} (hf : NatMonotone f) {m n : ℕ}
    (hmn : m ≤ n) : natLe (f m) (f n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction k with | zero => simpa using natLe_refl (f m) | succ k ih => exact natLe_trans ih (hf _)

theorem NatMonotone.add [AddCommSemigroup M] {f g : ℕ → M} (hf : NatMonotone f)
    (hg : NatMonotone g) : NatMonotone (fun n ↦ f n + g n) := fun n ↦ (hf n).add (hg n)

theorem NatMonotone.mul [NonUnitalNonAssocSemiring K] {f g : ℕ → K} (hf : NatMonotone f)
    (hg : NatMonotone g) : NatMonotone (fun n ↦ f n * g n) := fun n ↦ (hf n).mul (hg n)

theorem NatMonotone.comp_add [Add M] {f : ℕ → M} (hf : NatMonotone f) (k : ℕ) :
    NatMonotone (fun n ↦ f (n + k)) := fun n ↦ by simpa [Nat.add_right_comm] using hf (n + k)

@[simp, grind =] theorem natMonotone_iff_monotone [AddMonoid M] [Preorder M]
    [CanonicallyOrderedAdd M] {f : ℕ → M} : NatMonotone f ↔ Monotone f :=
  ⟨fun hf ↦ monotone_nat_of_le_succ fun n ↦ natLe_iff_le.mp (hf n),
    fun hf n ↦ natLe_iff_le.mpr (hf (Nat.le_succ n))⟩

theorem natMonotone_partialSum [AddCommMonoid M] (a : ℕ → M) :
    NatMonotone (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) :=
  fun n ↦ ⟨a (n + 1), (Finset.sum_range_succ a (n + 1)).symm⟩

private theorem exists_natSum_eq_of_natMonotone [AddCommMonoid M] {f : ℕ → M}
    (hf : NatMonotone f) : ∃ d : ℕ → M, ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), d i = f n := by
  classical
  refine ⟨fun i ↦ match i with | 0 => f 0 | n + 1 => (hf n).choose, fun n ↦ ?_⟩
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, ih]; exact (hf n).choose_spec

/-- A sequence `f : ℕ → M` is `NatAntitone` if `natLe (f (n + 1)) (f n)` for all `n`. -/
@[expose] def NatAntitone [Add M] (f : ℕ → M) : Prop := ∀ n : ℕ, natLe (f (n + 1)) (f n)

theorem natAntitone_def [Add M] (f : ℕ → M) :
    NatAntitone f = ∀ n : ℕ, natLe (f (n + 1)) (f n) := rfl

@[simp] theorem natAntitone_const [AddZeroClass M] (c : M) :
    NatAntitone (fun _ : ℕ ↦ c) := fun _ ↦ natLe_refl c

theorem NatAntitone.natLe_of_le [AddMonoid M] {f : ℕ → M} (hf : NatAntitone f) {m n : ℕ}
    (hmn : m ≤ n) : natLe (f n) (f m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction k with | zero => simpa using natLe_refl (f m) | succ k ih => exact natLe_trans (hf _) ih

theorem NatAntitone.add [AddCommSemigroup M] {f g : ℕ → M} (hf : NatAntitone f)
    (hg : NatAntitone g) : NatAntitone (fun n ↦ f n + g n) := fun n ↦ (hf n).add (hg n)

theorem NatAntitone.mul [NonUnitalNonAssocSemiring K] {f g : ℕ → K} (hf : NatAntitone f)
    (hg : NatAntitone g) : NatAntitone (fun n ↦ f n * g n) := fun n ↦ (hf n).mul (hg n)

theorem NatAntitone.comp_add [Add M] {f : ℕ → M} (hf : NatAntitone f) (k : ℕ) :
    NatAntitone (fun n ↦ f (n + k)) := fun n ↦ by simpa [Nat.add_right_comm] using hf (n + k)

@[simp, grind =] theorem natAntitone_iff_antitone [AddMonoid M] [Preorder M]
    [CanonicallyOrderedAdd M] {f : ℕ → M} : NatAntitone f ↔ Antitone f :=
  ⟨fun hf ↦ antitone_nat_of_succ_le fun n ↦ natLe_iff_le.mp (hf n),
    fun hf n ↦ natLe_iff_le.mpr (hf (Nat.le_succ n))⟩
end MonotoneAntitone

@[grind =] theorem natLe_pi_iff {ι M : Type*} [Add M] {f g : ι → M} :
    natLe f g ↔ ∀ i : ι, natLe (f i) (g i) := by
  classical
  exact ⟨fun ⟨h, hh⟩ i ↦ ⟨h i, congrFun hh i⟩,
    fun h ↦ ⟨fun i ↦ (h i).choose, funext fun i ↦ (h i).choose_spec⟩⟩

/-- Negative witness: `ℤ` is not a `NatOrderedSemiring`. -/
theorem int_not_natOrderedSemiring : ¬ NatOrderedSemiring ℤ := fun h ↦
  one_ne_zero (h.natLe_antisymm ⟨-1, add_neg_cancel 1⟩ (zero_natLe 1))

end PaperLib.ContinuousSemiring

namespace PaperLib.Nat
@[expose] instance instNatOrderedSemiring : PaperLib.ContinuousSemiring.NatOrderedSemiring ℕ :=
  .of_canonicallyOrderedAdd
end PaperLib.Nat

namespace PaperLib.ENat
@[expose] instance instNatOrderedSemiring : PaperLib.ContinuousSemiring.NatOrderedSemiring ℕ∞ :=
  .of_canonicallyOrderedAdd
end PaperLib.ENat

namespace PaperLib.BoolSemifield
@[expose] instance instNatOrderedSemiring :
    PaperLib.ContinuousSemiring.NatOrderedSemiring BoolSemifield :=
  .of_canonicallyOrderedAdd
end PaperLib.BoolSemifield

namespace PaperLib.Pi
open PaperLib.ContinuousSemiring
@[expose] instance instNatOrderedSemiring {ι K : Type*} [Semiring K] [NatOrderedSemiring K] :
    NatOrderedSemiring (ι → K) :=
  ⟨fun hab hba ↦ funext fun i ↦ natLe_antisymm (natLe_pi_iff.mp hab i) (natLe_pi_iff.mp hba i)⟩
end PaperLib.Pi

namespace PaperLib.MinTropical
open PaperLib.ContinuousSemiring
@[expose] instance instNatOrderedSemiring {R : Type*} [LinearOrderedAddCommMonoidWithTop R] :
    NatOrderedSemiring (MinTropical R) := .of_add_idem MinTropical.add_self

theorem natLe_iff_ge {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {a b : MinTropical R} : natLe a b ↔ b ≤ a := by
  rw [natLe_iff_add_eq_of_add_idem MinTropical.add_self, MinTropical.add_eq_right_iff]
end PaperLib.MinTropical

namespace PaperLib.ContinuousSemiring

/-! ### `OmegaContinuousSemiring`, `omegaSum`, and `kleeneStar` -/

/-- Commutative naturally ordered semiring with `ω`-chain suprema `omegaSup`, distributivity
over `omegaSum`, and partition invariance. -/
class OmegaContinuousSemiring (K : Type*) [CommSemiring K] extends NatOrderedSemiring K where
  /-- Least upper bound of an ascending `ω`-chain (`NatMonotone` sequence) in `K`. -/
  omegaSup : (ℕ → K) → K
  le_omegaSup : ∀ {f : ℕ → K}, NatMonotone f → ∀ n : ℕ, natLe (f n) (omegaSup f)
  omegaSup_le : ∀ {f : ℕ → K} {b : K},
    NatMonotone f → (∀ n : ℕ, natLe (f n) b) → natLe (omegaSup f) b
  mul_omegaSum_axiom : ∀ (c : K) (a : ℕ → K),
    c * omegaSup (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) =
      omegaSup (fun n ↦ ∑ i ∈ Finset.range (n + 1), c * a i)
  omegaSum_partition_axiom : ∀ (a : ℕ → K) (p : ℕ → ℕ),
    omegaSup (fun m ↦ ∑ j ∈ Finset.range (m + 1),
      omegaSup (fun n ↦ ∑ i ∈ Finset.range (n + 1), if p i = j then a i else 0)) =
      omegaSup (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i)

section OmegaContinuousSemiring
open OmegaContinuousSemiring
variable {K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]

/-- Countable infinite sum `∑' i : ℕ, a i` in an `OmegaContinuousSemiring`. -/
@[expose] def omegaSum (a : ℕ → K) : K := omegaSup (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i)

theorem omegaSum_def (a : ℕ → K) :
    omegaSum a = omegaSup (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) := rfl

/-- Kleene star `a* = ∑_{n=0}^∞ a^n` in an `OmegaContinuousSemiring`. -/
@[expose] def kleeneStar (a : K) : K := omegaSum (fun n ↦ a ^ n)

theorem kleeneStar_def (a : K) : kleeneStar a = omegaSum (fun n ↦ a ^ n) := rfl

theorem omegaSup_unique {f : ℕ → K} (hf : NatMonotone f) {b : K} (hub : ∀ n : ℕ, natLe (f n) b)
    (hle : ∀ c : K, (∀ n : ℕ, natLe (f n) c) → natLe b c) : omegaSup f = b :=
  natLe_antisymm (omegaSup_le hf hub) (hle (omegaSup f) (le_omegaSup hf))

theorem omegaSup_mono {f g : ℕ → K} (hf : NatMonotone f) (hg : NatMonotone g)
    (h : ∀ n : ℕ, natLe (f n) (g n)) : natLe (omegaSup f) (omegaSup g) :=
  omegaSup_le hf fun n ↦ natLe_trans (h n) (le_omegaSup hg n)

@[simp] theorem omegaSup_const (c : K) : omegaSup (fun _ : ℕ ↦ c) = c :=
  omegaSup_unique (natMonotone_const c) (fun _ ↦ natLe_refl c) fun _ hc ↦ hc 0

theorem omegaSup_eq_of_eventually_eq {f : ℕ → K} (hf : NatMonotone f) {c : K}
    (hc : ∃ N : ℕ, ∀ n ≥ N, f n = c) : omegaSup f = c := by
  obtain ⟨N, hN⟩ := hc; refine omegaSup_unique hf (fun n ↦ ?_) (fun b hb ↦ hN N le_rfl ▸ hb N)
  have hle : natLe (f n) (f (max n N)) := hf.natLe_of_le (le_max_left n N)
  rwa [hN (max n N) (le_max_right n N)] at hle

theorem omegaSup_shift {f : ℕ → K} (hf : NatMonotone f) (k : ℕ) :
    omegaSup (fun n ↦ f (n + k)) = omegaSup f :=
  natLe_antisymm (omegaSup_le (hf.comp_add k) fun n ↦ le_omegaSup hf (n + k)) (omegaSup_le hf
    fun n ↦ natLe_trans (hf.natLe_of_le (Nat.le_add_right n k)) (le_omegaSup (hf.comp_add k) n))

theorem mul_omegaSum (c : K) (a : ℕ → K) : c * omegaSum a = omegaSum (fun i ↦ c * a i) :=
  mul_omegaSum_axiom c a

theorem omegaSum_mul (a : ℕ → K) (c : K) : omegaSum a * c = omegaSum (fun i ↦ a i * c) := by
  simpa only [mul_comm] using mul_omegaSum c a

theorem omegaSum_partition (a : ℕ → K) (p : ℕ → ℕ) :
    omegaSum (fun j ↦ omegaSum (fun i ↦ if p i = j then a i else 0)) = omegaSum a :=
  omegaSum_partition_axiom a p
end OmegaContinuousSemiring

end PaperLib.ContinuousSemiring

namespace PaperLib.Finset
open PaperLib.ContinuousSemiring OmegaContinuousSemiring
theorem sum_natLe_omegaSum {K : Type*} [CommSemiring K] [OmegaContinuousSemiring K] (s : Finset ℕ)
    (a : ℕ → K) : natLe (∑ i ∈ s, a i) (omegaSum a) :=
  natLe_trans (Finset.sum_natLe_sum_of_subset (fun _ hi ↦
    _root_.Finset.mem_range.mpr (Nat.lt_succ_of_le (_root_.Finset.le_sup (f := id) hi))) a)
    (le_omegaSup (natMonotone_partialSum a) (s.sup id))
end PaperLib.Finset

namespace PaperLib.ContinuousSemiring
section OmegaContinuousSemiring2
open OmegaContinuousSemiring
variable {K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
theorem natLe_omegaSum (a : ℕ → K) (i : ℕ) : natLe (a i) (omegaSum a) := by
  simpa using PaperLib.Finset.sum_natLe_omegaSum {i} a

theorem omegaSum_le {a : ℕ → K} {b : K}
    (h : ∀ n : ℕ, natLe (∑ i ∈ Finset.range (n + 1), a i) b) : natLe (omegaSum a) b :=
  omegaSup_le (natMonotone_partialSum a) h

theorem omegaSum_mono {a b : ℕ → K} (h : ∀ i : ℕ, natLe (a i) (b i)) :
    natLe (omegaSum a) (omegaSum b) := omegaSum_le fun n ↦
  natLe_trans (PaperLib.Finset.sum_natLe_sum fun i _ ↦ h i)
    (le_omegaSup (natMonotone_partialSum b) n)

@[simp, grind =] theorem omegaSum_zero :
    omegaSum (fun _ : ℕ ↦ (0 : K)) = 0 := by simp [omegaSum_def]

theorem omegaSum_eq_sum_of_support_subset {a : ℕ → K} {s : Finset ℕ} (h : ∀ i ∉ s, a i = 0) :
    omegaSum a = ∑ i ∈ s, a i :=
  omegaSup_eq_of_eventually_eq (natMonotone_partialSum a) ⟨s.sup id, fun _ hn ↦
    (_root_.Finset.sum_subset (fun _ hi ↦ _root_.Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((_root_.Finset.le_sup (f := id) hi).trans hn))) fun i _ hi ↦ h i hi).symm⟩

theorem omegaSum_equiv (σ : ℕ ≃ ℕ) (a : ℕ → K) : omegaSum (a ∘ σ) = omegaSum a := by
  refine natLe_antisymm (omegaSum_le fun n ↦ ?_) (omegaSum_le fun n ↦ ?_)
  · exact ((_root_.Finset.sum_image fun _ _ _ _ h ↦ σ.injective h).symm :
      ∑ i ∈ _root_.Finset.range (n + 1), (a ∘ σ) i = _) ▸
      PaperLib.Finset.sum_natLe_omegaSum _ a
  · have hEq : ∑ i ∈ _root_.Finset.range (n + 1), a i =
        ∑ j ∈ (_root_.Finset.range (n + 1)).image σ.symm, (a ∘ σ) j := by
      rw [_root_.Finset.sum_image fun _ _ _ _ h ↦ σ.symm.injective h]
      exact _root_.Finset.sum_congr rfl fun i _ ↦ by simp
    exact hEq ▸ PaperLib.Finset.sum_natLe_omegaSum _ (a ∘ σ)

private lemma omegaSum_filter_parity (c : ℕ → K) (r : ℕ) (hr : r < 2) (a : ℕ → K)
    (ha : ∀ k : ℕ, c (2 * k + r) = a k) :
    omegaSum (fun i ↦ if i % 2 = r then c i else 0) = omegaSum a := by
  refine natLe_antisymm (omegaSum_le fun n ↦ ?_) (omegaSum_le fun n ↦ ?_)
  · let s := ((_root_.Finset.range (n + 1)).filter (· % 2 = r)).image (· / 2)
    have hle : natLe (∑ i ∈ _root_.Finset.range (n + 1), if i % 2 = r then c i else 0)
        (∑ k ∈ s, a k) := by
      rw [← _root_.Finset.sum_filter, _root_.Finset.sum_image fun x hx y hy _ ↦ by
        rw [_root_.Finset.mem_coe, _root_.Finset.mem_filter] at hx hy; omega]
      exact PaperLib.Finset.sum_natLe_sum fun i hi ↦ by
        rw [_root_.Finset.mem_filter] at hi
        rw [← ha (i / 2), (by omega : 2 * (i / 2) + r = i)]
    exact natLe_trans hle (PaperLib.Finset.sum_natLe_omegaSum s a)
  · let t := (_root_.Finset.range (n + 1)).image (fun k ↦ 2 * k + r)
    have hEq : ∑ k ∈ _root_.Finset.range (n + 1), a k =
        ∑ i ∈ t, if i % 2 = r then c i else 0 := by
      rw [_root_.Finset.sum_image fun _ _ _ _ h ↦ by omega]
      exact _root_.Finset.sum_congr rfl fun k _ ↦ by
        simp [(by omega : (2 * k + r) % 2 = r), ha k]
    exact hEq ▸ PaperLib.Finset.sum_natLe_omegaSum t _

theorem omegaSum_add (a b : ℕ → K) : omegaSum a + omegaSum b = omegaSum (fun n ↦ a n + b n) := by
  let c : ℕ → K := fun n ↦ if n % 2 = 0 then a (n / 2) else b (n / 2)
  have h0 := omegaSum_filter_parity c 0 (by decide) a fun k ↦ by dsimp only [c]; simp
  have h1 := omegaSum_filter_parity c 1 (by decide) b fun k ↦ by
    dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]; exact congrArg b (by omega)
  have hp1 : omegaSum c = omegaSum a + omegaSum b := by
    rw [← omegaSum_partition c (· % 2)]
    refine omegaSup_eq_of_eventually_eq (natMonotone_partialSum _) ⟨1, fun m hm ↦ ?_⟩
    have hsub : ({0, 1} : _root_.Finset ℕ) ⊆ _root_.Finset.range (m + 1) := fun j hj ↦ by
      rcases _root_.Finset.mem_insert.mp hj with rfl | hj
      · exact _root_.Finset.mem_range.mpr (by omega)
      · rw [_root_.Finset.mem_singleton.mp hj]; exact _root_.Finset.mem_range.mpr (by omega)
    rw [← _root_.Finset.sum_subset hsub, _root_.Finset.sum_pair (by decide), h0, h1]
    intro j _ hj; simp only [_root_.Finset.mem_insert, _root_.Finset.mem_singleton, not_or] at hj
    have hz : (fun i ↦ if i % 2 = j then c i else 0) = fun _ ↦ 0 := funext fun i ↦ by
      split_ifs with hij; exacts [(by have := Nat.mod_lt i (by decide : 0 < 2); omega), rfl]
    rw [hz, omegaSum_zero]
  have hp2 : omegaSum c = omegaSum (fun n ↦ a n + b n) := by
    rw [← omegaSum_partition c (· / 2)]; congr 1; ext j
    rw [omegaSum_eq_sum_of_support_subset (s := {2 * j, 2 * j + 1}),
      _root_.Finset.sum_pair (by omega)]
    · have hm0 : (2 * j) % 2 = 0 := by omega
      have hm1 : (2 * j + 1) % 2 = 1 := by omega
      dsimp only [c]; split_ifs <;> first | omega | simp [*]
    · intro i hi; simp only [_root_.Finset.mem_insert, _root_.Finset.mem_singleton, not_or] at hi
      split_ifs with hij; exacts [(by omega), rfl]
  exact hp1.symm.trans hp2
end OmegaContinuousSemiring2

end PaperLib.ContinuousSemiring

namespace PaperLib.Finset
open PaperLib.ContinuousSemiring OmegaContinuousSemiring
theorem sum_omegaSum {ι K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
    (s : _root_.Finset ι)
    (a : ι → ℕ → K) : ∑ p ∈ s, omegaSum (a p) = omegaSum (fun i ↦ ∑ p ∈ s, a p i) := by
  classical
  induction s using _root_.Finset.induction_on with | empty => simp | insert p s hp ih =>
    rw [_root_.Finset.sum_insert hp, ih, omegaSum_add]; simp_rw [_root_.Finset.sum_insert hp]
end PaperLib.Finset

namespace PaperLib.ContinuousSemiring
section OmegaContinuousSemiring3
open OmegaContinuousSemiring
variable {K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]

theorem omegaSum_succ (a : ℕ → K) : omegaSum a = a 0 + omegaSum (fun n ↦ a (n + 1)) := by
  have hsh : omegaSum a = omegaSup (fun n ↦ a 0 + ∑ i ∈ Finset.range (n + 1), a (i + 1)) := by
    rw [omegaSum_def, ← omegaSup_shift (natMonotone_partialSum a) 1]
    congr 1; ext n; rw [Finset.sum_range_succ']; ring
  rw [hsh]; refine natLe_antisymm (omegaSup_le
    (fun n ↦ (natLe_refl _).add (natMonotone_partialSum _ n)) fun n ↦
      (natLe_refl (a 0)).add (le_omegaSup (natMonotone_partialSum fun i ↦ a (i + 1)) n)) ?_
  have ha0 : a 0 = omegaSum (fun n ↦ if n = 0 then a 0 else 0) := by
    rw [omegaSum_eq_sum_of_support_subset (s := {0})]
    · simp
    · intro i hi; simp [Finset.mem_singleton.not.mp hi]
  conv_lhs => rw [ha0]
  rw [omegaSum_add]; refine omegaSum_le fun n ↦ ?_
  have hEq : ∑ i ∈ Finset.range (n + 1), ((if i = 0 then a 0 else 0) + a (i + 1)) =
      a 0 + ∑ i ∈ Finset.range (n + 1), a (i + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  exact hEq ▸ le_omegaSup (fun k ↦ (natLe_refl (a 0)).add
    (natMonotone_partialSum (fun i ↦ a (i + 1)) k)) n

theorem omegaSum_mul_omegaSum (a b : ℕ → K) :
    omegaSum a * omegaSum b = omegaSum (fun n ↦ a (Nat.unpair n).1 * b (Nat.unpair n).2) := by
  rw [omegaSum_mul]; simp_rw [mul_omegaSum]
  let c : ℕ → K := fun n ↦ a (Nat.unpair n).1 * b (Nat.unpair n).2
  rw [← omegaSum_partition c (fun n ↦ (Nat.unpair n).1)]; congr 1; ext i
  refine natLe_antisymm (omegaSum_le fun N ↦ ?_) (omegaSum_le fun M ↦ ?_)
  · let t := (Finset.range (N + 1)).image (Nat.pair i)
    have hEq : ∑ j ∈ Finset.range (N + 1), a i * b j =
        ∑ k ∈ t, if (Nat.unpair k).1 = i then c k else 0 := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ (Nat.pair_eq_pair.mp h).2]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [c, Nat.unpair_pair]
    exact hEq ▸ PaperLib.Finset.sum_natLe_omegaSum t _
  · let s := ((Finset.range (M + 1)).filter (fun k ↦ (Nat.unpair k).1 = i)).image
      (fun k ↦ (Nat.unpair k).2)
    have hle : natLe (∑ k ∈ Finset.range (M + 1), if (Nat.unpair k).1 = i then c k else 0)
        (∑ j ∈ s, a i * b j) := by
      rw [← Finset.sum_filter, Finset.sum_image fun k₁ hk₁ k₂ hk₂ h₂ ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
        exact Nat.pairEquiv.symm.injective (Prod.ext (hk₁.2.trans hk₂.2.symm) h₂)]
      exact PaperLib.Finset.sum_natLe_sum fun k hk ↦ by
        rw [Finset.mem_filter] at hk; simp [c, hk.2, natLe_refl]
    exact natLe_trans hle (PaperLib.Finset.sum_natLe_omegaSum s _)

theorem mul_omegaSup (c : K) {f : ℕ → K} (hf : NatMonotone f) :
    c * omegaSup f = omegaSup (fun n ↦ c * f n) := by
  obtain ⟨d, hd⟩ := exists_natSum_eq_of_natMonotone hf
  rw [(funext fun n ↦ (hd n).symm : f = fun n ↦ ∑ i ∈ Finset.range (n + 1), d i),
    mul_omegaSum_axiom]; congr 1; ext n; rw [Finset.mul_sum]

theorem omegaSup_mul {f : ℕ → K} (hf : NatMonotone f) (c : K) :
    omegaSup f * c = omegaSup (fun n ↦ f n * c) := by simpa only [mul_comm] using mul_omegaSup c hf

theorem omegaSup_add {f g : ℕ → K} (hf : NatMonotone f) (hg : NatMonotone g) :
    omegaSup f + omegaSup g = omegaSup (fun n ↦ f n + g n) := by
  obtain ⟨df, hdf⟩ := exists_natSum_eq_of_natMonotone hf
  obtain ⟨dg, hdg⟩ := exists_natSum_eq_of_natMonotone hg
  rw [(funext fun n ↦ (hdf n).symm : f = fun n ↦ ∑ i ∈ Finset.range (n + 1), df i),
    (funext fun n ↦ (hdg n).symm : g = fun n ↦ ∑ i ∈ Finset.range (n + 1), dg i),
    ← omegaSum_def, ← omegaSum_def, omegaSum_add, omegaSum_def]
  congr 1; ext n; rw [Finset.sum_add_distrib]

theorem add_omegaSup (c : K) {f : ℕ → K} (hf : NatMonotone f) :
    c + omegaSup f = omegaSup (fun n ↦ c + f n) := by
  conv_lhs => rw [← omegaSup_const c]; exact omegaSup_add (natMonotone_const c) hf
end OmegaContinuousSemiring3

end PaperLib.ContinuousSemiring

namespace PaperLib.Finset
open PaperLib.ContinuousSemiring OmegaContinuousSemiring
theorem sum_omegaSup {ι K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
    (s : _root_.Finset ι) (g : ι → ℕ → K) (hg : ∀ p ∈ s, NatMonotone (g p)) :
    ∑ p ∈ s, omegaSup (g p) = omegaSup (fun n ↦ ∑ p ∈ s, g p n) := by
  classical
  induction s using _root_.Finset.induction_on with | empty => simp | insert p s hp ih =>
    rw [_root_.Finset.sum_insert hp, ih fun q hq ↦ hg q (_root_.Finset.mem_insert_of_mem hq),
      omegaSup_add (hg p (_root_.Finset.mem_insert_self p s))
        fun n ↦ sum_natLe_sum fun q hq ↦ hg q (_root_.Finset.mem_insert_of_mem hq) n]
    simp_rw [_root_.Finset.sum_insert hp]
end PaperLib.Finset

namespace PaperLib.ContinuousSemiring
section OmegaContinuousSemiring4
open OmegaContinuousSemiring
variable {K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
theorem omegaSup_mul_omegaSup {f g : ℕ → K} (hf : NatMonotone f) (hg : NatMonotone g) :
    omegaSup f * omegaSup g = omegaSup (fun n ↦ f n * g n) := by
  refine natLe_antisymm ?_
    (omegaSup_le (hf.mul hg) fun n ↦ (le_omegaSup hf n).mul (le_omegaSup hg n))
  rw [omegaSup_mul hf]; simp_rw [mul_omegaSup _ hg]
  refine omegaSup_le (fun m ↦ omegaSup_mono (fun n ↦ (natLe_refl _).mul (hg n))
    (fun n ↦ (natLe_refl _).mul (hg n)) fun n ↦ (hf m).mul (natLe_refl _)) fun m ↦
    omegaSup_le (fun n ↦ (natLe_refl _).mul (hg n)) fun n ↦ natLe_trans
      ((hf.natLe_of_le (le_max_left m n)).mul (hg.natLe_of_le (le_max_right m n)))
      (le_omegaSup (hf.mul hg) (max m n))

theorem one_add_mul_kleeneStar (a : K) : 1 + a * kleeneStar a = kleeneStar a := by
  rw [kleeneStar_def, mul_omegaSum, omegaSum_succ (fun n ↦ a ^ n), pow_zero]
  congr 2; ext n; rw [pow_succ']

theorem kleeneStar_eq_one_add_kleeneStar_mul (a : K) : kleeneStar a = 1 + kleeneStar a * a := by
  rw [mul_comm (kleeneStar a) a, one_add_mul_kleeneStar]

@[simp] theorem kleeneStar_zero : kleeneStar (0 : K) = 1 := by
  rw [← one_add_mul_kleeneStar 0, zero_mul, add_zero]

theorem natLe_kleeneStar (a : K) (n : ℕ) : natLe (a ^ n) (kleeneStar a) :=
  natLe_omegaSum (fun k ↦ a ^ k) n

theorem kleeneStar_least {a x : K} (h : natLe (1 + a * x) x) : natLe (kleeneStar a) x := by
  refine omegaSum_le fun n ↦ ?_; induction n with
  | zero => simpa using natLe_trans (natLe_add_right 1 (a * x)) h
  | succ n ih =>
    have hsum : ∑ i ∈ Finset.range (n + 2), a ^ i = 1 + a * ∑ i ∈ Finset.range (n + 1), a ^ i := by
      rw [Finset.sum_range_succ', pow_zero, add_comm _ 1, Finset.mul_sum]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ pow_succ' a i)
    exact hsum ▸ natLe_trans ((natLe_refl 1).add (natLe.mul_left a ih)) h
end OmegaContinuousSemiring4

section IsOmegaContinuous
open OmegaContinuousSemiring
section
variable {A B K : Type*} [CommSemiring A] [OmegaContinuousSemiring A]
  [CommSemiring B] [OmegaContinuousSemiring B] [CommSemiring K] [OmegaContinuousSemiring K]
/-- A map `f : A → K` between `ω`-continuous semirings is `ω`-continuous if it preserves `natLe`
and `omegaSup`. -/
@[expose] def IsOmegaContinuous (f : A → K) : Prop :=
  (∀ ⦃a b : A⦄, natLe a b → natLe (f a) (f b)) ∧
    ∀ (c : ℕ → A), NatMonotone c → f (omegaSup c) = omegaSup (f ∘ c)

theorem isOmegaContinuous_def (f : A → K) : IsOmegaContinuous f =
    ((∀ ⦃a b : A⦄, natLe a b → natLe (f a) (f b)) ∧
      ∀ (c : ℕ → A), NatMonotone c → f (omegaSup c) = omegaSup (f ∘ c)) := rfl

@[grind =] theorem isOmegaContinuous_iff {f : A → K} : IsOmegaContinuous f ↔
    (∀ ⦃a b : A⦄, natLe a b → natLe (f a) (f b)) ∧
      ∀ (c : ℕ → A), NatMonotone c → f (omegaSup c) = omegaSup (f ∘ c) := Iff.rfl

theorem IsOmegaContinuous.comp {f : B → K} {g : A → B} (hf : IsOmegaContinuous f)
    (hg : IsOmegaContinuous g) : IsOmegaContinuous (f ∘ g) :=
  ⟨fun _ _ h ↦ hf.1 (hg.1 h), fun c hc ↦ by
    change f (g (omegaSup c)) = omegaSup (f ∘ g ∘ c)
    rw [hg.2 c hc, hf.2 (g ∘ c) fun n ↦ hg.1 (hc n)]⟩

theorem IsOmegaContinuous.const (c : K) : IsOmegaContinuous (fun _ : A ↦ c) :=
  ⟨fun _ _ _ ↦ natLe_refl c, fun _ _ ↦ (omegaSup_const c).symm⟩

theorem IsOmegaContinuous.add {f g : A → K} (hf : IsOmegaContinuous f) (hg : IsOmegaContinuous g) :
    IsOmegaContinuous (fun x ↦ f x + g x) := ⟨fun _ _ h ↦ (hf.1 h).add (hg.1 h), fun c hc ↦ by
  simpa [Function.comp_def] using (congrArg₂ (· + ·) (hf.2 c hc) (hg.2 c hc)).trans
    (omegaSup_add (fun n ↦ hf.1 (hc n)) (fun n ↦ hg.1 (hc n)))⟩

theorem IsOmegaContinuous.mul {f g : A → K} (hf : IsOmegaContinuous f) (hg : IsOmegaContinuous g) :
    IsOmegaContinuous (fun x ↦ f x * g x) := ⟨fun _ _ h ↦ (hf.1 h).mul (hg.1 h), fun c hc ↦ by
  simpa [Function.comp_def] using (congrArg₂ (· * ·) (hf.2 c hc) (hg.2 c hc)).trans
    (omegaSup_mul_omegaSup (fun n ↦ hf.1 (hc n)) (fun n ↦ hg.1 (hc n)))⟩
end
theorem IsOmegaContinuous.id (K : Type*) [CommSemiring K] [OmegaContinuousSemiring K] :
    IsOmegaContinuous (id : K → K) := ⟨fun _ _ h ↦ h, fun _ _ ↦ rfl⟩

theorem IsOmegaContinuous.add_left {K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
    (c : K) : IsOmegaContinuous (c + ·) := (IsOmegaContinuous.const c).add (IsOmegaContinuous.id K)

theorem IsOmegaContinuous.mul_left {K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
    (c : K) : IsOmegaContinuous (c * ·) := (IsOmegaContinuous.const c).mul (IsOmegaContinuous.id K)
end IsOmegaContinuous

end PaperLib.ContinuousSemiring

namespace PaperLib.RingHom
open PaperLib.ContinuousSemiring
theorem map_natLe {K L : Type*} [Semiring K] [Semiring L] (φ : K →+* L) {a b : K}
    (h : natLe a b) : natLe (φ a) (φ b) := by
  obtain ⟨c, rfl⟩ := h; exact ⟨φ c, (map_add φ a c).symm⟩

theorem natMonotone_comp {K L : Type*} [Semiring K] [Semiring L] (φ : K →+* L)
    {c : ℕ → K} (hc : NatMonotone c) : NatMonotone (φ ∘ c) := fun n ↦ map_natLe φ (hc n)
end PaperLib.RingHom

namespace PaperLib.ContinuousSemiring

section OmegaContinuousHom
open OmegaContinuousSemiring
section
variable {K L : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
  [CommSemiring L] [OmegaContinuousSemiring L]
/-- A semiring homomorphism `φ : K →+* L` is *`ω`-continuous* if it preserves `omegaSup`. -/
@[expose] def IsOmegaContinuousHom (φ : K →+* L) : Prop :=
  ∀ (c : ℕ → K), NatMonotone c → φ (omegaSup c) = omegaSup (φ ∘ c)

theorem isOmegaContinuousHom_def (φ : K →+* L) : IsOmegaContinuousHom φ =
    ∀ (c : ℕ → K), NatMonotone c → φ (omegaSup c) = omegaSup (φ ∘ c) := rfl

@[grind =] theorem isOmegaContinuousHom_iff {φ : K →+* L} : IsOmegaContinuousHom φ ↔
    ∀ (c : ℕ → K), NatMonotone c → φ (omegaSup c) = omegaSup (φ ∘ c) := Iff.rfl

theorem isOmegaContinuousHom_iff_omegaSum {φ : K →+* L} :
    IsOmegaContinuousHom φ ↔ ∀ a : ℕ → K, φ (omegaSum a) = omegaSum (φ ∘ a) := by
  constructor
  · intro hφ a; rw [omegaSum_def, hφ _ (natMonotone_partialSum a), omegaSum_def]
    congr 1; ext n; simp [map_sum]
  · intro hφ c hc; obtain ⟨d, hd⟩ := exists_natSum_eq_of_natMonotone hc
    rw [(funext fun n ↦ (hd n).symm : c = fun n ↦ ∑ i ∈ Finset.range (n + 1), d i),
      ← omegaSum_def, hφ d, omegaSum_def]; congr 1; ext n; simp [map_sum]

theorem IsOmegaContinuousHom.map_omegaSum {φ : K →+* L} (hφ : IsOmegaContinuousHom φ)
    (a : ℕ → K) : φ (omegaSum a) = omegaSum (φ ∘ a) := isOmegaContinuousHom_iff_omegaSum.mp hφ a

theorem IsOmegaContinuousHom.map_kleeneStar {φ : K →+* L} (hφ : IsOmegaContinuousHom φ) (a : K) :
    φ (kleeneStar a) = kleeneStar (φ a) := by
  rw [kleeneStar_def, hφ.map_omegaSum, kleeneStar_def]; congr 1; ext n; simp

theorem isOmegaContinuousHom_iff_isOmegaContinuous {φ : K →+* L} :
    IsOmegaContinuousHom φ ↔ IsOmegaContinuous φ :=
  ⟨fun h ↦ ⟨fun _ _ hab ↦ PaperLib.RingHom.map_natLe φ hab, h⟩, fun h ↦ h.2⟩
end
theorem IsOmegaContinuousHom.id (K : Type*) [CommSemiring K] [OmegaContinuousSemiring K] :
    IsOmegaContinuousHom (RingHom.id K) := fun _ _ ↦ rfl

theorem IsOmegaContinuousHom.comp {K L M : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
    [CommSemiring L] [OmegaContinuousSemiring L] [CommSemiring M] [OmegaContinuousSemiring M]
    {ψ : L →+* M} {φ : K →+* L} (hψ : IsOmegaContinuousHom ψ) (hφ : IsOmegaContinuousHom φ) :
    IsOmegaContinuousHom (ψ.comp φ) := fun c hc ↦ by
  change ψ (φ (omegaSup c)) = omegaSup (ψ ∘ φ ∘ c)
  rw [hφ c hc, hψ (φ ∘ c) (PaperLib.RingHom.natMonotone_comp φ hc)]
end OmegaContinuousHom

/-! ### Countably Indexed Sums `omegaCountSum` -/

section CountableSum
open OmegaContinuousSemiring
variable {K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]

private lemma omegaSum_option_natLe {γ : Type*} (f g : ℕ → Option γ) (w : γ → K)
    (hf_inj : ∀ i j c, f i = some c → f j = some c → i = j)
    (hg_surj : ∀ c : γ, ∃ j : ℕ, g j = some c) :
    natLe (omegaSum fun i ↦ (f i).elim 0 w) (omegaSum fun j ↦ (g j).elim 0 w) := by
  classical
  refine omegaSum_le fun n ↦ ?_
  let s := (Finset.range (n + 1)).filter fun i ↦ (f i).isSome
  have hsplit : ∑ i ∈ Finset.range (n + 1), (f i).elim 0 w = ∑ i ∈ s, (f i).elim 0 w := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i ↦ (f i).isSome) (Finset.range (n + 1)))]
    intro i _ his; rw [Finset.mem_filter, not_and, Bool.not_eq_true] at his
    cases hd : f i <;> simp_all
  let φ : ℕ → ℕ := fun i ↦ match f i with | some c => (hg_surj c).choose | none => 0
  have hinj : Set.InjOn φ ↑s := fun i hi j hj hij ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp hi.2
    obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp hj.2
    exact hf_inj i j c₁ hc₁ ((Option.some.inj
      ((by simpa [φ, hc₁] using (hg_surj c₁).choose_spec : g (φ i) = some c₁).symm.trans
      (congrArg g hij |>.trans (by simpa [φ, hc₂] using (hg_surj c₂).choose_spec)))) ▸ hc₂)
  have hEq : ∑ i ∈ s, (f i).elim 0 w = ∑ j ∈ s.image φ, (g j).elim 0 w := by
    rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi; obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi.2
    rw [hc, (by simpa [φ, hc] using (hg_surj c).choose_spec : g (φ i) = some c)]
  rw [hsplit, hEq]; exact PaperLib.Finset.sum_natLe_omegaSum (s.image φ) _

private lemma omegaSum_option_eq {γ : Type*} (f g : ℕ → Option γ) (w : γ → K)
    (hf_inj : ∀ i j c, f i = some c → f j = some c → i = j)
    (hg_inj : ∀ i j c, g i = some c → g j = some c → i = j)
    (hf_surj : ∀ c : γ, ∃ i : ℕ, f i = some c) (hg_surj : ∀ c : γ, ∃ j : ℕ, g j = some c) :
    omegaSum (fun i ↦ (f i).elim 0 w) = omegaSum (fun j ↦ (g j).elim 0 w) :=
  natLe_antisymm (omegaSum_option_natLe f g w hf_inj hg_surj)
    (omegaSum_option_natLe g f w hg_inj hf_surj)

/-- Sum of `v : α → K` over any countable type `α`, independent of enumeration. -/
@[expose] noncomputable def omegaCountSum {α : Type*} [Countable α] (v : α → K) : K :=
  omegaSum fun n ↦ (@Encodable.decode₂ α (Classical.choice (nonempty_encodable α)) n).elim 0 v

theorem omegaCountSum_def {α : Type*} [Countable α] (v : α → K) : omegaCountSum v =
    omegaSum fun n ↦ (@Encodable.decode₂ α (Classical.choice (nonempty_encodable α)) n).elim 0 v :=
  rfl

private lemma omegaCountSum_eq_of_option {α : Type*} [Countable α] (f : ℕ → Option α) (w : α → K)
    (hf_inj : ∀ i j c, f i = some c → f j = some c → i = j)
    (hf_surj : ∀ c : α, ∃ i : ℕ, f i = some c) :
    omegaSum (fun i ↦ (f i).elim 0 w) = omegaCountSum w := by
  let eα := Classical.choice (nonempty_encodable α)
  exact omegaSum_option_eq f (@Encodable.decode₂ α eα) w hf_inj
    (fun i j c hi hj ↦ ((@Encodable.decode₂_eq_some α eα i c).mp hi).symm.trans
      ((@Encodable.decode₂_eq_some α eα j c).mp hj))
    hf_surj (fun c ↦ ⟨@Encodable.encode α eα c, @Encodable.decode₂_encode α eα c⟩)

theorem omegaCountSum_eq_omegaSum_of_equiv {α : Type*} [Countable α] (e : ℕ ≃ α) (v : α → K) :
    omegaCountSum v = omegaSum (fun n ↦ v (e n)) :=
  (omegaCountSum_eq_of_option (fun n ↦ some (e n)) v
    (fun _ _ _ hi hj ↦ e.injective (Option.some.inj (hi.trans hj.symm)))
    (fun c ↦ ⟨e.symm c, by simp⟩)).symm

theorem omegaCountSum_eq_sum_of_support_subset {α : Type*} [Countable α] {v : α → K}
    {s : Finset α} (h : ∀ a ∉ s, v a = 0) : omegaCountSum v = ∑ a ∈ s, v a := by
  classical
  let eα := Classical.choice (nonempty_encodable α)
  rw [omegaCountSum_def, omegaSum_eq_sum_of_support_subset (s := s.image (@Encodable.encode α eα))]
  · rw [Finset.sum_image fun _ _ _ _ heq ↦ @Encodable.encode_injective α eα _ _ heq]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [@Encodable.decode₂_encode α eα a]; rfl
  · intro i hi; cases hd : @Encodable.decode₂ α eα i with
    | none => rfl
    | some a =>
      exact h a fun has ↦
        absurd (Finset.mem_image.mpr ⟨a, has, (@Encodable.decode₂_eq_some α eα i a).mp hd⟩) hi

theorem omegaCountSum_add {α : Type*} [Countable α] (u v : α → K) :
    omegaCountSum u + omegaCountSum v = omegaCountSum (fun a ↦ u a + v a) := by
  rw [omegaCountSum_def, omegaCountSum_def, omegaSum_add, omegaCountSum_def]
  congr 1; ext n; cases @Encodable.decode₂ α (Classical.choice (nonempty_encodable α)) n <;> simp

theorem mul_omegaCountSum {α : Type*} [Countable α] (c : K) (v : α → K) :
    c * omegaCountSum v = omegaCountSum (fun a ↦ c * v a) := by
  rw [omegaCountSum_def, mul_omegaSum, omegaCountSum_def]
  congr 1; ext n; cases @Encodable.decode₂ α (Classical.choice (nonempty_encodable α)) n <;> simp

theorem omegaCountSum_mul {α : Type*} [Countable α] (v : α → K) (c : K) :
    omegaCountSum v * c = omegaCountSum (fun a ↦ v a * c) := by
  simpa only [mul_comm] using mul_omegaCountSum c v

theorem omegaCountSum_omegaSup {α : Type*} [Countable α] {f : ℕ → α → K}
    (hf : ∀ a : α, NatMonotone (fun n ↦ f n a)) :
    omegaCountSum (fun a ↦ omegaSup (fun n ↦ f n a)) = omegaSup (fun n ↦ omegaCountSum (f n)) := by
  let eα := Classical.choice (nonempty_encodable α)
  have hmono : ∀ n : ℕ, NatMonotone (fun k ↦ (@Encodable.decode₂ α eα n).elim 0 (f k)) :=
    fun n k ↦ by
      cases @Encodable.decode₂ α eα n with | none => exact natLe_refl 0 | some a => exact hf a k
  have houter : NatMonotone (fun k ↦ omegaCountSum (f k)) := fun k ↦ omegaSum_mono fun n ↦ by
    cases @Encodable.decode₂ α eα n with | none => exact natLe_refl 0 | some a => exact hf a k
  refine natLe_antisymm (omegaSum_le fun M ↦ ?_)
    (omegaSup_le houter fun k ↦ omegaSum_mono fun n ↦ ?_)
  · have hswap : (∑ n ∈ Finset.range (M + 1),
        (@Encodable.decode₂ α eα n).elim 0 fun a ↦ omegaSup (fun n ↦ f n a)) =
        ∑ n ∈ Finset.range (M + 1), omegaSup (fun k ↦ (@Encodable.decode₂ α eα n).elim 0 (f k)) :=
      Finset.sum_congr rfl fun n _ ↦ by cases @Encodable.decode₂ α eα n <;> simp
    rw [hswap, PaperLib.Finset.sum_omegaSup _ _ fun n _ ↦ hmono n]
    exact omegaSup_le (fun k ↦ PaperLib.Finset.sum_natLe_sum fun n _ ↦ hmono n k) fun k ↦
      natLe_trans (le_omegaSup (natMonotone_partialSum _) M) (le_omegaSup houter k)
  · cases @Encodable.decode₂ α eα n with
    | none => exact natLe_refl 0 | some a => exact le_omegaSup (hf a) k

theorem omegaCountSum_mul_omegaCountSum {α β : Type*} [Countable α] [Countable β]
    (u : α → K) (v : β → K) :
    omegaCountSum u * omegaCountSum v = omegaCountSum (fun p : α × β ↦ u p.1 * v p.2) := by
  let eα := Classical.choice (nonempty_encodable α)
  let eβ := Classical.choice (nonempty_encodable β)
  let f : ℕ → Option (α × β) := fun k ↦ match @Encodable.decode₂ α eα (Nat.unpair k).1,
      @Encodable.decode₂ β eβ (Nat.unpair k).2 with | some a, some b => some (a, b) | _, _ => none
  have h1 : omegaCountSum u * omegaCountSum v =
      omegaSum fun k ↦ (f k).elim 0 (fun p : α × β ↦ u p.1 * v p.2) := by
    rw [omegaCountSum_def, omegaCountSum_def, omegaSum_mul_omegaSum]; congr 1; ext k
    cases hda : @Encodable.decode₂ α eα (Nat.unpair k).1 <;>
    cases hdb : @Encodable.decode₂ β eβ (Nat.unpair k).2 <;> simp [f, hda, hdb]
  rw [h1]; refine omegaCountSum_eq_of_option f (fun p : α × β ↦ u p.1 * v p.2)
    (fun k₁ k₂ p hk₁ hk₂ ↦ ?_) fun p ↦
    ⟨Nat.pair (@Encodable.encode α eα p.1) (@Encodable.encode β eβ p.2), by
      simp [f, Nat.unpair_pair, @Encodable.decode₂_encode α eα, @Encodable.decode₂_encode β eβ]⟩
  rcases hda₁ : @Encodable.decode₂ α eα (Nat.unpair k₁).1 with _ | a₁ <;>
  rcases hdb₁ : @Encodable.decode₂ β eβ (Nat.unpair k₁).2 with _ | b₁ <;>
    simp [f, hda₁, hdb₁] at hk₁
  rcases hda₂ : @Encodable.decode₂ α eα (Nat.unpair k₂).1 with _ | a₂ <;>
  rcases hdb₂ : @Encodable.decode₂ β eβ (Nat.unpair k₂).2 with _ | b₂ <;>
    simp [f, hda₂, hdb₂] at hk₂
  rcases Prod.ext_iff.mp (hk₁.trans hk₂.symm) with ⟨rfl, rfl⟩
  exact Nat.pairEquiv.symm.injective (Prod.ext
    (((@Encodable.decode₂_eq_some α eα _ _).mp hda₁).symm.trans
      ((@Encodable.decode₂_eq_some α eα _ _).mp hda₂))
    (((@Encodable.decode₂_eq_some β eβ _ _).mp hdb₁).symm.trans
      ((@Encodable.decode₂_eq_some β eβ _ _).mp hdb₂)))

theorem omegaCountSum_fiber {α γ : Type*} [Countable α] [Countable γ] [DecidableEq γ]
    (u : α → K) (p : α → γ) :
    omegaCountSum (fun c : γ ↦ omegaCountSum (fun a : α ↦ if p a = c then u a else 0)) =
      omegaCountSum u := by
  let eα := Classical.choice (nonempty_encodable α)
  let eγ := Classical.choice (nonempty_encodable γ)
  let aSeq : ℕ → K := fun i ↦ (@Encodable.decode₂ α eα i).elim 0 u
  let q : ℕ → ℕ := fun i ↦
    match @Encodable.decode₂ α eα i with | some x => @Encodable.encode γ eγ (p x) | none => 0
  have hEq : omegaCountSum (fun c : γ ↦ omegaCountSum (fun x : α ↦ if p x = c then u x else 0)) =
      omegaSum (fun j ↦ omegaSum (fun i ↦ if q i = j then aSeq i else 0)) := by
    rw [omegaCountSum_def]; congr 1; ext j; cases hdj : @Encodable.decode₂ γ eγ j with
    | none =>
      symm; have hzero : (fun i ↦ if q i = j then aSeq i else 0) = fun _ ↦ 0 := by
        ext i; cases hdi : @Encodable.decode₂ α eα i with | none => simp [aSeq, hdi] | some x =>
          have hne : q i ≠ j := fun hqj ↦ by
            have hdec : @Encodable.decode₂ γ eγ (q i) = some (p x) := by
              simp [q, hdi, @Encodable.decode₂_encode γ eγ]
            rw [hqj, hdj] at hdec; cases hdec
          simp [hne]
      rw [hzero, omegaSum_zero]; rfl
    | some c =>
      rw [Option.elim_some, omegaCountSum_def]; congr 1; ext i
      cases hdi : @Encodable.decode₂ α eα i with | none => simp [aSeq, hdi] | some x =>
        have hqiff : q i = j ↔ p x = c := by
          simp only [q, hdi, ← (@Encodable.decode₂_eq_some γ eγ j c).mp hdj]
          exact (@Encodable.encode_injective γ eγ).eq_iff
        by_cases hp : p x = c <;> simp [aSeq, hdi, hp, hqiff]
  rw [hEq, omegaSum_partition]; rfl

omit [OmegaContinuousSemiring K] in
private lemma map_elim_option {L : Type*} [CommSemiring L] (φ : K →+* L) {α : Type*}
    (v : α → K) (o : Option α) : φ (o.elim 0 v) = o.elim 0 (φ ∘ v) := by cases o <;> simp
end CountableSum

theorem IsOmegaContinuousHom.map_omegaCountSum {K L : Type*} [CommSemiring K]
    [OmegaContinuousSemiring K] [CommSemiring L] [OmegaContinuousSemiring L]
    {φ : K →+* L} (hφ : IsOmegaContinuousHom φ) {α : Type*} [Countable α] (v : α → K) :
    φ (omegaCountSum v) = omegaCountSum (φ ∘ v) := by
  rw [omegaCountSum_def, hφ.map_omegaSum, omegaCountSum_def]; congr 1; ext n
  exact map_elim_option φ v _

/-! ### `FullyOmegaContinuousSemiring`, Instances, and Witnesses -/

/-- Commutative `ω`-continuous semiring closed under `ω`-infima `omegaInf` of antitone chains. -/
class FullyOmegaContinuousSemiring (K : Type*) [CommSemiring K]
    extends OmegaContinuousSemiring K where
  /-- Greatest lower bound of a descending `ω`-chain (`NatAntitone` sequence) in `K`. -/
  omegaInf : (ℕ → K) → K
  omegaInf_le : ∀ {f : ℕ → K}, NatAntitone f → ∀ n : ℕ, natLe (omegaInf f) (f n)
  le_omegaInf : ∀ {f : ℕ → K} {b : K},
    NatAntitone f → (∀ n : ℕ, natLe b (f n)) → natLe b (omegaInf f)
  add_omegaInf : ∀ (c : K) {f : ℕ → K},
    NatAntitone f → c + omegaInf f = omegaInf (fun n ↦ c + f n)
  mul_omegaInf : ∀ (c : K) {f : ℕ → K},
    NatAntitone f → c * omegaInf f = omegaInf (fun n ↦ c * f n)

section FullyOmegaContinuousSemiring
open OmegaContinuousSemiring FullyOmegaContinuousSemiring
variable {K : Type*} [CommSemiring K] [FullyOmegaContinuousSemiring K]

/-- A map `f : K → K` on a fully `ω`-continuous semiring is `ω`-co-continuous if it preserves
`natLe` and `omegaInf`. -/
@[expose] def IsOmegaCoContinuous (f : K → K) : Prop :=
  (∀ ⦃a b : K⦄, natLe a b → natLe (f a) (f b)) ∧
    ∀ (c : ℕ → K), NatAntitone c → f (omegaInf c) = omegaInf (f ∘ c)

theorem isOmegaCoContinuous_def (f : K → K) : IsOmegaCoContinuous f =
    ((∀ ⦃a b : K⦄, natLe a b → natLe (f a) (f b)) ∧
      ∀ (c : ℕ → K), NatAntitone c → f (omegaInf c) = omegaInf (f ∘ c)) := rfl

@[grind =] theorem isOmegaCoContinuous_iff {f : K → K} : IsOmegaCoContinuous f ↔
    (∀ ⦃a b : K⦄, natLe a b → natLe (f a) (f b)) ∧
      ∀ (c : ℕ → K), NatAntitone c → f (omegaInf c) = omegaInf (f ∘ c) := Iff.rfl

theorem omegaInf_unique {f : ℕ → K} (hf : NatAntitone f) {b : K} (hlb : ∀ n : ℕ, natLe b (f n))
    (hge : ∀ c : K, (∀ n : ℕ, natLe c (f n)) → natLe c b) : omegaInf f = b :=
  natLe_antisymm (hge (omegaInf f) (omegaInf_le hf)) (le_omegaInf hf hlb)

theorem omegaInf_mono {f g : ℕ → K} (hf : NatAntitone f) (hg : NatAntitone g)
    (h : ∀ n : ℕ, natLe (f n) (g n)) : natLe (omegaInf f) (omegaInf g) :=
  le_omegaInf hg fun n ↦ natLe_trans (omegaInf_le hf n) (h n)

@[simp] theorem omegaInf_const (c : K) : omegaInf (fun _ : ℕ ↦ c) = c :=
  omegaInf_unique (natAntitone_const c) (fun _ ↦ natLe_refl c) fun _ hc ↦ hc 0

theorem omegaInf_shift {f : ℕ → K} (hf : NatAntitone f) (k : ℕ) :
    omegaInf (fun n ↦ f (n + k)) = omegaInf f :=
  natLe_antisymm (le_omegaInf hf fun n ↦
    natLe_trans (omegaInf_le (hf.comp_add k) n) (hf.natLe_of_le (Nat.le_add_right n k)))
    (le_omegaInf (hf.comp_add k) fun n ↦ omegaInf_le hf (n + k))

theorem omegaInf_add_right {f : ℕ → K} (hf : NatAntitone f) (c : K) :
    omegaInf f + c = omegaInf (fun n ↦ f n + c) := by simpa only [add_comm] using add_omegaInf c hf

theorem omegaInf_mul_right {f : ℕ → K} (hf : NatAntitone f) (c : K) :
    omegaInf f * c = omegaInf (fun n ↦ f n * c) := by simpa only [mul_comm] using mul_omegaInf c hf

theorem omegaInf_add {f g : ℕ → K} (hf : NatAntitone f) (hg : NatAntitone g) :
    omegaInf f + omegaInf g = omegaInf (fun n ↦ f n + g n) := by
  refine natLe_antisymm (le_omegaInf (hf.add hg) fun n ↦ (omegaInf_le hf n).add (omegaInf_le hg n))
    ?_
  rw [omegaInf_add_right hf]; simp_rw [add_omegaInf _ hg]
  refine le_omegaInf (fun m ↦ omegaInf_mono (fun n ↦ (natLe_refl _).add (hg n))
    (fun n ↦ (natLe_refl _).add (hg n)) fun n ↦ (hf m).add (natLe_refl _)) fun m ↦
    le_omegaInf (fun n ↦ (natLe_refl _).add (hg n)) fun n ↦ natLe_trans
      (omegaInf_le (hf.add hg) (max m n))
      ((hf.natLe_of_le (le_max_left m n)).add (hg.natLe_of_le (le_max_right m n)))

theorem omegaInf_mul_omegaInf {f g : ℕ → K} (hf : NatAntitone f) (hg : NatAntitone g) :
    omegaInf f * omegaInf g = omegaInf (fun n ↦ f n * g n) := by
  refine natLe_antisymm (le_omegaInf (hf.mul hg) fun n ↦ (omegaInf_le hf n).mul (omegaInf_le hg n))
    ?_
  rw [omegaInf_mul_right hf]; simp_rw [mul_omegaInf _ hg]
  refine le_omegaInf (fun m ↦ omegaInf_mono (fun n ↦ (natLe_refl _).mul (hg n))
    (fun n ↦ (natLe_refl _).mul (hg n)) fun n ↦ (hf m).mul (natLe_refl _)) fun m ↦
    le_omegaInf (fun n ↦ (natLe_refl _).mul (hg n)) fun n ↦ natLe_trans
      (omegaInf_le (hf.mul hg) (max m n))
      ((hf.natLe_of_le (le_max_left m n)).mul (hg.natLe_of_le (le_max_right m n)))

theorem IsOmegaCoContinuous.id : IsOmegaCoContinuous (id : K → K) := ⟨fun _ _ h ↦ h, fun _ _ ↦ rfl⟩

theorem IsOmegaCoContinuous.comp {f g : K → K} (hf : IsOmegaCoContinuous f)
    (hg : IsOmegaCoContinuous g) : IsOmegaCoContinuous (f ∘ g) :=
  ⟨fun _ _ h ↦ hf.1 (hg.1 h), fun c hc ↦ by
    change f (g (omegaInf c)) = omegaInf (f ∘ g ∘ c)
    rw [hg.2 c hc, hf.2 (g ∘ c) fun n ↦ hg.1 (hc n)]⟩

theorem IsOmegaCoContinuous.const (c : K) : IsOmegaCoContinuous (fun _ : K ↦ c) :=
  ⟨fun _ _ _ ↦ natLe_refl c, fun _ _ ↦ (omegaInf_const c).symm⟩

theorem IsOmegaCoContinuous.add {f g : K → K} (hf : IsOmegaCoContinuous f)
    (hg : IsOmegaCoContinuous g) : IsOmegaCoContinuous (fun x ↦ f x + g x) :=
  ⟨fun _ _ h ↦ (hf.1 h).add (hg.1 h), fun c hc ↦ by
    simpa [Function.comp_def] using (congrArg₂ (· + ·) (hf.2 c hc) (hg.2 c hc)).trans
      (omegaInf_add (fun n ↦ hf.1 (hc n)) (fun n ↦ hg.1 (hc n)))⟩

theorem IsOmegaCoContinuous.mul {f g : K → K} (hf : IsOmegaCoContinuous f)
    (hg : IsOmegaCoContinuous g) : IsOmegaCoContinuous (fun x ↦ f x * g x) :=
  ⟨fun _ _ h ↦ (hf.1 h).mul (hg.1 h), fun c hc ↦ by
    simpa [Function.comp_def] using (congrArg₂ (· * ·) (hf.2 c hc) (hg.2 c hc)).trans
      (omegaInf_mul_omegaInf (fun n ↦ hf.1 (hc n)) (fun n ↦ hg.1 (hc n)))⟩
end FullyOmegaContinuousSemiring

end PaperLib.ContinuousSemiring

namespace PaperLib.ENat
open PaperLib.ContinuousSemiring

noncomputable instance instFullyOmegaContinuousSemiring :
    FullyOmegaContinuousSemiring ℕ∞ where
  omegaSup f := iSup f
  le_omegaSup _ n := natLe_iff_le.mpr (le_iSup _ n)
  omegaSup_le _ hb := natLe_iff_le.mpr (iSup_le fun n ↦ natLe_iff_le.mp (hb n))
  mul_omegaSum_axiom c a := by rw [ENat.mul_iSup]; congr 1; ext n; rw [Finset.mul_sum]
  omegaSum_partition_axiom a p := by
    refine le_antisymm (iSup_le fun m ↦ ?_)
      (iSup_le fun n ↦ le_iSup_of_le ((Finset.range (n + 1)).sup p) ?_)
    · rw [ENat.sum_iSup_of_monotone fun j ↦
        natMonotone_iff_monotone.mp (natMonotone_partialSum fun i ↦ if p i = j then a i else 0)]
      refine iSup_le fun n ↦ le_iSup_of_le n ?_; rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hite : (∑ j ∈ Finset.range (m + 1), if p i = j then a i else 0) =
          if p i ∈ Finset.range (m + 1) then a i else 0 := by simp [Finset.sum_ite_eq]
      rw [hite]; split_ifs <;> simp
    · have hEq : ∑ i ∈ Finset.range (n + 1), a i = ∑ j ∈ Finset.range
          ((Finset.range (n + 1)).sup p + 1), ∑ i ∈ Finset.range (n + 1),
            if p i = j then a i else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i hi ↦ by
          simp [Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := p) hi))]
      rw [hEq]; exact Finset.sum_le_sum fun j _ ↦ le_iSup
        (fun k ↦ ∑ i ∈ Finset.range (k + 1), if p i = j then a i else 0) n
  omegaInf f := iInf f
  omegaInf_le _ n := natLe_iff_le.mpr (iInf_le _ n)
  le_omegaInf _ hb := natLe_iff_le.mpr (le_iInf fun n ↦ natLe_iff_le.mp (hb n))
  add_omegaInf c {_} _ := ENat.add_iInf
  mul_omegaInf c {_} _ := ENat.mul_iInf

@[simp] theorem omegaSup_eq_iSup (f : ℕ → ℕ∞) :
    OmegaContinuousSemiring.omegaSup f = iSup f := rfl

@[simp] theorem omegaInf_eq_iInf (f : ℕ → ℕ∞) :
    FullyOmegaContinuousSemiring.omegaInf f = iInf f := rfl

theorem omegaSum_eq_iSup (a : ℕ → ℕ∞) :
    omegaSum a = ⨆ n : ℕ, ∑ i ∈ Finset.range (n + 1), a i := rfl

theorem kleeneStar_of_ne_zero {a : ℕ∞} (ha : a ≠ 0) : kleeneStar a = ⊤ := by
  refine top_le_iff.mp (ENat.iSup_natCast ▸ iSup_le fun n ↦ ?_)
  have hsum : (n + 1 : ℕ∞) ≤ ∑ i ∈ Finset.range (n + 1), a ^ i :=
    (by simp : (n + 1 : ℕ∞) = ∑ _ ∈ Finset.range (n + 1), (1 : ℕ∞)).trans_le
      (Finset.sum_le_sum fun k _ ↦ one_le_pow_of_one_le' (Order.one_le_iff_ne_zero.mpr ha) k)
  exact le_self_add.trans (hsum.trans (natLe_iff_le.mp
    (OmegaContinuousSemiring.le_omegaSup (natMonotone_partialSum (fun k ↦ a ^ k)) n)))
end PaperLib.ENat

namespace PaperLib.BoolSemifield
open PaperLib.ContinuousSemiring

private lemma sum_eq_one_iff {s : Finset ℕ} {a : ℕ → BoolSemifield} :
    (∑ i ∈ s, a i) = 1 ↔ ∃ i ∈ s, a i = 1 := by
  rw [← _root_.BoolSemifield.ne_zero_iff_eq_one, ne_eq, Finset.sum_eq_zero_iff_of_isZeroSumFree]
  push Not; simp_rw [_root_.BoolSemifield.ne_zero_iff_eq_one]

noncomputable instance instFullyOmegaContinuousSemiring :
    FullyOmegaContinuousSemiring BoolSemifield where
  omegaSup f := by classical exact if ∃ n : ℕ, f n = 1 then 1 else 0
  le_omegaSup {f} _ n := by
    classical
    refine natLe_iff_le.mpr ?_; rcases _root_.BoolSemifield.eq_zero_or_eq_one (f n) with h0 | h1
    · rw [h0]; exact bot_le
    · rw [h1]; split_ifs with h; exacts [le_rfl, (h ⟨n, h1⟩).elim]
  omegaSup_le {f b} _ hb := by
    classical
    refine natLe_iff_le.mpr ?_; rcases _root_.BoolSemifield.eq_zero_or_eq_one b with rfl | rfl
    · split_ifs with h; exacts [(h.choose_spec ▸ natLe_iff_le.mp (hb h.choose)), le_rfl]
    · exact le_top
  mul_omegaSum_axiom c a := by
    classical
    rcases _root_.BoolSemifield.eq_zero_or_eq_one c with rfl | rfl <;> simp
  omegaSum_partition_axiom a p := by
    classical
    simp only [sum_eq_one_iff, Finset.mem_range]
    by_cases hR : ∃ i : ℕ, a i = 1
    · obtain ⟨i, hi⟩ := hR
      have h1 : ∃ m, ∃ j < m + 1, (if ∃ k, ∃ r < k + 1,
          (if p r = j then a r else 0) = 1 then (1 : BoolSemifield) else 0) = 1 := by
        refine ⟨p i, p i, Nat.lt_succ_self _, ?_⟩
        split_ifs with h; exacts [rfl, (h ⟨i, i, Nat.lt_succ_self _, by simp [hi]⟩).elim]
      have h2 : ∃ n, ∃ i < n + 1, a i = 1 := ⟨i, i, Nat.lt_succ_self _, hi⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
    · have hn1 : ¬ ∃ m, ∃ j < m + 1, (if ∃ k, ∃ r < k + 1,
          (if p r = j then a r else 0) = 1 then (1 : BoolSemifield) else 0) = 1 := by
        rintro ⟨_, j, _, hj⟩; split_ifs at hj with h
        · obtain ⟨_, i, _, hi⟩ := h; split_ifs at hi
          exacts [hR ⟨i, hi⟩, absurd hi zero_ne_one]
        · exact absurd hj zero_ne_one
      have hn2 : ¬ ∃ n, ∃ i < n + 1, a i = 1 := fun ⟨_, i, _, hi⟩ ↦ hR ⟨i, hi⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (hn1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hn2 h).elim]
  omegaInf f := by classical exact if ∀ n : ℕ, f n = 1 then 1 else 0
  omegaInf_le {f} _ n := by
    classical
    refine natLe_iff_le.mpr ?_; split_ifs with hall; exacts [(hall n).symm ▸ le_rfl, bot_le]
  le_omegaInf {f b} _ hb := by
    classical
    refine natLe_iff_le.mpr ?_; rcases _root_.BoolSemifield.eq_zero_or_eq_one b with rfl | rfl
    · exact bot_le
    · split_ifs with hall
      · exact le_rfl
      · exact (hall fun n ↦ le_antisymm le_top (natLe_iff_le.mp (hb n))).elim
  add_omegaInf c {f} _ := by
    classical
    rcases _root_.BoolSemifield.eq_zero_or_eq_one c with rfl | rfl
    · simp_rw [zero_add]
    · by_cases hall : ∀ n : ℕ, f n = 1 <;> simp [hall]
  mul_omegaInf c {f} _ := by
    classical
    rcases _root_.BoolSemifield.eq_zero_or_eq_one c with rfl | rfl <;> simp
end PaperLib.BoolSemifield

namespace PaperLib.Pi
open PaperLib.ContinuousSemiring
instance instOmegaContinuousSemiring {ι K : Type*} [CommSemiring K]
    [OmegaContinuousSemiring K] : OmegaContinuousSemiring (ι → K) where
  omegaSup f i := OmegaContinuousSemiring.omegaSup (fun n ↦ f n i)
  le_omegaSup hf n := natLe_pi_iff.mpr fun i ↦
    OmegaContinuousSemiring.le_omegaSup (fun k ↦ natLe_pi_iff.mp (hf k) i) n
  omegaSup_le hf hb := natLe_pi_iff.mpr fun i ↦
    OmegaContinuousSemiring.omegaSup_le (fun k ↦ natLe_pi_iff.mp (hf k) i)
      fun n ↦ natLe_pi_iff.mp (hb n) i
  mul_omegaSum_axiom c a := funext fun i ↦ by
    simpa [Finset.sum_apply] using OmegaContinuousSemiring.mul_omegaSum_axiom (c i) (fun n ↦ a n i)
  omegaSum_partition_axiom a p := funext fun i ↦ by
    simpa [Finset.sum_apply, apply_ite (fun x : ι → K ↦ x i)] using
      OmegaContinuousSemiring.omegaSum_partition_axiom (fun n ↦ a n i) p

@[simp, grind =] theorem omegaSup_apply {ι K : Type*} [CommSemiring K]
    [OmegaContinuousSemiring K] (f : ℕ → ι → K) (i : ι) :
    OmegaContinuousSemiring.omegaSup f i = OmegaContinuousSemiring.omegaSup (fun n ↦ f n i) := rfl

@[simp, grind =] theorem omegaSum_apply {ι K : Type*} [CommSemiring K]
    [OmegaContinuousSemiring K] (a : ℕ → ι → K) (i : ι) :
    omegaSum a i = omegaSum (fun n ↦ a n i) := by
  change OmegaContinuousSemiring.omegaSup (fun n ↦ (∑ j ∈ Finset.range (n + 1), a j) i) = _
  simp [omegaSum_def]

instance instFullyOmegaContinuousSemiring {ι K : Type*} [CommSemiring K]
    [FullyOmegaContinuousSemiring K] : FullyOmegaContinuousSemiring (ι → K) where
  omegaInf f i := FullyOmegaContinuousSemiring.omegaInf (fun n ↦ f n i)
  omegaInf_le hf n := natLe_pi_iff.mpr fun i ↦
    FullyOmegaContinuousSemiring.omegaInf_le (fun k ↦ natLe_pi_iff.mp (hf k) i) n
  le_omegaInf hf hb := natLe_pi_iff.mpr fun i ↦
    FullyOmegaContinuousSemiring.le_omegaInf (fun k ↦ natLe_pi_iff.mp (hf k) i)
      fun n ↦ natLe_pi_iff.mp (hb n) i
  add_omegaInf c {_} hf := funext fun i ↦
    FullyOmegaContinuousSemiring.add_omegaInf (c i) (fun k ↦ natLe_pi_iff.mp (hf k) i)
  mul_omegaInf c {_} hf := funext fun i ↦
    FullyOmegaContinuousSemiring.mul_omegaInf (c i) (fun k ↦ natLe_pi_iff.mp (hf k) i)

@[simp, grind =] theorem omegaInf_apply {ι K : Type*} [CommSemiring K]
    [FullyOmegaContinuousSemiring K] (f : ℕ → ι → K) (i : ι) :
    FullyOmegaContinuousSemiring.omegaInf f i =
      FullyOmegaContinuousSemiring.omegaInf (fun n ↦ f n i) := rfl
end PaperLib.Pi

namespace PaperLib.ContinuousSemiring

/-- Negative witness: `ℕ` admits no `OmegaContinuousSemiring` structure. -/
theorem nat_not_omegaContinuousSemiring : ¬ Nonempty (OmegaContinuousSemiring ℕ) := by
  rintro ⟨inst⟩; let S : ℕ := @OmegaContinuousSemiring.omegaSup ℕ _ inst id
  exact Nat.not_succ_le_self S (natLe_iff_le.mp (@OmegaContinuousSemiring.le_omegaSup ℕ _ inst id
    (fun n ↦ natLe_iff_le.mpr (Nat.le_succ n)) (S + 1)))

/-! ### Kleene Fixed-Point Theorems -/

section KleeneFixedPoint
open OmegaContinuousSemiring FullyOmegaContinuousSemiring

theorem natMonotone_iterate_zero {K : Type*} [Semiring K] {F : K → K}
    (hF : ∀ ⦃a b : K⦄, natLe a b → natLe (F a) (F b)) : NatMonotone (fun n ↦ F^[n] 0) := fun n ↦ by
  induction n with | zero => simp | succ n ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢; exact hF ih

theorem natAntitone_iterate_top {K : Type*} [Semiring K] {t : K} {F : K → K}
    (hF : ∀ ⦃a b : K⦄, natLe a b → natLe (F a) (F b)) (ht : natLe (F t) t) :
    NatAntitone (fun n ↦ F^[n] t) := fun n ↦ by
  induction n with | zero => simpa using ht | succ n ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢; exact hF ih

section Lfp
variable {K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
/-- Least fixed point `sup_{n : ℕ} F^[n] 0` for `ω`-continuous endomorphisms. -/
@[expose] def omegaLfp (F : K → K) : K := omegaSup (fun n ↦ F^[n] 0)

theorem omegaLfp_def (F : K → K) : omegaLfp F = omegaSup (fun n ↦ F^[n] 0) := rfl

theorem iterate_zero_natLe_omegaLfp {F : K → K}
    (hF : ∀ ⦃a b : K⦄, natLe a b → natLe (F a) (F b)) (n : ℕ) :
    natLe (F^[n] 0) (omegaLfp F) := le_omegaSup (natMonotone_iterate_zero hF) n

theorem map_omegaLfp {F : K → K} (hF : IsOmegaContinuous F) : F (omegaLfp F) = omegaLfp F := by
  rw [omegaLfp_def, hF.2 _ (natMonotone_iterate_zero hF.1)]
  exact (funext fun n ↦ (Function.iterate_succ_apply' F n 0).symm :
    (F ∘ fun n ↦ F^[n] 0) = fun n ↦ F^[n + 1] 0) ▸ omegaSup_shift (natMonotone_iterate_zero hF.1) 1

theorem omegaLfp_le {F : K → K} (hF : ∀ ⦃a b : K⦄, natLe a b → natLe (F a) (F b)) {x : K}
    (hx : natLe (F x) x) : natLe (omegaLfp F) x :=
  omegaSup_le (natMonotone_iterate_zero hF) fun n ↦ by
    induction n with | zero => exact zero_natLe x | succ n ih =>
      rw [Function.iterate_succ_apply']; exact natLe_trans (hF ih) hx

theorem omegaLfp_least {F : K → K} (hF : ∀ ⦃a b : K⦄, natLe a b → natLe (F a) (F b)) {x : K}
    (hx : F x = x) : natLe (omegaLfp F) x := omegaLfp_le hF (by rw [hx])

theorem natLe_omegaLfp_of_fix {F : K → K} (hF : IsOmegaContinuous F) {y : K}
    (hy : ∀ x : K, F x = x → natLe y x) : natLe y (omegaLfp F) := hy (omegaLfp F) (map_omegaLfp hF)

theorem omegaLfp_unique {F : K → K} (hF : IsOmegaContinuous F) {x : K} (hfix : F x = x)
    (hleast : ∀ y : K, F y = y → natLe x y) : x = omegaLfp F :=
  natLe_antisymm (hleast (omegaLfp F) (map_omegaLfp hF)) (omegaLfp_least hF.1 hfix)

/-- Sanity witness: `omegaLfp (fun x ↦ b + a * x) = kleeneStar a * b`. -/
theorem omegaLfp_affine_eq (a b : K) : omegaLfp (fun x ↦ b + a * x) = kleeneStar a * b := by
  have hcont : IsOmegaContinuous (fun x ↦ b + a * x) :=
    (IsOmegaContinuous.const b).add ((IsOmegaContinuous.const a).mul (IsOmegaContinuous.id K))
  refine (omegaLfp_unique hcont ?_ fun y hy ↦ ?_).symm
  · calc b + a * (kleeneStar a * b) = (1 + a * kleeneStar a) * b := by ring
      _ = kleeneStar a * b := by rw [one_add_mul_kleeneStar]
  · rw [kleeneStar_def, omegaSum_mul]; refine omegaSum_le fun n ↦ ?_
    induction n with
    | zero => simpa using hy ▸ natLe_add_right b (a * y)
    | succ n ih =>
      have hstep : ∑ i ∈ Finset.range (n + 2), a ^ i * b =
          b + a * ∑ i ∈ Finset.range (n + 1), a ^ i * b := by
        rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm _ b, Finset.mul_sum]
        exact congrArg (b + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', mul_assoc])
      rw [hstep, ← hy]; exact (natLe_refl b).add (natLe.mul_left a ih)
end Lfp

section Gfp
variable {K : Type*} [CommSemiring K] [FullyOmegaContinuousSemiring K]
/-- Greatest fixed point `inf_{n : ℕ} F^[n] t` from top `t` for `ω`-co-continuous maps. -/
@[expose] def omegaGfp (t : K) (F : K → K) : K := omegaInf (fun n ↦ F^[n] t)

theorem omegaGfp_def (t : K) (F : K → K) : omegaGfp t F = omegaInf (fun n ↦ F^[n] t) := rfl

theorem omegaGfp_natLe_iterate {t : K} {F : K → K}
    (hF : ∀ ⦃a b : K⦄, natLe a b → natLe (F a) (F b)) (ht : natLe (F t) t) (n : ℕ) :
    natLe (omegaGfp t F) (F^[n] t) := omegaInf_le (natAntitone_iterate_top hF ht) n

theorem map_omegaGfp {t : K} {F : K → K} (ht : natLe (F t) t) (hF : IsOmegaCoContinuous F) :
    F (omegaGfp t F) = omegaGfp t F := by
  rw [omegaGfp_def, hF.2 _ (natAntitone_iterate_top hF.1 ht)]
  exact (funext fun n ↦ (Function.iterate_succ_apply' F n t).symm :
    (F ∘ fun n ↦ F^[n] t) = fun n ↦ F^[n + 1] t) ▸
      omegaInf_shift (natAntitone_iterate_top hF.1 ht) 1

theorem le_omegaGfp {t : K} (ht : ∀ a : K, natLe a t) {F : K → K}
    (hF : ∀ ⦃a b : K⦄, natLe a b → natLe (F a) (F b)) {x : K} (hx : natLe x (F x)) :
    natLe x (omegaGfp t F) :=
  le_omegaInf (natAntitone_iterate_top hF (ht (F t))) fun n ↦ by
    induction n with | zero => exact ht x | succ n ih =>
      rw [Function.iterate_succ_apply']; exact natLe_trans hx (hF ih)

theorem omegaGfp_greatest {t : K} (ht : ∀ a : K, natLe a t) {F : K → K}
    (hF : ∀ ⦃a b : K⦄, natLe a b → natLe (F a) (F b)) {x : K} (hx : F x = x) :
    natLe x (omegaGfp t F) := le_omegaGfp ht hF (by rw [hx])

theorem omegaGfp_unique {t : K} (ht : ∀ a : K, natLe a t) {F : K → K} (hF : IsOmegaCoContinuous F)
    {x : K} (hfix : F x = x) (hgreat : ∀ y : K, F y = y → natLe y x) : x = omegaGfp t F :=
  natLe_antisymm (omegaGfp_greatest ht hF.1 hfix)
    (hgreat (omegaGfp t F) (map_omegaGfp (ht (F t)) hF))
end Gfp

/-- Concrete fixed-point witness on `ℕ∞`: `omegaGfp ⊤ (fun x ↦ 1 + x) = ⊤`. -/
theorem enat_omegaGfp_add_one_eq_top : omegaGfp (⊤ : ℕ∞) (fun x ↦ 1 + x) = ⊤ :=
  (omegaGfp_unique (fun _ ↦ natLe_iff_le.mpr le_top)
    ((IsOmegaCoContinuous.const 1).add IsOmegaCoContinuous.id) (by simp)
    fun _ _ ↦ natLe_iff_le.mpr le_top).symm

end KleeneFixedPoint
end PaperLib.ContinuousSemiring
