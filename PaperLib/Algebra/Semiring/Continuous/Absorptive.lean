module

public import PaperLib.Algebra.Semiring.Continuous.OmegaContinuous
public import PaperLib.Algebra.Semiring.Provenance
public import Mathlib.Data.Fintype.Order

/-!
# Absorptive Semirings, Infinite Powers, and Canonical Models

Develops absorptive semirings (`ProvenanceSemiring.IsAbsorptive`), infinite and `ℕ∞`-indexed powers
(`PaperLib.ContinuousSemiring.infPow`, `PaperLib.ContinuousSemiring.enatPow`), chain positivity
(`PaperLib.ContinuousSemiring.IsChainPositive`), canonical fully `ω`-continuous absorptive semiring
models (`BoolSemifield`, `ProvenanceSemiring.Viterbi`, `MinTropical (WithTop ℝ≥0)`,
`ProvenanceSemiring.LatticeSemiring`), and the semiring isomorphism
`PaperLib.ContinuousSemiring.tropRingEquivViterbi`. All proofs use only standard Lean axioms.

## Main definitions

* `PaperLib.ContinuousSemiring.IsOmegaCoContinuousHom`: `ω`-co-continuous semiring homomorphisms
  preserving infima of descending `ω`-chains.
* `PaperLib.ContinuousSemiring.infPow`, `PaperLib.ContinuousSemiring.enatPow`: infinite and
  `ℕ∞`-indexed powers in a fully `ω`-continuous semiring.
* `PaperLib.ContinuousSemiring.IsChainPositive`: chain positivity of naturally ordered semirings.
* `PaperLib.ContinuousSemiring.FullyOmegaContinuousSemiring.ofCompleteLattice`,
  `PaperLib.ContinuousSemiring.FullyOmegaContinuousSemiring.ofRingEquiv`: structural constructors
  for full `ω`-continuity.
* `PaperLib.ContinuousSemiring.viterbiCompleteLinearOrder`,
  `PaperLib.ContinuousSemiring.tropRingEquivViterbi`,
  `PaperLib.ContinuousSemiring.latticeSemiringCompleteLinearOrder`,
  `PaperLib.ContinuousSemiring.latticeSemiringFullyOmegaContinuousOfFinite`: order structures and
  semiring isomorphism on canonical models.

## Main results

* `PaperLib.ContinuousSemiring.isAbsorptive_iff_one_add`,
  `PaperLib.ContinuousSemiring.instNatOrderedSemiringOfIsAbsorptive`,
  `PaperLib.ContinuousSemiring.nat_not_isAbsorptive`: absorptive semiring characterizations and
  natural order structure.
* `PaperLib.ContinuousSemiring.enatPow_add`, `PaperLib.ContinuousSemiring.enatPow_antitone`,
  `PaperLib.ContinuousSemiring.IsOmegaCoContinuousHom.map_enatPow`: `ℕ∞`-power laws and
  preservation under `ω`-co-continuous homomorphisms.
* `PaperLib.ContinuousSemiring.IsChainPositive.omegaInf_ne_zero`,
  `PaperLib.ContinuousSemiring.isChainPositive_iff_of_ringEquiv`: chain-positivity properties and
  isomorphism invariance.
* `PaperLib.ContinuousSemiring.instIsAbsorptiveBoolSemifield`,
  `PaperLib.ContinuousSemiring.boolSemifield_isChainPositive`,
  `PaperLib.ContinuousSemiring.instFullyOmegaContinuousSemiringViterbi`,
  `PaperLib.ContinuousSemiring.viterbi_not_isChainPositive`,
  `PaperLib.ContinuousSemiring.instIsAbsorptiveMinTropical`,
  `PaperLib.ContinuousSemiring.instFullyOmegaContinuousSemiringMinTropicalNNReal`,
  `PaperLib.ContinuousSemiring.tropRingEquivViterbi_isOmegaContinuousHom`,
  `PaperLib.ContinuousSemiring.tropRingEquivViterbi_isOmegaCoContinuousHom`,
  `PaperLib.ContinuousSemiring.minTropical_nnreal_not_isChainPositive`,
  `PaperLib.ContinuousSemiring.instFullyOmegaContinuousSemiringLatticeSemiring`,
  `PaperLib.ContinuousSemiring.latticeSemiring_isChainPositive_of_finite`,
  `PaperLib.ContinuousSemiring.latticeSemiring_unitInterval_not_isChainPositive`: canonical models
  and chain-positivity separation witnesses.

## References

* A. K. Salomaa and M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*,
  Springer-Verlag, New York, 1978, DOI `10.1007/978-1-4612-6264-0`.
* M. Naaf, *Computing Least and Greatest Fixed Points in Absorptive Semirings*, LNCS 12989,
  Springer, 2021, pp. 344–361, DOI `10.1007/978-3-030-88701-8_21`.
* E. Grädel, N. Lücking, and M. Naaf, *Semiring Provenance for Büchi Games: Strategy Analysis with
  Absorptive Polynomials*, EPTCS 346, 2021, pp. 67–82, DOI `10.4204/eptcs.346.5`.
-/

public section

open scoped NNReal

namespace PaperLib.ContinuousSemiring

open ProvenanceSemiring

/-! ### Absorptive Semirings, Infinite Powers, and Chain Positivity -/

/-- Construct `ProvenanceSemiring.IsAbsorptive K` from `∀ a : K, 1 + a = 1`. -/
theorem isAbsorptive_of_one_add {K : Type*} [Semiring K] (h : ∀ a : K, 1 + a = 1) :
    IsAbsorptive K where
  add_mul_self a b := by rw [← mul_one a, mul_assoc, one_mul, ← mul_add, h b, mul_one]

/-- A semiring is absorptive (`a + a * b = a`) iff `1 + a = 1` for all `a`. -/
theorem isAbsorptive_iff_one_add {K : Type*} [Semiring K] :
    IsAbsorptive K ↔ ∀ a : K, 1 + a = 1 :=
  ⟨fun h a ↦ by simpa [one_mul] using h.add_mul_self 1 a, isAbsorptive_of_one_add⟩

/-- Every absorptive semiring is naturally ordered because `1 + 1 = 1`. -/
theorem instNatOrderedSemiringOfIsAbsorptive (K : Type*) [Semiring K] [IsAbsorptive K] :
    NatOrderedSemiring K :=
  .of_one_add_one (isAbsorptive_iff_one_add.mp ‹_› 1)

scoped[PaperLib.ContinuousSemiring] attribute [instance 50] instNatOrderedSemiringOfIsAbsorptive

section AbsorptiveBasic
variable {K : Type*} [Semiring K] [IsAbsorptive K]
@[simp] theorem one_add_eq_one (a : K) : 1 + a = 1 := isAbsorptive_iff_one_add.mp ‹_› a

@[simp] theorem add_one_eq_one (a : K) : a + 1 = 1 := by rw [add_comm, one_add_eq_one]

theorem add_mul_self (a b : K) : a + a * b = a := IsAbsorptive.add_mul_self a b

theorem add_self_eq (a : K) : a + a = a := by simp

theorem natLe_iff_add_eq_absorptive {a b : K} : natLe a b ↔ a + b = b :=
  natLe_iff_add_eq (one_add_eq_one 1)

@[simp] theorem natLe_one (a : K) : natLe a 1 := ⟨1, add_one_eq_one a⟩

theorem mul_natLe_left (a b : K) : natLe (a * b) a := ⟨a, by rw [add_comm, add_mul_self]⟩

theorem natAntitone_pow (a : K) : NatAntitone (fun n : ℕ ↦ a ^ n) := fun n ↦ by
  dsimp only; rw [pow_succ]; exact mul_natLe_left (a ^ n) a

theorem sum_natLe_of_forall {ι : Type*} {s : Finset ι} {f : ι → K} {b : K}
    (h : ∀ i ∈ s, natLe (f i) b) : natLe (∑ i ∈ s, f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact natLe_iff_add_eq_absorptive.mpr (by
      rw [add_assoc,
        natLe_iff_add_eq_absorptive.mp (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)),
        natLe_iff_add_eq_absorptive.mp (h i (Finset.mem_insert_self i s))])
end AbsorptiveBasic

theorem add_mul_right_self {K : Type*} [CommSemiring K] [IsAbsorptive K] (a b : K) :
    a + b * a = a := by rw [mul_comm, add_mul_self]

theorem mul_natLe_right {K : Type*} [CommSemiring K] [IsAbsorptive K] (a b : K) :
    natLe (a * b) b := by rw [mul_comm]; exact mul_natLe_left b a

theorem isAbsorptive_of_ringEquiv {K L : Type*} [Semiring K] [Semiring L]
    (e : K ≃+* L) [IsAbsorptive L] : IsAbsorptive K :=
  isAbsorptive_of_one_add fun a ↦ e.injective (by simp)

/-- Negative witness: `ℕ` is not an absorptive semiring. -/
theorem nat_not_isAbsorptive : ¬ IsAbsorptive ℕ := fun h ↦ by
  have h1 : (1 : ℕ) + 1 = 1 := @one_add_eq_one ℕ _ h 1; omega

section CoContinuousHom
open FullyOmegaContinuousSemiring
section HomDef
variable {K L : Type*} [CommSemiring K] [FullyOmegaContinuousSemiring K]
  [CommSemiring L] [FullyOmegaContinuousSemiring L]
/-- A semiring homomorphism `φ : K →+* L` between fully `ω`-continuous semirings is
*`ω`-co-continuous* if it preserves `omegaInf` of descending `ω`-chains. -/
@[expose] def IsOmegaCoContinuousHom (φ : K →+* L) : Prop :=
  ∀ (c : ℕ → K), NatAntitone c → φ (omegaInf c) = omegaInf (φ ∘ c)

theorem isOmegaCoContinuousHom_def (φ : K →+* L) :
    IsOmegaCoContinuousHom φ =
      ∀ (c : ℕ → K), NatAntitone c → φ (omegaInf c) = omegaInf (φ ∘ c) := rfl

@[grind =] theorem isOmegaCoContinuousHom_iff {φ : K →+* L} :
    IsOmegaCoContinuousHom φ ↔
      ∀ (c : ℕ → K), NatAntitone c → φ (omegaInf c) = omegaInf (φ ∘ c) := Iff.rfl
end HomDef

theorem IsOmegaCoContinuousHom.id (K : Type*) [CommSemiring K] [FullyOmegaContinuousSemiring K] :
    IsOmegaCoContinuousHom (RingHom.id K) := fun _ _ ↦ rfl

theorem IsOmegaCoContinuousHom.comp {K L M : Type*} [CommSemiring K]
    [FullyOmegaContinuousSemiring K] [CommSemiring L] [FullyOmegaContinuousSemiring L]
    [CommSemiring M] [FullyOmegaContinuousSemiring M] {ψ : L →+* M} {φ : K →+* L}
    (hψ : IsOmegaCoContinuousHom ψ) (hφ : IsOmegaCoContinuousHom φ) :
    IsOmegaCoContinuousHom (ψ.comp φ) := fun c hc ↦ by
  change ψ (φ (omegaInf c)) = omegaInf (ψ ∘ φ ∘ c)
  rw [hφ c hc, hψ (φ ∘ c) fun n ↦ PaperLib.RingHom.map_natLe φ (hc n)]

section InfFinite
variable {K : Type*} [CommSemiring K] [FullyOmegaContinuousSemiring K]
theorem omegaInf_eq_of_eventually_eq {f : ℕ → K} (hf : NatAntitone f) {c : K}
    (hc : ∃ N : ℕ, ∀ n ≥ N, f n = c) : omegaInf f = c := by
  obtain ⟨N, hN⟩ := hc
  refine omegaInf_unique hf (fun n ↦ ?_) (fun b hb ↦ hN N le_rfl ▸ hb N)
  have hle := hf.natLe_of_le (le_max_left n N); rwa [hN (max n N) (le_max_right n N)] at hle

theorem sum_omegaInf {ι : Type*} (s : Finset ι) (g : ι → ℕ → K)
    (hg : ∀ p ∈ s, NatAntitone (g p)) :
    ∑ p ∈ s, omegaInf (g p) = omegaInf (fun n ↦ ∑ p ∈ s, g p n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, ih fun q hq ↦ hg q (Finset.mem_insert_of_mem hq),
      omegaInf_add (hg p (Finset.mem_insert_self p s))
        fun n ↦ PaperLib.Finset.sum_natLe_sum fun q hq ↦ hg q (Finset.mem_insert_of_mem hq) n]
    simp_rw [Finset.sum_insert hp]

theorem prod_omegaInf {ι : Type*} (s : Finset ι) (g : ι → ℕ → K)
    (hg : ∀ p ∈ s, NatAntitone (g p)) :
    ∏ p ∈ s, omegaInf (g p) = omegaInf (fun n ↦ ∏ p ∈ s, g p n) := by
  classical
  have hprod : ∀ t : Finset ι, (∀ p ∈ t, NatAntitone (g p)) →
      NatAntitone (fun n ↦ ∏ q ∈ t, g q n) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _ _; simp [natLe_refl]
    | insert r t hr iht =>
      intro ht n; dsimp only; rw [Finset.prod_insert hr, Finset.prod_insert hr]
      exact (ht r (Finset.mem_insert_self r t) n).mul
        (iht (fun q hq ↦ ht q (Finset.mem_insert_of_mem hq)) n)
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, ih fun q hq ↦ hg q (Finset.mem_insert_of_mem hq),
      omegaInf_mul_omegaInf (hg p (Finset.mem_insert_self p s))
        (hprod s fun q hq ↦ hg q (Finset.mem_insert_of_mem hq))]
    simp_rw [Finset.prod_insert hp]
end InfFinite
end CoContinuousHom

section InfinitePowers
open FullyOmegaContinuousSemiring
section Defs
variable {K : Type*} [CommSemiring K] [FullyOmegaContinuousSemiring K]
/-- Infinite power `a^∞ := ⨅ n : ℕ, a ^ n` in a fully `ω`-continuous semiring. -/
@[expose] def infPow (a : K) : K := omegaInf (fun n : ℕ ↦ a ^ n)

theorem infPow_def (a : K) : infPow a = omegaInf (fun n : ℕ ↦ a ^ n) := rfl

/-- `ℕ∞`-indexed powers extending finite powers by `enatPow a ⊤ = infPow a`. -/
@[expose] def enatPow (a : K) (e : ℕ∞) : K := ENat.recTopCoe (infPow a) (fun n : ℕ ↦ a ^ n) e

theorem enatPow_def (a : K) (e : ℕ∞) :
    enatPow a e = ENat.recTopCoe (infPow a) (fun n : ℕ ↦ a ^ n) e := rfl

@[simp] theorem enatPow_coe (a : K) (n : ℕ) : enatPow a n = a ^ n := rfl

@[simp] theorem enatPow_top (a : K) : enatPow a ⊤ = infPow a := rfl

@[simp] theorem enatPow_zero (a : K) : enatPow a 0 = 1 := by simpa using enatPow_coe a 0

@[simp] theorem enatPow_one (a : K) : enatPow a 1 = a := by simpa using enatPow_coe a 1

@[simp] theorem infPow_one : infPow (1 : K) = 1 := by simp [infPow_def]

@[simp] theorem one_enatPow (e : ℕ∞) : enatPow (1 : K) e = 1 := by cases e <;> simp
end Defs

section AbsorptiveProps
variable {K : Type*} [CommSemiring K] [FullyOmegaContinuousSemiring K] [IsAbsorptive K]
theorem infPow_natLe_pow (a : K) (n : ℕ) : natLe (infPow a) (a ^ n) :=
  omegaInf_le (natAntitone_pow a) n

@[simp] theorem infPow_zero : infPow (0 : K) = 0 :=
  natLe_zero_iff.mp (by simpa using infPow_natLe_pow (0 : K) 1)

theorem infPow_mul_pow (a : K) (n : ℕ) : infPow a * a ^ n = infPow a := by
  rw [infPow_def, omegaInf_mul_right (natAntitone_pow a)]
  simpa only [← pow_add] using omegaInf_shift (natAntitone_pow a) n

theorem pow_mul_infPow (a : K) (n : ℕ) : a ^ n * infPow a = infPow a := by
  rw [mul_comm, infPow_mul_pow]

theorem infPow_mul_self (a : K) : infPow a * infPow a = infPow a := by
  rw [infPow_def, mul_omegaInf _ (natAntitone_pow a)]
  simpa only [← infPow_def, infPow_mul_pow] using omegaInf_const (infPow a)

theorem infPow_mono {a b : K} (h : natLe a b) : natLe (infPow a) (infPow b) :=
  omegaInf_mono (natAntitone_pow a) (natAntitone_pow b) fun n ↦ h.pow n

theorem enatPow_add (a : K) (e₁ e₂ : ℕ∞) :
    enatPow a (e₁ + e₂) = enatPow a e₁ * enatPow a e₂ := by
  cases e₁ with
  | top => cases e₂ with
    | top => simpa using (infPow_mul_self a).symm
    | coe m => simpa using (infPow_mul_pow a m).symm
  | coe n => cases e₂ with
    | top => simpa using (pow_mul_infPow a n).symm
    | coe m => rw [← Nat.cast_add, enatPow_coe, enatPow_coe, enatPow_coe, pow_add]

theorem enatPow_antitone (a : K) {e₁ e₂ : ℕ∞} (h : e₁ ≤ e₂) :
    natLe (enatPow a e₂) (enatPow a e₁) := by
  cases e₁ with
  | top => rw [top_unique h]
  | coe n => cases e₂ with
    | top => exact infPow_natLe_pow a n
    | coe m => exact (natAntitone_pow a).natLe_of_le (Nat.cast_le.mp h)

theorem enatPow_mono_base {a b : K} (h : natLe a b) (e : ℕ∞) :
    natLe (enatPow a e) (enatPow b e) := by
  cases e with | top => exact infPow_mono h | coe n => exact h.pow n
end AbsorptiveProps
end InfinitePowers

theorem IsOmegaCoContinuousHom.map_infPow {K L : Type*} [CommSemiring K]
    [FullyOmegaContinuousSemiring K] [IsAbsorptive K] [CommSemiring L]
    [FullyOmegaContinuousSemiring L] {φ : K →+* L} (hφ : IsOmegaCoContinuousHom φ) (a : K) :
    φ (infPow a) = infPow (φ a) := by
  rw [infPow_def, hφ _ (natAntitone_pow a), infPow_def]; congr 1; ext n; simp

theorem IsOmegaCoContinuousHom.map_enatPow {K L : Type*} [CommSemiring K]
    [FullyOmegaContinuousSemiring K] [IsAbsorptive K] [CommSemiring L]
    [FullyOmegaContinuousSemiring L] {φ : K →+* L} (hφ : IsOmegaCoContinuousHom φ) (a : K)
    (e : ℕ∞) : φ (enatPow a e) = enatPow (φ a) e := by
  cases e with | top => exact hφ.map_infPow a | coe n => simp

/-- A semiring is *chain-positive* if every nonempty `natLe`-chain of nonzero elements whose
greatest lower bound exists has a nonzero greatest lower bound. -/
@[expose] def IsChainPositive (K : Type*) [Semiring K] : Prop :=
  ∀ C : Set K, C.Nonempty → IsChain natLe C → (∀ x ∈ C, x ≠ 0) →
    ∀ b : K, (∀ x ∈ C, natLe b x) → (∀ c : K, (∀ x ∈ C, natLe c x) → natLe c b) → b ≠ 0

theorem isChainPositive_def (K : Type*) [Semiring K] :
    IsChainPositive K =
      (∀ C : Set K, C.Nonempty → IsChain natLe C → (∀ x ∈ C, x ≠ 0) →
        ∀ b : K, (∀ x ∈ C, natLe b x) → (∀ c : K, (∀ x ∈ C, natLe c x) → natLe c b) → b ≠ 0) :=
  rfl

theorem IsChainPositive.omegaInf_ne_zero {K : Type*} [CommSemiring K]
    [FullyOmegaContinuousSemiring K] (hK : IsChainPositive K) {f : ℕ → K} (hf : NatAntitone f)
    (hne : ∀ n : ℕ, f n ≠ 0) : FullyOmegaContinuousSemiring.omegaInf f ≠ 0 := by
  refine hK (Set.range f) ⟨f 0, 0, rfl⟩ ?_ (by rintro _ ⟨n, rfl⟩; exact hne n)
    (FullyOmegaContinuousSemiring.omegaInf f)
    (by rintro _ ⟨n, rfl⟩; exact FullyOmegaContinuousSemiring.omegaInf_le hf n)
    (fun c hc ↦ FullyOmegaContinuousSemiring.le_omegaInf hf fun n ↦ hc (f n) ⟨n, rfl⟩)
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
  exact (le_total m n).elim (fun h ↦ Or.inr (hf.natLe_of_le h)) (fun h ↦ Or.inl (hf.natLe_of_le h))

private lemma isChainPositive_of_ringEquiv {K L : Type*} [Semiring K] [Semiring L]
    (e : K ≃+* L) (hK : IsChainPositive K) : IsChainPositive L := by
  have hle : ∀ {a b : K}, natLe (e a) (e b) ↔ natLe a b := fun {a b} ↦
    ⟨fun h ↦ by simpa using PaperLib.RingHom.map_natLe e.symm.toRingHom h,
      fun h ↦ PaperLib.RingHom.map_natLe e.toRingHom h⟩
  intro C ⟨y, hy⟩ hCch hCnz b hlb hglb hb0
  refine hK (e ⁻¹' C) ⟨e.symm y, by simpa using hy⟩
    (fun x hx z hz hxz ↦ (hCch hx hz fun h ↦ hxz (e.injective h)).imp hle.mp hle.mp)
    (fun x hx hx0 ↦ hCnz (e x) hx (by rw [hx0, map_zero])) (e.symm b)
    (fun x hx ↦ hle.mp (by simpa using hlb (e x) hx)) (fun c hc ↦ hle.mp (by
      simpa using hglb (e c) fun w hw ↦ by
        simpa using PaperLib.RingHom.map_natLe e.toRingHom (hc (e.symm w) (by simpa using hw))))
    (by rw [hb0, map_zero])

theorem isChainPositive_iff_of_ringEquiv {K L : Type*} [Semiring K] [Semiring L] (e : K ≃+* L) :
    IsChainPositive K ↔ IsChainPositive L :=
  ⟨isChainPositive_of_ringEquiv e, isChainPositive_of_ringEquiv e.symm⟩

/-! ### Complete-Lattice and Isomorphism Constructors for Full `ω`-Continuity -/

private lemma finset_sum_eq_sup_of_add_eq_sup {ι K : Type*} [AddCommMonoid K] [CompleteLattice K]
    (hzero : (0 : K) = ⊥) (hadd : ∀ a b : K, a + b = a ⊔ b) (s : Finset ι) (f : ι → K) :
    ∑ i ∈ s, f i = s.sup f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sup_insert, hadd, ih]

private lemma iSup_partialSum_eq_iSup {K : Type*} [AddCommMonoid K] [CompleteLattice K]
    (hzero : (0 : K) = ⊥) (hadd : ∀ a b : K, a + b = a ⊔ b) (a : ℕ → K) :
    (⨆ n : ℕ, ∑ i ∈ Finset.range (n + 1), a i) = ⨆ i : ℕ, a i := by
  refine le_antisymm (iSup_le fun _ ↦ by
      rw [finset_sum_eq_sup_of_add_eq_sup hzero hadd]; exact Finset.sup_le fun j _ ↦ le_iSup a j)
    (iSup_le fun i ↦ le_trans (by
      rw [finset_sum_eq_sup_of_add_eq_sup hzero hadd]
      exact Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_self i)))
      (le_iSup (fun n ↦ ∑ j ∈ Finset.range (n + 1), a j) i))

/-- Construct a `FullyOmegaContinuousSemiring` on a complete lattice whose `0` is `⊥` and `+` is
`⊔`, setting `omegaSup = iSup` and `omegaInf = iInf`. -/
@[expose, instance_reducible]
def FullyOmegaContinuousSemiring.ofCompleteLattice {K : Type*} [CommSemiring K]
    [CompleteLattice K] [IsAbsorptive K]
    (hzero : (0 : K) = ⊥) (hadd : ∀ a b : K, a + b = a ⊔ b)
    (hmulSup : ∀ (c : K) (f : ℕ → K), c * (⨆ n : ℕ, f n) = ⨆ n : ℕ, c * f n)
    (haddInf : ∀ (c : K) {f : ℕ → K}, Antitone f → c + (⨅ n : ℕ, f n) = ⨅ n : ℕ, (c + f n))
    (hmulInf : ∀ (c : K) {f : ℕ → K}, Antitone f → c * (⨅ n : ℕ, f n) = ⨅ n : ℕ, (c * f n)) :
    FullyOmegaContinuousSemiring K :=
  have hle : ∀ {x y : K}, natLe x y ↔ x ≤ y := fun {_ _} ↦ by
    rw [natLe_iff_add_eq_absorptive, hadd, sup_eq_right]
  { omegaSup := iSup, le_omegaSup := fun _ n ↦ hle.mpr (le_iSup _ n)
    omegaSup_le := fun _ hb ↦ hle.mpr (iSup_le fun n ↦ hle.mp (hb n))
    mul_omegaSum_axiom := fun c _ ↦ by rw [hmulSup]; congr 1; ext n; rw [Finset.mul_sum]
    omegaSum_partition_axiom := fun a p ↦ by
      simp_rw [iSup_partialSum_eq_iSup hzero hadd]
      refine le_antisymm (iSup_le fun _ ↦ iSup_le fun i ↦ ?_)
        (iSup_le fun i ↦ le_iSup_of_le (p i) (le_iSup_of_le i (by simp)))
      split_ifs
      · exact le_iSup a i
      · rw [hzero]; exact bot_le
    omegaInf := iInf, omegaInf_le := fun _ n ↦ hle.mpr (iInf_le _ n)
    le_omegaInf := fun _ hb ↦ hle.mpr (le_iInf fun n ↦ hle.mp (hb n))
    add_omegaInf := fun c {_} hf ↦ haddInf c (antitone_nat_of_succ_le fun n ↦ hle.mp (hf n))
    mul_omegaInf := fun c {_} hf ↦ hmulInf c (antitone_nat_of_succ_le fun n ↦ hle.mp (hf n)) }

/-- Transport a `FullyOmegaContinuousSemiring` structure backwards along a semiring isomorphism. -/
@[expose, instance_reducible]
def FullyOmegaContinuousSemiring.ofRingEquiv {K L : Type*} [CommSemiring K] [CommSemiring L]
    [FullyOmegaContinuousSemiring L] (e : K ≃+* L) : FullyOmegaContinuousSemiring K where
  natLe_antisymm hab hba := e.injective
    (natLe_antisymm (PaperLib.RingHom.map_natLe e.toRingHom hab)
      (PaperLib.RingHom.map_natLe e.toRingHom hba))
  omegaSup f := e.symm (OmegaContinuousSemiring.omegaSup (e ∘ f))
  le_omegaSup {_} hf n := by
    simpa using PaperLib.RingHom.map_natLe e.symm.toRingHom
      (OmegaContinuousSemiring.le_omegaSup (PaperLib.RingHom.natMonotone_comp e.toRingHom hf) n)
  omegaSup_le {_ _} hf hb := by
    simpa using PaperLib.RingHom.map_natLe e.symm.toRingHom
      (OmegaContinuousSemiring.omegaSup_le (PaperLib.RingHom.natMonotone_comp e.toRingHom hf)
        fun n ↦ PaperLib.RingHom.map_natLe e.toRingHom (hb n))
  mul_omegaSum_axiom c a := e.injective (by
    simpa [Function.comp_def, map_sum, map_mul] using
      OmegaContinuousSemiring.mul_omegaSum_axiom (e c) (fun i ↦ e (a i)))
  omegaSum_partition_axiom a p := e.injective (by
    simpa [Function.comp_def, map_sum, apply_ite] using
      OmegaContinuousSemiring.omegaSum_partition_axiom (fun i ↦ e (a i)) p)
  omegaInf f := e.symm (FullyOmegaContinuousSemiring.omegaInf (e ∘ f))
  omegaInf_le {f} hf n := by
    have hf' : NatAntitone (e ∘ f) := fun k ↦ PaperLib.RingHom.map_natLe e.toRingHom (hf k)
    simpa using PaperLib.RingHom.map_natLe e.symm.toRingHom
      (FullyOmegaContinuousSemiring.omegaInf_le hf' n)
  le_omegaInf {f _} hf hb := by
    have hf' : NatAntitone (e ∘ f) := fun k ↦ PaperLib.RingHom.map_natLe e.toRingHom (hf k)
    simpa using PaperLib.RingHom.map_natLe e.symm.toRingHom
      (FullyOmegaContinuousSemiring.le_omegaInf hf' fun n ↦
        PaperLib.RingHom.map_natLe e.toRingHom (hb n))
  add_omegaInf c {f} hf := e.injective (by
    have hf' : NatAntitone (e ∘ f) := fun k ↦ PaperLib.RingHom.map_natLe e.toRingHom (hf k)
    simpa [Function.comp_def, map_add] using FullyOmegaContinuousSemiring.add_omegaInf (e c) hf')
  mul_omegaInf c {f} hf := e.injective (by
    have hf' : NatAntitone (e ∘ f) := fun k ↦ PaperLib.RingHom.map_natLe e.toRingHom (hf k)
    simpa [Function.comp_def, map_mul] using FullyOmegaContinuousSemiring.mul_omegaInf (e c) hf')

/-! ### Canonical Absorptive Semiring Models -/

/-- The Boolean semifield is an absorptive semiring. -/
theorem instIsAbsorptiveBoolSemifield : IsAbsorptive BoolSemifield :=
  isAbsorptive_of_one_add fun a ↦ by
    rcases BoolSemifield.eq_zero_or_eq_one a with rfl | rfl <;> simp

scoped[PaperLib.ContinuousSemiring] attribute [instance] instIsAbsorptiveBoolSemifield

/-- The Boolean semifield is chain-positive. -/
theorem boolSemifield_isChainPositive : IsChainPositive BoolSemifield := by
  intro C _ _ hCnz b _ hglb hb0
  have hle := hglb 1 fun x hx ↦ by rw [BoolSemifield.ne_zero_iff_eq_one.mp (hCnz x hx)]
  rw [hb0, natLe_zero_iff] at hle; exact one_ne_zero hle

/-! #### The Viterbi Semiring `ProvenanceSemiring.Viterbi` (`([0, 1], max, *, 0, 1)`) -/

/-- Complete linear order on `ProvenanceSemiring.Viterbi` induced by the completeness of `ℝ` on
`[0, 1]`. -/
@[expose, instance_reducible]
noncomputable def viterbiCompleteLinearOrder : CompleteLinearOrder Viterbi :=
  let hlo : LinearOrder Viterbi := Viterbi.instLinearOrder
  let sSupVal : Set Viterbi → Viterbi := fun s ↦ by
    classical
    exact if h : s.Nonempty then
      ⟨sSup ((fun x : Viterbi ↦ x.val) '' s),
        h.some.nonneg.trans (le_csSup ⟨1, by rintro _ ⟨x, _, rfl⟩; exact x.le_one⟩
          ⟨h.some, h.some_mem, rfl⟩),
        csSup_le (h.image _) (by rintro _ ⟨x, _, rfl⟩; exact x.le_one)⟩
    else 0
  let sInfVal : Set Viterbi → Viterbi := fun s ↦ by
    classical
    exact if h : s.Nonempty then
      ⟨sInf ((fun x : Viterbi ↦ x.val) '' s),
        le_csInf (h.image _) (by rintro _ ⟨x, _, rfl⟩; exact x.nonneg),
        le_trans (csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact x.nonneg⟩
          ⟨h.some, h.some_mem, rfl⟩) h.some.le_one⟩
    else 1
  let hcl : CompleteLattice Viterbi :=
    { hlo.toLattice with
      sSup := sSupVal, sInf := sInfVal, top := 1, bot := 0
      le_top := fun a ↦ a.le_one
      bot_le := fun a ↦ a.nonneg
      isLUB_sSup := fun s ↦ ⟨fun a ha ↦ (Viterbi.le_iff a _).mpr (by
          classical
          have hne : s.Nonempty := ⟨a, ha⟩
          simp only [sSupVal, hne, ↓reduceDIte]
          exact le_csSup ⟨1, by rintro _ ⟨x, _, rfl⟩; exact x.le_one⟩ ⟨a, ha, rfl⟩),
        fun a ha ↦ (Viterbi.le_iff _ a).mpr (by
          classical
          dsimp only [sSupVal]; split_ifs with hne
          · exact csSup_le (hne.image _) (by
              rintro _ ⟨b, hb, rfl⟩; exact (Viterbi.le_iff b a).mp (ha hb))
          · exact a.nonneg)⟩
      isGLB_sInf := fun s ↦ ⟨fun a ha ↦ (Viterbi.le_iff _ a).mpr (by
          classical
          have hne : s.Nonempty := ⟨a, ha⟩
          simp only [sInfVal, hne, ↓reduceDIte]
          exact csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact x.nonneg⟩ ⟨a, ha, rfl⟩),
        fun a ha ↦ (Viterbi.le_iff a _).mpr (by
          classical
          dsimp only [sInfVal]; split_ifs with hne
          · exact le_csInf (hne.image _) (by
              rintro _ ⟨b, hb, rfl⟩; exact (Viterbi.le_iff a b).mp (ha hb))
          · exact a.le_one)⟩ }
  let _ : BoundedOrder Viterbi := Viterbi.instBoundedOrder
  { hcl, hlo, LinearOrder.toBiheytingAlgebra Viterbi with }

scoped[PaperLib.ContinuousSemiring] attribute [instance] viterbiCompleteLinearOrder

@[simp, grind =] theorem viterbi_bot_eq_zero : (⊥ : Viterbi) = 0 := rfl

@[simp, grind =] theorem viterbi_top_eq_one : (⊤ : Viterbi) = 1 := rfl

@[simp, grind =] theorem viterbi_sup_eq_add (a b : Viterbi) : a ⊔ b = a + b := by
  rcases le_total a b with h | h
  · rw [sup_eq_right.mpr h]; exact Viterbi.ext (max_eq_right ((Viterbi.le_iff a b).mp h)).symm
  · rw [sup_eq_left.mpr h]; exact Viterbi.ext (max_eq_left ((Viterbi.le_iff b a).mp h)).symm

@[grind =] theorem viterbi_max_eq_add (a b : Viterbi) : max a b = a + b :=
  viterbi_sup_eq_add a b

@[simp, grind =] theorem viterbi_natLe_iff_le {a b : Viterbi} : natLe a b ↔ a ≤ b := by
  rw [natLe_iff_add_eq_absorptive, ← viterbi_sup_eq_add, sup_eq_right]

/-- `ProvenanceSemiring.Viterbi` is a fully `ω`-continuous absorptive semiring with
`omegaSup = iSup` and `omegaInf = iInf`. -/
noncomputable instance instFullyOmegaContinuousSemiringViterbi :
    FullyOmegaContinuousSemiring Viterbi :=
  FullyOmegaContinuousSemiring.ofCompleteLattice rfl (fun a b ↦ (viterbi_sup_eq_add a b).symm)
    (fun c f ↦ by
      refine le_antisymm ?_ (iSup_le fun n ↦ viterbi_natLe_iff_le.mp (natLe.mul_left c
        (viterbi_natLe_iff_le.mpr (le_iSup f n))))
      by_cases hc : c.val = 0
      · rw [(Viterbi.ext hc : c = 0), zero_mul]; exact bot_le
      · have hcpos : 0 < c.val := lt_of_le_of_ne c.nonneg (Ne.symm hc)
        let u : Viterbi := ⨆ n : ℕ, c * f n
        have huc : u.val ≤ c.val := (Viterbi.le_iff u c).mp
          (iSup_le fun n ↦ viterbi_natLe_iff_le.mp (mul_natLe_left c (f n)))
        let q : Viterbi := ⟨u.val / c.val, div_nonneg u.nonneg hcpos.le, (div_le_one hcpos).mpr huc⟩
        have hle : (⨆ n : ℕ, f n) ≤ q := iSup_le fun n ↦ (Viterbi.le_iff (f n) q).mpr
          ((le_div_iff₀' hcpos).mpr ((Viterbi.le_iff (c * f n) u).mp (le_iSup (fun k ↦ c * f k) n)))
        have hcqu : c * q = u := Viterbi.ext (mul_div_cancel₀ _ hc)
        exact (viterbi_natLe_iff_le.mp (natLe.mul_left c (viterbi_natLe_iff_le.mpr hle))).trans_eq
          hcqu)
    (fun c {_} _ ↦ by simp_rw [← viterbi_sup_eq_add]; exact sup_iInf_eq _ _)
    (fun c {f} _ ↦ by
      refine le_antisymm (le_iInf fun n ↦ viterbi_natLe_iff_le.mp (natLe.mul_left c
        (viterbi_natLe_iff_le.mpr (iInf_le f n)))) ?_
      by_cases hc : c.val = 0
      · rw [(Viterbi.ext hc : c = 0), zero_mul]; exact iInf_le_of_le 0 (by simp)
      · have hcpos : 0 < c.val := lt_of_le_of_ne c.nonneg (Ne.symm hc)
        let v : Viterbi := ⨅ n : ℕ, c * f n
        have hvc : v.val ≤ c.val := (Viterbi.le_iff v c).mp
          ((iInf_le (fun k ↦ c * f k) 0).trans (viterbi_natLe_iff_le.mp (mul_natLe_left c (f 0))))
        let q : Viterbi := ⟨v.val / c.val, div_nonneg v.nonneg hcpos.le, (div_le_one hcpos).mpr hvc⟩
        have hle : q ≤ ⨅ n : ℕ, f n := le_iInf fun n ↦ (Viterbi.le_iff q (f n)).mpr
          ((div_le_iff₀' hcpos).mpr ((Viterbi.le_iff v (c * f n)).mp (iInf_le (fun k ↦ c * f k) n)))
        have hcqv : c * q = v := Viterbi.ext (mul_div_cancel₀ _ hc)
        exact hcqv.symm.trans_le (viterbi_natLe_iff_le.mp (natLe.mul_left c
          (viterbi_natLe_iff_le.mpr hle))))

@[simp, grind =] theorem viterbi_omegaSup_eq_iSup (f : ℕ → Viterbi) :
    OmegaContinuousSemiring.omegaSup f = iSup f := rfl

@[simp, grind =] theorem viterbi_omegaInf_eq_iInf (f : ℕ → Viterbi) :
    FullyOmegaContinuousSemiring.omegaInf f = iInf f := rfl

/-- Negative witness: `ProvenanceSemiring.Viterbi` is not chain-positive
(witnessed by `n ↦ (1 / 2) ^ n`). -/
theorem viterbi_not_isChainPositive : ¬ IsChainPositive Viterbi := by
  intro hpos; let half : Viterbi := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  refine hpos.omegaInf_ne_zero (natAntitone_pow half) (fun n h0 ↦
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n).ne'
      (by simpa [half] using congrArg Viterbi.val h0)) ?_
  let v : Viterbi := FullyOmegaContinuousSemiring.omegaInf (fun n : ℕ ↦ half ^ n)
  refine Viterbi.ext (le_antisymm ?_ v.nonneg)
  by_contra hgt; push Not at hgt; obtain ⟨n, hn⟩ := exists_nat_gt (v.val⁻¹)
  have hle : v.val ≤ (1 / 2 : ℝ) ^ n := by
    simpa [v, half] using (Viterbi.le_iff v (half ^ n)).mp (viterbi_natLe_iff_le.mp
      (FullyOmegaContinuousSemiring.omegaInf_le (natAntitone_pow half) n))
  have h1 : (1 : ℝ) < v.val * (2 : ℝ) ^ n := (inv_lt_iff_one_lt_mul₀' hgt).mp
    (hn.trans (by exact_mod_cast Nat.lt_two_pow_self (n := n)))
  have h2 : v.val * (2 : ℝ) ^ n ≤ 1 := by
    calc v.val * (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  linarith

/-! #### Tropical Semiring `MinTropical (WithTop ℝ≥0)` and Isomorphism with `Viterbi` -/

/-- `MinTropical (WithTop R)` is absorptive whenever `R` is canonically additively ordered
(so `0 = ⊥` in `R` and `1 = trop 0` is the top element for `natLe`). -/
theorem instIsAbsorptiveMinTropical
    {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R] [CanonicallyOrderedAdd R] :
    IsAbsorptive (MinTropical (WithTop R)) :=
  isAbsorptive_of_one_add fun a ↦ by
    change MinTropical.trop (min (0 : WithTop R) (MinTropical.untrop a)) =
      MinTropical.trop (0 : WithTop R)
    congr 1; cases MinTropical.untrop a with
    | top => exact min_eq_left le_top
    | coe r => exact min_eq_left (WithTop.coe_le_coe.mpr (zero_le (a := r)))

scoped[PaperLib.ContinuousSemiring] attribute [instance] instIsAbsorptiveMinTropical

/-- Semiring isomorphism `MinTropical (WithTop ℝ≥0) ≃+* ProvenanceSemiring.Viterbi` given by
`trop x ↦ exp (-x)` and `trop ⊤ ↦ 0`, obtained as the base-`e` inverse of
`ProvenanceSemiring.Viterbi.ringEquivTropical`. -/
@[expose] noncomputable def tropRingEquivViterbi : MinTropical (WithTop ℝ≥0) ≃+* Viterbi :=
  (Viterbi.ringEquivTropical (Real.exp 1) (Real.one_lt_exp_iff.mpr zero_lt_one)).symm

theorem tropRingEquivViterbi_def :
    tropRingEquivViterbi =
      (Viterbi.ringEquivTropical (Real.exp 1) (Real.one_lt_exp_iff.mpr zero_lt_one)).symm :=
  rfl

theorem tropRingEquivViterbi_apply_coe (x : ℝ≥0) :
    (tropRingEquivViterbi (MinTropical.trop (x : WithTop ℝ≥0))).val = Real.exp (-(x : ℝ)) := by
  rw [tropRingEquivViterbi_def, Viterbi.ringEquivTropical_symm_apply_coe]
  exact Real.exp_one_rpow (-(x : ℝ))

theorem tropRingEquivViterbi_apply_top :
    tropRingEquivViterbi (MinTropical.trop (⊤ : WithTop ℝ≥0)) = 0 :=
  Viterbi.ringEquivTropical_symm_apply_top (Real.exp 1) (Real.one_lt_exp_iff.mpr zero_lt_one)

@[simp] theorem tropRingEquivViterbi_symm_apply_pos {y : Viterbi} (hy : 0 < y) :
    tropRingEquivViterbi.symm y = MinTropical.trop (WithTop.some (⟨-Real.log y.val,
      neg_nonneg.mpr (Real.log_nonpos y.nonneg y.le_one)⟩ : ℝ≥0)) := by
  have hne : y ≠ 0 := Viterbi.val_pos_iff.mp ((Viterbi.lt_iff 0 y).mp hy)
  rw [tropRingEquivViterbi_def, RingEquiv.symm_symm,
    Viterbi.ringEquivTropical_apply_of_ne_zero _ _ hne]
  congr 1; apply congrArg WithTop.some; apply Subtype.ext
  simp [Real.log_exp]

/-- `MinTropical (WithTop ℝ≥0)` is a fully `ω`-continuous absorptive semiring via
`tropRingEquivViterbi`. -/
noncomputable instance instFullyOmegaContinuousSemiringMinTropicalNNReal :
    FullyOmegaContinuousSemiring (MinTropical (WithTop ℝ≥0)) :=
  FullyOmegaContinuousSemiring.ofRingEquiv tropRingEquivViterbi

theorem tropRingEquivViterbi_map_omegaSup (f : ℕ → MinTropical (WithTop ℝ≥0)) :
    tropRingEquivViterbi (OmegaContinuousSemiring.omegaSup f) =
      OmegaContinuousSemiring.omegaSup (tropRingEquivViterbi ∘ f) :=
  tropRingEquivViterbi.apply_symm_apply _

theorem tropRingEquivViterbi_map_omegaInf (f : ℕ → MinTropical (WithTop ℝ≥0)) :
    tropRingEquivViterbi (FullyOmegaContinuousSemiring.omegaInf f) =
      FullyOmegaContinuousSemiring.omegaInf (tropRingEquivViterbi ∘ f) :=
  tropRingEquivViterbi.apply_symm_apply _

theorem tropRingEquivViterbi_isOmegaContinuousHom :
    IsOmegaContinuousHom tropRingEquivViterbi.toRingHom := fun f _ ↦
  tropRingEquivViterbi_map_omegaSup f

theorem tropRingEquivViterbi_isOmegaCoContinuousHom :
    IsOmegaCoContinuousHom tropRingEquivViterbi.toRingHom := fun f _ ↦
  tropRingEquivViterbi_map_omegaInf f

/-- Negative witness: `MinTropical (WithTop ℝ≥0)` is not chain-positive. -/
theorem minTropical_nnreal_not_isChainPositive :
    ¬ IsChainPositive (MinTropical (WithTop ℝ≥0)) := fun h ↦
  viterbi_not_isChainPositive ((isChainPositive_iff_of_ringEquiv tropRingEquivViterbi).mp h)

/-! #### Bounded Min-Max Semiring `ProvenanceSemiring.LatticeSemiring A` -/

/-- Linear order on `ProvenanceSemiring.LatticeSemiring A` induced by `LatticeSemiring.val`. -/
@[expose, instance_reducible]
def latticeSemiringLinearOrder (A : Type*) [LinearOrder A] :
    LinearOrder (LatticeSemiring A) :=
  LinearOrder.lift' LatticeSemiring.val (fun _ _ h ↦ LatticeSemiring.ext h)

/-- Bottom element `0 = ofLattice ⊥` on `LatticeSemiring A`. -/
@[expose, instance_reducible]
def latticeSemiringOrderBot (A : Type*) [LinearOrder A] [BoundedOrder A] :
    @OrderBot (LatticeSemiring A) (latticeSemiringLinearOrder A).toLE :=
  let _ := latticeSemiringLinearOrder A
  { bot := 0, bot_le := fun a ↦ bot_le (a := a.val) }

/-- Top element `1 = ofLattice ⊤` on `LatticeSemiring A`. -/
@[expose, instance_reducible]
def latticeSemiringOrderTop (A : Type*) [LinearOrder A] [BoundedOrder A] :
    @OrderTop (LatticeSemiring A) (latticeSemiringLinearOrder A).toLE :=
  let _ := latticeSemiringLinearOrder A
  { top := 1, le_top := fun a ↦ le_top (a := a.val) }

scoped[PaperLib.ContinuousSemiring] attribute [instance]
  latticeSemiringLinearOrder latticeSemiringOrderBot latticeSemiringOrderTop

@[simp, grind =] theorem latticeSemiring_le_iff {A : Type*} [LinearOrder A]
    {a b : LatticeSemiring A} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

@[simp, grind =] theorem latticeSemiring_lt_iff {A : Type*} [LinearOrder A]
    {a b : LatticeSemiring A} : a < b ↔ a.val < b.val := Iff.rfl

@[simp, grind =] theorem latticeSemiring_bot_eq_zero {A : Type*} [LinearOrder A]
    [BoundedOrder A] : (⊥ : LatticeSemiring A) = 0 := rfl

@[simp, grind =] theorem latticeSemiring_top_eq_one {A : Type*} [LinearOrder A]
    [BoundedOrder A] : (⊤ : LatticeSemiring A) = 1 := rfl

@[simp, grind =] theorem latticeSemiring_sup_eq_add {A : Type*} [LinearOrder A]
    (a b : LatticeSemiring A) : a ⊔ b = a + b := by
  change (if a ≤ b then b else a) = a + b; split_ifs with h
  · exact LatticeSemiring.ext (max_eq_right (latticeSemiring_le_iff.mp h)).symm
  · exact LatticeSemiring.ext
      (max_eq_left (le_of_not_ge fun h' ↦ h (latticeSemiring_le_iff.mpr h'))).symm

@[simp, grind =] theorem latticeSemiring_inf_eq_mul {A : Type*} [LinearOrder A]
    (a b : LatticeSemiring A) : a ⊓ b = a * b := by
  change (if a ≤ b then a else b) = a * b; split_ifs with h
  · exact LatticeSemiring.ext (min_eq_left (latticeSemiring_le_iff.mp h)).symm
  · exact LatticeSemiring.ext
      (min_eq_right (le_of_not_ge fun h' ↦ h (latticeSemiring_le_iff.mpr h'))).symm

@[simp, grind =] theorem latticeSemiring_natLe_iff_le {A : Type*} [LinearOrder A]
    [BoundedOrder A] {a b : LatticeSemiring A} : natLe a b ↔ a ≤ b := by
  rw [natLe_iff_add_eq_absorptive, ← latticeSemiring_sup_eq_add, sup_eq_right]

/-- Order isomorphism between `ProvenanceSemiring.LatticeSemiring A` and `A`. -/
@[expose] def latticeSemiringValOrderIso (A : Type*) [LinearOrder A] : LatticeSemiring A ≃o A :=
  ⟨LatticeSemiring.equivLattice, Iff.rfl⟩

/-- Complete linear order on `ProvenanceSemiring.LatticeSemiring A` lifted from
`CompleteLinearOrder A`. -/
@[expose, instance_reducible]
def latticeSemiringCompleteLinearOrder (A : Type*) [CompleteLinearOrder A] :
    CompleteLinearOrder (LatticeSemiring A) :=
  let hlo := latticeSemiringLinearOrder A
  let hcl : CompleteLattice (LatticeSemiring A) :=
    { hlo.toLattice with
      sSup := fun s ↦ ⟨sSup (LatticeSemiring.val '' s)⟩
      sInf := fun s ↦ ⟨sInf (LatticeSemiring.val '' s)⟩
      isLUB_sSup := fun _ ↦ ⟨fun _ ha ↦ le_sSup ⟨_, ha, rfl⟩,
        fun _ ha ↦ sSup_le (by rintro _ ⟨_, hb, rfl⟩; exact ha hb)⟩
      isGLB_sInf := fun _ ↦ ⟨fun _ ha ↦ sInf_le ⟨_, ha, rfl⟩,
        fun _ ha ↦ le_sInf (by rintro _ ⟨_, hb, rfl⟩; exact ha hb)⟩
      top := 1, bot := 0
      le_top := fun a ↦ le_top (a := a.val), bot_le := fun a ↦ bot_le (a := a.val) }
  { hcl, hlo, LinearOrder.toBiheytingAlgebra (LatticeSemiring A) with }

scoped[PaperLib.ContinuousSemiring] attribute [instance] latticeSemiringCompleteLinearOrder

/-- `ProvenanceSemiring.LatticeSemiring A` is fully `ω`-continuous whenever `A` is a
`CompleteLinearOrder`. -/
instance instFullyOmegaContinuousSemiringLatticeSemiring (A : Type*) [CompleteLinearOrder A] :
    FullyOmegaContinuousSemiring (LatticeSemiring A) :=
  FullyOmegaContinuousSemiring.ofCompleteLattice rfl
    (fun a b ↦ (latticeSemiring_sup_eq_add a b).symm)
    (fun c f ↦ by simp_rw [← latticeSemiring_inf_eq_mul]; exact inf_iSup_eq c f)
    (fun c {_} _ ↦ by simp_rw [← latticeSemiring_sup_eq_add]; exact sup_iInf_eq c _)
    (fun c {_} _ ↦ by simp_rw [← latticeSemiring_inf_eq_mul]; exact inf_iInf)

@[simp, grind =] theorem latticeSemiring_omegaSup_eq_iSup {A : Type*} [CompleteLinearOrder A]
    (f : ℕ → LatticeSemiring A) :
    OmegaContinuousSemiring.omegaSup f = iSup f := rfl

@[simp, grind =] theorem latticeSemiring_omegaInf_eq_iInf {A : Type*} [CompleteLinearOrder A]
    (f : ℕ → LatticeSemiring A) :
    FullyOmegaContinuousSemiring.omegaInf f = iInf f := rfl

/-- Any finite bounded linear order induces a `FullyOmegaContinuousSemiring` structure on
`ProvenanceSemiring.LatticeSemiring A`. -/
@[expose, instance_reducible]
noncomputable def latticeSemiringFullyOmegaContinuousOfFinite (A : Type*) [Finite A]
    [LinearOrder A] [BoundedOrder A] : FullyOmegaContinuousSemiring (LatticeSemiring A) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : CompleteLinearOrder A := Fintype.toCompleteLinearOrder A
  exact instFullyOmegaContinuousSemiringLatticeSemiring A

/-- Every finite bounded min-max semiring `LatticeSemiring A` is chain-positive. -/
theorem latticeSemiring_isChainPositive_of_finite {A : Type*} [Finite A] [LinearOrder A]
    [BoundedOrder A] : IsChainPositive (LatticeSemiring A) := by
  classical
  intro C ⟨x₀, hx₀⟩ _ hCnz b _ hglb hb0
  let _ : Finite (LatticeSemiring A) :=
    Finite.of_equiv A (latticeSemiringValOrderIso A).symm.toEquiv
  let s : Finset (LatticeSemiring A) := (Set.toFinite C).toFinset
  have hsne : s.Nonempty := ⟨x₀, (Set.Finite.mem_toFinset _).mpr hx₀⟩
  have hmb : s.min' hsne ≤ b := latticeSemiring_natLe_iff_le.mp (hglb (s.min' hsne) fun x hx ↦
    latticeSemiring_natLe_iff_le.mpr (Finset.min'_le s x ((Set.Finite.mem_toFinset _).mpr hx)))
  rw [hb0] at hmb
  exact hCnz (s.min' hsne) ((Set.Finite.mem_toFinset _).mp (Finset.min'_mem s hsne))
    (le_antisymm hmb bot_le)

/-- Negative witness: `ProvenanceSemiring.LatticeSemiring unitInterval` is not chain-positive. -/
theorem latticeSemiring_unitInterval_not_isChainPositive :
    ¬ IsChainPositive (LatticeSemiring unitInterval) := fun hpos ↦ by
  refine hpos {x | (0 : LatticeSemiring unitInterval) < x}
    ⟨1, latticeSemiring_lt_iff.mpr (Subtype.coe_lt_coe.mp (by norm_num : (0 : ℝ) < 1))⟩
    (fun x _ y _ _ ↦ (le_total x y).imp latticeSemiring_natLe_iff_le.mpr
      latticeSemiring_natLe_iff_le.mpr) (fun _ hx ↦ ne_of_gt hx) 0
    (fun x _ ↦ latticeSemiring_natLe_iff_le.mpr (Subtype.coe_le_coe.mp x.val.2.1))
    (fun c hc ↦ latticeSemiring_natLe_iff_le.mpr (le_of_not_gt fun hcpos ↦ ?_)) rfl
  have hcr : (0 : ℝ) < (c.val : ℝ) := Subtype.coe_lt_coe.mpr hcpos
  have hle : (c.val : ℝ) ≤ (c.val : ℝ) / 2 := Subtype.coe_le_coe.mpr
    (latticeSemiring_natLe_iff_le.mp (hc ⟨⟨(c.val : ℝ) / 2, by linarith, by linarith [c.val.2.2]⟩⟩
      (latticeSemiring_lt_iff.mpr (Subtype.coe_lt_coe.mp
        (show (0 : ℝ) < (c.val : ℝ) / 2 by linarith)))))
  linarith

end PaperLib.ContinuousSemiring
