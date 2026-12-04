module

public import PaperLib.Computability.AutomaticSequence.Decimation
public import Mathlib.RingTheory.Finiteness.Defs

import PaperLib.Computability.AutomaticSequence.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Computability.AutomaticSequence.PowerBase

/-!
# `k`-Regular Sequences: Definition, Functoriality, and Noetherian Closure

This module introduces `Computability.IsRegularSequence k R a`, formalizing Allouche and Shallit's
notion of a `k`-regular sequence with values in an `R`-module `M`: a sequence `a : ℕ → M` is
`k`-regular over `R` if its `k`-kernel `TauCeti.kernel k a` spans a finitely generated
`R`-submodule of `ℕ → M`.

Over an arbitrary semiring `R`, we prove:
- `IsRegularSequence.of_isAutomatic`: every `k`-automatic sequence taking values in `M`
  (`[NeZero k]`) is `k`-regular over `R`, with `isRegularSequence_one` holding unconditionally in
  base `1`.
- Functorial pushforwards (`IsRegularSequence.comp_semilinear`, `IsRegularSequence.comp_linearMap`,
  `IsRegularSequence.map_ringHom`) and module-scalar / negation closure without Noetherian or
  surjectivity hypotheses.

Over a Noetherian ring `R` (`[Ring R] [IsNoetherianRing R]`), we establish:
- Submodule-inclusion and kernel-invariance criteria (`isRegularSequence_of_kernel_subset_fg`,
  `isRegularSequence_iff_exists_fg_kernel_subset`, `isRegularSequence_iff_exists_fg_invariant`).
- Closure under pointwise addition, subtraction, finite sums, radix-power base changes
  (`isRegularSequence_pow_iff`), forward shifts and padded backward shifts (`shiftRightPad`,
  `comp_sub`), arbitrary affine decimations `n ↦ a (m * n + c)`, and finite index modifications.
- Strict containment of automatic sequences inside regular sequences under standard Lean axioms via
  the witness `n ↦ (n : ℤ)`, which is `k`-regular over `ℤ` for every `k` while failing
  `IsAutomatic k` for every `[NeZero k]`.

## Main declarations

- `Computability.IsRegularSequence`: `k`-regularity predicate `(Submodule.span R (kernel k a)).FG`.
- `Computability.isRegularSequence_iff`, `Computability.isRegularSequence_iff_exists_finset_subset`,
  `Computability.isRegularSequence_one`, `Computability.isRegularSequence_const`,
  `Computability.IsRegularSequence.of_isAutomatic`.
- `Computability.IsRegularSequence.comp_semilinear`,
  `Computability.IsRegularSequence.comp_linearMap`,
  `Computability.IsRegularSequence.map_ringHom`, `Computability.IsRegularSequence.neg`,
  `Computability.IsRegularSequence.const_smul`.
- `Computability.isRegularSequence_of_kernel_subset_fg`,
  `Computability.isRegularSequence_iff_exists_fg_kernel_subset`,
  `Computability.isRegularSequence_iff_exists_fg_invariant`.
- `Computability.IsRegularSequence.add`, `Computability.IsRegularSequence.sub`,
  `Computability.IsRegularSequence.finset_sum`, `Computability.isRegularSequence_pow_iff`.
- `Computability.IsRegularSequence.comp_add_one`, `Computability.IsRegularSequence.comp_add_right`,
  `Computability.IsRegularSequence.comp_add_left`, `Computability.IsRegularSequence.shiftRightPad`,
  `Computability.isRegularSequence_shiftRightPad_iff`, `Computability.IsRegularSequence.comp_sub`,
  `Computability.isRegularSequence_comp_sub_iff`,
  `Computability.isRegularSequence_comp_add_right_iff`,
  `Computability.isRegularSequence_comp_add_left_iff`,
  `Computability.IsRegularSequence.comp_mul_add`,
  `Computability.IsRegularSequence.comp_mul_left`,
  `Computability.IsRegularSequence.comp_mul_right`.
- `Computability.isRegularSequence_of_finite_ne`, `Computability.IsRegularSequence.of_finite_ne`,
  `Computability.isRegularSequence_congr_of_finite_ne`,
  `Computability.isRegularSequence_congr_of_eventually_eq`.
- `Computability.isRegularSequence_natCastIntSeq`, `Computability.not_isAutomatic_natCastIntSeq`.
-/

public section

namespace Computability

open TauCeti

/-! ### Definition and semiring-general properties -/

section Definition

/-- A sequence `a : ℕ → M` with values in an `R`-module `M` is **`k`-regular** over `R` if its
`k`-kernel `TauCeti.kernel k a` spans a finitely generated `R`-submodule of `ℕ → M`. -/
def IsRegularSequence (k : ℕ) (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (a : ℕ → M) : Prop :=
  (Submodule.span R (kernel k a)).FG

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Definitional unfolding of `IsRegularSequence`. -/
theorem isRegularSequence_iff {k : ℕ} {a : ℕ → M} :
    IsRegularSequence k R a ↔ (Submodule.span R (kernel k a)).FG :=
  Iff.rfl

/-- A sequence `a : ℕ → M` is `k`-regular over `R` if and only if some finite subset `s` of
`kernel k a` already spans `Submodule.span R (kernel k a)`. -/
theorem isRegularSequence_iff_exists_finset_subset {k : ℕ} {a : ℕ → M} :
    IsRegularSequence k R a ↔
      ∃ s : Finset (ℕ → M), (s : Set (ℕ → M)) ⊆ kernel k a ∧
        Submodule.span R (kernel k a) = Submodule.span R (s : Set (ℕ → M)) :=
  Submodule.fg_span_iff_fg_span_finset_subset (R := R) (kernel k a)

private lemma kernel_one {Δ : Type*} (a : ℕ → Δ) : kernel 1 a = {a} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 (self_mem_kernel 1 a))
  rintro _ hg
  obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hg
  obtain rfl : r = 0 := by simpa using hr
  simp

/-- In base `1`, every sequence `a : ℕ → M` is `1`-regular over `R`, since its `1`-kernel is `{a}`.
-/
theorem isRegularSequence_one (a : ℕ → M) : IsRegularSequence 1 R a := by
  rw [isRegularSequence_iff, kernel_one]
  exact Submodule.fg_span_singleton a

/-- Any constant sequence `n ↦ c` is `k`-regular over `R` for every `k : ℕ`. -/
theorem isRegularSequence_const (k : ℕ) (c : M) :
    IsRegularSequence k R fun _ : ℕ ↦ c := by
  rw [isRegularSequence_iff, kernel_const]
  exact Submodule.fg_span_singleton _

/-- The zero sequence is `k`-regular over `R` for every `k : ℕ`. -/
theorem isRegularSequence_zero (k : ℕ) : IsRegularSequence k R (0 : ℕ → M) :=
  isRegularSequence_const k (0 : M)

/-- Every `k`-automatic sequence (`[NeZero k]`) taking values in `M` is `k`-regular over every
semiring `R` for which `M` is an `R`-module. -/
theorem IsRegularSequence.of_isAutomatic {k : ℕ} [NeZero k] {a : ℕ → M} (ha : IsAutomatic k a) :
    IsRegularSequence k R a :=
  Submodule.fg_span ha.finite_kernel

/-- Every sequence agreeing with a constant outside a finite index set is `k`-regular over `R`
in every nonzero base `k`. -/
theorem isRegularSequence_of_finite_ne {k : ℕ} [NeZero k] (c : M) {a : ℕ → M}
    (hfin : {n : ℕ | a n ≠ c}.Finite) : IsRegularSequence k R a :=
  IsRegularSequence.of_isAutomatic (isAutomatic_of_finite_ne (c := c) hfin)

end Definition

/-! ### Semilinear functoriality and non-Noetherian operations -/

section Functorial

variable {k : ℕ} {R S M P : Type*} [Semiring R] [Semiring S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module S P]

private lemma kernel_comp_eq {Δ₁ Δ₂ : Type*} (k : ℕ) (f : Δ₁ → Δ₂) (a : ℕ → Δ₁) :
    kernel k (fun n ↦ f (a n)) = (fun b n ↦ f (b n)) '' kernel k a := by
  ext c
  constructor
  · intro hc
    obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hc
    exact ⟨fun n ↦ a (k ^ e * n + r), mem_kernel.mpr ⟨e, r, hr, rfl⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hb
    exact mem_kernel.mpr ⟨e, r, hr, rfl⟩

/-- Post-composing a `k`-regular sequence `a : ℕ → M` with a semilinear map `f : M →ₛₗ[σ] P`
along any ring homomorphism `σ : R →+* S` yields a `k`-regular sequence over `S`. -/
theorem IsRegularSequence.comp_semilinear {σ : R →+* S} (f : M →ₛₗ[σ] P) {a : ℕ → M}
    (ha : IsRegularSequence k R a) : IsRegularSequence k S fun n ↦ f (a n) := by
  classical
  obtain ⟨s, hs_sub, hs_span⟩ := isRegularSequence_iff_exists_finset_subset.mp ha
  let φ : (ℕ → M) → (ℕ → P) := fun b n ↦ f (b n)
  let s' : Finset (ℕ → P) := s.image φ
  have hs'_sub : (s' : Set (ℕ → P)) ⊆ kernel k fun n ↦ f (a n) := by
    rintro _ hmem
    rw [Finset.coe_image] at hmem
    obtain ⟨g, hg, rfl⟩ := hmem
    rw [kernel_comp_eq]
    exact ⟨g, hs_sub hg, rfl⟩
  have hspan_eq : Submodule.span S (kernel k fun n ↦ f (a n)) =
      Submodule.span S (s' : Set (ℕ → P)) := by
    refine le_antisymm ?_ (Submodule.span_mono hs'_sub)
    refine Submodule.span_le.mpr ?_
    rw [kernel_comp_eq]
    rintro _ ⟨b, hb, rfl⟩
    have hb_span : b ∈ Submodule.span R (s : Set (ℕ → M)) :=
      hs_span ▸ Submodule.subset_span hb
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hb_span
    change φ b ∈ Submodule.span S (s' : Set (ℕ → P))
    have hcomb : φ b = ∑ g ∈ s, σ (c g) • φ g := by
      ext n
      have hbn : (∑ g ∈ s, c g • g) n = b n := congrFun hc n
      dsimp only [φ]
      rw [← hbn]
      simp [Finset.sum_apply, map_sum, map_smulₛₗ]
    rw [hcomb]
    refine Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hg))
  exact isRegularSequence_iff_exists_finset_subset.mpr ⟨s', hs'_sub, hspan_eq⟩

/-- Post-composing a `k`-regular sequence over `R` with an `R`-linear map preserves
`k`-regularity. -/
theorem IsRegularSequence.comp_linearMap {P' : Type*} [AddCommMonoid P'] [Module R P']
    (f : M →ₗ[R] P') {a : ℕ → M} (ha : IsRegularSequence k R a) :
    IsRegularSequence k R fun n ↦ f (a n) :=
  ha.comp_semilinear f

/-- Pushing a `k`-regular sequence `a : ℕ → R` forward along a ring homomorphism `φ : R →+* S`
yields a `k`-regular sequence over `S`. -/
theorem IsRegularSequence.map_ringHom (φ : R →+* S) {a : ℕ → R}
    (ha : IsRegularSequence k R a) : IsRegularSequence k S fun n ↦ φ (a n) := by
  let f : R →ₛₗ[φ] S :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun r x ↦ φ.map_mul r x }
  exact ha.comp_semilinear f

end Functorial

section RingOperations

variable {k : ℕ} {R M : Type*}

/-- Negating a `k`-regular sequence over a ring preserves `k`-regularity. -/
theorem IsRegularSequence.neg [Ring R] [AddCommGroup M] [Module R M] {a : ℕ → M}
    (ha : IsRegularSequence k R a) : IsRegularSequence k R fun n ↦ -a n := by
  simpa using ha.comp_linearMap (-LinearMap.id : M →ₗ[R] M)

/-- Scaling a `k`-regular sequence over a commutative semiring preserves `k`-regularity. -/
theorem IsRegularSequence.const_smul [CommSemiring R] [AddCommMonoid M] [Module R M] (c : R)
    {a : ℕ → M} (ha : IsRegularSequence k R a) : IsRegularSequence k R fun n ↦ c • a n := by
  simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
    ha.comp_linearMap (c • (LinearMap.id : M →ₗ[R] M))

end RingOperations

/-! ### Noetherian criteria and algebraic closure -/

section Noetherian

variable {k : ℕ} {R M : Type*} [Ring R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

/-- Over a Noetherian ring `R`, any sequence whose `k`-kernel lies inside a finitely generated
`R`-submodule of `ℕ → M` is `k`-regular. -/
theorem isRegularSequence_of_kernel_subset_fg {a : ℕ → M} {N : Submodule R (ℕ → M)}
    (hN : N.FG) (hsub : kernel k a ⊆ N) : IsRegularSequence k R a := by
  have : IsNoetherian R N := isNoetherian_of_fg_of_noetherian N hN
  have hle : Submodule.span R (kernel k a) ≤ N := Submodule.span_le.mpr hsub
  have hfg : ((Submodule.span R (kernel k a)).comap N.subtype).FG := IsNoetherian.noetherian _
  have hmap : Submodule.map N.subtype ((Submodule.span R (kernel k a)).comap N.subtype) =
      Submodule.span R (kernel k a) :=
    Submodule.map_comap_eq_self (by simpa only [Submodule.range_subtype] using hle)
  rw [isRegularSequence_iff, ← hmap]
  exact hfg.map N.subtype

/-- Over a Noetherian ring `R`, `a : ℕ → M` is `k`-regular if and only if its `k`-kernel is
contained in some finitely generated `R`-submodule of `ℕ → M`. -/
theorem isRegularSequence_iff_exists_fg_kernel_subset {a : ℕ → M} :
    IsRegularSequence k R a ↔
      ∃ N : Submodule R (ℕ → M), N.FG ∧ kernel k a ⊆ N :=
  ⟨fun ha ↦ ⟨Submodule.span R (kernel k a), ha, Submodule.subset_span⟩,
    fun ⟨_, hN, hsub⟩ ↦ isRegularSequence_of_kernel_subset_fg hN hsub⟩

/-- Over a Noetherian ring `R`, `a : ℕ → M` is `k`-regular if and only if it belongs to a
finitely generated `R`-submodule `N` of `ℕ → M` closed under all decimation maps
`b ↦ (n ↦ b (k * n + d))` (`d < k`). -/
theorem isRegularSequence_iff_exists_fg_invariant {a : ℕ → M} :
    IsRegularSequence k R a ↔
      ∃ N : Submodule R (ℕ → M), N.FG ∧ a ∈ N ∧
        ∀ b ∈ N, ∀ d < k, (fun n ↦ b (k * n + d)) ∈ N := by
  constructor
  · intro ha
    refine ⟨Submodule.span R (kernel k a), ha,
      Submodule.subset_span (self_mem_kernel k a), fun b hb d hd ↦ ?_⟩
    have hcomap : Submodule.span R (kernel k a) ≤
        (Submodule.span R (kernel k a)).comap
          (LinearMap.funLeft R M (fun n ↦ k * n + d)) := by
      refine Submodule.span_le.mpr fun g hg ↦ ?_
      exact Submodule.subset_span (kernel_subset hg (apply_mul_add_mem_kernel hd))
    exact hcomap hb
  · rintro ⟨N, hN, haN, hclosed⟩
    exact isRegularSequence_of_kernel_subset_fg hN
      (kernel_subset_of_mem_of_forall haN hclosed)

/-- Over a Noetherian ring `R`, the pointwise sum of two `k`-regular sequences is `k`-regular. -/
theorem IsRegularSequence.add {a b : ℕ → M} (ha : IsRegularSequence k R a)
    (hb : IsRegularSequence k R b) : IsRegularSequence k R (a + b) := by
  refine isRegularSequence_of_kernel_subset_fg (ha.sup hb) ?_
  intro g hg
  obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hg
  have h1 : (fun n ↦ a (k ^ e * n + r)) ∈ Submodule.span R (kernel k a) :=
    Submodule.subset_span (mem_kernel.mpr ⟨e, r, hr, rfl⟩)
  have h2 : (fun n ↦ b (k ^ e * n + r)) ∈ Submodule.span R (kernel k b) :=
    Submodule.subset_span (mem_kernel.mpr ⟨e, r, hr, rfl⟩)
  exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)

/-- Over a Noetherian ring `R`, the pointwise difference of two `k`-regular sequences is
`k`-regular. -/
theorem IsRegularSequence.sub {a b : ℕ → M} (ha : IsRegularSequence k R a)
    (hb : IsRegularSequence k R b) : IsRegularSequence k R (a - b) := by
  have hsub : a - b = a + fun n ↦ -b n := funext fun n ↦ sub_eq_add_neg (a n) (b n)
  exact hsub ▸ ha.add hb.neg

/-- Over a Noetherian ring `R`, any finite pointwise sum of `k`-regular sequences is `k`-regular.
-/
theorem IsRegularSequence.finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → M)
    (hf : ∀ i ∈ s, IsRegularSequence k R (f i)) :
    IsRegularSequence k R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRegularSequence_zero (R := R) (M := M) k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Over a Noetherian ring `R`, a sequence `a : ℕ → M` is `k ^ m`-regular if and only if it is
`k`-regular (`[NeZero k]`, `0 < m`). -/
theorem isRegularSequence_pow_iff {k m : ℕ} [NeZero k] (hm : 0 < m) {a : ℕ → M} :
    IsRegularSequence (k ^ m) R a ↔ IsRegularSequence k R a := by
  constructor
  · intro ha
    let S₀ := Submodule.span R (kernel (k ^ m) a)
    let T (p : Σ j : Fin m, Fin (k ^ j.1)) : (ℕ → M) →ₗ[R] (ℕ → M) :=
      LinearMap.funLeft R M (fun n ↦ k ^ p.1.1 * n + p.2.1)
    let N : Submodule R (ℕ → M) := ⨆ p, S₀.map (T p)
    have hN : N.FG := Submodule.fg_iSup _ fun p ↦ ha.map (T p)
    refine isRegularSequence_of_kernel_subset_fg hN ?_
    intro b hb
    obtain ⟨c, hc, j, hj, r, hr, rfl⟩ := (mem_kernel_iff_exists_mem_kernel_pow hm).mp hb
    have hmem : T ⟨⟨j, hj⟩, ⟨r, hr⟩⟩ c ∈ S₀.map (T ⟨⟨j, hj⟩, ⟨r, hr⟩⟩) :=
      Submodule.mem_map_of_mem (Submodule.subset_span hc)
    exact Submodule.mem_iSup_of_mem ⟨⟨j, hj⟩, ⟨r, hr⟩⟩ hmem
  · intro ha
    exact isRegularSequence_of_kernel_subset_fg ha fun b hb ↦
      Submodule.subset_span (kernel_pow_subset k m a hb)

end Noetherian

/-! ### Shifts, affine decimations, and finite modifications -/

section ShiftsAndDecimations

variable {k : ℕ} {R M : Type*} [Ring R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

/-- Shifting a `k`-regular sequence forward by `1` preserves `k`-regularity. -/
theorem IsRegularSequence.comp_add_one {a : ℕ → M} (ha : IsRegularSequence k R a) :
    IsRegularSequence k R fun n ↦ a (n + 1) := by
  let S : (ℕ → M) →ₗ[R] (ℕ → M) := LinearMap.funLeft R M Nat.succ
  refine isRegularSequence_of_kernel_subset_fg (ha.sup (ha.map S)) ?_
  intro g hg
  rcases kernel_add_one_subset a hg with hg0 | ⟨b, hb, rfl⟩
  · exact Submodule.mem_sup_left (Submodule.subset_span hg0)
  · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem (Submodule.subset_span hb))

/-- Shifting a `k`-regular sequence forward by `c` preserves `k`-regularity. -/
theorem IsRegularSequence.comp_add_right {a : ℕ → M} (ha : IsRegularSequence k R a) (c : ℕ) :
    IsRegularSequence k R fun n ↦ a (n + c) := by
  induction c with
  | zero => simpa using ha
  | succ c ih => simpa [Nat.add_assoc, Nat.add_comm 1 c] using ih.comp_add_one

/-- Left-added index translation `n ↦ a (c + n)` preserves `k`-regularity. -/
theorem IsRegularSequence.comp_add_left {a : ℕ → M} (ha : IsRegularSequence k R a) (c : ℕ) :
    IsRegularSequence k R fun n ↦ a (c + n) := by
  simpa [Nat.add_comm c] using ha.comp_add_right c

/-- Precomposing a `k`-regular sequence with any affine map `n ↦ m * n + c` preserves
`k`-regularity. -/
theorem IsRegularSequence.comp_mul_add {a : ℕ → M} (ha : IsRegularSequence k R a) (m c : ℕ) :
    IsRegularSequence k R fun n ↦ a (m * n + c) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using isRegularSequence_const (R := R) k (a c)
  · let S₀ := Submodule.span R (kernel k a)
    let T (j : Fin (m + c)) : (ℕ → M) →ₗ[R] (ℕ → M) :=
      LinearMap.funLeft R M (fun n ↦ m * n + j.1)
    refine isRegularSequence_of_kernel_subset_fg (Submodule.fg_iSup _ fun j ↦ ha.map (T j)) ?_
    intro g hg
    obtain ⟨b, hb, j, hj, rfl⟩ := kernel_comp_mul_add_subset hm c a hg
    exact Submodule.mem_iSup_of_mem ⟨j, hj⟩ (Submodule.mem_map_of_mem (Submodule.subset_span hb))

/-- Precomposing a `k`-regular sequence with left multiplication `n ↦ m * n` preserves
`k`-regularity. -/
theorem IsRegularSequence.comp_mul_left {a : ℕ → M} (ha : IsRegularSequence k R a) (m : ℕ) :
    IsRegularSequence k R fun n ↦ a (m * n) := by
  simpa using ha.comp_mul_add m 0

/-- Precomposing a `k`-regular sequence with right multiplication `n ↦ n * m` preserves
`k`-regularity. -/
theorem IsRegularSequence.comp_mul_right {a : ℕ → M} (ha : IsRegularSequence k R a) (m : ℕ) :
    IsRegularSequence k R fun n ↦ a (n * m) := by
  simp_rw [Nat.mul_comm _ m]
  exact ha.comp_mul_left m

private lemma isRegularSequence_shiftRightPad_zero_one [NeZero k] {a : ℕ → M}
    (ha : IsRegularSequence k R a) :
    IsRegularSequence k R (shiftRightPad 1 (0 : M) a) := by
  let S : (ℕ → M) →ₗ[R] (ℕ → M) :=
    { toFun := shiftRightPad 1 (0 : M)
      map_add' := fun x y ↦ by
        ext n
        cases n <;> simp [shiftRightPad_def]
      map_smul' := fun r x ↦ by
        ext n
        cases n <;> simp [shiftRightPad_def] }
  refine isRegularSequence_of_kernel_subset_fg (ha.sup (ha.map S)) ?_
  intro g hg
  rcases kernel_shiftRightPad_one_subset (0 : M) a hg with hg0 | ⟨b, hb, rfl⟩
  · exact Submodule.mem_sup_left (Submodule.subset_span hg0)
  · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem (Submodule.subset_span hb))

/-- Right-shifting and padding a `k`-regular sequence by `c` positions preserves `k`-regularity
in every nonzero base `k`. -/
theorem IsRegularSequence.shiftRightPad [NeZero k] {a : ℕ → M} (ha : IsRegularSequence k R a)
    (c : ℕ) (x₀ : M) : IsRegularSequence k R (TauCeti.shiftRightPad c x₀ a) := by
  have hzero : IsRegularSequence k R (TauCeti.shiftRightPad c (0 : M) a) := by
    induction c with
    | zero => simpa using ha
    | succ c ih =>
      rw [shiftRightPad_succ]
      exact isRegularSequence_shiftRightPad_zero_one ih
  have hdiff : IsRegularSequence k R (fun n ↦ if n < c then x₀ else 0) :=
    isRegularSequence_of_finite_ne (0 : M)
      ((Set.finite_lt_nat c).subset fun n hn ↦ by
        by_contra hle
        exact hn (ite_eq_right (fun hlt ↦ hle hlt)))
  convert hzero.add hdiff using 1
  ext n
  by_cases hn : n < c <;> simp [TauCeti.shiftRightPad_def, hn]

/-- In every nonzero base `k`, `shiftRightPad c x₀ a` is `k`-regular if and only if `a` is
`k`-regular. -/
@[simp]
theorem isRegularSequence_shiftRightPad_iff [NeZero k] (c : ℕ) (x₀ : M) {a : ℕ → M} :
    IsRegularSequence k R (shiftRightPad c x₀ a) ↔ IsRegularSequence k R a :=
  ⟨fun h ↦ by simpa using h.comp_add_right c, fun ha ↦ ha.shiftRightPad c x₀⟩

/-- Modifying a `k`-regular sequence on a finite set of indices preserves `k`-regularity in every
nonzero base `k`. -/
theorem IsRegularSequence.of_finite_ne [NeZero k] {a b : ℕ → M} (ha : IsRegularSequence k R a)
    (hfin : {n : ℕ | a n ≠ b n}.Finite) : IsRegularSequence k R b := by
  have hdiff : IsRegularSequence k R (b - a) := by
    refine isRegularSequence_of_finite_ne (0 : M) (hfin.subset fun n hn ↦ ?_)
    exact fun hab ↦ hn (sub_eq_zero.mpr hab.symm)
  simpa using ha.add hdiff

/-- Two sequences differing at only finitely many indices are `k`-regular simultaneously in every
nonzero base `k`. -/
theorem isRegularSequence_congr_of_finite_ne [NeZero k] {a b : ℕ → M}
    (hfin : {n : ℕ | a n ≠ b n}.Finite) :
    IsRegularSequence k R a ↔ IsRegularSequence k R b :=
  ⟨fun ha ↦ ha.of_finite_ne hfin, fun hb ↦ hb.of_finite_ne (by simpa [ne_comm] using hfin)⟩

/-- Eventually equal sequences are `k`-regular simultaneously in every nonzero base `k`. -/
theorem isRegularSequence_congr_of_eventually_eq [NeZero k] {N : ℕ} {a b : ℕ → M}
    (heq : ∀ n, N ≤ n → a n = b n) :
    IsRegularSequence k R a ↔ IsRegularSequence k R b :=
  isRegularSequence_congr_of_finite_ne <|
    (Set.finite_lt_nat N).subset fun n hne ↦ by
      by_contra hle
      exact hne (heq n (Nat.not_lt.mp hle))

/-- Precomposing a `k`-regular sequence with truncating subtraction `n ↦ n - c` preserves
`k`-regularity in every nonzero base `k`. -/
theorem IsRegularSequence.comp_sub [NeZero k] {a : ℕ → M} (ha : IsRegularSequence k R a)
    (c : ℕ) : IsRegularSequence k R fun n ↦ a (n - c) :=
  (isRegularSequence_congr_of_eventually_eq (N := c) fun _ hn ↦
    shiftRightPad_of_le hn (a 0) a).mp (ha.shiftRightPad c (a 0))

/-- In every nonzero base `k`, `n ↦ a (n - c)` is `k`-regular if and only if `a` is `k`-regular.
-/
@[simp]
theorem isRegularSequence_comp_sub_iff [NeZero k] (c : ℕ) {a : ℕ → M} :
    IsRegularSequence k R (fun n ↦ a (n - c)) ↔ IsRegularSequence k R a :=
  ⟨fun h ↦ by simpa using h.comp_add_right c, fun ha ↦ ha.comp_sub c⟩

/-- In every nonzero base `k`, `n ↦ a (n + c)` is `k`-regular if and only if `a` is `k`-regular.
-/
@[simp]
theorem isRegularSequence_comp_add_right_iff [NeZero k] (c : ℕ) {a : ℕ → M} :
    IsRegularSequence k R (fun n ↦ a (n + c)) ↔ IsRegularSequence k R a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ha.comp_add_right c⟩
  exact (isRegularSequence_congr_of_eventually_eq (N := c) fun n hn ↦
    congrArg a (Nat.sub_add_cancel hn)).mp (h.comp_sub c)

/-- In every nonzero base `k`, `n ↦ a (c + n)` is `k`-regular if and only if `a` is `k`-regular.
-/
@[simp]
theorem isRegularSequence_comp_add_left_iff [NeZero k] (c : ℕ) {a : ℕ → M} :
    IsRegularSequence k R (fun n ↦ a (c + n)) ↔ IsRegularSequence k R a := by
  simp_rw [Nat.add_comm c]
  exact isRegularSequence_comp_add_right_iff c

end ShiftsAndDecimations

/-! ### Non-automatic witness -/

section Witnesses

/-- The integer sequence `n ↦ (n : ℤ)` is `k`-regular over `ℤ` for every `k : ℕ`: its `k`-kernel
lies inside the `ℤ`-span of `n ↦ (n : ℤ)` and the constant sequence `1`. -/
theorem isRegularSequence_natCastIntSeq (k : ℕ) :
    IsRegularSequence k ℤ fun n : ℕ ↦ (n : ℤ) := by
  let N : Submodule ℤ (ℕ → ℤ) :=
    Submodule.span ℤ ({fun n : ℕ ↦ (n : ℤ), fun _ : ℕ ↦ (1 : ℤ)} : Set (ℕ → ℤ))
  have hN : N.FG :=
    Submodule.fg_span ((Set.finite_singleton (fun _ : ℕ ↦ (1 : ℤ))).insert _)
  refine isRegularSequence_of_kernel_subset_fg hN ?_
  intro g hg
  obtain ⟨e, r, _, rfl⟩ := mem_kernel.mp hg
  have hid : (fun n : ℕ ↦ (n : ℤ)) ∈ N := Submodule.subset_span (Set.mem_insert _ _)
  have hone : (fun _ : ℕ ↦ (1 : ℤ)) ∈ N :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hlin : (fun n : ℕ ↦ ((k ^ e * n + r : ℕ) : ℤ)) =
      ((k ^ e : ℕ) : ℤ) • (fun n : ℕ ↦ (n : ℤ)) + (r : ℤ) • (fun _ : ℕ ↦ (1 : ℤ)) := by
    ext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul, mul_one]
  rw [hlin]
  exact N.add_mem (N.smul_mem _ hid) (N.smul_mem _ hone)

/-- The sequence `n ↦ (n : ℤ)` has infinite range and is therefore not `k`-automatic in any
nonzero base `k`, showing that `k`-regular sequences strictly extend `k`-automatic sequences. -/
theorem not_isAutomatic_natCastIntSeq (k : ℕ) [NeZero k] :
    ¬ IsAutomatic k fun n : ℕ ↦ (n : ℤ) := fun h ↦
  Set.infinite_range_of_injective Nat.cast_injective h.finite_range

end Witnesses

end Computability
