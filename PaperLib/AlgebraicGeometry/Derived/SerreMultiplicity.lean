module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Length

import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor
import TauCeti.Algebra.Homology.Bifunctor.Support
import TauCeti.Algebra.Homology.Monoidal.KoszulBraiding
import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# Serre `Tor`-Admissibility, Balanced `Tor` Symmetry, and Short-Exact Biadditivity

For modules `M` and `N` over a commutative ring `R`, `Tor_n^R(M, N)` computes the homology of
`M ⊗_R^L N`. When every `Tor_n^R(M, N)` has finite Jordan–Hölder length over `R` and vanishes in
large degrees (`ModuleCat.IsSerreTorAdmissible`), Serre's derived intersection multiplicity
(`ModuleCat.serreIntersectionMultiplicity`) is `χ^R(M, N) = ∑_{n < B} (-1)^n ℓ_R(Tor_n^R(M, N))`.
This module establishes cutoff independence, flat collapse, balanced `Tor` symmetry, Euler–Poincaré
realization on bounded projective resolutions, and short-exact two-out-of-three and biadditivity.

## Main declarations

* `ModuleCat.IsSerreTorBoundedBy`, `ModuleCat.IsSerreTorAdmissible`,
  `ModuleCat.truncatedSerreMultiplicity`, `ModuleCat.serreIntersectionMultiplicity`,
  `ModuleCat.exists_nontrivial_serreTorBoundedBy_witnesses`.
* `ModuleCat.torZeroEquiv`, `ModuleCat.torSymmIso`, `ModuleCat.torSymmEquiv`,
  `ModuleCat.torIsoLeftResolutionHomology`.
* `ModuleCat.serreIntersectionMultiplicity_eq_truncated`,
  `ModuleCat.serreIntersectionMultiplicity_of_boundedBy_one`,
  `ModuleCat.serreIntersectionMultiplicity_of_flat_left`,
  `ModuleCat.serreIntersectionMultiplicity_of_flat_right`.
* `ModuleCat.isSerreTorAdmissible_of_projectiveResolution_right`,
  `ModuleCat.serreIntersectionMultiplicity_eq_sum_projectiveResolution_right`,
  `ModuleCat.isSerreTorAdmissible_of_projectiveResolution_left`,
  `ModuleCat.serreIntersectionMultiplicity_eq_sum_projectiveResolution_left`.
* `ModuleCat.IsSerreTorAdmissible.symm`, `ModuleCat.serreIntersectionMultiplicity_comm`,
  `CategoryTheory.ShortComplex.ShortExact.isSerreTorAdmissible_left_X₂`,
  `CategoryTheory.ShortComplex.ShortExact.isSerreTorAdmissible_left_X₁`,
  `CategoryTheory.ShortComplex.ShortExact.isSerreTorAdmissible_left_X₃`,
  `CategoryTheory.ShortComplex.ShortExact.serreIntersectionMultiplicity_left`,
  `CategoryTheory.ShortComplex.ShortExact.isSerreTorAdmissible_right_X₂`,
  `CategoryTheory.ShortComplex.ShortExact.isSerreTorAdmissible_right_X₁`,
  `CategoryTheory.ShortComplex.ShortExact.isSerreTorAdmissible_right_X₃`,
  `CategoryTheory.ShortComplex.ShortExact.serreIntersectionMultiplicity_right`.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

universe u

namespace ModuleCat

section Helpers
variable {R : Type u} [Ring R]

private abbrev finLen (M : Type*) [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) : ℕ :=
  (Module.length R M).untop (Module.length_ne_top_iff.mpr h)

private lemma coe_finLen (M : Type*) [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) :
    ((finLen M h : ℕ) : ℕ∞) = Module.length R M :=
  WithTop.coe_untop (Module.length R M) (Module.length_ne_top_iff.mpr h)

private lemma untop_length_congr {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {hM : Module.length R M ≠ ⊤} {hN : Module.length R N ≠ ⊤}
    (hlen : Module.length R M = Module.length R N) :
    (Module.length R M).untop hM = (Module.length R N).untop hN :=
  ENat.natCast_inj.mp ((WithTop.coe_untop _ hM).trans (hlen.trans (WithTop.coe_untop _ hN).symm))

private lemma untop_length_eq_zero_of_subsingleton (M : Type*) [AddCommGroup M] [Module R M]
    [Subsingleton M] (hM : Module.length R M ≠ ⊤) : (Module.length R M).untop hM = 0 :=
  ENat.natCast_inj.mp
    ((WithTop.coe_untop _ hM).trans (Module.length_eq_zero.trans ENat.natCast_zero.symm))

private lemma finLen_eq_add {M A B : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {hM : IsFiniteLength R M} {hA : IsFiniteLength R A} {hB : IsFiniteLength R B}
    (h : Module.length R M = Module.length R A + Module.length R B) :
    finLen M hM = finLen A hA + finLen B hB :=
  ENat.natCast_inj.mp (by rw [Nat.cast_add, coe_finLen, coe_finLen, coe_finLen, h])

private lemma sum_attach_range_eq {G : Type*} [AddCommGroup G] (B : ℕ) (f : ∀ n < B, G)
    (g : ℕ → G) (hfg : ∀ n (hn : n < B), f n hn = g n) :
    ∑ n ∈ (Finset.range B).attach, f n.1 (Finset.mem_range.mp n.2) = ∑ n ∈ Finset.range B, g n := by
  rw [← Finset.sum_attach (Finset.range B) g]
  exact Finset.sum_congr rfl fun n _ ↦ hfg n.1 (Finset.mem_range.mp n.2)

private lemma sum_attach_range_succ {G : Type*} [AddCommGroup G] (B : ℕ) (f : ∀ n < B + 1, G) :
    ∑ n ∈ (Finset.range (B + 1)).attach, f n.1 (Finset.mem_range.mp n.2) =
      (∑ n ∈ (Finset.range B).attach, f n.1 (Nat.lt_succ_of_lt (Finset.mem_range.mp n.2))) +
        f B (Nat.lt_succ_self B) := by
  have h (m : ℕ) (φ : ∀ n < m, G) :
      ∑ n ∈ (Finset.range m).attach, φ n.1 (Finset.mem_range.mp n.2) = ∑ i : Fin m, φ i.1 i.2 :=
    Finset.sum_bij (fun n _ ↦ ⟨n.1, Finset.mem_range.mp n.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Subtype.ext (congrArg Fin.val heq))
      (fun i _ ↦ ⟨⟨i.1, Finset.mem_range.mpr i.2⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [h (B + 1) f, h B (fun n hn ↦ f n (Nat.lt_succ_of_lt hn)), Fin.sum_univ_castSucc]; rfl

private lemma alternating_range_sum_eq (m : ℕ) (a b c : ℕ → ℕ)
    (hc0 : c 0 = 0) (hcm : c m = 0) (hstep : ∀ i < m, (a i : ℤ) = b i + c (i + 1) + c i) :
    ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * a i = ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * b i := by
  have haux : ∀ k ≤ m, ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (a i : ℤ) =
      (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (b i : ℤ)) + (-1 : ℤ) ^ (k - 1) * (c k : ℤ) *
        (if k = 0 then 0 else 1) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (Nat.le_of_succ_le hk),
        hstep k (Nat.lt_of_succ_le hk)]
      cases k with
      | zero => simp [hc0]
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        ring
  simpa [hcm] using haux m le_rfl
end Helpers

section DefinitionsAndCutoff
variable {R : Type u} [CommRing R]

/-- `(M, N)` is **Serre `Tor`-bounded below degree `B`** if `Tor_n^R(M, N) = 0` for all `n ≥ B`. -/
@[expose] def IsSerreTorBoundedBy (M N : ModuleCat.{u} R) (B : ℕ) : Prop :=
  ∀ n : ℕ, B ≤ n → IsZero (((Tor (ModuleCat.{u} R) n).obj M).obj N)

/-- Characterization of `IsSerreTorBoundedBy M N B` as vanishing of `Tor_n^R(M, N)` for `n ≥ B`. -/
@[grind =]
theorem isSerreTorBoundedBy_iff (M N : ModuleCat.{u} R) (B : ℕ) :
    IsSerreTorBoundedBy M N B ↔
      ∀ n : ℕ, B ≤ n → IsZero (((Tor (ModuleCat.{u} R) n).obj M).obj N) := Iff.rfl

/-- Upward monotonicity of the degree bound `B` in `IsSerreTorBoundedBy`. -/
theorem IsSerreTorBoundedBy.mono {M N : ModuleCat.{u} R} {B B' : ℕ}
    (h : IsSerreTorBoundedBy M N B) (hle : B ≤ B') : IsSerreTorBoundedBy M N B' :=
  fun n hn ↦ h n (hle.trans hn)

/-- Isomorphism invariance of `IsSerreTorBoundedBy`. -/
theorem IsSerreTorBoundedBy.of_iso {M M' N N' : ModuleCat.{u} R} {B : ℕ}
    (h : IsSerreTorBoundedBy M N B) (eM : M ≅ M') (eN : N ≅ N') : IsSerreTorBoundedBy M' N' B :=
  fun n hn ↦ (h n hn).of_iso ((((Tor (ModuleCat.{u} R) n).mapIso eM).app N ≪≫
    ((Tor (ModuleCat.{u} R) n).obj M').mapIso eN).symm)

/-- `(M, N)` is **Serre `Tor`-admissible** if every `Tor_n^R(M, N)` has finite length over `R` and
vanishes for sufficiently large `n`. -/
@[expose] def IsSerreTorAdmissible (M N : ModuleCat.{u} R) : Prop :=
  (∀ n : ℕ, IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N)) ∧
    ∃ B : ℕ, IsSerreTorBoundedBy M N B

/-- Characterization of `IsSerreTorAdmissible M N` via finite length and eventual vanishing of
`Tor`. -/
@[grind =]
theorem isSerreTorAdmissible_iff (M N : ModuleCat.{u} R) :
    IsSerreTorAdmissible M N ↔
      (∀ n : ℕ, IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N)) ∧
        ∃ B : ℕ, IsSerreTorBoundedBy M N B := Iff.rfl

/-- Every `Tor_n^R(M, N)` of a Serre `Tor`-admissible pair has finite length. -/
theorem IsSerreTorAdmissible.isFiniteLength {M N : ModuleCat.{u} R}
    (h : IsSerreTorAdmissible M N) (n : ℕ) :
    IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N) := h.1 n

/-- Every Serre `Tor`-admissible pair is `Tor`-bounded above some degree `B`. -/
theorem IsSerreTorAdmissible.exists_isSerreTorBoundedBy {M N : ModuleCat.{u} R}
    (h : IsSerreTorAdmissible M N) : ∃ B : ℕ, IsSerreTorBoundedBy M N B := h.2

/-- Isomorphism invariance of `IsSerreTorAdmissible`. -/
theorem IsSerreTorAdmissible.of_iso {M M' N N' : ModuleCat.{u} R}
    (h : IsSerreTorAdmissible M N) (eM : M ≅ M') (eN : N ≅ N') : IsSerreTorAdmissible M' N' :=
  ⟨fun n ↦ ((((Tor (ModuleCat.{u} R) n).mapIso eM).app N ≪≫
    ((Tor (ModuleCat.{u} R) n).obj M').mapIso eN).toLinearEquiv.isFiniteLength
      (h.isFiniteLength n)), let ⟨B, hB⟩ := h.2; ⟨B, hB.of_iso eM eN⟩⟩

/-- Boundedness below `B` and finite length in degrees `< B` imply `IsSerreTorAdmissible`. -/
theorem isSerreTorAdmissible_of_boundedBy {M N : ModuleCat.{u} R} {B : ℕ}
    (hB : IsSerreTorBoundedBy M N B)
    (hfin : ∀ n < B, IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N)) :
    IsSerreTorAdmissible M N := by
  refine ⟨fun n ↦ ?_, ⟨B, hB⟩⟩
  by_cases hn : n < B
  · exact hfin n hn
  · have : Subsingleton (((Tor (ModuleCat.{u} R) n).obj M).obj N) :=
      ModuleCat.isZero_iff_subsingleton.mp (hB n (Nat.not_lt.mp hn))
    exact IsFiniteLength.of_subsingleton

/-- **Truncated Serre `Tor` Euler characteristic**
`χ_{< B}^R(M, N) = ∑_{n < B} (-1)^n ℓ_R(Tor_n^R(M, N)) ∈ ℤ` via `WithTop.untop`. -/
def truncatedSerreMultiplicity (M N : ModuleCat.{u} R) (B : ℕ)
    (hfin : ∀ n < B, IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N)) : ℤ :=
  ∑ n ∈ (Finset.range B).attach, (-1 : ℤ) ^ (n : ℕ) *
    (((Module.length R (((Tor (ModuleCat.{u} R) n).obj M).obj N)).untop
      (Module.length_ne_top_iff.mpr (hfin n (Finset.mem_range.mp n.2))) : ℕ) : ℤ)

/-- Definitional formula for `ModuleCat.truncatedSerreMultiplicity`. -/
theorem truncatedSerreMultiplicity_def (M N : ModuleCat.{u} R) (B : ℕ)
    (hfin : ∀ n < B, IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N)) :
    truncatedSerreMultiplicity M N B hfin =
      ∑ n ∈ (Finset.range B).attach, (-1 : ℤ) ^ (n : ℕ) *
        (((Module.length R (((Tor (ModuleCat.{u} R) n).obj M).obj N)).untop
          (Module.length_ne_top_iff.mpr (hfin n (Finset.mem_range.mp n.2))) : ℕ) : ℤ) := (rfl)

/-- At cutoff `0`, `truncatedSerreMultiplicity` vanishes. -/
@[simp, grind =]
theorem truncatedSerreMultiplicity_zero (M N : ModuleCat.{u} R)
    (hfin : ∀ n < 0, IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N)) :
    truncatedSerreMultiplicity M N 0 hfin = 0 := by simp [truncatedSerreMultiplicity]

/-- Step recurrence for `truncatedSerreMultiplicity` at `B + 1`. -/
theorem truncatedSerreMultiplicity_succ (M N : ModuleCat.{u} R) (B : ℕ)
    (hfin : ∀ n < B + 1, IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N)) :
    truncatedSerreMultiplicity M N (B + 1) hfin =
      truncatedSerreMultiplicity M N B (fun n hn ↦ hfin n (Nat.lt_succ_of_lt hn)) +
        (-1 : ℤ) ^ B *
          (((Module.length R (((Tor (ModuleCat.{u} R) B).obj M).obj N)).untop
            (Module.length_ne_top_iff.mpr (hfin B (Nat.lt_succ_self B))) : ℕ) : ℤ) :=
  sum_attach_range_succ B fun n hn ↦ (-1 : ℤ) ^ n * (finLen _ (hfin n hn) : ℤ)

private lemma untop_length_eq_zero_of_isZero {X : ModuleCat.{u} R} (hX : IsZero X)
    (hne : Module.length R X ≠ ⊤) : (Module.length R X).untop hne = 0 := by
  have : Subsingleton X := ModuleCat.isZero_iff_subsingleton.mp hX
  exact untop_length_eq_zero_of_subsingleton X hne

/-- Stabilization of `truncatedSerreMultiplicity` above a `Tor`-vanishing bound `B ≤ B'`. -/
theorem truncatedSerreMultiplicity_eq_of_le {M N : ModuleCat.{u} R} {B B' : ℕ}
    (hle : B ≤ B') (hB : IsSerreTorBoundedBy M N B)
    (hfin : ∀ n < B', IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N)) :
    truncatedSerreMultiplicity M N B' hfin =
      truncatedSerreMultiplicity M N B (fun n hn ↦ hfin n (hn.trans_le hle)) := by
  induction B', hle using Nat.le_induction with
  | base => rfl
  | succ k hBk ih =>
    rw [truncatedSerreMultiplicity_succ, ih (fun n hn ↦ hfin n (Nat.lt_succ_of_lt hn)),
      untop_length_eq_zero_of_isZero (hB k hBk)]; simp

/-- Agreement of `truncatedSerreMultiplicity` at any two `Tor`-vanishing cutoffs `B₁` and `B₂`. -/
theorem truncatedSerreMultiplicity_eq_of_boundedBy {M N : ModuleCat.{u} R} {B₁ B₂ : ℕ}
    (hB₁ : IsSerreTorBoundedBy M N B₁) (hB₂ : IsSerreTorBoundedBy M N B₂)
    (hfin₁ : ∀ n < B₁, IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N))
    (hfin₂ : ∀ n < B₂, IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N)) :
    truncatedSerreMultiplicity M N B₁ hfin₁ = truncatedSerreMultiplicity M N B₂ hfin₂ := by
  have hadm := isSerreTorAdmissible_of_boundedBy hB₁ hfin₁
  exact (truncatedSerreMultiplicity_eq_of_le (Nat.le_max_left B₁ B₂) hB₁
    (fun n _ ↦ hadm.isFiniteLength n)).symm.trans
    (truncatedSerreMultiplicity_eq_of_le (Nat.le_max_right B₁ B₂) hB₂
      (fun n _ ↦ hadm.isFiniteLength n))

/-- **Serre's derived intersection multiplicity** `χ^R(M, N) ∈ ℤ` of an admissible pair `(M, N)`. -/
def serreIntersectionMultiplicity {M N : ModuleCat.{u} R} (h : IsSerreTorAdmissible M N) : ℤ :=
  truncatedSerreMultiplicity M N h.exists_isSerreTorBoundedBy.choose (fun n _ ↦ h.isFiniteLength n)

/-- Definitional formula for `ModuleCat.serreIntersectionMultiplicity`. -/
theorem serreIntersectionMultiplicity_def {M N : ModuleCat.{u} R} (h : IsSerreTorAdmissible M N) :
    serreIntersectionMultiplicity h =
      truncatedSerreMultiplicity M N h.exists_isSerreTorBoundedBy.choose
        (fun n _ ↦ h.isFiniteLength n) := (rfl)

/-- **Cutoff independence**: `χ^R(M, N) = χ_{< B}^R(M, N)` whenever `IsSerreTorBoundedBy M N B`. -/
theorem serreIntersectionMultiplicity_eq_truncated {M N : ModuleCat.{u} R}
    (h : IsSerreTorAdmissible M N) {B : ℕ} (hB : IsSerreTorBoundedBy M N B)
    (hfin : ∀ n < B, IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj M).obj N)) :
    serreIntersectionMultiplicity h = truncatedSerreMultiplicity M N B hfin :=
  truncatedSerreMultiplicity_eq_of_boundedBy h.exists_isSerreTorBoundedBy.choose_spec hB _ _

/-- Proof irrelevance of `serreIntersectionMultiplicity` in the admissibility witness. -/
theorem serreIntersectionMultiplicity_proof_irrel {M N : ModuleCat.{u} R}
    (h₁ h₂ : IsSerreTorAdmissible M N) :
    serreIntersectionMultiplicity h₁ = serreIntersectionMultiplicity h₂ := rfl

/-- Isomorphism invariance of `serreIntersectionMultiplicity`. -/
theorem serreIntersectionMultiplicity_congr {M M' N N' : ModuleCat.{u} R}
    (h : IsSerreTorAdmissible M N) (eM : M ≅ M') (eN : N ≅ N') :
    serreIntersectionMultiplicity (h.of_iso eM eN) = serreIntersectionMultiplicity h := by
  obtain ⟨B, hB⟩ := h.exists_isSerreTorBoundedBy
  rw [serreIntersectionMultiplicity_eq_truncated (h.of_iso eM eN) (hB.of_iso eM eN)
      (fun n _ ↦ (h.of_iso eM eN).isFiniteLength n),
    serreIntersectionMultiplicity_eq_truncated h hB (fun n _ ↦ h.isFiniteLength n),
    truncatedSerreMultiplicity, truncatedSerreMultiplicity]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _ <| congrArg Nat.cast <|
    untop_length_congr ((((Tor (ModuleCat.{u} R) n).mapIso eM).app N ≪≫
      ((Tor (ModuleCat.{u} R) n).obj M').mapIso eN).symm.toLinearEquiv.length_eq)

/-- Canonical `R`-linear equivalence `Tor_0^R(M, N) ≃ₗ[R] M ⊗[R] N`. -/
def torZeroEquiv (M N : ModuleCat.{u} R) :
    (((Tor (ModuleCat.{u} R) 0).obj M).obj N) ≃ₗ[R] M ⊗[R] N :=
  (((tensoringLeft (ModuleCat.{u} R)).obj M).leftDerivedZeroIsoSelf.app N).toLinearEquiv

/-- **`Tor`-independent admissibility**: `Tor_{n≥1} = 0` and finite-length `M ⊗[R] N`. -/
theorem isSerreTorAdmissible_of_boundedBy_one {M N : ModuleCat.{u} R}
    (hB : IsSerreTorBoundedBy M N 1) (hfin : IsFiniteLength R (M ⊗[R] N)) :
    IsSerreTorAdmissible M N := by
  refine isSerreTorAdmissible_of_boundedBy hB fun n hn ↦ ?_
  obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
  exact (torZeroEquiv M N).symm.isFiniteLength hfin

/-- **`Tor`-independent collapse**: `χ^R(M, N) = ℓ_R(M ⊗[R] N)` when `Tor_{n≥1}^R(M, N) = 0`. -/
theorem serreIntersectionMultiplicity_of_boundedBy_one {M N : ModuleCat.{u} R}
    (hB : IsSerreTorBoundedBy M N 1) (hfin : IsFiniteLength R (M ⊗[R] N)) :
    serreIntersectionMultiplicity (isSerreTorAdmissible_of_boundedBy_one hB hfin) =
      (((Module.length R (M ⊗[R] N)).untop (Module.length_ne_top_iff.mpr hfin) : ℕ) : ℤ) := by
  rw [serreIntersectionMultiplicity_eq_truncated _ hB
      (fun n _ ↦ (isSerreTorAdmissible_of_boundedBy_one hB hfin).isFiniteLength n),
    truncatedSerreMultiplicity_succ, truncatedSerreMultiplicity_zero]
  simp only [zero_add, pow_zero, one_mul]
  exact congrArg Nat.cast (untop_length_congr (torZeroEquiv M N).length_eq)

/-- Nonnegativity `0 ≤ χ^R(M, N)` under higher-`Tor` vanishing. -/
theorem serreIntersectionMultiplicity_nonneg_of_boundedBy_one {M N : ModuleCat.{u} R}
    (hB : IsSerreTorBoundedBy M N 1) (hfin : IsFiniteLength R (M ⊗[R] N)) :
    0 ≤ serreIntersectionMultiplicity (isSerreTorAdmissible_of_boundedBy_one hB hfin) := by
  rw [serreIntersectionMultiplicity_of_boundedBy_one hB hfin]; exact Nat.cast_nonneg _

/-- **Left-flat collapse**: if `M` is flat over `R` and `M ⊗[R] N` has finite length, then
`χ^R(M, N) = ℓ_R(M ⊗[R] N)`. -/
theorem serreIntersectionMultiplicity_of_flat_left (M N : ModuleCat.{u} R) [Module.Flat R M]
    (hfin : IsFiniteLength R (M ⊗[R] N)) :
    ∃ h : IsSerreTorAdmissible M N,
      serreIntersectionMultiplicity h =
        (((Module.length R (M ⊗[R] N)).untop (Module.length_ne_top_iff.mpr hfin) : ℕ) : ℤ) :=
  have hB : IsSerreTorBoundedBy M N 1 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm]
    exact ModuleCat.isZero_Tor_succ_of_flat M N k
  ⟨isSerreTorAdmissible_of_boundedBy_one hB hfin,
    serreIntersectionMultiplicity_of_boundedBy_one hB hfin⟩
end DefinitionsAndCutoff

section BalancedTorAndEulerPoincare
variable {R : Type u} [CommRing R]

private def singleZeroTensorLeftXIso (M : ModuleCat.{u} R)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (j : ℕ) :
    (HomologicalComplex.tensorObj ((single (ModuleCat.{u} R) (.down ℕ) 0).obj M) K).X j ≅
      ((((tensoringLeft (ModuleCat.{u} R)).obj M).mapHomologicalComplex (.down ℕ)).obj K).X j :=
  mapBifunctorSingleSummandIso _ K (curriedTensor (ModuleCat.{u} R)) (.down ℕ) 0 j j
    (zero_add j) (fun p q hpq hne ↦ by
      have hp : p ≠ 0 := by rintro rfl; exact hne ⟨rfl, by simpa using hpq⟩
      exact (tensorRight (K.X q)).map_isZero (isZero_single_obj_X (.down ℕ) 0 M p hp)) ≪≫
    ((singleObjXSelf (.down ℕ) 0 M) ⊗ᵢ Iso.refl (K.X j))

private def singleZeroTensorLeftIso (M : ModuleCat.{u} R) (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    HomologicalComplex.tensorObj ((single (ModuleCat.{u} R) (.down ℕ) 0).obj M) K ≅
      (((tensoringLeft (ModuleCat.{u} R)).obj M).mapHomologicalComplex (.down ℕ)).obj K :=
  (Hom.isoOfComponents (fun j ↦ (singleZeroTensorLeftXIso M K j).symm) (fun i j hij ↦ by
    obtain rfl : j + 1 = i := hij
    simp only [singleZeroTensorLeftXIso, Iso.symm_hom, Iso.trans_inv, tensorIso_inv, Iso.refl_inv,
      Functor.mapHomologicalComplex_obj_d, Category.assoc, mapBifunctorSingleSummandIso_inv,
      curriedTensor_obj_map]
    rw [tensorHom_id, tensorHom_id, whisker_exchange_assoc]; congr 1
    rw [mapBifunctor.d_eq, Preadditive.comp_add, ChainComplex.ιTensorObj_D₁_zero,
      ChainComplex.ιTensorObj_D₂_succ _ _ 0 j j (zero_add (j + 1)), zero_add, pow_zero,
      one_smul])).symm

private lemma quasiIso_tensorHom_π_id (M N : ModuleCat.{u} R)
    (P : ProjectiveResolution M) (Q : ProjectiveResolution N) :
    QuasiIso (HomologicalComplex.tensorHom P.π (𝟙 Q.complex)) := by
  dsimp only [HomologicalComplex.tensorHom, HomologicalComplex.mapBifunctorMap]
  apply HomologicalComplex₂.quasiIso_total_map_of_rows; intro q
  have : Module.Flat R (Q.complex.X q) := Module.Flat.of_projective
  have : (tensorRight (Q.complex.X q)).PreservesHomology := inferInstance
  have hrow : (((HomologicalComplex.eval (ModuleCat.{u} R) (.down ℕ) q).mapHomologicalComplex
        (.down ℕ)).map ((((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex
          (.down ℕ) (.down ℕ)).map P.π).app Q.complex ≫
        (((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex (.down ℕ) (.down ℕ)).obj
          ((ChainComplex.single₀ (ModuleCat.{u} R)).obj M)).map (𝟙 Q.complex))) =
      ((tensorRight (Q.complex.X q)).mapHomologicalComplex (.down ℕ)).map P.π := by
    ext p : 1; simp; rfl
  rw [hrow]
  exact HomologicalComplex.quasiIso_map_of_preservesHomology P.π (tensorRight (Q.complex.X q))

private def torIsoLeftResAux {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (N : ModuleCat.{u} R) (Q : ProjectiveResolution N) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).obj M).obj N ≅
      ((((tensoringLeft (ModuleCat.{u} R)).obj N).mapHomologicalComplex (.down ℕ)).obj
        P.complex).homology n := by
  have := quasiIso_tensorHom_π_id M N P Q
  have := quasiIso_tensorHom_π_id N M Q P
  exact Q.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} R)).obj M) n ≪≫
    (homologyFunctor (ModuleCat.{u} R) (.down ℕ) n).mapIso
      (singleZeroTensorLeftIso M Q.complex).symm ≪≫
    (isoOfQuasiIsoAt (HomologicalComplex.tensorHom P.π (𝟙 Q.complex)) n).symm ≪≫
    (homologyFunctor (ModuleCat.{u} R) (.down ℕ) n).mapIso
      (TauCeti.NatChainComplex.koszulBraiding P.complex Q.complex) ≪≫
    isoOfQuasiIsoAt (HomologicalComplex.tensorHom Q.π (𝟙 P.complex)) n ≪≫
    (homologyFunctor (ModuleCat.{u} R) (.down ℕ) n).mapIso (singleZeroTensorLeftIso N P.complex)

/-- **Balanced `Tor` symmetry isomorphism** `Tor_n^R(M, N) ≅ Tor_n^R(N, M)`. -/
def torSymmIso (M N : ModuleCat.{u} R) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).obj M).obj N ≅ ((Tor (ModuleCat.{u} R) n).obj N).obj M :=
  let P := projectiveResolution M
  torIsoLeftResAux P N (projectiveResolution N) n ≪≫
    (P.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} R)).obj N) n).symm

/-- **Balanced `Tor` symmetry** as an `R`-linear equivalence `Tor_n^R(M, N) ≃ₗ[R] Tor_n^R(N, M)`. -/
def torSymmEquiv (M N : ModuleCat.{u} R) (n : ℕ) :
    (((Tor (ModuleCat.{u} R) n).obj M).obj N) ≃ₗ[R] (((Tor (ModuleCat.{u} R) n).obj N).obj M) :=
  (torSymmIso M N n).toLinearEquiv

/-- **Balanced `Tor` from a left projective resolution** `P` of `M`:
`Tor_n^R(M, N) ≅ H_n(P ⊗ N)`. -/
def torIsoLeftResolutionHomology {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (N : ModuleCat.{u} R) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).obj M).obj N ≅
      ((((tensorRight N).mapHomologicalComplex (.down ℕ)).obj P.complex)).homology n :=
  torIsoLeftResAux P N (projectiveResolution N) n ≪≫
    (homologyFunctor (ModuleCat.{u} R) (.down ℕ) n).mapIso
      (Hom.isoOfComponents (fun k ↦ β_ N (P.complex.X k)) fun i j _ ↦
        (BraidedCategory.braiding_naturality_right N (P.complex.d i j)).symm)

/-- Symmetry of `IsSerreTorBoundedBy` over a commutative ring `R`. -/
theorem IsSerreTorBoundedBy.symm {M N : ModuleCat.{u} R} {B : ℕ}
    (h : IsSerreTorBoundedBy M N B) : IsSerreTorBoundedBy N M B :=
  fun n hn ↦ (h n hn).of_iso (torSymmIso M N n).symm

/-- Symmetry of `IsSerreTorAdmissible` over a commutative ring `R`. -/
theorem IsSerreTorAdmissible.symm {M N : ModuleCat.{u} R}
    (h : IsSerreTorAdmissible M N) : IsSerreTorAdmissible N M :=
  ⟨fun n ↦ (torSymmEquiv M N n).isFiniteLength (h.isFiniteLength n),
    let ⟨B, hB⟩ := h.2; ⟨B, hB.symm⟩⟩

/-- **Symmetry of Serre's intersection multiplicity**: `χ^R(M, N) = χ^R(N, M)`. -/
theorem serreIntersectionMultiplicity_comm {M N : ModuleCat.{u} R}
    (h : IsSerreTorAdmissible M N) :
    serreIntersectionMultiplicity h = serreIntersectionMultiplicity h.symm := by
  obtain ⟨B, hB⟩ := h.exists_isSerreTorBoundedBy
  rw [serreIntersectionMultiplicity_eq_truncated h hB (fun n _ ↦ h.isFiniteLength n),
    serreIntersectionMultiplicity_eq_truncated h.symm hB.symm (fun n _ ↦ h.symm.isFiniteLength n),
    truncatedSerreMultiplicity, truncatedSerreMultiplicity]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _ <| congrArg Nat.cast <|
    untop_length_congr (torSymmEquiv M N n).length_eq

/-- **Right-flat collapse**: if `N` is flat over `R` and `M ⊗[R] N` has finite length, then
`χ^R(M, N) = ℓ_R(M ⊗[R] N)`. -/
theorem serreIntersectionMultiplicity_of_flat_right (M N : ModuleCat.{u} R) [Module.Flat R N]
    (hfin : IsFiniteLength R (M ⊗[R] N)) :
    ∃ h : IsSerreTorAdmissible M N,
      serreIntersectionMultiplicity h =
        (((Module.length R (M ⊗[R] N)).untop (Module.length_ne_top_iff.mpr hfin) : ℕ) : ℤ) :=
  have hBN : IsSerreTorBoundedBy N M 1 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm]
    exact ModuleCat.isZero_Tor_succ_of_flat N M k
  ⟨isSerreTorAdmissible_of_boundedBy_one hBN.symm hfin,
    serreIntersectionMultiplicity_of_boundedBy_one hBN.symm hfin⟩

private lemma length_ker_add_range' {A B : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) :
    Module.length R A = Module.length R (LinearMap.ker f) + Module.length R (LinearMap.range f) :=
  Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
    (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict f)
    (fun x ↦ by simp [Subtype.ext_iff])

private lemma length_sc_homology_add (S : ShortComplex (ModuleCat.{u} R)) :
    Module.length R (LinearMap.ker S.g.hom) =
      Module.length R (LinearMap.range S.f.hom) + Module.length R S.homology := by
  have hle : LinearMap.range S.f.hom ≤ LinearMap.ker S.g.hom :=
    fun _ ⟨y, hy⟩ ↦ hy ▸ LinearMap.mem_ker.mpr (S.moduleCat_zero_apply y)
  have h1 : Module.length R (LinearMap.ker S.g.hom) =
      Module.length R (LinearMap.range S.moduleCatToCycles) + Module.length R S.homology := by
    rw [S.moduleCatHomologyIso.toLinearEquiv.length_eq, ShortComplex.moduleCatLeftHomologyData_H]
    exact Module.length_eq_add_of_exact _ _ (Submodule.subtype_injective _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [h1, ShortComplex.moduleCatToCycles,
    LinearMap.range_codRestrict _ _ (fun x ↦ LinearMap.mem_ker.mpr (S.moduleCat_zero_apply x)),
    (Submodule.comapSubtypeEquivOfLe hle).length_eq]

private lemma length_X_zero (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    Module.length R (K.X 0) =
      Module.length R (K.homology 0) + Module.length R (LinearMap.range (K.d 1 0).hom) := by
  have h1 := length_sc_homology_add (K.sc' 1 0 0)
  have e : K.homology 0 ≅ (K.sc' 1 0 0).homology :=
    ShortComplex.homologyMapIso (K.isoSc' 1 0 0 (by simp) (by simp))
  have hg : (K.sc' 1 0 0).g = 0 := K.shape 0 0 (by simp)
  have hker : Module.length R (LinearMap.ker (K.sc' 1 0 0).g.hom) = Module.length R (K.X 0) := by
    rw [hg, ModuleCat.hom_zero, LinearMap.ker_zero, Module.length_top]; rfl
  rw [← hker, h1, e.toLinearEquiv.length_eq, add_comm]; rfl

private lemma length_X_succ (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    Module.length R (K.X (n + 1)) =
      Module.length R (K.homology (n + 1)) +
        Module.length R (LinearMap.range (K.d (n + 2) (n + 1)).hom) +
        Module.length R (LinearMap.range (K.d (n + 1) n).hom) := by
  have h1 : Module.length R (LinearMap.ker (K.d (n + 1) n).hom) =
      Module.length R (LinearMap.range (K.d (n + 2) (n + 1)).hom) +
        Module.length R (K.sc' (n + 2) (n + 1) n).homology :=
    length_sc_homology_add (K.sc' (n + 2) (n + 1) n)
  have e : K.homology (n + 1) ≅ (K.sc' (n + 2) (n + 1) n).homology :=
    ShortComplex.homologyMapIso (K.isoSc' (n + 2) (n + 1) n (by simp) (by simp))
  rw [length_ker_add_range' (K.d (n + 1) n).hom, h1, e.toLinearEquiv.length_eq]; ac_rfl

private lemma isFiniteLength_homology_of_X (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
    (hX : IsFiniteLength R (K.X n)) : IsFiniteLength R (K.homology n) :=
  IsFiniteLength.of_surjective (IsFiniteLength.of_injective hX
    ((ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance))
    ((ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance)

/-- **Euler–Poincaré admissibility (right resolution)**: bounded `Q → N` with finite-length
`M ⊗[R] Q_n` implies `IsSerreTorAdmissible M N`. -/
theorem isSerreTorAdmissible_of_projectiveResolution_right {M N : ModuleCat.{u} R}
    (Q : ProjectiveResolution N) (B : ℕ) (hvan : ∀ n, B ≤ n → IsZero (Q.complex.X n))
    (hfin : ∀ n < B, IsFiniteLength R (M ⊗[R] Q.complex.X n)) : IsSerreTorAdmissible M N := by
  let K := (((tensoringLeft (ModuleCat.{u} R)).obj M).mapHomologicalComplex (.down ℕ)).obj Q.complex
  refine isSerreTorAdmissible_of_boundedBy (B := B) (fun n hn ↦ ?_) fun n hn ↦ ?_
  · let e : ((Tor (ModuleCat.{u} R) n).obj M).obj N ≅ K.homology n :=
      Q.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} R)).obj M) n
    exact (((K.exactAt_iff n).mpr (ShortComplex.exact_of_isZero_X₂ _
      (((tensoringLeft (ModuleCat.{u} R)).obj M).map_isZero (hvan n hn)))).isZero_homology).of_iso e
  · let e : ((Tor (ModuleCat.{u} R) n).obj M).obj N ≅ K.homology n :=
      Q.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} R)).obj M) n
    exact e.symm.toLinearEquiv.isFiniteLength (isFiniteLength_homology_of_X K n (hfin n hn))

/-- **Euler–Poincaré realization (right resolution)**:
`χ^R(M, N) = ∑_{n < B} (-1)^n ℓ_R(M ⊗[R] Q_n)` on any bounded projective resolution `Q` of `N`. -/
theorem serreIntersectionMultiplicity_eq_sum_projectiveResolution_right {M N : ModuleCat.{u} R}
    (Q : ProjectiveResolution N) (B : ℕ) (hvan : ∀ n, B ≤ n → IsZero (Q.complex.X n))
    (hfin : ∀ n < B, IsFiniteLength R (M ⊗[R] Q.complex.X n)) :
    serreIntersectionMultiplicity
        (isSerreTorAdmissible_of_projectiveResolution_right Q B hvan hfin) =
      ∑ n ∈ (Finset.range B).attach, (-1 : ℤ) ^ (n : ℕ) *
        (((Module.length R (M ⊗[R] Q.complex.X n)).untop
          (Module.length_ne_top_iff.mpr (hfin n (Finset.mem_range.mp n.2))) : ℕ) : ℤ) := by
  let hadm := isSerreTorAdmissible_of_projectiveResolution_right Q B hvan hfin
  let K := (((tensoringLeft (ModuleCat.{u} R)).obj M).mapHomologicalComplex (.down ℕ)).obj Q.complex
  have hB : IsSerreTorBoundedBy M N B := fun n hn ↦ by
    let e : ((Tor (ModuleCat.{u} R) n).obj M).obj N ≅ K.homology n :=
      Q.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} R)).obj M) n
    exact (((K.exactAt_iff n).mpr (ShortComplex.exact_of_isZero_X₂ _
      (((tensoringLeft (ModuleCat.{u} R)).obj M).map_isZero (hvan n hn)))).isZero_homology).of_iso e
  have hfinK : ∀ k : ℕ, IsFiniteLength R (K.X k) := fun k ↦ by
    by_cases hk : k < B
    · exact hfin k hk
    · have : Subsingleton (K.X k) := ModuleCat.isZero_iff_subsingleton.mp
        (((tensoringLeft (ModuleCat.{u} R)).obj M).map_isZero (hvan k (Nat.not_lt.mp hk)))
      exact IsFiniteLength.of_subsingleton
  let c : ℕ → ℕ := fun
    | 0 => 0
    | k + 1 => finLen (LinearMap.range (K.d (k + 1) k).hom)
        (IsFiniteLength.of_injective (hfinK k) (Submodule.subtype_injective _))
  have hcB : c B = 0 := by
    cases B with
    | zero => rfl
    | succ m =>
      have hd : K.d (m + 1) m = 0 :=
        (((tensoringLeft (ModuleCat.{u} R)).obj M).map_isZero (hvan (m + 1) le_rfl)).eq_of_src _ _
      exact ENat.natCast_inj.mp (by
        rw [coe_finLen, hd, ModuleCat.hom_zero, LinearMap.range_zero, Module.length_bot,
          Nat.cast_zero])
  have htel := alternating_range_sum_eq B (fun i ↦ finLen (K.X i) (hfinK i))
    (fun i ↦ finLen (K.homology i) (isFiniteLength_homology_of_X K i (hfinK i))) c rfl hcB
    fun i _ ↦ by
      cases i with
      | zero =>
        change (finLen (K.X 0) _ : ℤ) = finLen (K.homology 0) _ +
          finLen (LinearMap.range (K.d 1 0).hom) _ + (0 : ℕ)
        rw [Nat.cast_zero, add_zero]; exact_mod_cast finLen_eq_add (length_X_zero K)
      | succ k =>
        exact_mod_cast (ENat.natCast_inj.mp (by
          rw [Nat.cast_add, Nat.cast_add, coe_finLen, coe_finLen, coe_finLen, coe_finLen,
            length_X_succ K k]) :
          finLen (K.X (k + 1)) (hfinK (k + 1)) =
            finLen (K.homology (k + 1)) (isFiniteLength_homology_of_X K (k + 1) (hfinK (k + 1))) +
            finLen (LinearMap.range (K.d (k + 2) (k + 1)).hom) _ +
            finLen (LinearMap.range (K.d (k + 1) k).hom) _)
  have hLHS : truncatedSerreMultiplicity M N B (fun n _ ↦ hadm.isFiniteLength n) =
      ∑ i ∈ Finset.range B, (-1 : ℤ) ^ i *
        (finLen (K.homology i) (isFiniteLength_homology_of_X K i (hfinK i)) : ℤ) :=
    sum_attach_range_eq B (fun n _ ↦ (-1 : ℤ) ^ n * (finLen _ (hadm.isFiniteLength n) : ℤ)) _
      fun n _ ↦ by
        let e : ((Tor (ModuleCat.{u} R) n).obj M).obj N ≅ K.homology n :=
          Q.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} R)).obj M) n
        exact congrArg ((-1 : ℤ) ^ n * ·)
          (congrArg Nat.cast (untop_length_congr e.toLinearEquiv.length_eq))
  have hRHS : (∑ n ∈ (Finset.range B).attach, (-1 : ℤ) ^ (n : ℕ) *
        (((Module.length R (M ⊗[R] Q.complex.X n)).untop
          (Module.length_ne_top_iff.mpr (hfin n (Finset.mem_range.mp n.2))) : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range B, (-1 : ℤ) ^ i * (finLen (K.X i) (hfinK i) : ℤ) :=
    sum_attach_range_eq B (fun n hn ↦ (-1 : ℤ) ^ n * (finLen _ (hfin n hn) : ℤ)) _ fun _ _ ↦ rfl
  rw [serreIntersectionMultiplicity_eq_truncated hadm hB (fun n _ ↦ hadm.isFiniteLength n),
    hLHS, hRHS, htel]

/-- **Euler–Poincaré admissibility (left resolution)**: bounded `P → M` with finite-length
`P_n ⊗[R] N` implies `IsSerreTorAdmissible M N`. -/
theorem isSerreTorAdmissible_of_projectiveResolution_left {M N : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (B : ℕ) (hvan : ∀ n, B ≤ n → IsZero (P.complex.X n))
    (hfin : ∀ n < B, IsFiniteLength R (P.complex.X n ⊗[R] N)) : IsSerreTorAdmissible M N :=
  (isSerreTorAdmissible_of_projectiveResolution_right P B hvan fun n hn ↦
    (TensorProduct.comm R N (P.complex.X n)).symm.isFiniteLength (hfin n hn)).symm

/-- **Euler–Poincaré realization (left resolution)**:
`χ^R(M, N) = ∑_{n < B} (-1)^n ℓ_R(P_n ⊗[R] N)` on any bounded projective resolution `P` of `M`. -/
theorem serreIntersectionMultiplicity_eq_sum_projectiveResolution_left {M N : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (B : ℕ) (hvan : ∀ n, B ≤ n → IsZero (P.complex.X n))
    (hfin : ∀ n < B, IsFiniteLength R (P.complex.X n ⊗[R] N)) :
    serreIntersectionMultiplicity
        (isSerreTorAdmissible_of_projectiveResolution_left P B hvan hfin) =
      ∑ n ∈ (Finset.range B).attach, (-1 : ℤ) ^ (n : ℕ) *
        (((Module.length R (P.complex.X n ⊗[R] N)).untop
          (Module.length_ne_top_iff.mpr (hfin n (Finset.mem_range.mp n.2))) : ℕ) : ℤ) := by
  have hfin' : ∀ n < B, IsFiniteLength R (N ⊗[R] P.complex.X n) := fun n hn ↦
    (TensorProduct.comm R N (P.complex.X n)).symm.isFiniteLength (hfin n hn)
  rw [serreIntersectionMultiplicity_comm,
    serreIntersectionMultiplicity_proof_irrel _
      (isSerreTorAdmissible_of_projectiveResolution_right P B hvan hfin'),
    serreIntersectionMultiplicity_eq_sum_projectiveResolution_right P B hvan hfin']
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _ <| congrArg Nat.cast <|
    untop_length_congr (TensorProduct.comm R N (P.complex.X n)).length_eq
end BalancedTorAndEulerPoincare
end ModuleCat

namespace CategoryTheory.ShortComplex.ShortExact
open ModuleCat
variable {R : Type u} [CommRing R]

private abbrev tensorRes {N : ModuleCat.{u} R} (P : ProjectiveResolution N)
    (X : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (((tensoringLeft (ModuleCat.{u} R)).obj X).mapHomologicalComplex (.down ℕ)).obj P.complex

private abbrev tensorResSC {N : ModuleCat.{u} R} (P : ProjectiveResolution N)
    (S : ShortComplex (ModuleCat.{u} R)) : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat.{u} R)).map S.f) (.down ℕ)).app
      P.complex)
    ((NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat.{u} R)).map S.g) (.down ℕ)).app
      P.complex)
    (by ext n : 2; simp [← comp_whiskerRight])

private lemma shortExact_tensorResSC {N : ModuleCat.{u} R} (P : ProjectiveResolution N)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) : (tensorResSC P S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have : Module.Flat R (P.complex.X n) := Module.Flat.of_projective
  exact .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact)
    ((ModuleCat.mono_iff_injective _).mpr <| Module.Flat.rTensor_preserves_injective_linearMap _
      ((ModuleCat.mono_iff_injective _).mp hS.mono_f))
    ((ModuleCat.epi_iff_surjective _).mpr <|
      LinearMap.rTensor_surjective _ ((ModuleCat.epi_iff_surjective _).mp hS.epi_g))

private lemma isFiniteLength_X₂_of_exact {T : ShortComplex (ModuleCat.{u} R)} (hT : T.Exact)
    (h₁ : IsFiniteLength R T.X₁) (h₃ : IsFiniteLength R T.X₃) : IsFiniteLength R T.X₂ := by
  have hker : IsFiniteLength R (LinearMap.ker T.g.hom) := hT.moduleCat_range_eq_ker ▸
    IsFiniteLength.of_surjective h₁ (LinearMap.surjective_rangeRestrict T.f.hom)
  have hran :=
    IsFiniteLength.of_injective h₃ (Submodule.subtype_injective (LinearMap.range T.g.hom))
  rw [← Module.length_ne_top_iff] at hker hran ⊢
  rw [ModuleCat.length_ker_add_range' T.g.hom]; exact WithTop.add_ne_top.mpr ⟨hker, hran⟩

private lemma isFiniteLength_Tor_iff {N : ModuleCat.{u} R} (P : ProjectiveResolution N)
    (X : ModuleCat.{u} R) (n : ℕ) :
    IsFiniteLength R (((Tor (ModuleCat.{u} R) n).obj X).obj N) ↔
      IsFiniteLength R ((tensorRes P X).homology n) := by
  let e : ((Tor (ModuleCat.{u} R) n).obj X).obj N ≅ (tensorRes P X).homology n :=
    P.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} R)).obj X) n
  rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff, e.toLinearEquiv.length_eq]

private lemma isZero_Tor_iff' {N : ModuleCat.{u} R} (P : ProjectiveResolution N)
    (X : ModuleCat.{u} R) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) n).obj X).obj N) ↔ IsZero ((tensorRes P X).homology n) := by
  let e : ((Tor (ModuleCat.{u} R) n).obj X).obj N ≅ (tensorRes P X).homology n :=
    P.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} R)).obj X) n
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- **Extension closure of `IsSerreTorAdmissible` in the first variable**. -/
theorem isSerreTorAdmissible_left_X₂ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    {N : ModuleCat.{u} R} (h₁ : IsSerreTorAdmissible S.X₁ N)
    (h₃ : IsSerreTorAdmissible S.X₃ N) : IsSerreTorAdmissible S.X₂ N := by
  let P := CategoryTheory.projectiveResolution N
  have hT := shortExact_tensorResSC P hS
  obtain ⟨B₁, hB₁⟩ := h₁.2; obtain ⟨B₃, hB₃⟩ := h₃.2
  exact ⟨fun n ↦ (isFiniteLength_Tor_iff P S.X₂ n).mpr
    (isFiniteLength_X₂_of_exact (hT.homology_exact₂ n)
      ((isFiniteLength_Tor_iff P S.X₁ n).mp (h₁.isFiniteLength n))
      ((isFiniteLength_Tor_iff P S.X₃ n).mp (h₃.isFiniteLength n))),
    max B₁ B₃, fun n hn ↦ hS.isZero_Tor_X₂ N
      (hB₁ n ((le_max_left B₁ B₃).trans hn)) (hB₃ n ((le_max_right B₁ B₃).trans hn))⟩

/-- **Subobject two-out-of-three for `IsSerreTorAdmissible` in the first variable**. -/
theorem isSerreTorAdmissible_left_X₁ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    {N : ModuleCat.{u} R} (h₂ : IsSerreTorAdmissible S.X₂ N)
    (h₃ : IsSerreTorAdmissible S.X₃ N) : IsSerreTorAdmissible S.X₁ N := by
  let P := CategoryTheory.projectiveResolution N
  have hT := shortExact_tensorResSC P hS
  obtain ⟨B₂, hB₂⟩ := h₂.2; obtain ⟨B₃, hB₃⟩ := h₃.2
  refine ⟨fun n ↦ (isFiniteLength_Tor_iff P S.X₁ n).mpr
    (isFiniteLength_X₂_of_exact (hT.homology_exact₁ (n + 1) n rfl)
      ((isFiniteLength_Tor_iff P S.X₃ (n + 1)).mp (h₃.isFiniteLength (n + 1)))
      ((isFiniteLength_Tor_iff P S.X₂ n).mp (h₂.isFiniteLength n))),
    max B₂ B₃, fun n hn ↦ (isZero_Tor_iff' P S.X₁ n).mpr ?_⟩
  exact (hT.homology_exact₁ (n + 1) n rfl).isZero_X₂
    (((isZero_Tor_iff' P S.X₃ (n + 1)).mp
      (hB₃ (n + 1) (((le_max_right B₂ B₃).trans hn).trans (Nat.le_succ n)))).eq_of_src _ _)
    (((isZero_Tor_iff' P S.X₂ n).mp (hB₂ n ((le_max_left B₂ B₃).trans hn))).eq_of_tgt _ _)

/-- **Quotient two-out-of-three for `IsSerreTorAdmissible` in the first variable**. -/
theorem isSerreTorAdmissible_left_X₃ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    {N : ModuleCat.{u} R} (h₁ : IsSerreTorAdmissible S.X₁ N)
    (h₂ : IsSerreTorAdmissible S.X₂ N) : IsSerreTorAdmissible S.X₃ N := by
  let P := CategoryTheory.projectiveResolution N
  have hT := shortExact_tensorResSC P hS
  obtain ⟨B₁, hB₁⟩ := h₁.2; obtain ⟨B₂, hB₂⟩ := h₂.2
  refine ⟨fun n ↦ (isFiniteLength_Tor_iff P S.X₃ n).mpr ?_, max B₂ (B₁ + 1), fun n hn ↦ ?_⟩
  · cases n with
    | zero =>
      have := hT.epi_g
      exact IsFiniteLength.of_surjective
        ((isFiniteLength_Tor_iff P S.X₂ 0).mp (h₂.isFiniteLength 0))
        ((ModuleCat.epi_iff_surjective _).mp
          (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel (tensorResSC P S).g 0 (by simp)))
    | succ k =>
      exact isFiniteLength_X₂_of_exact (hT.homology_exact₃ (k + 1) k rfl)
        ((isFiniteLength_Tor_iff P S.X₂ (k + 1)).mp (h₂.isFiniteLength (k + 1)))
        ((isFiniteLength_Tor_iff P S.X₁ k).mp (h₁.isFiniteLength k))
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact hS.isZero_Tor_succ_X₃ N (hB₂ (k + 1) ((le_max_left B₂ (B₁ + 1)).trans hn))
      (hB₁ k (by have := (le_max_right B₂ (B₁ + 1)).trans hn; omega))

private lemma exact_mk_range_eq_ker {X₁ X₂ X₃ : ModuleCat.{u} R} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) :
    LinearMap.range f.hom = LinearMap.ker g.hom := h.moduleCat_range_eq_ker

/-- **Short-exact additivity of `χ^R` in the first variable**:
`χ^R(M₂, N) = χ^R(M₁, N) + χ^R(M₃, N)`. -/
theorem serreIntersectionMultiplicity_left {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) {N : ModuleCat.{u} R}
    (h₁ : IsSerreTorAdmissible S.X₁ N) (h₂ : IsSerreTorAdmissible S.X₂ N)
    (h₃ : IsSerreTorAdmissible S.X₃ N) :
    serreIntersectionMultiplicity h₂ =
      serreIntersectionMultiplicity h₁ + serreIntersectionMultiplicity h₃ := by
  obtain ⟨B₁, hB₁⟩ := h₁.2; obtain ⟨B₂, hB₂⟩ := h₂.2; obtain ⟨B₃, hB₃⟩ := h₃.2
  let m := max B₁ (max B₂ B₃)
  have hm₁ := hB₁.mono ((le_max_left B₁ _).trans (Nat.le_succ m))
  have hm₂ := hB₂.mono (((le_max_left B₂ B₃).trans (le_max_right B₁ _)).trans (Nat.le_succ m))
  have hm₃ := hB₃.mono (((le_max_right B₂ B₃).trans (le_max_right B₁ _)).trans (Nat.le_succ m))
  rw [serreIntersectionMultiplicity_eq_truncated h₁ hm₁ (fun n _ ↦ h₁.isFiniteLength n),
    serreIntersectionMultiplicity_eq_truncated h₂ hm₂ (fun n _ ↦ h₂.isFiniteLength n),
    serreIntersectionMultiplicity_eq_truncated h₃ hm₃ (fun n _ ↦ h₃.isFiniteLength n)]
  let P := CategoryTheory.projectiveResolution N
  let T := tensorResSC P S
  have hT : T.ShortExact := shortExact_tensorResSC P hS
  have hf₁ : ∀ i, IsFiniteLength R (T.X₁.homology i) :=
    fun i ↦ (isFiniteLength_Tor_iff P S.X₁ i).mp (h₁.isFiniteLength i)
  have hf₂ : ∀ i, IsFiniteLength R (T.X₂.homology i) :=
    fun i ↦ (isFiniteLength_Tor_iff P S.X₂ i).mp (h₂.isFiniteLength i)
  have hf₃ : ∀ i, IsFiniteLength R (T.X₃.homology i) :=
    fun i ↦ (isFiniteLength_Tor_iff P S.X₃ i).mp (h₃.isFiniteLength i)
  let c : ℕ → ℕ := fun
    | 0 => 0
    | k + 1 => ModuleCat.finLen (LinearMap.ker (HomologicalComplex.homologyMap T.f k).hom)
        (IsFiniteLength.of_injective (hf₁ k) (Submodule.subtype_injective _))
  have hcm : c (m + 1) = 0 := by
    have hz₃ := (isZero_Tor_iff' P S.X₃ (m + 1)).mp (hm₃ (m + 1) le_rfl)
    have hex₁ := exact_mk_range_eq_ker (hT.homology_exact₁ (m + 1) m rfl)
    rw [hz₃.eq_of_src (hT.δ (m + 1) m rfl) 0, ModuleCat.hom_zero, LinearMap.range_zero] at hex₁
    exact ENat.natCast_inj.mp
      (by rw [ModuleCat.coe_finLen, ← hex₁, Module.length_bot, Nat.cast_zero])
  have hkerEq {A B C : ModuleCat.{u} R} {f : A ⟶ B} {g : B ⟶ C} {w : f ≫ g = 0}
      (hex : (ShortComplex.mk f g w).Exact) {hA : IsFiniteLength R A}
      (hB : IsFiniteLength R B) :
      ModuleCat.finLen A hA =
        ModuleCat.finLen (LinearMap.ker f.hom)
          (IsFiniteLength.of_injective hA (Submodule.subtype_injective _)) +
        ModuleCat.finLen (LinearMap.ker g.hom)
          (IsFiniteLength.of_injective hB (Submodule.subtype_injective _)) :=
    ModuleCat.finLen_eq_add ((ModuleCat.length_ker_add_range' f.hom).trans <| by
      rw [(LinearEquiv.ofEq _ _ (exact_mk_range_eq_ker hex)).length_eq])
  have htel := ModuleCat.alternating_range_sum_eq (m + 1)
    (fun i ↦ ModuleCat.finLen (T.X₁.homology i) (hf₁ i) +
      ModuleCat.finLen (T.X₃.homology i) (hf₃ i))
    (fun i ↦ ModuleCat.finLen (T.X₂.homology i) (hf₂ i)) c rfl hcm fun i _ ↦ by
      cases i with
      | zero =>
        change ((ModuleCat.finLen (T.X₁.homology 0) (hf₁ 0) +
          ModuleCat.finLen (T.X₃.homology 0) (hf₃ 0) : ℕ) : ℤ) =
          ModuleCat.finLen (T.X₂.homology 0) (hf₂ 0) +
          ModuleCat.finLen (LinearMap.ker (HomologicalComplex.homologyMap T.f 0).hom) _ + (0 : ℕ)
        have := hT.epi_g
        have hl₁ := hkerEq (hT.homology_exact₂ 0) (hA := hf₁ 0) (hf₂ 0)
        have hl₂ : ModuleCat.finLen (T.X₂.homology 0) (hf₂ 0) =
            ModuleCat.finLen (LinearMap.ker (HomologicalComplex.homologyMap T.g 0).hom)
              (IsFiniteLength.of_injective (hf₂ 0) (Submodule.subtype_injective _)) +
            ModuleCat.finLen (T.X₃.homology 0) (hf₃ 0) :=
          ModuleCat.finLen_eq_add (Module.length_eq_add_of_exact _ _ (Submodule.subtype_injective _)
            ((ModuleCat.epi_iff_surjective _).mp
              (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel T.g 0 (by simp)))
            (LinearMap.exact_subtype_ker_map _))
        omega
      | succ k =>
        change ((ModuleCat.finLen (T.X₁.homology (k + 1)) (hf₁ (k + 1)) +
          ModuleCat.finLen (T.X₃.homology (k + 1)) (hf₃ (k + 1)) : ℕ) : ℤ) =
          ModuleCat.finLen (T.X₂.homology (k + 1)) (hf₂ (k + 1)) +
          ModuleCat.finLen (LinearMap.ker (HomologicalComplex.homologyMap T.f (k + 1)).hom) _ +
          ModuleCat.finLen (LinearMap.ker (HomologicalComplex.homologyMap T.f k).hom) _
        have hl₁ := hkerEq (hT.homology_exact₂ (k + 1)) (hA := hf₁ (k + 1)) (hf₂ (k + 1))
        have hl₂ := hkerEq (hT.homology_exact₃ (k + 1) k rfl) (hA := hf₂ (k + 1)) (hf₃ (k + 1))
        have hl₃ := hkerEq (hT.homology_exact₁ (k + 1) k rfl) (hA := hf₃ (k + 1)) (hf₁ k)
        omega
  have hcongr (X : ModuleCat.{u} R) (hX : IsSerreTorAdmissible X N)
      (hTX : ∀ i, IsFiniteLength R ((tensorRes P X).homology i)) :
      truncatedSerreMultiplicity X N (m + 1) (fun n _ ↦ hX.isFiniteLength n) =
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (ModuleCat.finLen _ (hTX i) : ℤ) :=
    ModuleCat.sum_attach_range_eq (m + 1)
      (fun n _ ↦ (-1 : ℤ) ^ n * (ModuleCat.finLen _ (hX.isFiniteLength n) : ℤ)) _ fun n _ ↦ by
        let e : ((Tor (ModuleCat.{u} R) n).obj X).obj N ≅ (tensorRes P X).homology n :=
          P.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} R)).obj X) n
        exact congrArg ((-1 : ℤ) ^ n * ·)
          (congrArg Nat.cast (ModuleCat.untop_length_congr e.toLinearEquiv.length_eq))
  rw [hcongr S.X₂ h₂ hf₂, hcongr S.X₁ h₁ hf₁, hcongr S.X₃ h₃ hf₃, ← htel, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring

/-- **Extension closure of `IsSerreTorAdmissible` in the second variable**. -/
theorem isSerreTorAdmissible_right_X₂ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    {M : ModuleCat.{u} R} (h₁ : IsSerreTorAdmissible M S.X₁)
    (h₃ : IsSerreTorAdmissible M S.X₃) : IsSerreTorAdmissible M S.X₂ :=
  (hS.isSerreTorAdmissible_left_X₂ h₁.symm h₃.symm).symm

/-- **Subobject two-out-of-three for `IsSerreTorAdmissible` in the second variable**. -/
theorem isSerreTorAdmissible_right_X₁ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    {M : ModuleCat.{u} R} (h₂ : IsSerreTorAdmissible M S.X₂)
    (h₃ : IsSerreTorAdmissible M S.X₃) : IsSerreTorAdmissible M S.X₁ :=
  (hS.isSerreTorAdmissible_left_X₁ h₂.symm h₃.symm).symm

/-- **Quotient two-out-of-three for `IsSerreTorAdmissible` in the second variable**. -/
theorem isSerreTorAdmissible_right_X₃ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    {M : ModuleCat.{u} R} (h₁ : IsSerreTorAdmissible M S.X₁)
    (h₂ : IsSerreTorAdmissible M S.X₂) : IsSerreTorAdmissible M S.X₃ :=
  (hS.isSerreTorAdmissible_left_X₃ h₁.symm h₂.symm).symm

/-- **Short-exact additivity of `χ^R` in the second variable**:
`χ^R(M, N₂) = χ^R(M, N₁) + χ^R(M, N₃)`. -/
theorem serreIntersectionMultiplicity_right {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) {M : ModuleCat.{u} R}
    (h₁ : IsSerreTorAdmissible M S.X₁) (h₂ : IsSerreTorAdmissible M S.X₂)
    (h₃ : IsSerreTorAdmissible M S.X₃) :
    serreIntersectionMultiplicity h₂ =
      serreIntersectionMultiplicity h₁ + serreIntersectionMultiplicity h₃ := by
  rw [serreIntersectionMultiplicity_comm h₂, serreIntersectionMultiplicity_comm h₁,
    serreIntersectionMultiplicity_comm h₃]
  exact hS.serreIntersectionMultiplicity_left h₁.symm h₂.symm h₃.symm
end CategoryTheory.ShortComplex.ShortExact

namespace ModuleCat

/-- Non-vacuity and non-tautology witnesses on `[Nontrivial]` `ℤ`-modules for
`IsSerreTorBoundedBy` and `IsSerreTorAdmissible`. -/
theorem exists_nontrivial_serreTorBoundedBy_witnesses :
    (∃ M N : ModuleCat.{0} ℤ, Nontrivial M ∧ Nontrivial N ∧
      IsSerreTorBoundedBy M N 1 ∧ IsSerreTorAdmissible M N) ∧
    (∃ M N : ModuleCat.{0} ℤ, Nontrivial M ∧ Nontrivial N ∧ ¬ IsSerreTorBoundedBy M N 0) := by
  refine ⟨?_, ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, inferInstance, inferInstance, fun h ↦ ?_⟩
  · let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
    let N : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
    have hfinN : IsFiniteLength ℤ (ZMod 2) :=
      isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩
    have hfinT : IsFiniteLength ℤ (M ⊗[ℤ] N) :=
      (TensorProduct.lid ℤ (ZMod 2)).symm.isFiniteLength hfinN
    have hB : IsSerreTorBoundedBy M N 1 := fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm]
      exact ModuleCat.isZero_Tor_succ_of_flat M N k
    exact ⟨M, N, inferInstanceAs (Nontrivial ℤ), inferInstanceAs (Nontrivial (ZMod 2)),
      hB, isSerreTorAdmissible_of_boundedBy_one hB hfinT⟩
  · have hsub : Subsingleton (((Tor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
        (ModuleCat.of ℤ ℤ)) :=
      ModuleCat.isZero_iff_subsingleton.mp (h 0 le_rfl)
    have hZ : Subsingleton ℤ :=
      (torZeroEquiv (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) ≪≫ₗ
        TensorProduct.lid ℤ ℤ).symm.toEquiv.subsingleton
    exact one_ne_zero (hZ.elim (1 : ℤ) 0)

end ModuleCat
